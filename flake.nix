{
  description = "Noon: a compiled full-stack web language built around scopes, entities, components, policies, and reactive views";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

  outputs =
    { self, nixpkgs }:
    let
      inherit (nixpkgs) lib;

      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];

      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      version = (lib.importTOML ./Cargo.toml).package.version;

      crateFiles = lib.fileset.unions [
        ./Cargo.toml
        ./Cargo.lock
        ./build.rs
        ./src
        (lib.fileset.maybeMissing ./runtime)
        (lib.fileset.maybeMissing ./docs/language.md)
        (lib.fileset.maybeMissing ./tests)
        (lib.fileset.maybeMissing ./examples)
        ./proofs
      ];

      src = lib.fileset.toSource {
        root = ./.;
        fileset = crateFiles;
      };

      proofsSrc = lib.fileset.toSource {
        root = ./.;
        fileset = lib.fileset.unions [
          ./proofs
          ./src/order_key.rs
          ./src/safe_url.rs
          ./src/query_codec.rs
          ./runtime/core.mjs
          ./runtime/client_view.mjs
          ./examples/screenplay.lean
          ./tests/lean
          ./tools/cert-mutants.sh
        ];
      };

      proofsFor =
        pkgs:
        pkgs.stdenvNoCC.mkDerivation {
          pname = "noon-proofs";
          inherit version;
          src = lib.fileset.toSource {
            root = ./proofs;
            fileset = lib.fileset.unions [
              ./proofs/lakefile.toml
              ./proofs/lean-toolchain
              ./proofs/Noon.lean
              ./proofs/Noon
            ];
          };
          nativeBuildInputs = [ pkgs.lean4 ];
          buildPhase = ''
            export HOME=$TMPDIR
            lake build --wfail
          '';
          installPhase = ''
            mkdir -p $out
            cp -r lakefile.toml lean-toolchain Noon.lean Noon .lake $out/
            # The source hash `noon prove` checks: for each embedded file in path
            # order, its path, NUL, its length in decimal, NUL, and its bytes.
            for f in $(find lakefile.toml Noon.lean Noon -type f | LC_ALL=C sort); do
              printf '%s\0%s\0' "$f" "$(stat -c %s "$f")"
              cat "$f"
            done | sha256sum | cut -d' ' -f1 > $out/noon-prelude.sha256
          '';
        };

      noonFor =
        pkgs:
        pkgs.rustPlatform.buildRustPackage {
          pname = "noon";
          inherit version src;
          cargoLock.lockFile = ./Cargo.lock;

          nativeBuildInputs = [ pkgs.makeWrapper ];
          nativeCheckInputs = [ pkgs.nodejs_22 ];
          doCheck = false;
          cargoTestFlags = [
            "--bins"
            "--test"
            "suite"
          ];

          preCheck = ''
            export NOON_NODE=${lib.getExe pkgs.nodejs_22}
          '';

          postInstall = ''
            wrapProgram $out/bin/noon \
              --set-default NOON_NODE ${lib.getExe pkgs.nodejs_22}
          '';

          meta = {
            description = "Compiler for the Noon language";
            license = lib.licenses.mit;
            mainProgram = "noon";
          };
        };

      proveFor =
        pkgs:
        pkgs.writeShellScriptBin "noon-prove" ''
          export NOON_LEAN=${lib.getBin pkgs.lean4}/bin
          export NOON_LEAN_PRELUDE=${proofsFor pkgs}
          export NOON_NODE=${lib.getExe pkgs.nodejs_22}
          exec ${lib.getExe (noonFor pkgs)} prove "$@"
        '';

      suiteFor =
        pkgs:
        (noonFor pkgs).overrideAttrs {
          pname = "noon-suite";
          buildPhase = ''
            cargo test --offline --release --no-run --test suite
          '';
          doCheck = false;
          installPhase = ''
            install -D "$(find target/release/deps -name 'suite-*' -type f -executable)" \
              $out/bin/noon-suite
          '';
          postInstall = "";
          meta.mainProgram = "noon-suite";
        };

      unitFor =
        pkgs:
        (noonFor pkgs).overrideAttrs {
          pname = "noon-unit";
          buildPhase = ''
            cargo test --offline --release --no-run --bin noon
          '';
          doCheck = false;
          installPhase = ''
            install -D "$(find target/release/deps -name 'noon-*' -type f -executable)" \
              $out/bin/noon-unit
          '';
          postInstall = "";
          meta.mainProgram = "noon-unit";
        };

      suiteTestsFor =
        pkgs: names:
        let
          suite = lib.getExe (suiteFor pkgs);
          list = lib.concatStringsSep " " names;
          count = toString (builtins.length names);
        in
        ''
          found=$(${suite} --exact --list ${list} | grep -c ': test$' || true)
          if [ "$found" != ${count} ]; then
            echo "noon-suite: ${count} tests named, $found found" >&2
            exit 1
          fi
          ${suite} --exact ${list}
        '';
    in
    {
      packages = forAllSystems (pkgs: {
        default = noonFor pkgs;
        noon = noonFor pkgs;
        proofs = proofsFor pkgs;
      });

      apps = forAllSystems (pkgs: {
        default = {
          type = "app";
          program = lib.getExe (noonFor pkgs);
          meta = (noonFor pkgs).meta;
        };
        prove = {
          type = "app";
          program = lib.getExe (proveFor pkgs);
          meta.description = "Check a Noon program's certificate and print its guarantees report";
        };
      });

      devShells = forAllSystems (
        pkgs:
        let
          devPackages = [
            pkgs.cargo
            pkgs.rustc
            pkgs.clippy
            pkgs.rustfmt
            pkgs.rust-analyzer
            pkgs.nodejs_22
            pkgs.sqlite
            pkgs.nixfmt
          ];
        in
        {
          default = pkgs.mkShell {
            packages = devPackages;
            NOON_NODE = lib.getExe pkgs.nodejs_22;
          };

          proofs = pkgs.mkShell {
            packages = devPackages ++ [
              pkgs.lean4
              pkgs.stdenv.cc
            ];
            NOON_NODE = lib.getExe pkgs.nodejs_22;
            NOON_LEAN = "${lib.getBin pkgs.lean4}/bin";
          };
        }
      );

      checks = forAllSystems (
        pkgs:
        let
          noon = noonFor pkgs;
        in
        {
          package = noon.overrideAttrs { doCheck = true; };

          clippy = noon.overrideAttrs (old: {
            pname = "noon-clippy";
            nativeBuildInputs = old.nativeBuildInputs ++ [ pkgs.clippy ];
            buildPhase = ''
              cargo clippy --offline --all-targets -- -D warnings
            '';
            doCheck = false;
            installPhase = ''
              touch $out
            '';
            postInstall = "";
          });

          rustfmt =
            pkgs.runCommand "check-rustfmt"
              {
                nativeBuildInputs = [
                  pkgs.cargo
                  pkgs.rustfmt
                ];
              }
              ''
                cd ${src}
                cargo fmt --check
                touch $out
              '';

          nixfmt =
            let
              nixFiles = lib.fileset.toSource {
                root = ./.;
                fileset = lib.fileset.fileFilter (file: file.hasExt "nix") ./.;
              };
            in
            pkgs.runCommand "check-nixfmt"
              {
                nativeBuildInputs = [ pkgs.nixfmt ];
              }
              ''
                find ${nixFiles} -name '*.nix' -exec nixfmt --check {} +
                touch $out
              '';

          sim =
            pkgs.runCommand "noon-sim-tests"
              {
                NOON_BIN = lib.getExe noon;
                NOON_NODE = lib.getExe pkgs.nodejs_22;
              }
              ''
                export HOME=$TMPDIR
                cd ${src}
                ${suiteTestsFor pkgs [
                  "sim_programs"
                  "sim_programs_expected_failures"
                  "v07_screenplay_drives"
                ]}
                touch $out
              '';

          proofs =
            pkgs.runCommandCC "noon-proofs-checks"
              {
                nativeBuildInputs = [
                  pkgs.lean4
                  pkgs.rustc
                  pkgs.nodejs_22
                ];
              }
              ''
                export HOME=$TMPDIR
                cp -r ${proofsSrc}/. work
                chmod -R u+w work
                cd work/proofs

                if grep -rnE '\bsorry\b|^\s*(private |protected )?axiom\b|native_decide|\bunsafe\b|implemented_by|@\[extern' --include='*.lean' --exclude-dir=Mutants .; then
                  echo "proofs: forbidden construct" >&2
                  exit 1
                fi

                lake build --wfail Noon Examples

                lake env lean Audit.lean > audit.txt
                printf 'import Examples.Tiny\n#print axioms guarantees\n' > $TMPDIR/ExampleAudit.lean
                lake env lean $TMPDIR/ExampleAudit.lean >> audit.txt
                printf 'import Examples.Forms\n#print axioms Forms.guarantees\n' > $TMPDIR/FormsAudit.lean
                lake env lean $TMPDIR/FormsAudit.lean >> audit.txt
                if grep -v -E "^'[^']+' (depends on axioms: \[[^]]*\]|does not depend on any axioms)$" audit.txt; then
                  echo "proofs: unexpected axiom audit line" >&2
                  exit 1
                fi
                if grep -o -E "\[[^]]*\]" audit.txt | tr -d '[]' | tr ',' '\n' | sed 's/^ *//' \
                    | grep -v -x -E 'propext|Classical\.choice|Quot\.sound'; then
                  echo "proofs: axiom outside propext, Classical.choice, Quot.sound" >&2
                  exit 1
                fi

                lake env leanchecker Noon
                lake env leanchecker Examples.Tiny
                lake env leanchecker Examples.Forms

                # Every certificate golden: proved by the kernel, audited, and re-checked.
                bash Goldens.sh $TMPDIR/goldens ../examples/screenplay.lean ../tests/lean/*.lean

                bash Mutants/run.sh $TMPDIR/mutants

                lake build orderkey-diff
                rustc --edition 2024 -O -o $TMPDIR/orderkey-harness Diff/orderkey/harness.rs
                bash Diff/orderkey/run.sh .lake/build/bin/orderkey-diff $TMPDIR/orderkey-harness \
                  ../runtime/core.mjs $TMPDIR/orderkey

                lake build safeurl-diff
                rustc --edition 2024 -O -o $TMPDIR/safeurl-harness Diff/safeurl/harness.rs
                bash Diff/safeurl/run.sh .lake/build/bin/safeurl-diff $TMPDIR/safeurl-harness \
                  ../runtime/core.mjs $TMPDIR/safeurl

                lake build querycodec-diff
                rustc --edition 2024 -O -o $TMPDIR/querycodec-harness Diff/querycodec/harness.rs
                bash Diff/querycodec/run.sh .lake/build/bin/querycodec-diff $TMPDIR/querycodec-harness \
                  ../runtime/core.mjs $TMPDIR/querycodec

                lake build keybind-diff
                bash Diff/keybind/run.sh .lake/build/bin/keybind-diff \
                  ../runtime/client_view.mjs $TMPDIR/keybind

                lake build sql-diff js-diff
                bash Diff/sql/run.sh .lake/build/bin/sql-diff $TMPDIR/sql
                bash Diff/js/run.sh .lake/build/bin/js-diff ../runtime/core.mjs $TMPDIR/js

                lake build meaning-diff
                bash Diff/meaning/dump.sh Examples/Tiny.lean $TMPDIR/tiny.dump
                .lake/build/bin/meaning-diff $TMPDIR/tiny.dump 1000 > $TMPDIR/tiny.meaning.jsonl
                if ! tail -n 1 $TMPDIR/tiny.meaning.jsonl | grep -q '^{"done":true,"databases":1000,'; then
                  echo "proofs: the meaning differential did not finish on the example" >&2
                  exit 1
                fi

                mkdir -p $TMPDIR/meaning
                for cert in ../examples/screenplay.lean ../tests/lean/*.lean; do
                  name=$(basename "$cert" .lean)
                  dbs=1000
                  if [ "$name" = screenplay ]; then dbs=10000; fi
                  bash Diff/meaning/dump.sh "$cert" $TMPDIR/meaning/$name.dump
                  .lake/build/bin/meaning-diff $TMPDIR/meaning/$name.dump $dbs > $TMPDIR/meaning/$name.jsonl
                done
                (
                  cd ${src}
                  NOON_MEANING_DIR=$TMPDIR/meaning NOON_NODE=${lib.getExe pkgs.nodejs_22} \
                    ${lib.getExe (unitFor pkgs)} --exact emit::oracle::tests::v08_meaning_differential --nocapture
                )

                # Text-level mutants of real certificates, each rejected by its item.
                (
                  cd ${src}
                  NOON_MUTANTS_DIR=$TMPDIR/cert-mutants \
                    ${lib.getExe (unitFor pkgs)} --exact emit::lean::tests::v08_certificate_mutants
                )
                bash ../tools/cert-mutants.sh . $TMPDIR/cert-mutants

                # `noon prove` through the prove app: the screenplay report is its
                # golden; `--json` is one JSON object; a prebuilt prelude whose
                # recorded hash differs is not used.
                (
                  cd ${src}
                  ${lib.getExe (proveFor pkgs)} examples/screenplay.noon > $TMPDIR/screenplay.prove
                  diff -u examples/screenplay.prove $TMPDIR/screenplay.prove
                  ${lib.getExe (proveFor pkgs)} examples/screenplay.noon --json > $TMPDIR/screenplay.json
                  ${lib.getExe pkgs.nodejs_22} -e 'const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")); if (Object.keys(r).join() !== "certificate,proved,tested,assumed,not_claimed,reveal_points") process.exit(1);' $TMPDIR/screenplay.json
                  cp -r ${proofsFor pkgs} $TMPDIR/stale-prelude
                  chmod -R u+w $TMPDIR/stale-prelude
                  echo 0000 > $TMPDIR/stale-prelude/noon-prelude.sha256
                  NOON_LEAN=${lib.getBin pkgs.lean4}/bin NOON_LEAN_PRELUDE=$TMPDIR/stale-prelude \
                    ${lib.getExe (noonFor pkgs)} prove examples/screenplay.noon > $TMPDIR/stale.prove 2> $TMPDIR/stale.err
                  grep -q -F 'noon: the prebuilt prelude in NOON_LEAN_PRELUDE does not match this compiler; building the embedded prelude' $TMPDIR/stale.err
                  diff -u examples/screenplay.prove $TMPDIR/stale.prove
                )

                touch $out
              '';
        }
      );

      formatter = forAllSystems (pkgs: pkgs.nixfmt-tree);
    };
}
