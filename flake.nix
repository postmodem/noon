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
        ./src
        (lib.fileset.maybeMissing ./runtime)
        (lib.fileset.maybeMissing ./docs/language.md)
        (lib.fileset.maybeMissing ./tests)
        (lib.fileset.maybeMissing ./examples)
      ];

      src = lib.fileset.toSource {
        root = ./.;
        fileset = crateFiles;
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
      });

      apps = forAllSystems (pkgs: {
        default = {
          type = "app";
          program = lib.getExe (noonFor pkgs);
          meta = (noonFor pkgs).meta;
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
            packages = devPackages ++ [ pkgs.lean4 ];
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
        }
      );

      formatter = forAllSystems (pkgs: pkgs.nixfmt-tree);
    };
}
