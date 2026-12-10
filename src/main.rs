//! The `noon` compiler and CLI.

#![forbid(unsafe_code)]

mod ast;
#[cfg_attr(not(test), allow(dead_code))]
mod case_map;
#[cfg_attr(not(test), allow(dead_code))]
mod case_tables;
mod check;
mod diag;
mod emit;
mod lexer;
mod loader;
mod migrate;
mod nir;
mod nir_interp;
mod nir_lower;
mod nir_own;
mod nir_view;
mod num_fmt;
mod order_key;
mod parser;
mod plan;
mod policy_sql;
mod prove;
// The decoding half of the codec serves its unit tests and the differential harness.
#[allow(dead_code)]
mod query_codec;
mod regex_vm;
mod rir;
mod routing;
mod safe_url;
mod sha256;
mod source;
mod sql_predicate;
mod sqlterm;
mod style;
mod tir;
mod vir;

use std::io::IsTerminal;
use std::path::PathBuf;
use std::process::{Command, ExitCode};

use source::SourceMap;

const USAGE: &str = "\
Usage:
  noon check FILE [--migrations DIR]                         type-check, policy-check, and validate FILE
  noon plan FILE [--migrations DIR]                          print schema_version, guards, SQL slices, and CSS budget
  noon build FILE [-o DIR] [--migrations DIR]                compile server, client, SQL, and CSS bundle
  noon run FILE [--port N] [--db PATH] [--migrations DIR] [--env dev|prod] [--secure-cookies] [--seed Name]
  noon seed FILE <SeedName> --db PATH [--migrations DIR] [--env dev|prod] [--arg JSON] [--json]
  noon migrate create FILE --name <slug> [--migrations DIR] [diff flags] [--json]
  noon migrate plan|up|status|verify|baseline FILE [--db PATH] [--migrations DIR] [flags] [--json]
  noon drive FILE [SCRIPT | -] [--migrations DIR]            run deterministic multi-client simulation
  noon emit-sql FILE                                         print generated SQLite DDL and query SQL
  noon emit-css FILE                                         print generated @layer atomic CSS
  noon emit-lean FILE [--migrations DIR]                     print the program's Lean certificate
  noon prove FILE [--migrations DIR] [--json]                check the certificate with Lean and print the guarantees report
  noon --version | --help

Environment:
  NOON_NODE    path to the Node 22.16+ executable (default: node)
  NOON_LEAN    directory holding the pinned `lean`, `lake`, and `leanchecker` (default: PATH)
  NOON_LEAN_PRELUDE  a prebuilt prelude (`packages.proofs`) for `noon prove`
";

const FAILURE: u8 = 1;
const USAGE_ERROR: u8 = 2;

struct Args {
    command: String,
    subcommand: Option<String>,
    file: PathBuf,
    out: Option<PathBuf>,
    port: Option<u16>,
    db: Option<PathBuf>,
    migrations: Option<PathBuf>,
    env: Option<String>,
    seed_name: Option<String>,
    arg_json: Option<String>,
    json_out: bool,
    secure_cookies: bool,
    allow_destructive: bool,
    no_backup: bool,
    migrate_create: migrate::create::MigrateCreateOpts,
    script: Option<PathBuf>,
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    match raw.first().map(String::as_str) {
        Some("--help" | "-h") => {
            print!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some("--version" | "-V") => {
            println!("noon {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        _ => {}
    }

    let args = match parse_args(&raw) {
        Ok(args) => args,
        Err(msg) => {
            eprintln!("noon: {msg}\n\n{USAGE}");
            return ExitCode::from(USAGE_ERROR);
        }
    };
    ExitCode::from(dispatch(&args))
}

fn parse_args(args: &[String]) -> Result<Args, String> {
    let mut iter = args.iter();
    let command = iter.next().ok_or("no command given")?.clone();
    if !matches!(
        command.as_str(),
        "check"
            | "plan"
            | "build"
            | "run"
            | "seed"
            | "migrate"
            | "drive"
            | "emit-sql"
            | "emit-css"
            | "emit-lean"
            | "prove"
    ) {
        return Err(format!("unknown command `{command}`"));
    }

    let subcommand = if command == "migrate" {
        let sub = iter
            .next()
            .ok_or("`noon migrate` requires a subcommand (`create`, `plan`, `up`, `status`, `verify`, `baseline`)")?
            .clone();
        if !matches!(
            sub.as_str(),
            "create" | "plan" | "up" | "status" | "verify" | "baseline"
        ) {
            return Err(format!("unknown `migrate` subcommand `{sub}`"));
        }
        Some(sub)
    } else {
        None
    };

    let mut file = None;
    let mut out = None;
    let mut port = None;
    let mut db = None;
    let mut migrations = None;
    let mut env = None;
    let mut seed_name = None;
    let mut arg_json = None;
    let mut json_out = false;
    let mut secure_cookies = false;
    let mut allow_destructive = false;
    let mut no_backup = false;
    let mut migrate_create = migrate::create::MigrateCreateOpts::default();
    let mut script = None;

    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-o" if command == "build" => {
                let p = iter.next().ok_or("`-o` needs a directory path")?;
                out = Some(PathBuf::from(p));
            }
            "--port" if command == "run" => {
                let raw_port = iter.next().ok_or("`--port` needs a port number")?;
                let parsed: u16 = raw_port
                    .parse()
                    .map_err(|_| format!("invalid port `{raw_port}`"))?;
                port = Some(parsed);
            }
            "--db"
                if matches!(command.as_str(), "run" | "seed")
                    || (command == "migrate"
                        && matches!(
                            subcommand.as_deref(),
                            Some("plan" | "up" | "status" | "verify" | "baseline")
                        )) =>
            {
                let p = iter.next().ok_or("`--db` needs a database path")?;
                db = Some(PathBuf::from(p));
            }
            "--migrations"
                if matches!(
                    command.as_str(),
                    "check"
                        | "plan"
                        | "build"
                        | "run"
                        | "seed"
                        | "migrate"
                        | "drive"
                        | "emit-lean"
                        | "prove"
                ) =>
            {
                let p = iter.next().ok_or("`--migrations` needs a directory path")?;
                migrations = Some(PathBuf::from(p));
            }
            "--env"
                if matches!(command.as_str(), "run" | "seed")
                    || (command == "migrate"
                        && matches!(subcommand.as_deref(), Some("up" | "baseline"))) =>
            {
                let v = iter.next().ok_or("`--env` needs `dev` or `prod`")?;
                if v != "dev" && v != "prod" {
                    return Err(format!(
                        "invalid `--env` value `{v}` (expected `dev` or `prod`)"
                    ));
                }
                env = Some(v.clone());
            }
            "--seed" if command == "run" => {
                let s = iter.next().ok_or("`--seed` needs a seed name")?;
                seed_name = Some(s.clone());
            }
            "--arg" if command == "seed" => {
                let j = iter.next().ok_or("`--arg` needs a JSON object")?;
                arg_json = Some(j.clone());
            }
            "--json" if command == "seed" || command == "migrate" || command == "prove" => {
                json_out = true;
                migrate_create.json = true;
            }
            "--secure-cookies" if command == "run" => {
                secure_cookies = true;
            }
            "--allow-destructive"
                if command == "migrate" && subcommand.as_deref() == Some("up") =>
            {
                allow_destructive = true;
            }
            "--no-backup" if command == "migrate" && subcommand.as_deref() == Some("up") => {
                no_backup = true;
            }
            "--name" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                let n = iter.next().ok_or("`--name` needs a snake_case slug")?;
                migrate_create.name = n.clone();
            }
            "--rename" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                let raw = iter.next().ok_or("`--rename` needs `Table.old=new`")?;
                migrate_create.renames.push(parse_col_rename_flag(raw)?);
            }
            "--rename-table" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                let raw = iter.next().ok_or("`--rename-table` needs `Old=New`")?;
                migrate_create
                    .table_renames
                    .push(parse_pair_eq(raw, "--rename-table")?);
            }
            "--rename-variant"
                if command == "migrate" && subcommand.as_deref() == Some("create") =>
            {
                let raw = iter
                    .next()
                    .ok_or("`--rename-variant` needs `Enum::Old=New`")?;
                migrate_create
                    .variant_renames
                    .push(parse_variant_flag(raw, "--rename-variant")?);
            }
            "--map-variant" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                let raw = iter.next().ok_or("`--map-variant` needs `Enum::Old=New`")?;
                migrate_create
                    .variant_maps
                    .push(parse_variant_flag(raw, "--map-variant")?);
            }
            "--fill" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                let raw = iter.next().ok_or("`--fill` needs `Table.col=<expr>`")?;
                migrate_create.fills.push(parse_fill_flag(raw)?);
            }
            "--accept-drops" if command == "migrate" && subcommand.as_deref() == Some("create") => {
                migrate_create.accept_drops = true;
            }
            flag if flag.starts_with('-') && flag != "-" => {
                return Err(format!("unknown option `{flag}` for `{command}`"));
            }
            positional => {
                if file.is_none() {
                    file = Some(PathBuf::from(positional));
                } else if command == "drive" && script.is_none() {
                    script = Some(PathBuf::from(positional));
                } else if command == "seed" && seed_name.is_none() {
                    seed_name = Some(positional.to_string());
                } else {
                    return Err(format!("unexpected argument `{positional}`"));
                }
            }
        }
    }

    let file = file.ok_or("no source file given")?;
    if command == "seed" {
        if seed_name.is_none() {
            return Err("`noon seed` requires a `<SeedName>`".into());
        }
        if db.is_none() {
            return Err("`noon seed` requires `--db PATH`".into());
        }
    }
    if command == "migrate" {
        match subcommand.as_deref() {
            Some("create") if migrate_create.name.is_empty() => {
                return Err("`noon migrate create` requires `--name <snake_name>`".into());
            }
            Some("up" | "status" | "verify" | "baseline") if db.is_none() => {
                return Err(format!(
                    "`noon migrate {}` requires `--db PATH`",
                    subcommand.as_deref().unwrap()
                ));
            }
            _ => {}
        }
    }
    Ok(Args {
        command,
        subcommand,
        file,
        out,
        port,
        db,
        migrations,
        env,
        seed_name,
        arg_json,
        json_out,
        secure_cookies,
        allow_destructive,
        no_backup,
        migrate_create,
        script,
    })
}

fn parse_pair_eq(raw: &str, flag: &str) -> Result<(String, String), String> {
    let Some((lhs, rhs)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `{flag}` value `{raw}` (expected `Old=New`)"
        ));
    };
    if lhs.is_empty() || rhs.is_empty() {
        return Err(format!(
            "invalid `{flag}` value `{raw}` (expected `Old=New`)"
        ));
    }
    Ok((lhs.to_string(), rhs.to_string()))
}

fn parse_col_rename_flag(raw: &str) -> Result<(String, String, String), String> {
    let Some((left, new_col)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `--rename` value `{raw}` (expected `Table.old=new`)"
        ));
    };
    let Some((tbl, old_col)) = left.split_once('.') else {
        return Err(format!(
            "invalid `--rename` value `{raw}` (expected `Table.old=new`)"
        ));
    };
    if tbl.is_empty() || old_col.is_empty() || new_col.is_empty() {
        return Err(format!(
            "invalid `--rename` value `{raw}` (expected `Table.old=new`)"
        ));
    }
    Ok((tbl.to_string(), old_col.to_string(), new_col.to_string()))
}

fn parse_variant_flag(raw: &str, flag: &str) -> Result<(String, String, String), String> {
    let Some((left, new_var)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `{flag}` value `{raw}` (expected `Enum::Old=New`)"
        ));
    };
    let Some((en, old_var)) = left.split_once("::") else {
        return Err(format!(
            "invalid `{flag}` value `{raw}` (expected `Enum::Old=New`)"
        ));
    };
    if en.is_empty() || old_var.is_empty() || new_var.is_empty() {
        return Err(format!(
            "invalid `{flag}` value `{raw}` (expected `Enum::Old=New`)"
        ));
    }
    Ok((en.to_string(), old_var.to_string(), new_var.to_string()))
}

fn parse_fill_flag(raw: &str) -> Result<(String, String, String), String> {
    let Some((left, expr)) = raw.split_once('=') else {
        return Err(format!(
            "invalid `--fill` value `{raw}` (expected `Table.col=<expr>`)"
        ));
    };
    let Some((tbl, col)) = left.split_once('.') else {
        return Err(format!(
            "invalid `--fill` value `{raw}` (expected `Table.col=<expr>`)"
        ));
    };
    if tbl.is_empty() || col.is_empty() || expr.is_empty() {
        return Err(format!(
            "invalid `--fill` value `{raw}` (expected `Table.col=<expr>`)"
        ));
    }
    Ok((tbl.to_string(), col.to_string(), expr.to_string()))
}

fn dispatch(args: &Args) -> u8 {
    let _ = (args.allow_destructive, args.no_backup);
    let mut sources = SourceMap::new();
    let color = std::io::stderr().is_terminal();

    let (program, _file_id) =
        match loader::load_program(&mut sources, &args.file, args.migrations.as_deref()) {
            Ok(loaded) => loaded,
            Err(loader::LoadError::Message(msg)) => {
                eprintln!("noon: {msg}");
                return FAILURE;
            }
            Err(loader::LoadError::Diagnostics(errors)) => {
                eprint!("{}", diag::render(&sources, &errors, color));
                return FAILURE;
            }
        };
    let tir = match check::check(program) {
        Ok(tir) => tir,
        Err(errors) => {
            eprint!("{}", diag::render(&sources, &errors, color));
            return FAILURE;
        }
    };
    let nir = match nir_lower::lower(&tir, &vir::build(&tir)) {
        Ok(nir) => nir,
        Err(errors) => {
            eprint!("{}", diag::render(&sources, &errors, color));
            return FAILURE;
        }
    };

    if args.command == "migrate" && args.subcommand.as_deref() == Some("create") {
        let dir = args
            .migrations
            .clone()
            .unwrap_or_else(|| sources.program_dir().join("migrations"));
        return match migrate::create::run_migrate_create(
            &mut sources,
            &args.file,
            &dir,
            &tir,
            &args.migrate_create,
        ) {
            Ok(code) => code,
            Err(msg) => {
                eprintln!("noon: {msg}");
                FAILURE
            }
        };
    }

    let migrations = if matches!(
        args.command.as_str(),
        "check" | "plan" | "build" | "run" | "seed" | "migrate" | "drive" | "emit-lean" | "prove"
    ) {
        match migrate::load_and_verify_migrations(
            &mut sources,
            &args.file,
            args.migrations.as_deref(),
            &tir,
        ) {
            Ok(m) => m,
            Err(migrate::MigrationLoadError::Message(msg)) => {
                eprintln!("noon: {msg}");
                return FAILURE;
            }
            Err(migrate::MigrationLoadError::Messages(msgs)) => {
                for m in msgs {
                    eprintln!("noon: {m}");
                }
                return FAILURE;
            }
            Err(migrate::MigrationLoadError::Diagnostics(errs)) => {
                eprint!("{}", diag::render(&sources, &errs, color));
                return FAILURE;
            }
        }
    } else {
        None
    };

    match args.command.as_str() {
        "check" => 0,
        "plan" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            let mut server = emit::server_plan(&tir, &rir, &nir);
            server.locate(&sources);
            print!(
                "{}",
                plan::format_plan(
                    &tir,
                    &rir,
                    &vir,
                    &nir,
                    &server,
                    migrations.as_ref(),
                    &sources
                )
            );
            0
        }
        "emit-sql" => {
            let rir = rir::build(&tir);
            print!("{}", rir.ddl);
            for route in &rir.routes {
                println!("\n-- route {} -> {}", route.path, route.view_name);
                for slice in &route.slices {
                    println!("-- slice: {}", slice.name);
                    println!("{};", slice.sql);
                }
            }
            0
        }
        "prove" => {
            let rir = rir::build(&tir);
            let server = emit::server_plan(&tir, &rir, &nir);
            prove::run(&tir, &rir, &server, &args.file, args.json_out)
        }
        "emit-lean" => {
            let rir = rir::build(&tir);
            let server = emit::server_plan(&tir, &rir, &nir);
            let base = args
                .file
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            print!("{}", emit::lean::emit_lean(&tir, &rir, &server, &base));
            0
        }
        "emit-css" => {
            let vir = vir::build(&tir);
            print!("{}", vir.css);
            0
        }
        "build" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            let out_dir = args.out.clone().unwrap_or_else(|| PathBuf::from("dist"));
            match emit::emit_bundle(&tir, &rir, &vir, &nir, migrations.as_ref(), &out_dir) {
                Ok(()) => 0,
                Err(msg) => {
                    eprintln!("noon: {msg}");
                    FAILURE
                }
            }
        }
        "run" => {
            if let Some(sname) = args.seed_name.as_deref() {
                match tir.seed_by_name.get(sname) {
                    None => {
                        eprintln!("noon: unknown seed `{sname}`");
                        return FAILURE;
                    }
                    Some(&idx) => {
                        let req: Vec<&str> = tir.seeds[idx]
                            .params
                            .iter()
                            .filter(|(_, _, has_def)| !has_def)
                            .map(|(n, _, _)| n.as_str())
                            .collect();
                        if !req.is_empty() {
                            eprintln!(
                                "noon: `--seed {sname}` requires parameters ({}); use `noon seed` with `--arg` instead",
                                req.join(", ")
                            );
                            return FAILURE;
                        }
                    }
                }
            }
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_server(
                &tir,
                &rir,
                &vir,
                &nir,
                migrations.as_ref(),
                &emit::RunServerOpts {
                    port: args.port.unwrap_or(3000),
                    db: args.db.as_deref(),
                    secure_cookies: args.secure_cookies,
                    env: args.env.as_deref(),
                    seed: args.seed_name.as_deref(),
                },
            )
        }
        "seed" => {
            let sname = args.seed_name.as_deref().unwrap();
            if !tir.seed_by_name.contains_key(sname) {
                eprintln!("noon: unknown seed `{sname}`");
                return FAILURE;
            }
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_seed(
                &tir,
                &rir,
                &vir,
                &nir,
                migrations.as_ref(),
                &emit::RunSeedOpts {
                    seed_name: sname,
                    db: args.db.as_deref().unwrap(),
                    env: args.env.as_deref(),
                    arg_json: args.arg_json.as_deref(),
                    json_out: args.json_out,
                },
            )
        }
        "migrate" => {
            let subcmd = args.subcommand.as_deref().unwrap_or("");
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_migrate(
                &tir,
                &rir,
                &vir,
                &nir,
                migrations.as_ref(),
                &emit::RunMigrateOpts {
                    subcmd,
                    db: args.db.as_deref(),
                    env: args.env.as_deref(),
                    allow_destructive: args.allow_destructive,
                    no_backup: args.no_backup,
                    json_out: args.json_out,
                },
            )
        }
        "drive" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_drive(
                &tir,
                &rir,
                &vir,
                &nir,
                migrations.as_ref(),
                args.script.as_deref(),
            )
        }
        other => {
            eprintln!("noon: `{other}` is not implemented yet");
            FAILURE
        }
    }
}

/// Builds a child `Command` for Node 22+ with `LD_LIBRARY_PATH` stripped.
#[allow(dead_code)]
pub fn node_command() -> Command {
    let bin = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
    let mut cmd = Command::new(bin);
    cmd.env_remove("LD_LIBRARY_PATH");
    cmd
}
