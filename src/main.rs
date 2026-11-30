//! The `noon` compiler and CLI.

#![forbid(unsafe_code)]

mod ast;
mod check;
mod diag;
mod emit;
mod lexer;
mod parser;
mod plan;
mod rir;
mod sha256;
mod source;
mod style;
mod tir;
mod vir;

use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use source::SourceMap;

const USAGE: &str = "\
Usage:
  noon check FILE                         type-check, policy-check, and validate FILE
  noon plan FILE                          print schema_version, guards, SQL slices, and CSS budget
  noon build FILE [-o DIR]                compile server, client, SQL, and CSS bundle
  noon run FILE [--port N] [--db PATH] [--secure-cookies]  compile and serve locally on Node 22+
  noon drive FILE [SCRIPT | -]            run deterministic multi-client simulation
  noon emit-sql FILE                      print generated SQLite DDL and query SQL
  noon emit-css FILE                      print generated @layer atomic CSS
  noon --version | --help

Environment:
  NOON_NODE    path to the Node 22+ executable (default: node)
";

const FAILURE: u8 = 1;
const USAGE_ERROR: u8 = 2;

struct Args {
    command: String,
    file: PathBuf,
    out: Option<PathBuf>,
    port: Option<u16>,
    db: Option<PathBuf>,
    secure_cookies: bool,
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
        "check" | "plan" | "build" | "run" | "drive" | "emit-sql" | "emit-css"
    ) {
        return Err(format!("unknown command `{command}`"));
    }

    let mut file = None;
    let mut out = None;
    let mut port = None;
    let mut db = None;
    let mut secure_cookies = false;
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
            "--db" if command == "run" => {
                let p = iter.next().ok_or("`--db` needs a database path")?;
                db = Some(PathBuf::from(p));
            }
            "--secure-cookies" if command == "run" => {
                secure_cookies = true;
            }
            flag if flag.starts_with('-') && flag != "-" => {
                return Err(format!("unknown option `{flag}` for `{command}`"));
            }
            positional => {
                if file.is_none() {
                    file = Some(PathBuf::from(positional));
                } else if command == "drive" && script.is_none() {
                    script = Some(PathBuf::from(positional));
                } else {
                    return Err(format!("unexpected argument `{positional}`"));
                }
            }
        }
    }

    let file = file.ok_or("no source file given")?;
    Ok(Args {
        command,
        file,
        out,
        port,
        db,
        secure_cookies,
        script,
    })
}

fn dispatch(args: &Args) -> u8 {
    let _ = (&args.out, args.port, &args.db, &args.script);
    let mut sources = SourceMap::new();
    let file_id = match load_file(&mut sources, &args.file) {
        Ok(id) => id,
        Err(msg) => {
            eprintln!("noon: {msg}");
            return FAILURE;
        }
    };

    let color = std::io::stderr().is_terminal();
    let text = sources.file(file_id).text.clone();
    let program = match parser::parse(file_id, &text) {
        Ok(program) => program,
        Err(errors) => {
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
    match args.command.as_str() {
        "check" => 0,
        "plan" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            print!("{}", plan::format_plan(&tir, &rir, &vir));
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
        "emit-css" => {
            let vir = vir::build(&tir);
            print!("{}", vir.css);
            0
        }
        "build" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            let out_dir = args.out.clone().unwrap_or_else(|| PathBuf::from("dist"));
            match emit::emit_bundle(&tir, &rir, &vir, &out_dir) {
                Ok(()) => 0,
                Err(msg) => {
                    eprintln!("noon: {msg}");
                    FAILURE
                }
            }
        }
        "run" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_server(
                &tir,
                &rir,
                &vir,
                args.port.unwrap_or(3000),
                args.db.as_deref(),
                args.secure_cookies,
            )
        }
        "drive" => {
            let rir = rir::build(&tir);
            let vir = vir::build(&tir);
            emit::run_drive(&tir, &rir, &vir, args.script.as_deref())
        }
        other => {
            eprintln!("noon: `{other}` is not implemented yet");
            FAILURE
        }
    }
}

fn load_file(sources: &mut SourceMap, path: &Path) -> Result<source::FileId, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read `{}`: {e}", path.display()))?;
    let name = path.to_string_lossy().into_owned();
    Ok(sources.add(name, path.to_path_buf(), text))
}

/// Builds a child `Command` for Node 22+ with `LD_LIBRARY_PATH` stripped.
#[allow(dead_code)]
pub fn node_command() -> Command {
    let bin = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
    let mut cmd = Command::new(bin);
    cmd.env_remove("LD_LIBRARY_PATH");
    cmd
}
