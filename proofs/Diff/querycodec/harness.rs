// The Rust side of the `QueryCodec` 3-way differential test, over
// `src/query_codec.rs`.
//
//   harness run CORPUS  prints, per `<tag>:<hex>` line, the codec's results
//
// Build: rustc --edition 2024 -O -o harness harness.rs
#![allow(dead_code)]

#[path = "../../../src/query_codec.rs"]
mod query_codec;

use query_codec::{
    QParam, QVal, Scalar, format_query, parse_query, parse_scalar, percent_decode,
    percent_decode_segment, percent_encode, to_kebab,
};
use std::fmt::Write as _;
use std::io::Write;

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

fn unhex(h: &str) -> Option<Vec<u8>> {
    let raw = h.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return None;
    }
    raw.chunks_exact(2)
        .map(|p| Some((hex_val(p[0])? << 4) | hex_val(p[1])?))
        .collect()
}

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        let _ = write!(s, "{x:02x}");
    }
    s
}

fn wires(ws: &[&str]) -> Scalar {
    Scalar::Enum(ws.iter().map(|w| w.to_string()).collect())
}

fn param(name: &str, scalar: Scalar, opt: bool, default: QVal) -> QParam {
    QParam {
        name: name.into(),
        scalar,
        opt,
        default,
    }
}

fn schemas() -> Vec<Vec<QParam>> {
    vec![
        vec![
            param("feed", wires(&["global", "following"]), false, QVal::Enum(0)),
            param("page", Scalar::Int, false, QVal::Int(1)),
        ],
        vec![
            param("q", Scalar::Str, false, QVal::Str(String::new())),
            param("author", Scalar::Str, true, QVal::None),
        ],
        vec![
            param("tag", Scalar::Id, true, QVal::None),
            param("flag", Scalar::Bool, false, QVal::Bool(false)),
            param("n", Scalar::Int, true, QVal::None),
            param("sort", wires(&["most-recent", "httpstatus", "a"]), true, QVal::None),
        ],
        vec![
            param("x", Scalar::Int, false, QVal::Int(-5)),
            param("y", Scalar::Bool, true, QVal::None),
            param("z", wires(&["a", "b", "c"]), false, QVal::Enum(2)),
            param("page_2", Scalar::Str, false, QVal::Str("é".into())),
        ],
    ]
}

fn show_val(v: &QVal) -> String {
    match v {
        QVal::Str(s) => format!("s{}", hex(s.as_bytes())),
        QVal::Int(i) => format!("i{i}"),
        QVal::Bool(true) => "b1".into(),
        QVal::Bool(false) => "b0".into(),
        QVal::Enum(i) => format!("e{i}"),
        QVal::None => "n".into(),
    }
}

fn show_dec(d: &Option<String>) -> String {
    match d {
        Some(s) => format!("x{}", hex(s.as_bytes())),
        None => "-".into(),
    }
}

fn run_line(tag: &str, input: &[u8], schemas: &[Vec<QParam>]) -> String {
    match tag {
        "e" => {
            let dp = percent_decode_segment(input);
            let seg_scalars = [
                Scalar::Int,
                Scalar::Bool,
                wires(&["global", "following", "most-recent"]),
                Scalar::Id,
            ];
            let mut parts = vec![
                percent_encode(input),
                show_dec(&percent_decode(input)),
                show_dec(&dp),
            ];
            for sc in &seg_scalars {
                parts.push(match &dp {
                    Some(t) => parse_scalar(sc, t).map_or("-".into(), |v| show_val(&v)),
                    None => "-".into(),
                });
            }
            parts.join(" ")
        }
        "k" => hex(to_kebab(&String::from_utf8_lossy(input)).as_bytes()),
        _ => {
            let idx: usize = tag[1..].parse().unwrap();
            let s = &schemas[idx];
            let vals = parse_query(s, input);
            let shown: Vec<String> = vals.iter().map(show_val).collect();
            format!("{} f{}", shown.join(","), format_query(s, &vals))
        }
    }
}

fn run(out: &mut impl Write, path: &str) -> std::io::Result<()> {
    let text = std::fs::read_to_string(path)?;
    let schemas = schemas();
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        let Some((tag, h)) = line.split_once(':') else {
            return Err(std::io::Error::other(format!("bad corpus line: {line}")));
        };
        let Some(bytes) = unhex(h) else {
            return Err(std::io::Error::other(format!("bad corpus line: {line}")));
        };
        writeln!(out, "{}", run_line(tag, &bytes, &schemas))?;
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    let code = match args.as_slice() {
        [_, cmd, path] if cmd == "run" => match run(&mut out, path) {
            Ok(()) => 0,
            Err(e) => {
                eprintln!("{e}");
                1
            }
        },
        _ => {
            eprintln!("usage: harness run CORPUS");
            2
        }
    };
    out.flush().unwrap();
    std::process::exit(code);
}
