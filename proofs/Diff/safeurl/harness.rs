// The Rust side of the `SafeUrl` 3-way differential test, over `src/safe_url.rs`.
//
//   harness run CORPUS  prints, per encoded line, `<image> <link>` booleans
//
// Build: rustc --edition 2024 -O -o harness harness.rs
#![allow(dead_code)]

#[path = "../../../src/safe_url.rs"]
mod safe_url;

use safe_url::{UrlKind, safe_url};
use std::io::Write;

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_line(line: &str) -> Result<String, String> {
    let Some(hex) = line.strip_prefix(':') else {
        return Err(format!("bad corpus line: {line}"));
    };
    let raw = hex.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(format!("odd hex length: {line}"));
    }
    let mut bytes = Vec::with_capacity(raw.len() / 2);
    for pair in raw.chunks_exact(2) {
        let Some(hi) = hex_val(pair[0]) else {
            return Err(format!("bad hex digit: {line}"));
        };
        let Some(lo) = hex_val(pair[1]) else {
            return Err(format!("bad hex digit: {line}"));
        };
        bytes.push((hi << 4) | lo);
    }
    String::from_utf8(bytes).map_err(|e| format!("bad utf-8: {e}"))
}

fn run(out: &mut impl Write, path: &str) -> std::io::Result<()> {
    let text = std::fs::read_to_string(path)?;
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        let s = decode_line(line).map_err(std::io::Error::other)?;
        writeln!(
            out,
            "{} {}",
            safe_url(&s, UrlKind::Image),
            safe_url(&s, UrlKind::Link),
        )?;
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    let args: Vec<&str> = args.iter().skip(1).map(String::as_str).collect();
    let result = match args.as_slice() {
        ["run", path] => run(&mut out, path),
        _ => {
            eprintln!("usage: harness run CORPUS");
            std::process::exit(2);
        }
    };
    if let Err(e) = result.and_then(|()| out.flush()) {
        eprintln!("harness: {e}");
        std::process::exit(1);
    }
}
