// The Rust side of the `OrderKey` differential test, over `src/order_key.rs`.
//
//   harness corpus      prints the key pairs, one `a b` per line
//   harness run CORPUS  prints, per pair, `first`, `between a b`,
//                       `between b a`, `after a`, `before a`, `before b`
//
// Build: rustc --edition 2024 -O -o harness harness.rs
#![allow(dead_code)]

#[path = "../../../src/order_key.rs"]
mod order_key;

use order_key::{OrderKeyTrap, after, before, between, first};
use std::io::Write;

const B62: &[u8; 62] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

const SUITE_SEED: u32 = 0x9e37_79b9;
const FURTHER_SEEDS: [u32; 10] = [
    0x1,
    0x2545_f491,
    0xdead_beef,
    0x0bad_c0de,
    0x1234_5678,
    0x9abc_def0,
    0x0f0f_0f0f,
    0x7fff_ffff,
    0xc0ff_ee11,
    0x5eed_5eed,
];
const PAIRS_PER_SEED: usize = 100_000;

/// Boundary digits of the three base-62 ranges.
const SMALL_ALPHABET: [&str; 8] = ["0", "1", "9", "A", "Y", "Z", "a", "z"];

/// Characters on each side of the three base-62 ranges, one non-ASCII
/// character, and valid digits.
const EDGE_ALPHABET: [&str; 14] = [
    "/", ":", "@", "[", "`", "{", "-", "é", "0", "9", "A", "Z", "a", "z",
];

const BOUNDARY_KEYS: [&str; 12] = [
    "",
    " ",
    "a b",
    "0",
    "00",
    "A00000000000000000000000000",
    "A00000000000000000000000001",
    "zzzzzzzzzzzzzzzzzzzzzzzzzzz",
    "zzzzzzzzzzzzzzzzzzzzzzzzzzzV",
    "zzzzzzzzzzzzzzzzzzzzzzzzzzz0",
    "a0",
    "Z9",
];

fn index(c: u8) -> usize {
    B62.iter().position(|&x| x == c).unwrap_or(0)
}

fn head_digits(h: usize) -> usize {
    if h <= 9 {
        0
    } else if h <= 35 {
        36 - h
    } else {
        h - 35
    }
}

/// The xorshift32 generator of the `v07_order_key` suite test.
struct Rnd(u32);

impl Rnd {
    fn next(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 17;
        self.0 ^= self.0 << 5;
        self.0 % n
    }

    fn digits(&mut self, n: u32) -> String {
        (0..n)
            .map(|_| B62[self.next(62) as usize] as char)
            .collect()
    }

    /// Any non-empty base-62 string.
    fn existing_key(&mut self) -> String {
        let n = 1 + self.next(6);
        self.digits(n)
    }

    /// A key with a whole integer part and, one time in three, a fraction.
    fn new_key(&mut self) -> String {
        let head = B62[self.next(62) as usize];
        let mut key = String::from(head as char);
        key += &self.digits(head_digits(index(head)) as u32);
        if self.next(3) == 0 {
            let n = 1 + self.next(4);
            let f = self.digits(n);
            key += f.trim_end_matches('0');
        }
        key
    }

    /// A key next to `a`.
    fn near(&mut self, a: &str) -> String {
        match self.next(6) {
            0 => {
                let n = 1 + self.next(3);
                format!("{a}{}", "0".repeat(n as usize))
            }
            1 => format!("{a}{}", B62[self.next(62) as usize] as char),
            2 => show(after(a)),
            3 if a == "0" => "1".into(),
            3 => show(before(a)),
            4 => {
                let last = index(a.as_bytes().last().copied().unwrap_or(b'0'));
                format!("{}{}", &a[..a.len() - 1], B62[(last + 1).min(61)] as char)
            }
            _ => a.into(),
        }
    }
}

fn show(r: Result<String, OrderKeyTrap>) -> String {
    match r {
        Ok(k) => k,
        Err(t) => format!("!{}", t.name()),
    }
}

fn seeded(out: &mut impl Write, seed: u32, count: usize) -> std::io::Result<()> {
    let mut rnd = Rnd(seed);
    for _ in 0..count {
        let a = if rnd.next(2) == 0 {
            rnd.existing_key()
        } else {
            rnd.new_key()
        };
        let b = if rnd.next(2) == 0 {
            if rnd.next(2) == 0 {
                rnd.existing_key()
            } else {
                rnd.new_key()
            }
        } else {
            rnd.near(&a)
        };
        writeln!(out, "{a}\t{b}")?;
    }
    Ok(())
}

/// Every string of length 1 to `len` over `alphabet`, shorter strings before
/// their extensions.
fn up_to(alphabet: &[&str], len: usize) -> Vec<String> {
    if len == 0 {
        return Vec::new();
    }
    let shorter = up_to(alphabet, len - 1);
    let mut out = Vec::new();
    for x in alphabet {
        out.push((*x).to_string());
        for rest in &shorter {
            out.push(format!("{x}{rest}"));
        }
    }
    out
}

fn all_pairs(out: &mut impl Write, keys: &[String]) -> std::io::Result<()> {
    for a in keys {
        for b in keys {
            writeln!(out, "{a}\t{b}")?;
        }
    }
    Ok(())
}

fn corpus(out: &mut impl Write) -> std::io::Result<()> {
    seeded(out, SUITE_SEED, PAIRS_PER_SEED)?;
    for seed in FURTHER_SEEDS {
        seeded(out, seed, PAIRS_PER_SEED)?;
    }
    all_pairs(out, &up_to(&SMALL_ALPHABET, 3))?;
    all_pairs(out, &up_to(&EDGE_ALPHABET, 2))?;
    let boundary: Vec<String> = BOUNDARY_KEYS.iter().map(|s| (*s).to_string()).collect();
    all_pairs(out, &boundary)
}

fn run(out: &mut impl Write, path: &str) -> std::io::Result<()> {
    let text = std::fs::read_to_string(path)?;
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        let Some((a, b)) = line.split_once('\t') else {
            return Err(std::io::Error::other(format!("bad line: {line}")));
        };
        writeln!(
            out,
            "{} {} {} {} {} {}",
            first(),
            show(between(a, b)),
            show(between(b, a)),
            show(after(a)),
            show(before(a)),
            show(before(b)),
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
        ["corpus"] => corpus(&mut out),
        ["run", path] => run(&mut out, path),
        _ => {
            eprintln!("usage: harness corpus | run CORPUS");
            std::process::exit(2);
        }
    };
    if let Err(e) = result.and_then(|()| out.flush()) {
        eprintln!("harness: {e}");
        std::process::exit(1);
    }
}
