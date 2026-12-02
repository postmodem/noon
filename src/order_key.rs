//! `OrderKey`: base-62 keys compared by code point, with the same results as
//! `OrderKey` in `runtime/core.mjs`.
//!
//! A key is an integer part (a head character and the digits it announces)
//! followed by a fraction. Head `0`..`9` announces no digits, `A`..`Z`
//! announce 26..1, and `a`..`z` announce 1..26. A key shorter than its head
//! announces reads as its integer part right-padded with `0`.

const B62: &[u8; 62] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

/// A trap raised by `OrderKey` functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderKeyTrap {
    /// An argument is empty or has a character outside `0-9A-Za-z`.
    InvalidOrderKey,
    /// No key lies in the requested range.
    InvalidOrderKeyRange,
}

impl OrderKeyTrap {
    /// The trap name as the runtime reports it.
    pub fn name(self) -> &'static str {
        match self {
            OrderKeyTrap::InvalidOrderKey => "InvalidOrderKey",
            OrderKeyTrap::InvalidOrderKeyRange => "InvalidOrderKeyRange",
        }
    }
}

fn b62_index(c: Option<u8>) -> Result<usize, OrderKeyTrap> {
    match c {
        Some(c @ b'0'..=b'9') => Ok((c - b'0') as usize),
        Some(c @ b'A'..=b'Z') => Ok((c - b'A') as usize + 10),
        Some(c @ b'a'..=b'z') => Ok((c - b'a') as usize + 36),
        _ => Err(OrderKeyTrap::InvalidOrderKey),
    }
}

fn digit(i: usize) -> u8 {
    B62[i]
}

fn validate(k: &str) -> Result<(), OrderKeyTrap> {
    if k.is_empty() {
        return Err(OrderKeyTrap::InvalidOrderKey);
    }
    for &c in k.as_bytes() {
        b62_index(Some(c))?;
    }
    Ok(())
}

/// Digits a head announces.
fn head_digits(h: usize) -> usize {
    if h <= 9 {
        0
    } else if h <= 35 {
        36 - h
    } else {
        h - 35
    }
}

struct Split {
    int: Vec<u8>,
    frac: Vec<u8>,
    padded: bool,
}

/// Splits a valid key into its integer part (right-padded with `0` when the
/// key is short) and fraction.
fn split(k: &[u8]) -> Split {
    let len = 1 + head_digits(index(k[0]));
    if k.len() < len {
        let mut int = k.to_vec();
        int.resize(len, b'0');
        return Split {
            int,
            frac: Vec::new(),
            padded: true,
        };
    }
    Split {
        int: k[..len].to_vec(),
        frac: k[len..].to_vec(),
        padded: false,
    }
}

/// Index of a character already validated as base-62.
fn index(c: u8) -> usize {
    b62_index(Some(c)).unwrap_or(0)
}

fn repeat(c: u8, n: usize) -> impl Iterator<Item = u8> {
    std::iter::repeat_n(c, n)
}

/// Next integer part, or `None` after `z` followed by 26 `z`.
fn succ(int: &[u8]) -> Option<Vec<u8>> {
    let h = index(int[0]);
    if h <= 9 {
        return Some(if h < 9 {
            vec![digit(h + 1)]
        } else {
            std::iter::once(b'A').chain(repeat(b'0', 26)).collect()
        });
    }
    let mut i = int.len() - 1;
    while i >= 1 && int[i] == b'z' {
        i -= 1;
    }
    if i >= 1 {
        let mut out = int[..i].to_vec();
        out.push(digit(index(int[i]) + 1));
        out.extend(repeat(b'0', int.len() - 1 - i));
        return Some(out);
    }
    if h >= 36 {
        if h == 61 {
            return None;
        }
        return Some(
            std::iter::once(digit(h + 1))
                .chain(repeat(b'0', int.len()))
                .collect(),
        );
    }
    if h == 35 {
        return Some(b"a0".to_vec());
    }
    Some(
        std::iter::once(digit(h + 1))
            .chain(repeat(b'0', int.len() - 2))
            .collect(),
    )
}

/// Previous integer part, or `None` below `0`.
fn pred(int: &[u8]) -> Option<Vec<u8>> {
    let h = index(int[0]);
    if h <= 9 {
        return if h > 0 {
            Some(vec![digit(h - 1)])
        } else {
            None
        };
    }
    let mut i = int.len() - 1;
    while i >= 1 && int[i] == b'0' {
        i -= 1;
    }
    if i >= 1 {
        let mut out = int[..i].to_vec();
        out.push(digit(index(int[i]) - 1));
        out.extend(repeat(b'z', int.len() - 1 - i));
        return Some(out);
    }
    if h <= 35 {
        if h == 10 {
            return Some(b"9".to_vec());
        }
        return Some(
            std::iter::once(digit(h - 1))
                .chain(repeat(b'z', int.len()))
                .collect(),
        );
    }
    if h == 36 {
        return Some(b"Zz".to_vec());
    }
    Some(
        std::iter::once(digit(h - 1))
            .chain(repeat(b'z', int.len() - 2))
            .collect(),
    )
}

/// Shortest digit string strictly between `lo` and `hi` (`None` is
/// unbounded), formed digit by digit at the midpoint and never ending in `0`.
fn mid_frac(lo: &[u8], hi: Option<&[u8]>) -> Result<Vec<u8>, OrderKeyTrap> {
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        let dl = if i < lo.len() { index(lo[i]) } else { 0 };
        let dh = match hi {
            None => B62.len(),
            Some(hi) => b62_index(hi.get(i).copied())?,
        };
        if dh > dl + 1 {
            out.push(digit((dl + dh) >> 1));
            return Ok(out);
        }
        if dh == dl {
            out.push(digit(dl));
            i += 1;
            continue;
        }
        if let Some(hi) = hi
            && i + 1 < hi.len()
        {
            out.push(digit(dh));
            return Ok(out);
        }
        out.push(digit(dl));
        let rest = if i < lo.len() { &lo[i + 1..] } else { &[][..] };
        out.extend(mid_frac(rest, None)?);
        return Ok(out);
    }
}

fn into_string(v: Vec<u8>) -> String {
    String::from_utf8(v).unwrap_or_default()
}

/// `OrderKey.first`.
pub fn first() -> String {
    "a0".into()
}

/// `OrderKey.after(a)`.
pub fn after(a: &str) -> Result<String, OrderKeyTrap> {
    validate(a)?;
    Ok(match succ(&split(a.as_bytes()).int) {
        Some(next) => into_string(next),
        None => format!("{a}V"),
    })
}

/// `OrderKey.before(b)`.
pub fn before(b: &str) -> Result<String, OrderKeyTrap> {
    validate(b)?;
    let pb = split(b.as_bytes());
    if !pb.frac.is_empty() && !pb.padded {
        return Ok(into_string(pb.int));
    }
    pred(&pb.int)
        .map(into_string)
        .ok_or(OrderKeyTrap::InvalidOrderKeyRange)
}

/// `OrderKey.between(a, b)`.
pub fn between(a: &str, b: &str) -> Result<String, OrderKeyTrap> {
    validate(a)?;
    validate(b)?;
    if a >= b {
        return Err(OrderKeyTrap::InvalidOrderKeyRange);
    }
    if let Some(rest) = b.strip_prefix(a)
        && rest.bytes().all(|c| c == b'0')
    {
        return Err(OrderKeyTrap::InvalidOrderKeyRange);
    }
    let pa = split(a.as_bytes());
    let pb = split(b.as_bytes());
    if pa.int != pb.int {
        if let Some(next) = succ(&pa.int)
            && next.as_slice() < b.as_bytes()
        {
            return Ok(into_string(next));
        }
        let mut out = pa.int;
        out.extend(mid_frac(&pa.frac, None)?);
        return Ok(into_string(out));
    }
    let mut out = pa.int;
    out.extend(mid_frac(&pa.frac, Some(&pb.frac))?);
    Ok(into_string(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    const RANGE: Result<String, OrderKeyTrap> = Err(OrderKeyTrap::InvalidOrderKeyRange);
    const INVALID: Result<String, OrderKeyTrap> = Err(OrderKeyTrap::InvalidOrderKey);

    fn ok(s: &str) -> Result<String, OrderKeyTrap> {
        Ok(s.to_string())
    }

    #[test]
    fn exact_values() {
        let mut k = first();
        assert_eq!(k, "a0");
        for &d in &B62[1..] {
            k = after(&k).unwrap();
            assert_eq!(k.as_bytes(), [b'a', d]);
        }
        assert_eq!(after(&k), ok("b00"));
        k = first();
        for _ in 0..2400 {
            let next = after(&k).unwrap();
            assert!(k < next, "{k} < {next}");
            k = next;
        }
        assert_eq!(k.len(), 3);

        let zeros26 = "0".repeat(26);
        let z27 = "z".repeat(27);
        assert_eq!(after("Zz"), ok("a0"));
        assert_eq!(after("Yzz"), ok("Z0"));
        assert_eq!(after("9"), Ok(format!("A{zeros26}")));
        assert_eq!(after("az"), ok("b00"));
        assert_eq!(before("a0"), ok("Zz"));
        assert_eq!(before("Z0"), ok("Yzz"));
        assert_eq!(before(&format!("A{zeros26}")), ok("9"));
        assert_eq!(before("b00"), ok("az"));
        assert_eq!(before("a0V"), ok("a0"));
        assert_eq!(before("0"), RANGE);
        assert_eq!(after(&z27), Ok(format!("{z27}V")));
        assert_eq!(between("a0", "a1"), ok("a0V"));
        assert_eq!(between("a0", "a2"), ok("a1"));
        assert_eq!(between("a0V", "a1"), ok("a0k"));
        assert_eq!(between("a1", "a0"), RANGE);
        assert_eq!(between("a0", "a0"), RANGE);
        assert_eq!(between("a0", "a000"), RANGE);
        assert_eq!(after(""), INVALID);
        assert_eq!(after("a-"), INVALID);
        assert_eq!(
            OrderKeyTrap::InvalidOrderKeyRange.name(),
            "InvalidOrderKeyRange"
        );
    }

    /// The xorshift32 generator and seed of the `v07_order_key` suite test.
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

        fn existing_key(&mut self) -> String {
            let n = 1 + self.next(6);
            self.digits(n)
        }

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

        fn near(&mut self, a: &str) -> String {
            match self.next(6) {
                0 => {
                    let n = 1 + self.next(3);
                    format!("{a}{}", "0".repeat(n as usize))
                }
                1 => format!("{a}{}", B62[self.next(62) as usize] as char),
                2 => after(a).unwrap(),
                3 if a == "0" => "1".into(),
                3 => before(a).unwrap(),
                4 => {
                    let last = index(*a.as_bytes().last().unwrap());
                    format!("{}{}", &a[..a.len() - 1], B62[(last + 1).min(61)] as char)
                }
                _ => a.into(),
            }
        }
    }

    /// The 100,000 key pairs the `v07_order_key` suite test draws.
    fn corpus() -> Vec<(String, String)> {
        let mut rnd = Rnd(0x9e37_79b9);
        (0..100_000)
            .map(|_| {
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
                (a, b)
            })
            .collect()
    }

    fn show(r: Result<String, OrderKeyTrap>) -> String {
        match r {
            Ok(k) => k,
            Err(t) => format!("!{}", t.name()),
        }
    }

    fn rust_line(a: &str, b: &str) -> String {
        [
            after(a),
            after(b),
            before(a),
            before(b),
            between(a, b),
            between(b, a),
        ]
        .into_iter()
        .map(show)
        .collect::<Vec<_>>()
        .join(" ")
    }

    const NODE_ORDER_KEY: &str = r#"
import fs from "node:fs";
const [core, path] = process.argv.slice(1);
const { OrderKey, NoonTrap } = await import(core);
const show = (f) => {
  try {
    return f();
  } catch (e) {
    if (e instanceof NoonTrap) return "!" + e.code;
    throw e;
  }
};
const out = [];
for (const line of fs.readFileSync(path, "utf8").split("\n")) {
  if (line.length === 0) continue;
  const [a, b] = line.split(" ");
  out.push([
    show(() => OrderKey.after(a)),
    show(() => OrderKey.after(b)),
    show(() => OrderKey.before(a)),
    show(() => OrderKey.before(b)),
    show(() => OrderKey.between(a, b)),
    show(() => OrderKey.between(b, a)),
  ].join(" "));
}
process.stdout.write(out.join("\n") + "\n");
"#;

    #[test]
    fn matches_runtime_on_seeded_corpus() {
        let pairs = corpus();
        let path = std::env::temp_dir().join(format!("noon_order_key_{}.txt", std::process::id()));
        let input: String = pairs.iter().map(|(a, b)| format!("{a} {b}\n")).collect();
        std::fs::write(&path, input).expect("write corpus");
        let core = concat!("file://", env!("CARGO_MANIFEST_DIR"), "/runtime/core.mjs");
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let out = std::process::Command::new(node)
            .args(["--input-type=module", "-e", NODE_ORDER_KEY, core])
            .arg(&path)
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .expect("run node");
        let _ = std::fs::remove_file(&path);
        assert!(
            out.status.success(),
            "node failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let js = String::from_utf8(out.stdout).expect("utf-8 output");
        let js_lines: Vec<&str> = js.lines().collect();
        assert_eq!(js_lines.len(), pairs.len());
        let mut inside = 0;
        for ((a, b), js_line) in pairs.iter().zip(js_lines) {
            let rs = rust_line(a, b);
            assert_eq!(rs, js_line, "pair {a} {b}");
            for (x, y) in [(a, b), (b, a)] {
                if let Ok(m) = between(x, y) {
                    assert!(x < &m && &m < y, "between({x}, {y}) = {m}");
                    inside += 1;
                }
            }
        }
        assert!(inside > 50_000, "only {inside} pairs had room");
    }
}
