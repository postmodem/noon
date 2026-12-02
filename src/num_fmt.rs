//! ECMAScript `Number::toString(x)` in radix 10.
//!
//! Digits come from exact integer arithmetic over the binary64 significand
//! and exponent: the free-format (shortest round-trip) digit generation of
//! Steele–White and Burger–Dybvig over a small unsigned bignum, choosing the
//! closest of the shortest candidates and breaking exact ties toward an even
//! last digit. The rounding interval's boundaries are inclusive when the
//! significand is even, matching round-half-even parsing.

use std::cmp::Ordering;

/// Unsigned integer as little-endian 32-bit limbs with no high zero limbs.
#[derive(Clone)]
struct Big(Vec<u32>);

impl Big {
    fn from_u64(v: u64) -> Big {
        let mut b = Big(vec![v as u32, (v >> 32) as u32]);
        b.trim();
        b
    }

    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn mul_small(&mut self, m: u32) {
        let mut carry = 0u64;
        for limb in &mut self.0 {
            let p = *limb as u64 * m as u64 + carry;
            *limb = p as u32;
            carry = p >> 32;
        }
        if carry > 0 {
            self.0.push(carry as u32);
        }
    }

    fn mul_pow10(&mut self, mut n: u32) {
        while n >= 9 {
            self.mul_small(1_000_000_000);
            n -= 9;
        }
        if n > 0 {
            self.mul_small(10u32.pow(n));
        }
    }

    fn shl(&mut self, n: u32) {
        if self.0.is_empty() {
            return;
        }
        let limbs = (n / 32) as usize;
        let bits = n % 32;
        if bits > 0 {
            let mut carry = 0u32;
            for limb in &mut self.0 {
                let next = *limb >> (32 - bits);
                *limb = (*limb << bits) | carry;
                carry = next;
            }
            if carry > 0 {
                self.0.push(carry);
            }
        }
        if limbs > 0 {
            self.0.splice(0..0, std::iter::repeat_n(0, limbs));
        }
    }

    fn cmp(&self, o: &Big) -> Ordering {
        if self.0.len() != o.0.len() {
            return self.0.len().cmp(&o.0.len());
        }
        for i in (0..self.0.len()).rev() {
            if self.0[i] != o.0[i] {
                return self.0[i].cmp(&o.0[i]);
            }
        }
        Ordering::Equal
    }

    fn add(&self, o: &Big) -> Big {
        let (long, short) = if self.0.len() >= o.0.len() {
            (self, o)
        } else {
            (o, self)
        };
        let mut out = Vec::with_capacity(long.0.len() + 1);
        let mut carry = 0u64;
        for i in 0..long.0.len() {
            let s = long.0[i] as u64 + short.0.get(i).copied().unwrap_or(0) as u64 + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Big(out)
    }

    /// `self -= q * s`; requires `self >= q * s`.
    fn sub_mul(&mut self, s: &Big, q: u32) {
        let mut carry = 0u64;
        let mut borrow = 0i64;
        for i in 0..self.0.len() {
            let p = s.0.get(i).copied().unwrap_or(0) as u64 * q as u64 + carry;
            carry = p >> 32;
            let t = self.0[i] as i64 - (p & 0xffff_ffff) as i64 + borrow;
            self.0[i] = t as u32;
            borrow = t >> 32;
        }
        self.trim();
    }

    /// Replaces `self` with `self % s` and returns `self / s`; requires `self < 10 * s`.
    fn div_rem_digit(&mut self, s: &Big) -> u32 {
        let n = s.0.len();
        if self.0.len() < n {
            return 0;
        }
        let top = |b: &Big, from: usize| -> u128 {
            let mut v = 0u128;
            for i in (from..b.0.len()).rev() {
                v = (v << 32) | b.0[i] as u128;
            }
            v
        };
        let from = n.saturating_sub(2);
        let q_est = (top(self, from) / (top(s, from) + 1)) as u32;
        let mut q = q_est;
        if q_est > 0 {
            self.sub_mul(s, q_est);
        }
        while self.cmp(s) != Ordering::Less {
            self.sub_mul(s, 1);
            q += 1;
        }
        q
    }
}

/// Shortest round-trip decimal digits of a positive finite `x` and the
/// exponent `n` with `x == 0.d1d2…dk × 10^n`.
fn shortest_digits(x: f64) -> (Vec<u8>, i32) {
    let bits = x.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (f, e) = if biased == 0 {
        (frac, -1074)
    } else {
        (frac | (1u64 << 52), biased - 1075)
    };
    let even = f & 1 == 0;
    let lower_gap_halved = frac == 0 && biased > 1;

    // x = r / s, upper boundary (r + m_plus) / s, lower boundary (r - m_minus) / s.
    let mut r = Big::from_u64(f);
    let mut s = Big::from_u64(1);
    let mut m_plus = Big::from_u64(1);
    let mut m_minus;
    if e >= 0 {
        r.shl(e as u32 + 1);
        s.shl(1);
        m_plus.shl(e as u32);
        m_minus = m_plus.clone();
        if lower_gap_halved {
            r.shl(1);
            s.shl(1);
            m_plus.shl(1);
        }
    } else {
        r.shl(1);
        s.shl((1 - e) as u32);
        m_minus = m_plus.clone();
        if lower_gap_halved {
            r.shl(1);
            s.shl(1);
            m_plus.shl(1);
        }
    }

    // Underestimate of the decimal exponent from the position of the top bit.
    let top_bit = e + 63 - f.leading_zeros() as i32;
    let mut k = (top_bit as f64 * std::f64::consts::LOG10_2 - 1e-9).ceil() as i32;
    if k >= 0 {
        s.mul_pow10(k as u32);
    } else {
        r.mul_pow10((-k) as u32);
        m_plus.mul_pow10((-k) as u32);
        m_minus.mul_pow10((-k) as u32);
    }
    loop {
        let c = r.add(&m_plus).cmp(&s);
        if c == Ordering::Greater || (even && c == Ordering::Equal) {
            s.mul_small(10);
            k += 1;
        } else {
            break;
        }
    }

    let mut digits: Vec<u8> = Vec::with_capacity(17);
    loop {
        r.mul_small(10);
        m_plus.mul_small(10);
        m_minus.mul_small(10);
        let d = r.div_rem_digit(&s) as u8;
        let low_cmp = r.cmp(&m_minus);
        let low = low_cmp == Ordering::Less || (even && low_cmp == Ordering::Equal);
        let high_cmp = r.add(&m_plus).cmp(&s);
        let high = high_cmp == Ordering::Greater || (even && high_cmp == Ordering::Equal);
        match (low, high) {
            (false, false) => digits.push(d),
            (true, false) => {
                digits.push(d);
                break;
            }
            (false, true) => {
                digits.push(d + 1);
                break;
            }
            (true, true) => {
                let mut twice = r.clone();
                twice.mul_small(2);
                let up = match twice.cmp(&s) {
                    Ordering::Less => false,
                    Ordering::Greater => true,
                    Ordering::Equal => d % 2 == 1,
                };
                digits.push(if up { d + 1 } else { d });
                break;
            }
        }
    }

    // Carry out of a rounded-up 9, then drop leading and trailing zeros.
    let mut i = digits.len();
    while i > 0 && digits[i - 1] == 10 {
        digits[i - 1] = 0;
        if i == 1 {
            digits.insert(0, 1);
            k += 1;
            break;
        }
        digits[i - 2] += 1;
        i -= 1;
    }
    let lead = digits.iter().take_while(|&&d| d == 0).count();
    digits.drain(..lead);
    k -= lead as i32;
    while digits.last() == Some(&0) {
        digits.pop();
    }
    (digits, k)
}

/// ECMAScript `Number::toString(x)` in radix 10.
pub fn number_to_string(x: f64) -> String {
    if x.is_nan() {
        return "NaN".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "Infinity" } else { "-Infinity" }.into();
    }
    if x == 0.0 {
        return "0".into();
    }
    let (digits, n) = shortest_digits(x.abs());
    let k = digits.len() as i32;
    let ds: String = digits.iter().map(|&d| (b'0' + d) as char).collect();
    let mut out = String::new();
    if x < 0.0 {
        out.push('-');
    }
    if k <= n && n <= 21 {
        out.push_str(&ds);
        out.extend(std::iter::repeat_n('0', (n - k) as usize));
    } else if 0 < n && n <= 21 {
        out.push_str(&ds[..n as usize]);
        out.push('.');
        out.push_str(&ds[n as usize..]);
    } else if -6 < n && n <= 0 {
        out.push_str("0.");
        out.extend(std::iter::repeat_n('0', (-n) as usize));
        out.push_str(&ds);
    } else {
        out.push_str(&ds[..1]);
        if k > 1 {
            out.push('.');
            out.push_str(&ds[1..]);
        }
        out.push('e');
        out.push(if n - 1 < 0 { '-' } else { '+' });
        out.push_str(&(n - 1).unsigned_abs().to_string());
    }
    out
}

/// ECMAScript `Number::toString(x)` for an `Int` (|x| ≤ 2^53 − 1).
pub fn int_to_string(x: i64) -> String {
    x.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_examples() {
        let cases: &[(f64, &str)] = &[
            (0.0, "0"),
            (-0.0, "0"),
            (1.0, "1"),
            (-1.5, "-1.5"),
            (0.1, "0.1"),
            (0.1 + 0.2, "0.30000000000000004"),
            (1e21, "1e+21"),
            (1e-7, "1e-7"),
            (1.5e-7, "1.5e-7"),
            (1e-6, "0.000001"),
            (123e18, "123000000000000000000"),
            (1e23, "1e+23"),
            (f64::MAX, "1.7976931348623157e+308"),
            (f64::from_bits(1), "5e-324"),
            (f64::from_bits(0x4340_0000_0000_0000), "9007199254740992"),
            (f64::from_bits(0x4340_0000_0000_0001), "9007199254740994"),
            (2.5e-5, "0.000025"),
            (-1.2345e-10, "-1.2345e-10"),
            (f64::NAN, "NaN"),
            (f64::NEG_INFINITY, "-Infinity"),
        ];
        for &(x, want) in cases {
            assert_eq!(number_to_string(x), want, "bits {:016x}", x.to_bits());
        }
        for i in [0i64, 7, -42, 9007199254740991, -9007199254740991] {
            assert_eq!(int_to_string(i), number_to_string(i as f64));
        }
    }

    struct XorShift(u64);

    impl XorShift {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    fn push_signed(out: &mut Vec<u64>, bits: u64) {
        out.push(bits & !(1u64 << 63));
        out.push(bits | (1u64 << 63));
    }

    /// The edge set followed by 200,000 seeded random finite values.
    fn corpus() -> Vec<u64> {
        let mut out = Vec::new();
        let mut edge = vec![0u64, 1, 2, 3, 0x000f_ffff_ffff_ffff, 0x0010_0000_0000_0000];
        edge.push(f64::MAX.to_bits());
        edge.push(f64::MIN_POSITIVE.to_bits());
        for v in [
            9007199254740991.0f64,
            9007199254740992.0,
            9007199254740994.0,
        ] {
            edge.push(v.to_bits());
        }
        for p in -7..=21 {
            edge.push(format!("1e{p}").parse::<f64>().unwrap().to_bits());
        }
        for b in edge {
            for bits in [b.wrapping_sub(1), b, b + 1] {
                if f64::from_bits(bits).is_finite() && bits >> 63 == 0 {
                    push_signed(&mut out, bits);
                }
            }
        }
        let mut rng = XorShift(0x2545_f491_4f6c_dd1d);
        let mut random = 0;
        while random < 200_000 {
            let r = rng.next();
            let bits = match random % 4 {
                0 | 1 => r,
                2 => {
                    let digits = 1 + rng.next() % 17;
                    let mantissa = rng.next() % 10u64.pow(digits as u32);
                    let exp = (rng.next() % 60) as i64 - 30;
                    format!("{mantissa}e{exp}")
                        .parse::<f64>()
                        .unwrap()
                        .to_bits()
                }
                _ => {
                    let int = (r % (1u64 << 53)) as f64;
                    let scale =
                        [1.0, 0.5, 0.25, 0.01, 1e-3, 1e5, 1e15, 3.0][(r >> 60) as usize % 8];
                    (int * scale).to_bits()
                }
            };
            if f64::from_bits(bits).is_finite() {
                out.push(bits);
                random += 1;
            }
        }
        out
    }

    const NODE_FORMAT: &str = r#"
import fs from "node:fs";
const lines = fs.readFileSync(process.argv[1], "utf8").split("\n").filter((l) => l.length > 0);
const view = new DataView(new ArrayBuffer(8));
const out = [];
for (const hex of lines) {
  view.setBigUint64(0, BigInt("0x" + hex));
  const x = view.getFloat64(0);
  view.setFloat64(0, x);
  out.push(view.getBigUint64(0).toString(16).padStart(16, "0") + " " + String(x));
}
process.stdout.write(out.join("\n") + "\n");
"#;

    #[test]
    fn matches_node_string_on_seeded_corpus_and_edge_set() {
        let bits = corpus();
        let path = std::env::temp_dir().join(format!("noon_num_fmt_{}.txt", std::process::id()));
        let input: String = bits.iter().map(|b| format!("{b:016x}\n")).collect();
        std::fs::write(&path, input).expect("write corpus");
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let out = std::process::Command::new(node)
            .args(["--input-type=module", "-e", NODE_FORMAT])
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
        assert_eq!(js_lines.len(), bits.len());
        let mut mismatches = Vec::new();
        for (b, line) in bits.iter().zip(js_lines) {
            let (hex, text) = line.split_once(' ').expect("hex and text");
            assert_eq!(hex, format!("{b:016x}"), "bit pattern transport");
            let rs = number_to_string(f64::from_bits(*b));
            if rs != text {
                mismatches.push(format!("{b:016x}: node {text} rust {rs}"));
            }
        }
        assert!(
            mismatches.is_empty(),
            "{} mismatches:\n{}",
            mismatches.len(),
            mismatches[..mismatches.len().min(20)].join("\n")
        );
    }
}
