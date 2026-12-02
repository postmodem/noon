//! Unicode default full case conversion (`.to_lower`, `.to_upper`) and the
//! fixed `.trim` character set, over the tables in `case_tables.rs`.

use crate::case_tables::{CASE_IGNORABLE, CASED, LOWER, LOWER_SPECIAL, UPPER, UPPER_SPECIAL};

/// Whether `c` belongs to the fixed set that `.trim` removes.
pub fn is_trim_space(c: char) -> bool {
    matches!(
        c,
        '\u{9}'..='\u{D}'
            | '\u{20}'
            | '\u{A0}'
            | '\u{1680}'
            | '\u{2000}'..='\u{200A}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{202F}'
            | '\u{205F}'
            | '\u{3000}'
            | '\u{FEFF}'
    )
}

/// `.trim`: removes leading and trailing characters of the fixed set.
pub fn trim(s: &str) -> &str {
    s.trim_matches(is_trim_space)
}

/// `.to_lower`: default full lowercase mapping with the `Final_Sigma` rule.
pub fn to_lower(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    for (i, &c) in chars.iter().enumerate() {
        if c == '\u{3A3}' {
            out.push(if final_sigma(&chars, i) {
                '\u{3C2}'
            } else {
                '\u{3C3}'
            });
        } else {
            push_mapped(&mut out, c, LOWER, LOWER_SPECIAL);
        }
    }
    out
}

/// `.to_upper`: default full uppercase mapping.
pub fn to_upper(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        push_mapped(&mut out, c, UPPER, UPPER_SPECIAL);
    }
    out
}

fn push_mapped(
    out: &mut String,
    c: char,
    ranges: &[(u32, u32, u32, i32)],
    special: &[(u32, &str)],
) {
    let cp = c as u32;
    if let Ok(i) = special.binary_search_by_key(&cp, |&(k, _)| k) {
        out.push_str(special[i].1);
        return;
    }
    out.push(char::from_u32(map_cp(ranges, cp)).unwrap_or(c));
}

fn map_cp(ranges: &[(u32, u32, u32, i32)], cp: u32) -> u32 {
    let i = ranges.partition_point(|r| r.0 <= cp);
    if i == 0 {
        return cp;
    }
    let (start, end, stride, delta) = ranges[i - 1];
    if cp > end || !(cp - start).is_multiple_of(stride) {
        return cp;
    }
    cp.wrapping_add_signed(delta)
}

fn in_ranges(ranges: &[(u32, u32)], c: char) -> bool {
    let cp = c as u32;
    let i = ranges.partition_point(|r| r.0 <= cp);
    i > 0 && cp <= ranges[i - 1].1
}

/// `Final_Sigma` at `chars[i]`: a cased letter before it and none after it,
/// skipping case-ignorable characters (a character that is both is skipped).
fn final_sigma(chars: &[char], i: usize) -> bool {
    let before = chars[..i]
        .iter()
        .rev()
        .find(|&&c| !in_ranges(CASE_IGNORABLE, c))
        .is_some_and(|&c| in_ranges(CASED, c));
    let after = chars[i + 1..]
        .iter()
        .find(|&&c| !in_ranges(CASE_IGNORABLE, c))
        .is_some_and(|&c| in_ranges(CASED, c));
    before && !after
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn case_mapping_examples() {
        assert_eq!(to_lower("ǅ"), "ǆ");
        assert_eq!(to_upper("ß"), "SS");
        assert_eq!(to_lower("ΑΣ"), "ας");
        assert_eq!(to_lower("Σ"), "σ");
        assert_eq!(to_lower("ΑΣ."), "ας.");
        assert_eq!(to_lower("ΑΣΑ"), "ασα");
        assert_eq!(to_lower("\u{16EA0}"), "\u{16EBB}");
        assert_eq!(to_lower("\u{130}"), "i\u{307}");
    }

    #[test]
    fn trim_set() {
        assert_eq!(
            trim("\u{FEFF}\u{3000}\u{2028} a\u{85} \u{2028}\u{3000}\u{FEFF}"),
            "a\u{85}"
        );
        assert_eq!(trim("\u{85}a\u{180E}"), "\u{85}a\u{180E}");
    }

    fn hexes(s: &str) -> String {
        let parts: Vec<String> = s.chars().map(|c| format!("{:x}", c as u32)).collect();
        parts.join(",")
    }

    /// Context strings around `x` that decide `Final_Sigma` in each direction.
    fn sigma_contexts(x: char) -> [String; 5] {
        [
            format!("{x}Σ"),
            format!("AΣ{x}"),
            format!("A{x}Σ"),
            format!("AΣ{x}A"),
            format!("Σ{x}"),
        ]
    }

    /// Every scalar value: the mappings that differ from identity, then one
    /// hex digit per scalar giving which `sigma_contexts` lowercase to `ς`.
    fn rust_listing() -> String {
        let mut out = String::new();
        let scalars = || (0..=0x10FFFFu32).filter_map(char::from_u32);
        for c in scalars() {
            let s = c.to_string();
            let (l, u) = (to_lower(&s), to_upper(&s));
            if l != s || u != s {
                out.push_str(&format!("{:x} {} {}\n", c as u32, hexes(&l), hexes(&u)));
            }
        }
        for c in scalars() {
            let mut mask = 0u32;
            for (bit, ctx) in sigma_contexts(c).iter().enumerate() {
                if to_lower(ctx).contains('ς') {
                    mask |= 1 << bit;
                }
            }
            out.push(char::from_digit(mask, 32).unwrap());
        }
        out
    }

    const NODE_LISTING: &str = r#"
const hexes = (s) => [...s].map((c) => c.codePointAt(0).toString(16)).join(",");
const lines = [];
const masks = [];
for (let cp = 0; cp <= 0x10ffff; cp++) {
  if (cp >= 0xd800 && cp <= 0xdfff) continue;
  const s = String.fromCodePoint(cp);
  const l = __NOON_CASE.lower(s);
  const u = __NOON_CASE.upper(s);
  if (l !== s || u !== s) lines.push(`${cp.toString(16)} ${hexes(l)} ${hexes(u)}\n`);
}
for (let cp = 0; cp <= 0x10ffff; cp++) {
  if (cp >= 0xd800 && cp <= 0xdfff) continue;
  const x = String.fromCodePoint(cp);
  let mask = 0;
  [x + "Σ", "AΣ" + x, "A" + x + "Σ", "AΣ" + x + "A", "Σ" + x].forEach((ctx, bit) => {
    if (__NOON_CASE.lower(ctx).includes("ς")) mask |= 1 << bit;
  });
  masks.push(mask.toString(32));
}
process.stdout.write(lines.join("") + masks.join(""));
"#;

    #[test]
    fn rust_tables_match_runtime_table_on_every_scalar() {
        let core = concat!(env!("CARGO_MANIFEST_DIR"), "/runtime/core.mjs");
        let script = format!(
            "import {{ NoonCaseTable }} from {core:?};\n{}\n{NODE_LISTING}",
            include_str!("emit/case_table.js")
        );
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let out = std::process::Command::new(node)
            .args(["--input-type=module", "-e", &script])
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .expect("run node");
        assert!(
            out.status.success(),
            "node failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let js = String::from_utf8(out.stdout).expect("utf-8 listing");
        let rs = rust_listing();
        if js != rs {
            let at = js
                .bytes()
                .zip(rs.bytes())
                .position(|(a, b)| a != b)
                .unwrap_or(js.len().min(rs.len()));
            let from = at.saturating_sub(80);
            panic!(
                "case tables differ at byte {at}:\nruntime: {:?}\nrust:    {:?}",
                &js[from..(at + 80).min(js.len())],
                &rs[from..(at + 80).min(rs.len())]
            );
        }
    }
}
