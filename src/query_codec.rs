//! The route URL codec shared by the compiler (`Routes::*` URLs), the runtime
//! (`runtime/core.mjs`), and the Lean model (`proofs/Noon/QueryCodec.lean`):
//! RFC 3986 percent-encoding, strict percent-decoding, kebab-case wire names
//! of unit `enum` variants, scalar wire forms, and the parsing and formatting
//! of a route's query parameters.

/// The largest magnitude of an `Int` wire value: `2^53 - 1`.
pub const INT_MAX: i64 = 9_007_199_254_740_991;

/// Whether `b` is in the RFC 3986 unreserved set (`A-Z a-z 0-9 - _ . ~`).
pub fn is_unreserved(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~')
}

fn hex_digit(n: u8) -> char {
    char::from(if n < 10 { b'0' + n } else { b'A' + n - 10 })
}

/// Percent-encodes `bytes`: unreserved bytes as they are, every other byte as
/// `%` and two uppercase hex digits.
pub fn percent_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    for &b in bytes {
        if is_unreserved(b) {
            out.push(char::from(b));
        } else {
            out.push('%');
            out.push(hex_digit(b >> 4));
            out.push(hex_digit(b & 0x0f));
        }
    }
    out
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Percent-decodes `raw` into a strict UTF-8 string with no NUL. `%XX` with
/// two hex digits decodes to its byte, `+` decodes to a space when
/// `plus_space` holds, and every other byte stands for itself. A truncated or
/// non-hex escape, invalid UTF-8, or a NUL gives `None`.
pub fn percent_decode_with(raw: &[u8], plus_space: bool) -> Option<String> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        let b = raw[i];
        if b == b'%' {
            let hi = hex_val(*raw.get(i + 1)?)?;
            let lo = hex_val(*raw.get(i + 2)?)?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(if plus_space && b == b'+' { b' ' } else { b });
            i += 1;
        }
    }
    if out.contains(&0) {
        return None;
    }
    String::from_utf8(out).ok()
}

/// Percent-decodes a query key or value (`+` is a space).
pub fn percent_decode(raw: &[u8]) -> Option<String> {
    percent_decode_with(raw, true)
}

/// Percent-decodes a path segment (`+` stays `+`).
pub fn percent_decode_segment(raw: &[u8]) -> Option<String> {
    percent_decode_with(raw, false)
}

/// The kebab-case wire name of a unit `enum` variant: a `-` before each ASCII
/// uppercase letter that follows a lowercase letter or digit, and every ASCII
/// uppercase letter lowercased.
pub fn to_kebab(name: &str) -> String {
    let b = name.as_bytes();
    let mut out = String::with_capacity(b.len() + 4);
    for i in 0..b.len() {
        if b[i].is_ascii_uppercase() {
            if i > 0 && (b[i - 1].is_ascii_lowercase() || b[i - 1].is_ascii_digit()) {
                out.push('-');
            }
            out.push(char::from(b[i] + 32));
        } else {
            out.push(char::from(b[i]));
        }
    }
    out
}

/// The scalar type of a route parameter's wire form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Scalar {
    Str,
    Int,
    Bool,
    /// A unit `enum`: its variants' wire names in declaration order.
    Enum(Vec<String>),
    /// An `Id<E>`: any non-empty string.
    Id,
}

/// A route parameter value: a scalar, or `None` for an absent `Option`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum QVal {
    Str(String),
    Int(i64),
    Bool(bool),
    /// A unit `enum` variant by index.
    Enum(usize),
    None,
}

/// A declared query parameter: its name, scalar type, whether it is an
/// `Option`, and its default value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QParam {
    pub name: String,
    pub scalar: Scalar,
    pub opt: bool,
    pub default: QVal,
}

/// Parses a strict canonical decimal (`0` or `-?[1-9][0-9]*`) within
/// `[-(2^53 - 1), 2^53 - 1]`.
pub fn parse_int(text: &str) -> Option<i64> {
    let b = text.as_bytes();
    let (neg, digits) = match b.first() {
        Some(b'-') => (true, &b[1..]),
        _ => (false, b),
    };
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    if digits[0] == b'0' && (digits.len() > 1 || neg) {
        return None;
    }
    if digits.len() > 16 {
        return None;
    }
    let mut n: i64 = 0;
    for &d in digits {
        n = n * 10 + i64::from(d - b'0');
    }
    if n > INT_MAX {
        return None;
    }
    Some(if neg { -n } else { n })
}

/// Parses the decoded wire text of one scalar.
pub fn parse_scalar(s: &Scalar, text: &str) -> Option<QVal> {
    match s {
        Scalar::Str => Some(QVal::Str(text.to_string())),
        Scalar::Id => (!text.is_empty()).then(|| QVal::Str(text.to_string())),
        Scalar::Int => parse_int(text).map(QVal::Int),
        Scalar::Bool => match text {
            "true" => Some(QVal::Bool(true)),
            "false" => Some(QVal::Bool(false)),
            _ => None,
        },
        Scalar::Enum(wires) => wires.iter().position(|w| w == text).map(QVal::Enum),
    }
}

/// The wire text of one scalar value, before percent-encoding.
pub fn format_scalar(s: &Scalar, v: &QVal) -> String {
    match (s, v) {
        (_, QVal::Str(t)) => t.clone(),
        (_, QVal::Int(n)) => n.to_string(),
        (_, QVal::Bool(b)) => b.to_string(),
        (Scalar::Enum(wires), QVal::Enum(i)) => wires[*i].clone(),
        _ => String::new(),
    }
}

/// Splits a raw query (`?` optional) into `(decoded key, raw value)` pairs:
/// `&`-separated non-empty segments, each split at its first `=`. Pairs whose
/// key does not decode are dropped.
pub fn split_query_pairs(raw: &[u8]) -> Vec<(String, &[u8])> {
    let raw = raw.strip_prefix(b"?").unwrap_or(raw);
    let mut out = Vec::new();
    for seg in raw.split(|&b| b == b'&') {
        if seg.is_empty() {
            continue;
        }
        let (k, v) = match seg.iter().position(|&b| b == b'=') {
            Some(i) => (&seg[..i], &seg[i + 1..]),
            None => (seg, &seg[seg.len()..]),
        };
        if let Some(key) = percent_decode(k) {
            out.push((key, v));
        }
    }
    out
}

/// Parses a route's query parameters from a raw query: each parameter takes
/// the value of the first pair with its key, or its default when there is no
/// such pair or its value does not decode or parse.
pub fn parse_query(schema: &[QParam], raw: &[u8]) -> Vec<QVal> {
    let pairs = split_query_pairs(raw);
    schema
        .iter()
        .map(|p| {
            pairs
                .iter()
                .find(|(k, _)| *k == p.name)
                .and_then(|(_, v)| percent_decode(v))
                .and_then(|t| parse_scalar(&p.scalar, &t))
                .unwrap_or_else(|| p.default.clone())
        })
        .collect()
}

/// Formats a route's query parameter values in declared order, omitting each
/// value equal to its default: `""`, or `?` followed by `&`-joined
/// `name=value` pairs.
pub fn format_query(schema: &[QParam], vals: &[QVal]) -> String {
    let mut parts = Vec::new();
    for (p, v) in schema.iter().zip(vals) {
        if *v == p.default {
            continue;
        }
        let text = format_scalar(&p.scalar, v);
        parts.push(format!(
            "{}={}",
            percent_encode(p.name.as_bytes()),
            percent_encode(text.as_bytes())
        ));
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!("?{}", parts.join("&"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn percent_encode_reserved_bytes() {
        assert_eq!(percent_encode(b"a b+&=#?/\\"), "a%20b%2B%26%3D%23%3F%2F%5C");
        assert_eq!(percent_encode(b"!'()*~._-"), "%21%27%28%29%2A~._-");
        assert_eq!(percent_encode("é".as_bytes()), "%C3%A9");
    }

    #[test]
    fn percent_decode_rules() {
        assert_eq!(percent_decode(b"a+b%20c").as_deref(), Some("a b c"));
        assert_eq!(percent_decode_segment(b"a+b").as_deref(), Some("a+b"));
        assert_eq!(percent_decode(b"%2"), None);
        assert_eq!(percent_decode(b"%ZZ"), None);
        assert_eq!(percent_decode(b"%00"), None);
        assert_eq!(percent_decode(b"%FF"), None);
        assert_eq!(percent_decode(b"%ED%A0%80"), None);
        assert_eq!(percent_decode(b"%c3%a9").as_deref(), Some("é"));
    }

    #[test]
    fn kebab_names() {
        assert_eq!(to_kebab("Global"), "global");
        assert_eq!(to_kebab("MostRecent"), "most-recent");
        assert_eq!(to_kebab("HttpStatus"), "http-status");
        assert_eq!(to_kebab("HTTPStatus"), "httpstatus");
        assert_eq!(to_kebab("Page2Up"), "page2-up");
    }

    #[test]
    fn int_wire_form() {
        assert_eq!(parse_int("0"), Some(0));
        assert_eq!(parse_int("-12"), Some(-12));
        assert_eq!(parse_int("9007199254740991"), Some(INT_MAX));
        assert_eq!(parse_int("-9007199254740991"), Some(-INT_MAX));
        for bad in [
            "",
            "-",
            "-0",
            "01",
            "+1",
            "9007199254740992",
            "1e3",
            " 1",
            "99999999999999999999",
        ] {
            assert_eq!(parse_int(bad), None, "{bad}");
        }
    }

    #[test]
    fn query_parse_and_format() {
        let schema = vec![
            QParam {
                name: "feed".into(),
                scalar: Scalar::Enum(vec!["global".into(), "following".into()]),
                opt: false,
                default: QVal::Enum(0),
            },
            QParam {
                name: "page".into(),
                scalar: Scalar::Int,
                opt: false,
                default: QVal::Int(1),
            },
            QParam {
                name: "q".into(),
                scalar: Scalar::Str,
                opt: true,
                default: QVal::None,
            },
        ];
        let v = parse_query(&schema, b"?utm=x&page=2&page=3&feed=following&q=");
        assert_eq!(
            v,
            vec![QVal::Enum(1), QVal::Int(2), QVal::Str(String::new())]
        );
        assert_eq!(format_query(&schema, &v), "?feed=following&page=2&q=");
        let d = parse_query(&schema, b"page=abc&feed=bogus");
        assert_eq!(d, vec![QVal::Enum(0), QVal::Int(1), QVal::None]);
        assert_eq!(format_query(&schema, &d), "");
    }
}
