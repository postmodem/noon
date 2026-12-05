//! Safe-URL recognizer shared by the compiler (`src/check/view.rs`), the
//! runtime (`runtime/core.mjs::safeUrl`), and the Lean model
//! (`proofs/Noon/SafeUrl.lean`).

/// Context in which a URL is validated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UrlKind {
    Image,
    Link,
}

fn strip_prefix_ascii_ci<'a>(s: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if s.len() < prefix.len() {
        return None;
    }
    let (head, rest) = s.split_at(prefix.len());
    if head.eq_ignore_ascii_case(prefix) {
        Some(rest)
    } else {
        None
    }
}

/// Checks an HTTP(S) authority after `http://` or `https://`: at least one
/// character, none of which is `/`, `\`, `?`, `#`, or `@`, ending at the first
/// `/`, `?`, `#`, or the end of the string.
fn check_authority(rest: &[u8]) -> bool {
    let mut seen = false;
    for &b in rest {
        if matches!(b, b'/' | b'?' | b'#') {
            return seen;
        }
        if matches!(b, b'\\' | b'@') {
            return false;
        }
        seen = true;
    }
    seen
}

/// Returns `true` when `raw` satisfies the shared safe-URL grammar for `kind`.
pub fn safe_url(raw: &str, kind: UrlKind) -> bool {
    let bytes = raw.as_bytes();
    if bytes.is_empty() || !bytes.iter().all(|&b| b > 0x20 && b != 0x7f) {
        return false;
    }
    if let Some(rest) = strip_prefix_ascii_ci(bytes, b"https://")
        .or_else(|| strip_prefix_ascii_ci(bytes, b"http://"))
    {
        return check_authority(rest);
    }
    match kind {
        UrlKind::Link => {
            strip_prefix_ascii_ci(bytes, b"mailto:").is_some_and(|rest| !rest.is_empty())
        }
        UrlKind::Image => match bytes {
            [b'/'] => true,
            [b'/', next, ..] => *next != b'/' && *next != b'\\',
            _ => false,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{UrlKind, safe_url};

    #[test]
    fn shared_table() {
        let cases: &[(&str, bool, bool)] = &[
            // (raw, image, link)
            ("https://a.example/x.png", true, true),
            ("HTTP://a.example", true, true),
            ("HtTpS://A.ExAmPlE:8080/path?q=1&b=@#frag@ment", true, true),
            ("http://a", true, true),
            ("https://[::1]:8080/x", true, true),
            ("https://a/b\\c", true, true),
            ("https://a?b\\c", true, true),
            ("https://a#b\\c", true, true),
            ("https://a/b@c", true, true),
            ("https://a?@=1", true, true),
            ("https://a#@", true, true),
            ("https://ü.example/é", true, true),
            ("https://🚀.example/🚀", true, true),
            ("https://a.example/\u{0080}", true, true),
            ("https://a.example/\u{00a0}", true, true),
            ("/", true, false),
            ("/a", true, false),
            ("/img/x.png", true, false),
            ("/a//b", true, false),
            ("/a\\b", true, false),
            ("/é", true, false),
            ("/🚀", true, false),
            ("mailto:a@b.example", false, true),
            ("MAILTO:a@b.example", false, true),
            ("MaIlTo:a", false, true),
            ("mailto:a@b.example?subject=hi", false, true),
            ("mailto:é", false, true),
            ("", false, false),
            (" ", false, false),
            (" https://a.example", false, false),
            ("https://a.example ", false, false),
            ("https://a.example/x y", false, false),
            ("\t", false, false),
            ("\n", false, false),
            ("\r", false, false),
            ("\u{0000}", false, false),
            ("\u{001f}", false, false),
            ("\u{007f}", false, false),
            ("https://a.example/\tx", false, false),
            ("https://a.example/\nx", false, false),
            ("https://a.example/\u{0000}", false, false),
            ("https://a.example/\u{007f}", false, false),
            ("javascript:alert(1)", false, false),
            ("JAVASCRIPT:alert(1)", false, false),
            ("data:text/html,x", false, false),
            ("DATA:image/png;base64,AA==", false, false),
            ("vbscript:msgbox(1)", false, false),
            ("file:///etc/passwd", false, false),
            ("blob:https://a.example/1", false, false),
            ("about:blank", false, false),
            ("https:a.example", false, false),
            ("http:a.example", false, false),
            ("https://", false, false),
            ("http://", false, false),
            ("https:///x", false, false),
            ("https://?x", false, false),
            ("https://#x", false, false),
            ("https://a@b.example", false, false),
            ("http://a@b.example/x", false, false),
            ("https://@b.example", false, false),
            ("https://a@", false, false),
            ("https://a\\b", false, false),
            ("https://\\a", false, false),
            ("https://a\\b/c", false, false),
            ("mailto:", false, false),
            ("MAILTO:", false, false),
            ("//", false, false),
            ("//host/x", false, false),
            ("/\\", false, false),
            ("/\\host/x", false, false),
            ("photo.png", false, false),
            ("../x", false, false),
            ("http\u{017f}://a.example", false, false),
        ];
        for &(raw, want_img, want_link) in cases {
            assert_eq!(
                safe_url(raw, UrlKind::Image),
                want_img,
                "image mismatch for {raw:?}"
            );
            assert_eq!(
                safe_url(raw, UrlKind::Link),
                want_link,
                "link mismatch for {raw:?}"
            );
        }
    }

    #[test]
    fn rejects_all_c0_space_and_del() {
        for b in (0x00u8..=0x20).chain(std::iter::once(0x7f)) {
            let c = b as char;
            let http = format!("https://a.example/{c}");
            let rel = format!("/{c}");
            let mail = format!("mailto:a{c}");
            for s in [&http, &rel, &mail] {
                assert!(!safe_url(s, UrlKind::Image), "image accepted {s:?}");
                assert!(!safe_url(s, UrlKind::Link), "link accepted {s:?}");
            }
        }
    }
}
