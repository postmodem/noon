//! Compile-time diagnostics and rendering.

use crate::source::{SourceMap, Span};

/// Maximum number of diagnostics rendered per invocation.
pub const MAX_ERRORS: usize = 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// One lowercase line with backticked names and no trailing period.
    pub message: String,
    pub span: Span,
    /// Hint or explanation printed beside the caret marker.
    pub label: Option<String>,
    pub notes: Vec<Note>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub message: String,
    pub span: Span,
}

impl Diagnostic {
    pub fn new(message: impl Into<String>, span: Span) -> Diagnostic {
        Diagnostic {
            message: message.into(),
            span,
            label: None,
            notes: Vec::new(),
        }
    }

    pub fn label(mut self, label: impl Into<String>) -> Diagnostic {
        self.label = Some(label.into());
        self
    }

    #[allow(dead_code)]
    pub fn note(mut self, message: impl Into<String>, span: Span) -> Diagnostic {
        self.notes.push(Note {
            message: message.into(),
            span,
        });
        self
    }
}

pub fn empty_parens_decl_diag(kind: &str, bare: &str, ep_span: Span) -> Diagnostic {
    Diagnostic::new(
        format!("empty `()` is not allowed on {kind} `{bare}`"),
        ep_span,
    )
    .label(format!("write `{bare}` without `()`"))
}

pub fn empty_parens_call_diag(bare: &str, ep_span: Span) -> Diagnostic {
    Diagnostic::new(
        format!("empty `()` is not allowed on zero-argument call `{bare}`"),
        ep_span,
    )
    .label(format!("write `{bare}` without `()`"))
}

pub fn empty_parens_variant_diag(bare: &str, ep_span: Span) -> Diagnostic {
    Diagnostic::new(
        format!("empty `()` is not allowed on unit variant `{bare}`"),
        ep_span,
    )
    .label(format!("write `{bare}` without `()`"))
}

const RED: &str = "\x1b[1;31m";
const BLUE: &str = "\x1b[1;34m";
const BOLD: &str = "\x1b[1m";
const RESET: &str = "\x1b[0m";

/// Renders up to [`MAX_ERRORS`] diagnostics in order.
pub fn render(sources: &SourceMap, diagnostics: &[Diagnostic], color: bool) -> String {
    let mut out = String::new();
    for (i, diagnostic) in diagnostics.iter().take(MAX_ERRORS).enumerate() {
        if i > 0 {
            out.push('\n');
        }
        let (red, bold, reset) = if color {
            (RED, BOLD, RESET)
        } else {
            ("", "", "")
        };
        out.push_str(&format!(
            "{red}error{reset}{bold}: {}{reset}\n",
            diagnostic.message
        ));
        excerpt(
            &mut out,
            sources,
            diagnostic.span,
            diagnostic.label.as_deref(),
            color,
            true,
        );
        for note in &diagnostic.notes {
            let (blue, reset) = if color { (BLUE, RESET) } else { ("", "") };
            out.push_str(&format!("{blue}note{reset}: {}\n", note.message));
            excerpt(&mut out, sources, note.span, None, color, false);
        }
    }
    if diagnostics.len() > MAX_ERRORS {
        let hidden = diagnostics.len() - MAX_ERRORS;
        let (blue, reset) = if color { (BLUE, RESET) } else { ("", "") };
        let word = if hidden == 1 { "error" } else { "errors" };
        out.push_str(&format!(
            "\n{blue}note{reset}: {hidden} more {word} not shown\n"
        ));
    }
    out
}

fn excerpt(
    out: &mut String,
    sources: &SourceMap,
    span: Span,
    label: Option<&str>,
    color: bool,
    primary: bool,
) {
    let file = sources.file(span.file);
    let (line, col) = file.line_col(span.start);
    let text = file.line_text(line);
    let number = line.to_string();
    let pad = " ".repeat(number.len());

    let line_chars = text.chars().count() as u32;
    let width = if span.end > span.start {
        let (end_line, end_col) = file.line_col(span.end);
        if end_line == line {
            end_col.saturating_sub(col)
        } else {
            (line_chars + 1).saturating_sub(col)
        }
    } else {
        1
    }
    .max(1);

    let (blue, mark, reset) = match (color, primary) {
        (true, true) => (BLUE, RED, RESET),
        (true, false) => (BLUE, BLUE, RESET),
        (false, _) => ("", "", ""),
    };
    let marker = if primary { "^" } else { "-" }.repeat(width as usize);
    let indent = " ".repeat((col as usize).saturating_sub(1));

    out.push_str(&format!(
        "{pad}{blue}-->{reset} {}:{line}:{col}\n",
        file.name
    ));
    out.push_str(&format!("{pad} {blue}|{reset}\n"));
    out.push_str(&format!("{blue}{number} |{reset} {text}\n"));
    out.push_str(&format!("{pad} {blue}|{reset} {indent}{mark}{marker}"));
    if let Some(label) = label {
        out.push_str(&format!(" {label}"));
    }
    out.push_str(&format!("{reset}\n"));
}

/// Returns the closest candidate within Levenshtein distance `max_dist`.
#[allow(dead_code)]
pub fn did_you_mean<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    max_dist: usize,
) -> Option<&'a str> {
    let mut best: Option<(usize, &str)> = None;
    for candidate in candidates {
        let d = edit_distance(name, candidate);
        if d > 0
            && d <= max_dist
            && best.is_none_or(|(bd, bc)| d < bd || (d == bd && candidate < bc))
        {
            best = Some((d, candidate));
        }
    }
    best.map(|(_, s)| s)
}

#[allow(dead_code)]
fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut curr = vec![0; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn renders_single_diagnostic_with_label() {
        let mut sources = SourceMap::new();
        let file = sources.add(
            "app.noon".into(),
            PathBuf::from("app.noon"),
            "scope Demo\n  x = 1;\nend\n".into(),
        );
        let d = Diagnostic::new("unexpected `;`", Span::new(file, 18, 19))
            .label("newlines terminate statements; remove `;`");
        let rendered = render(&sources, &[d], false);
        assert_eq!(
            rendered,
            "\
error: unexpected `;`
 --> app.noon:2:8
  |
2 |   x = 1;
  |        ^ newlines terminate statements; remove `;`
"
        );
    }

    #[test]
    fn did_you_mean_finds_close_match() {
        let hit = did_you_mean("titel", ["title", "text", "kind"], 2);
        assert_eq!(hit, Some("title"));
        let miss = did_you_mean("zzzzzz", ["title", "text", "kind"], 2);
        assert_eq!(miss, None);
    }
}
