//! Lexer for Noon (`.noon`) source files.

use crate::ast::DimUnit;
use crate::diag::Diagnostic;
use crate::source::{FileId, Span};

/// Largest magnitude representable in Noon's checked 53-bit `Int` (`2^53 - 1`).
pub const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kw {
    Auth,
    Break,
    Derive,
    Else,
    Enum,
    False,
    Function,
    If,
    Match,
    Mutation,
    Next,
    Policy,
    Predicate,
    Require,
    Return,
    Route,
    Scope,
    Struct,
    Style,
    Theme,
    True,
    View,
    When,
    While,
}

impl Kw {
    pub fn as_str(self) -> &'static str {
        match self {
            Kw::Auth => "auth",
            Kw::Break => "break",
            Kw::Derive => "derive",
            Kw::Else => "else",
            Kw::Enum => "enum",
            Kw::False => "false",
            Kw::Function => "function",
            Kw::If => "if",
            Kw::Match => "match",
            Kw::Mutation => "mutation",
            Kw::Next => "next",
            Kw::Policy => "policy",
            Kw::Predicate => "predicate",
            Kw::Require => "require",
            Kw::Return => "return",
            Kw::Route => "route",
            Kw::Scope => "scope",
            Kw::Struct => "struct",
            Kw::Style => "style",
            Kw::Theme => "theme",
            Kw::True => "true",
            Kw::View => "view",
            Kw::When => "when",
            Kw::While => "while",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum StrPiece {
    Lit(String),
    /// Interpolated tokens and the span of the whole `#{...}`.
    Interp(Vec<Token>, Span),
}

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    Kw(Kw),
    /// `snake_case` identifier (optional trailing `?` or `!`).
    Ident(String),
    /// `PascalCase` type/declaration identifier (including built-in `H1`..`H6`).
    TypeIdent(String),
    /// `UPPER_CASE` top-level constant identifier.
    ConstIdent(String),
    Int(u64),
    Float(f64),
    Dim {
        value: f64,
        raw: String,
        unit: DimUnit,
    },
    Str(Vec<StrPiece>),

    // Delimiters and punctuation
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    ColonColon,
    Question,
    Dot,
    Arrow,
    FatArrow,
    LeftArrow,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eq,
    EqEq,
    Bang,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    AndAnd,
    OrOr,

    Newline,
    InterpEnd,
    Eof,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub space_before: bool,
}

pub fn int_too_large(span: Span) -> Diagnostic {
    Diagnostic::new("integer literal outside 53-bit `Int` range", span).label(
        "valid `Int` values are between `-9_007_199_254_740_991` and `9_007_199_254_740_991`",
    )
}

/// Lexes a complete `.noon` file into tokens with raw `Newline` tokens preserved.
pub fn lex(file: FileId, text: &str) -> Result<Vec<Token>, Vec<Diagnostic>> {
    if let Some(p) = text.find('\0') {
        return Err(vec![
            Diagnostic::new(
                "source contains a NUL character",
                Span::new(file, p as u32, p as u32 + 1),
            )
            .label("a `String` never contains U+0000; remove this character"),
        ]);
    }
    let mut scanner = Scanner::new(file, text, 0);
    let raw = scanner.scan_all();
    if !scanner.errors.is_empty() {
        return Err(scanner.errors);
    }
    Ok(raw)
}

const MAX_INTERP_DEPTH: usize = 64;

struct Scanner<'a> {
    file: FileId,
    text: &'a str,
    bytes: &'a [u8],
    base_offset: usize,
    pos: usize,
    depth: usize,
    errors: Vec<Diagnostic>,
}

impl<'a> Scanner<'a> {
    fn new(file: FileId, text: &'a str, base_offset: usize) -> Scanner<'a> {
        Scanner::with_depth(file, text, base_offset, 0)
    }

    fn with_depth(file: FileId, text: &'a str, base_offset: usize, depth: usize) -> Scanner<'a> {
        Scanner {
            file,
            text,
            bytes: text.as_bytes(),
            base_offset,
            pos: 0,
            depth,
            errors: Vec::new(),
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(
            self.file,
            (self.base_offset + start) as u32,
            (self.base_offset + end) as u32,
        )
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn scan_all(&mut self) -> Vec<Token> {
        let mut tokens = Vec::new();
        let mut space_before = true;

        while let Some(b) = self.peek() {
            match b {
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                    space_before = true;
                }
                b'\n' => {
                    let start = self.pos;
                    self.pos += 1;
                    tokens.push(Token {
                        kind: TokenKind::Newline,
                        span: self.span(start, self.pos),
                        space_before,
                    });
                    space_before = true;
                }
                b'#' => {
                    self.pos += 1;
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                    space_before = true;
                }
                b'/' if self.peek_at(1) == Some(b'/') => {
                    let start = self.pos;
                    self.pos += 2;
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                    self.errors.push(
                        Diagnostic::new(
                            "`//` comments are not supported",
                            self.span(start, start + 2),
                        )
                        .label("use `#` for line comments"),
                    );
                    space_before = true;
                }
                b'/' if self.peek_at(1) == Some(b'*') => {
                    let start = self.pos;
                    self.pos += 2;
                    while self.pos + 1 < self.bytes.len()
                        && !(self.bytes[self.pos] == b'*' && self.bytes[self.pos + 1] == b'/')
                    {
                        self.pos += 1;
                    }
                    if self.pos + 1 < self.bytes.len() {
                        self.pos += 2;
                    } else {
                        self.pos = self.bytes.len();
                    }
                    self.errors.push(
                        Diagnostic::new(
                            "block comments are not supported",
                            self.span(start, self.pos),
                        )
                        .label("use `#` for line comments"),
                    );
                    space_before = true;
                }
                b'"' => {
                    if let Some(tok) = self.scan_string(space_before) {
                        tokens.push(tok);
                    }
                    space_before = false;
                }
                b'0'..=b'9' => {
                    if let Some(tok) = self.scan_number(space_before) {
                        tokens.push(tok);
                    }
                    space_before = false;
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    if let Some(tok) = self.scan_ident(space_before) {
                        tokens.push(tok);
                    }
                    space_before = false;
                }
                _ => {
                    if let Some(tok) = self.scan_punct(space_before) {
                        tokens.push(tok);
                    }
                    space_before = false;
                }
            }
        }

        tokens.push(Token {
            kind: TokenKind::Eof,
            span: self.span(self.pos, self.pos),
            space_before,
        });
        tokens
    }

    fn scan_punct(&mut self, space_before: bool) -> Option<Token> {
        let start = self.pos;
        let b = self.bytes[self.pos];
        let next = self.peek_at(1);
        let next2 = self.peek_at(2);

        let kind = match (b, next, next2) {
            (b'=', Some(b'='), Some(b'=')) => {
                self.pos += 3;
                self.errors.push(
                    Diagnostic::new("unexpected `===`", self.span(start, self.pos))
                        .label("use `==` for equality"),
                );
                return None;
            }
            (b'!', Some(b'='), Some(b'=')) => {
                self.pos += 3;
                self.errors.push(
                    Diagnostic::new("unexpected `!==`", self.span(start, self.pos))
                        .label("use `!=` for inequality"),
                );
                return None;
            }
            (b'|', Some(b'>'), _) => {
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new("unexpected `|>`", self.span(start, self.pos))
                        .label("use method chaining such as `.where { x => ... }`"),
                );
                return None;
            }
            (b'|', Some(b'|'), _) => {
                self.pos += 2;
                TokenKind::OrOr
            }
            (b'&', Some(b'&'), _) => {
                self.pos += 2;
                TokenKind::AndAnd
            }
            (b'-', Some(b'>'), _) => {
                self.pos += 2;
                TokenKind::Arrow
            }
            (b'=', Some(b'>'), _) => {
                self.pos += 2;
                TokenKind::FatArrow
            }
            (b'<', Some(b'-'), _) => {
                self.pos += 2;
                TokenKind::LeftArrow
            }
            (b':', Some(b':'), _) => {
                self.pos += 2;
                TokenKind::ColonColon
            }
            (b'=', Some(b'='), _) => {
                self.pos += 2;
                TokenKind::EqEq
            }
            (b'!', Some(b'='), _) => {
                self.pos += 2;
                TokenKind::BangEq
            }
            (b'<', Some(b'='), _) => {
                self.pos += 2;
                TokenKind::LtEq
            }
            (b'>', Some(b'='), _) => {
                self.pos += 2;
                TokenKind::GtEq
            }
            (b'+' | b'-' | b'*' | b'/' | b'%', Some(b'='), _) => {
                let op_ch = b as char;
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new(
                        format!("compound assignment `{op_ch}=` is not supported"),
                        self.span(start, self.pos),
                    )
                    .label(format!("use `x <- x {op_ch} ...` instead of `{op_ch}=`")),
                );
                return None;
            }
            (b'(', _, _) => {
                self.pos += 1;
                TokenKind::LParen
            }
            (b')', _, _) => {
                self.pos += 1;
                TokenKind::RParen
            }
            (b'[', _, _) => {
                self.pos += 1;
                TokenKind::LBracket
            }
            (b']', _, _) => {
                self.pos += 1;
                TokenKind::RBracket
            }
            (b'{', _, _) => {
                self.pos += 1;
                TokenKind::LBrace
            }
            (b'}', _, _) => {
                self.pos += 1;
                TokenKind::RBrace
            }
            (b',', _, _) => {
                self.pos += 1;
                TokenKind::Comma
            }
            (b':', _, _) => {
                self.pos += 1;
                TokenKind::Colon
            }
            (b'?', _, _) => {
                self.pos += 1;
                TokenKind::Question
            }
            (b'.', _, _) => {
                self.pos += 1;
                TokenKind::Dot
            }
            (b'|', _, _) => {
                self.pos += 1;
                self.errors.push(
                    Diagnostic::new("unexpected `|`", self.span(start, self.pos))
                        .label("use `{ x => ... }` instead of `|x|`, or `||` for logical or"),
                );
                return None;
            }
            (b'+', _, _) => {
                self.pos += 1;
                TokenKind::Plus
            }
            (b'-', _, _) => {
                self.pos += 1;
                TokenKind::Minus
            }
            (b'*', _, _) => {
                self.pos += 1;
                TokenKind::Star
            }
            (b'/', _, _) => {
                self.pos += 1;
                TokenKind::Slash
            }
            (b'%', _, _) => {
                self.pos += 1;
                TokenKind::Percent
            }
            (b'=', _, _) => {
                self.pos += 1;
                TokenKind::Eq
            }
            (b'!', _, _) => {
                self.pos += 1;
                TokenKind::Bang
            }
            (b'<', _, _) => {
                self.pos += 1;
                TokenKind::Lt
            }
            (b'>', _, _) => {
                self.pos += 1;
                TokenKind::Gt
            }
            (b';', _, _) => {
                self.pos += 1;
                self.errors.push(
                    Diagnostic::new("unexpected `;`", self.span(start, self.pos))
                        .label("newlines terminate statements; remove `;`"),
                );
                return None;
            }
            (b'@', _, _) => {
                self.pos += 1;
                while self.peek().is_some_and(is_ident_continue) {
                    self.pos += 1;
                }
                self.errors.push(
                    Diagnostic::new("unexpected `@` annotation", self.span(start, self.pos))
                        .label("use prefix modifiers such as `stamped` or `server` instead"),
                );
                return None;
            }
            (b'&', _, _) => {
                self.pos += 1;
                self.errors.push(
                    Diagnostic::new("unexpected `&`", self.span(start, self.pos))
                        .label("use `&&` for logical and"),
                );
                return None;
            }
            _ => {
                let ch = self.text[self.pos..].chars().next().unwrap_or('\0');
                self.pos += ch.len_utf8();
                self.errors.push(Diagnostic::new(
                    format!("unexpected character `{ch}`"),
                    self.span(start, self.pos),
                ));
                return None;
            }
        };

        Some(Token {
            kind,
            span: self.span(start, self.pos),
            space_before,
        })
    }

    fn scan_number(&mut self, space_before: bool) -> Option<Token> {
        let start = self.pos;

        // Hex or binary integer literal.
        if self.bytes[self.pos] == b'0'
            && matches!(self.peek_at(1), Some(b'x' | b'X' | b'b' | b'B'))
        {
            let radix = if matches!(self.peek_at(1), Some(b'x' | b'X')) {
                16
            } else {
                2
            };
            self.pos += 2;
            let digits_start = self.pos;
            while self.peek().is_some_and(|c| {
                c == b'_'
                    || if radix == 16 {
                        c.is_ascii_hexdigit()
                    } else {
                        c == b'0' || c == b'1'
                    }
            }) {
                self.pos += 1;
            }
            let raw = &self.text[digits_start..self.pos];
            let clean: String = raw.chars().filter(|&c| c != '_').collect();
            if clean.is_empty() {
                self.errors.push(
                    Diagnostic::new("invalid integer literal", self.span(start, self.pos))
                        .label("expected digits after base prefix"),
                );
                return None;
            }
            match u64::from_str_radix(&clean, radix) {
                Ok(v) if v <= MAX_SAFE_INT => {
                    return Some(Token {
                        kind: TokenKind::Int(v),
                        span: self.span(start, self.pos),
                        space_before,
                    });
                }
                _ => {
                    self.errors.push(int_too_large(self.span(start, self.pos)));
                    return None;
                }
            }
        }

        // Decimal integer or float.
        while self.peek().is_some_and(|c| c.is_ascii_digit() || c == b'_') {
            self.pos += 1;
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') && self.peek_at(1).is_some_and(|c| c.is_ascii_digit()) {
            is_float = true;
            self.pos += 1;
            while self.peek().is_some_and(|c| c.is_ascii_digit() || c == b'_') {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let mut look = self.pos + 1;
            if matches!(self.bytes.get(look), Some(b'+' | b'-')) {
                look += 1;
            }
            if self.bytes.get(look).is_some_and(|c| c.is_ascii_digit()) {
                is_float = true;
                self.pos = look;
                while self.peek().is_some_and(|c| c.is_ascii_digit() || c == b'_') {
                    self.pos += 1;
                }
            }
        }

        let num_end = self.pos;
        let num_raw = &self.text[start..num_end];
        let num_clean: String = num_raw.chars().filter(|&c| c != '_').collect();

        // Check for immediate alphabetic dimension unit suffix (`%` is fused in the parser).
        if let Some((unit, unit_len)) = self.match_dim_suffix() {
            let unit_start = self.pos;
            self.pos += unit_len;
            match num_clean.parse::<f64>() {
                Ok(v) if v.is_finite() => {
                    let raw = format!("{num_clean}{}", &self.text[unit_start..self.pos]);
                    return Some(Token {
                        kind: TokenKind::Dim {
                            value: if v == 0.0 { 0.0 } else { v },
                            raw,
                            unit,
                        },
                        span: self.span(start, self.pos),
                        space_before,
                    });
                }
                _ => {
                    self.errors.push(Diagnostic::new(
                        "invalid dimension literal",
                        self.span(start, self.pos),
                    ));
                    return None;
                }
            }
        }

        // Reject unknown unit suffixes attached directly to a number (e.g. `12cm`).
        if self
            .peek()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        {
            let suffix_start = self.pos;
            while self.peek().is_some_and(is_ident_continue) {
                self.pos += 1;
            }
            let suffix = &self.text[suffix_start..self.pos];
            self.errors.push(
                Diagnostic::new(
                    format!("unknown dimension unit `{suffix}`"),
                    self.span(start, self.pos),
                )
                .label("valid units are `px`, `pt`, `in`, `rem`, `em`, `ch`, `vh`, `vw`, and `%`"),
            );
            return None;
        }

        if is_float {
            match num_clean.parse::<f64>() {
                Ok(v) if v.is_finite() => Some(Token {
                    kind: TokenKind::Float(if v == 0.0 { 0.0 } else { v }),
                    span: self.span(start, self.pos),
                    space_before,
                }),
                _ => {
                    self.errors.push(
                        Diagnostic::new("invalid float literal", self.span(start, self.pos))
                            .label("float literals must be finite IEEE 754 numbers"),
                    );
                    None
                }
            }
        } else {
            match num_clean.parse::<u64>() {
                Ok(v) if v <= MAX_SAFE_INT => Some(Token {
                    kind: TokenKind::Int(v),
                    span: self.span(start, self.pos),
                    space_before,
                }),
                _ => {
                    self.errors.push(int_too_large(self.span(start, self.pos)));
                    None
                }
            }
        }
    }

    fn match_dim_suffix(&self) -> Option<(DimUnit, usize)> {
        let rest = &self.text[self.pos..];
        for (lit, unit) in [
            ("rem", DimUnit::Rem),
            ("px", DimUnit::Px),
            ("pt", DimUnit::Pt),
            ("in", DimUnit::In),
            ("em", DimUnit::Em),
            ("ch", DimUnit::Ch),
            ("vh", DimUnit::Vh),
            ("vw", DimUnit::Vw),
        ] {
            if rest.starts_with(lit) {
                let after = self.bytes.get(self.pos + lit.len()).copied();
                if !after.is_some_and(is_ident_continue) {
                    return Some((unit, lit.len()));
                }
            }
        }
        None
    }

    fn scan_ident(&mut self, space_before: bool) -> Option<Token> {
        let start = self.pos;
        while self.peek().is_some_and(is_ident_continue) {
            self.pos += 1;
        }
        let base = &self.text[start..self.pos];

        // Hard reserved keywords never absorb trailing `!` or `?` (`if!ok`, `return!ok`, `true? 1 : 2`).
        if let Some(kw) = lookup_keyword(base) {
            return Some(Token {
                kind: TokenKind::Kw(kw),
                span: self.span(start, self.pos),
                space_before,
            });
        }

        // Check for trailing `?` / `!` effect suffixes (and reject double/compound suffixes).
        let mut has_suffix = false;
        if self.peek() == Some(b'?') {
            if self.peek_at(1) == Some(b'!') && self.peek_at(2) != Some(b'=') {
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new(
                        format!("invalid suffix `?!` on `{base}?!`"),
                        self.span(start, self.pos),
                    )
                    .label("mutating functions end in `!` only, never `?!`"),
                );
                return None;
            }
            if self.peek_at(1) == Some(b'?') {
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new(
                        format!("invalid suffix `??` on `{base}??`"),
                        self.span(start, self.pos),
                    )
                    .label("use a single trailing `?`"),
                );
                return None;
            }
            self.pos += 1;
            has_suffix = true;
        } else if self.peek() == Some(b'!') && self.peek_at(1) != Some(b'=') {
            if self.peek_at(1) == Some(b'?') {
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new(
                        format!("invalid suffix `!?` on `{base}!?`"),
                        self.span(start, self.pos),
                    )
                    .label("mutating functions end in `!` only, never `?!`"),
                );
                return None;
            }
            if self.peek_at(1) == Some(b'!') && self.peek_at(2) != Some(b'=') {
                self.pos += 2;
                self.errors.push(
                    Diagnostic::new(
                        format!("invalid suffix `!!` on `{base}!!`"),
                        self.span(start, self.pos),
                    )
                    .label("use a single trailing `!`"),
                );
                return None;
            }
            self.pos += 1;
            has_suffix = true;
        }

        let full = &self.text[start..self.pos];

        // Built-in heading elements `H1`..`H6` lex as `TypeIdent` rather than `ConstIdent`.
        if !has_suffix && matches!(base, "H1" | "H2" | "H3" | "H4" | "H5" | "H6") {
            return Some(Token {
                kind: TokenKind::TypeIdent(full.to_string()),
                span: self.span(start, self.pos),
                space_before,
            });
        }

        let first = base.as_bytes()[0];
        let has_upper = base.bytes().any(|c| c.is_ascii_uppercase());
        let has_lower = base.bytes().any(|c| c.is_ascii_lowercase());
        let has_underscore = base.bytes().any(|c| c == b'_');

        // Total disjoint partition:
        // 1. UPPER_CASE: ^[A-Z][A-Z0-9_]+$ with no lowercase letters
        if first.is_ascii_uppercase() && !has_lower && base.len() >= 2 && !has_suffix {
            return Some(Token {
                kind: TokenKind::ConstIdent(full.to_string()),
                span: self.span(start, self.pos),
                space_before,
            });
        }

        // 2. PascalCase: ^[A-Z]$ or ^[A-Z][A-Za-z0-9]*[a-z][A-Za-z0-9]*$ (no `_`)
        if first.is_ascii_uppercase()
            && !has_underscore
            && !has_suffix
            && (base.len() == 1 || has_lower)
        {
            return Some(Token {
                kind: TokenKind::TypeIdent(full.to_string()),
                span: self.span(start, self.pos),
                space_before,
            });
        }

        // 3. snake_case: ^[a-z_][a-z0-9_]*[?!]?$
        if (first.is_ascii_lowercase() || first == b'_') && !has_upper {
            return Some(Token {
                kind: TokenKind::Ident(full.to_string()),
                span: self.span(start, self.pos),
                space_before,
            });
        }

        let hint = if has_suffix {
            "trailing `?` and `!` are only allowed on `snake_case` function/method names"
        } else if first.is_ascii_uppercase() {
            "use `PascalCase` for types/declarations or `UPPER_CASE` for constants"
        } else {
            "use `snake_case` for variables, fields, and functions"
        };
        self.errors.push(
            Diagnostic::new(
                format!("invalid identifier casing `{full}`"),
                self.span(start, self.pos),
            )
            .label(hint),
        );
        None
    }

    fn scan_string(&mut self, space_before: bool) -> Option<Token> {
        let start = self.pos;
        self.pos += 1; // opening '"'
        let mut pieces = Vec::new();
        let mut lit = String::new();

        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    self.pos += 1;
                    if !lit.is_empty() || pieces.is_empty() {
                        pieces.push(StrPiece::Lit(lit));
                    }
                    return Some(Token {
                        kind: TokenKind::Str(pieces),
                        span: self.span(start, self.pos),
                        space_before,
                    });
                }
                b'\n' => {
                    self.errors.push(
                        Diagnostic::new("unterminated string literal", self.span(start, self.pos))
                            .label("close the string before the end of the line"),
                    );
                    return None;
                }
                b'\\' => {
                    let esc_start = self.pos;
                    self.pos += 1;
                    match self.peek() {
                        Some(b'n') => {
                            self.pos += 1;
                            lit.push('\n');
                        }
                        Some(b't') => {
                            self.pos += 1;
                            lit.push('\t');
                        }
                        Some(b'r') => {
                            self.pos += 1;
                            lit.push('\r');
                        }
                        Some(b'\\') => {
                            self.pos += 1;
                            lit.push('\\');
                        }
                        Some(b'"') => {
                            self.pos += 1;
                            lit.push('"');
                        }
                        Some(b'#') => {
                            self.pos += 1;
                            lit.push('#');
                        }
                        Some(_) => {
                            let ch = self.text[self.pos..].chars().next().unwrap();
                            self.pos += ch.len_utf8();
                            self.errors.push(
                                Diagnostic::new(
                                    format!("unknown escape sequence `\\{ch}`"),
                                    self.span(esc_start, self.pos),
                                )
                                .label(
                                    "valid escapes are `\\n`, `\\t`, `\\r`, `\\\\`, `\\\"`, and `\\#`",
                                ),
                            );
                        }
                        None => {
                            self.errors.push(Diagnostic::new(
                                "unterminated string literal",
                                self.span(start, self.pos),
                            ));
                            return None;
                        }
                    }
                }
                b'#' if self.peek_at(1) == Some(b'{') => {
                    if !lit.is_empty() {
                        pieces.push(StrPiece::Lit(std::mem::take(&mut lit)));
                    }
                    let open_interp = self.pos;
                    self.pos += 2; // consume '#{'
                    let expr_start = self.pos;
                    #[derive(Clone, Copy)]
                    enum InterpMode {
                        Code(usize),
                        Str,
                    }
                    let mut modes = vec![InterpMode::Code(1)];
                    while let Some(c) = self.peek() {
                        match modes.last_mut() {
                            Some(InterpMode::Str) => {
                                if c == b'\\' {
                                    self.pos += 1;
                                    if self.pos < self.bytes.len() {
                                        let ch = self.text[self.pos..].chars().next().unwrap();
                                        self.pos += ch.len_utf8();
                                    }
                                    continue;
                                }
                                if c == b'#' && self.peek_at(1) == Some(b'{') {
                                    modes.push(InterpMode::Code(1));
                                    self.pos += 2;
                                    continue;
                                }
                                if c == b'"' {
                                    modes.pop();
                                    self.pos += 1;
                                    continue;
                                }
                                if c == b'\n' {
                                    break;
                                }
                                let ch = self.text[self.pos..].chars().next().unwrap();
                                self.pos += ch.len_utf8();
                            }
                            Some(InterpMode::Code(depth)) => match c {
                                b'"' => {
                                    modes.push(InterpMode::Str);
                                    self.pos += 1;
                                }
                                b'{' => {
                                    *depth += 1;
                                    self.pos += 1;
                                }
                                b'}' => {
                                    *depth -= 1;
                                    if *depth == 0 {
                                        modes.pop();
                                        if modes.is_empty() {
                                            break;
                                        }
                                    }
                                    self.pos += 1;
                                }
                                b'\n' => break,
                                _ => {
                                    let ch = self.text[self.pos..].chars().next().unwrap();
                                    self.pos += ch.len_utf8();
                                }
                            },
                            None => break,
                        }
                    }
                    if !modes.is_empty() || self.peek() != Some(b'}') {
                        self.errors.push(
                            Diagnostic::new(
                                "unclosed `#{` in string interpolation",
                                self.span(open_interp, self.pos),
                            )
                            .label("close the interpolation with `}` or escape with `\\#`"),
                        );
                        return None;
                    }
                    let expr_end = self.pos;
                    let close_brace = self.pos;
                    self.pos += 1; // consume '}'

                    if self.depth >= MAX_INTERP_DEPTH {
                        self.errors.push(
                            Diagnostic::new(
                                "string interpolation nesting exceeds maximum depth",
                                self.span(open_interp, close_brace + 1),
                            )
                            .label("simplify or extract nested string interpolations"),
                        );
                        return None;
                    }
                    let sub_text = &self.text[expr_start..expr_end];
                    let mut sub = Scanner::with_depth(
                        self.file,
                        sub_text,
                        self.base_offset + expr_start,
                        self.depth + 1,
                    );
                    let mut sub_tokens = sub.scan_all();
                    self.errors.extend(sub.errors);
                    // Replace trailing Eof with InterpEnd at the closing brace.
                    if let Some(last) = sub_tokens.last_mut() {
                        last.kind = TokenKind::InterpEnd;
                        last.span = self.span(close_brace, close_brace + 1);
                    }
                    pieces.push(StrPiece::Interp(
                        sub_tokens,
                        self.span(open_interp, close_brace + 1),
                    ));
                }
                _ => {
                    let ch = self.text[self.pos..].chars().next().unwrap();
                    self.pos += ch.len_utf8();
                    lit.push(ch);
                }
            }
        }

        self.errors.push(
            Diagnostic::new("unterminated string literal", self.span(start, self.pos))
                .label("missing closing `\"`"),
        );
        None
    }
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn lookup_keyword(s: &str) -> Option<Kw> {
    Some(match s {
        "auth" => Kw::Auth,
        "break" => Kw::Break,
        "derive" => Kw::Derive,
        "else" => Kw::Else,
        "enum" => Kw::Enum,
        "false" => Kw::False,
        "function" => Kw::Function,
        "if" => Kw::If,
        "match" => Kw::Match,
        "mutation" => Kw::Mutation,
        "next" => Kw::Next,
        "policy" => Kw::Policy,
        "predicate" => Kw::Predicate,
        "require" => Kw::Require,
        "return" => Kw::Return,
        "route" => Kw::Route,
        "scope" => Kw::Scope,
        "struct" => Kw::Struct,
        "style" => Kw::Style,
        "theme" => Kw::Theme,
        "true" => Kw::True,
        "view" => Kw::View,
        "when" => Kw::When,
        "while" => Kw::While,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(FileId(0), src)
            .expect("expected clean lex")
            .into_iter()
            .map(|t| t.kind)
            .collect()
    }

    #[test]
    fn identifier_casing_partition_and_effect_suffixes() {
        let ks = kinds("MAX_PAGES V2 H1 H6 Screenplay X block_id has? push! :: ? <- => -> {}");
        assert_eq!(
            ks,
            vec![
                TokenKind::ConstIdent("MAX_PAGES".into()),
                TokenKind::ConstIdent("V2".into()),
                TokenKind::TypeIdent("H1".into()),
                TokenKind::TypeIdent("H6".into()),
                TokenKind::TypeIdent("Screenplay".into()),
                TokenKind::TypeIdent("X".into()),
                TokenKind::Ident("block_id".into()),
                TokenKind::Ident("has?".into()),
                TokenKind::Ident("push!".into()),
                TokenKind::ColonColon,
                TokenKind::Question,
                TokenKind::LeftArrow,
                TokenKind::FatArrow,
                TokenKind::Arrow,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn keywords_do_not_absorb_bang_or_question() {
        assert_eq!(
            kinds("if!ok return!ok while!done true? 1 : 2 found!=false ok?!=true"),
            vec![
                TokenKind::Kw(Kw::If),
                TokenKind::Bang,
                TokenKind::Ident("ok".into()),
                TokenKind::Kw(Kw::Return),
                TokenKind::Bang,
                TokenKind::Ident("ok".into()),
                TokenKind::Kw(Kw::While),
                TokenKind::Bang,
                TokenKind::Ident("done".into()),
                TokenKind::Kw(Kw::True),
                TokenKind::Question,
                TokenKind::Int(1),
                TokenKind::Colon,
                TokenKind::Int(2),
                TokenKind::Ident("found".into()),
                TokenKind::BangEq,
                TokenKind::Kw(Kw::False),
                TokenKind::Ident("ok?".into()),
                TokenKind::BangEq,
                TokenKind::Kw(Kw::True),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn rejects_invalid_casing_double_suffixes_and_foreign_idioms() {
        assert!(lex(FileId(0), "camelCase").is_err());
        assert!(lex(FileId(0), "Foo_Bar").is_err());
        assert!(lex(FileId(0), "User?").is_err());
        assert!(lex(FileId(0), "User!").is_err());
        assert!(lex(FileId(0), "save?!").is_err());
        assert!(lex(FileId(0), "save!?").is_err());
        assert!(lex(FileId(0), "save!!").is_err());
        assert!(lex(FileId(0), "save??").is_err());
        assert!(lex(FileId(0), "x = 1;").is_err());
        assert!(lex(FileId(0), "@server_assigned").is_err());
        assert!(lex(FileId(0), "// c comment").is_err());
        assert!(lex(FileId(0), "/* block */").is_err());
        assert!(lex(FileId(0), "a |> b").is_err());
        assert!(lex(FileId(0), "a === b").is_err());
        assert!(lex(FileId(0), "|x|").is_err());
        assert!(lex(FileId(0), "x += 1").is_err());
    }

    #[test]
    fn dimensions_strip_underscores_and_percent_stays_operator() {
        let ks = kinds("1_000px 12.5em 40ch 50vw 100vh 50% 10 % 3 10%3");
        assert_eq!(
            ks[0],
            TokenKind::Dim {
                value: 1000.0,
                raw: "1000px".into(),
                unit: DimUnit::Px,
            }
        );
        assert_eq!(
            ks[1],
            TokenKind::Dim {
                value: 12.5,
                raw: "12.5em".into(),
                unit: DimUnit::Em,
            }
        );
        assert_eq!(
            ks[2],
            TokenKind::Dim {
                value: 40.0,
                raw: "40ch".into(),
                unit: DimUnit::Ch,
            }
        );
        assert_eq!(
            ks[3],
            TokenKind::Dim {
                value: 50.0,
                raw: "50vw".into(),
                unit: DimUnit::Vw,
            }
        );
        assert_eq!(
            ks[4],
            TokenKind::Dim {
                value: 100.0,
                raw: "100vh".into(),
                unit: DimUnit::Vh,
            }
        );
        // `%` is always lexed as `TokenKind::Percent`; parser fuses `%` in dimension contexts.
        assert_eq!(ks[5], TokenKind::Int(50));
        assert_eq!(ks[6], TokenKind::Percent);
        assert_eq!(ks[7], TokenKind::Int(10));
        assert_eq!(ks[8], TokenKind::Percent);
        assert_eq!(ks[9], TokenKind::Int(3));
        assert_eq!(ks[10], TokenKind::Int(10));
        assert_eq!(ks[11], TokenKind::Percent);
        assert_eq!(ks[12], TokenKind::Int(3));
    }

    #[test]
    fn string_interpolation_and_escapes() {
        let ks = kinds("\"#f6f4ef {raw} \\#{esc} #{x + 1}\"");
        let TokenKind::Str(pieces) = &ks[0] else {
            panic!("expected string");
        };
        assert_eq!(pieces.len(), 2);
        assert_eq!(pieces[0], StrPiece::Lit("#f6f4ef {raw} #{esc} ".into()));
        assert!(matches!(pieces[1], StrPiece::Interp(..)));
    }

    #[test]
    fn preserves_raw_newlines() {
        let src = "a\n\nb\n";
        let ks = kinds(src);
        assert_eq!(
            ks,
            vec![
                TokenKind::Ident("a".into()),
                TokenKind::Newline,
                TokenKind::Newline,
                TokenKind::Ident("b".into()),
                TokenKind::Newline,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn utf8_error_inputs_and_nested_interpolation_do_not_panic() {
        assert!(lex(FileId(0), "\"\\é\"").is_err());
        assert!(lex(FileId(0), "/*é").is_err());
        assert!(lex(FileId(0), "\"#{\"\\é\"").is_err());
        assert!(lex(FileId(0), "\"#{\"\\").is_err());

        // Nested string interpolation parses cleanly.
        let nested = lex(FileId(0), "\"#{\"#{\"hi\"}\"}\"").expect("nested interp");
        assert!(matches!(nested[0].kind, TokenKind::Str(_)));

        // Excessive interpolation nesting returns a diagnostic rather than overflowing.
        let deep = format!(
            "{}\"x\"{}",
            "\"#{".repeat(MAX_INTERP_DEPTH + 4),
            "}\"".repeat(MAX_INTERP_DEPTH + 4)
        );
        assert!(lex(FileId(0), &deep).is_err());
    }
}
