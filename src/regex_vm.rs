//! Zero-crate RE2-style linear-time regex parser and PikeVM bytecode compiler.
//!
//! Compiles a deterministic linear-time regular expression subset into flat PikeVM
//! instructions with a static 4,096-instruction budget.

pub const MAX_REGEX_INSTRUCTIONS: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegexCompileError {
    pub message: String,
    pub hint: Option<String>,
}

impl RegexCompileError {
    fn new(message: impl Into<String>, hint: Option<&str>) -> Self {
        Self {
            message: message.into(),
            hint: hint.map(str::to_string),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssertKind {
    Start = 0,
    End = 1,
    WordBoundary = 2,
    NonWordBoundary = 3,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inst {
    Lit(u32),
    Any,
    Class { neg: bool, ranges: Vec<(u32, u32)> },
    Assert(AssertKind),
    Save(usize),
    Jmp(usize),
    Split(usize, usize),
    Match,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRegex {
    pub pattern: String,
    pub ignore_case: bool,
    pub group_count: usize,
    pub insts: Vec<Inst>,
}

impl CompiledRegex {
    /// Emits a compact deterministic JS literal representing this compiled PikeVM program:
    /// `[groupCount, [op, ...], ...]`
    pub fn to_js_literal(&self) -> String {
        let mut items = Vec::with_capacity(self.insts.len());
        for inst in &self.insts {
            let s = match inst {
                Inst::Lit(cp) => format!("[0,{cp}]"),
                Inst::Any => "[1]".to_string(),
                Inst::Class { neg, ranges } => {
                    let mut flat = Vec::with_capacity(ranges.len() * 2);
                    for (lo, hi) in ranges {
                        flat.push(lo.to_string());
                        flat.push(hi.to_string());
                    }
                    format!("[2,{},[{}]]", usize::from(*neg), flat.join(","))
                }
                Inst::Assert(kind) => format!("[3,{}]", *kind as u8),
                Inst::Save(slot) => format!("[4,{slot}]"),
                Inst::Jmp(t) => format!("[5,{t}]"),
                Inst::Split(a, b) => format!("[6,{a},{b}]"),
                Inst::Match => "[7]".to_string(),
            };
            items.push(s);
        }
        format!("[{},[{}]]", self.group_count, items.join(","))
    }
}

#[derive(Clone, Debug)]
enum AstNode {
    Empty,
    Lit(char),
    Any,
    Class {
        neg: bool,
        ranges: Vec<(u32, u32)>,
    },
    Assert(AssertKind),
    Group {
        index: Option<usize>,
        inner: Box<AstNode>,
    },
    Concat(Vec<AstNode>),
    Alt(Vec<AstNode>),
    Repeat {
        inner: Box<AstNode>,
        min: usize,
        max: Option<usize>,
        greedy: bool,
    },
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
    next_group: usize,
    ignore_case: bool,
}

impl Parser {
    fn new(pattern: &str, ignore_case: bool) -> Self {
        Self {
            chars: pattern.chars().collect(),
            pos: 0,
            next_group: 1,
            ignore_case,
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        self.chars.get(self.pos + offset).copied()
    }

    fn advance(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += 1;
        Some(ch)
    }

    fn parse_alt(&mut self) -> Result<AstNode, RegexCompileError> {
        let mut branches = vec![self.parse_concat()?];
        while self.peek() == Some('|') {
            self.advance();
            branches.push(self.parse_concat()?);
        }
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(AstNode::Alt(branches))
        }
    }

    fn parse_concat(&mut self) -> Result<AstNode, RegexCompileError> {
        let mut items = Vec::new();
        while let Some(ch) = self.peek() {
            if ch == ')' || ch == '|' {
                break;
            }
            if matches!(ch, '*' | '+' | '?') {
                return Err(RegexCompileError::new(
                    format!("nothing to repeat before `{ch}` in `Regex` pattern"),
                    Some("escape a literal quantifier with `\\` or provide an atom before it"),
                ));
            }
            if ch == '{' {
                return Err(RegexCompileError::new(
                    "nothing to repeat before `{` in `Regex` pattern",
                    Some("escape a literal brace as `\\{`"),
                ));
            }
            if ch == '}' {
                return Err(RegexCompileError::new(
                    "unescaped `}` in `Regex` pattern",
                    Some("escape a literal brace as `\\}`"),
                ));
            }
            let atom = self.parse_atom()?;
            let quantified = self.parse_quantifier(atom)?;
            items.push(quantified);
        }
        match items.len() {
            0 => Ok(AstNode::Empty),
            1 => Ok(items.pop().unwrap()),
            _ => Ok(AstNode::Concat(items)),
        }
    }

    fn parse_atom(&mut self) -> Result<AstNode, RegexCompileError> {
        let ch = self
            .advance()
            .ok_or_else(|| RegexCompileError::new("unexpected end of `Regex` pattern", None))?;
        match ch {
            '.' => Ok(AstNode::Any),
            '^' => Ok(AstNode::Assert(AssertKind::Start)),
            '$' => Ok(AstNode::Assert(AssertKind::End)),
            '[' => self.parse_class(),
            '(' => self.parse_group(),
            '\\' => self.parse_escape(false),
            ']' => Ok(AstNode::Lit(']')),
            other => Ok(AstNode::Lit(other)),
        }
    }

    fn parse_group(&mut self) -> Result<AstNode, RegexCompileError> {
        let group_idx = if self.peek() == Some('?') {
            self.advance();
            match self.peek() {
                Some(':') => {
                    self.advance();
                    None
                }
                Some('=') | Some('!') => {
                    return Err(RegexCompileError::new(
                        "lookaround assertions are not supported in `Regex`",
                        Some("inspect context around `match.start` or `match.end` in Noon"),
                    ));
                }
                Some('<') => {
                    if matches!(self.peek_at(1), Some('=') | Some('!')) {
                        return Err(RegexCompileError::new(
                            "lookaround assertions are not supported in `Regex`",
                            Some("inspect context around `match.start` or `match.end` in Noon"),
                        ));
                    }
                    return Err(RegexCompileError::new(
                        "named capture groups are not supported in `Regex`",
                        Some("use numbered capture groups `(...)` and `match.group(n)`"),
                    ));
                }
                Some(flag) if matches!(flag, 'i' | 'm' | 's' | 'u' | 'x' | '-') => {
                    let hint = if flag == 'i' {
                        "pass `ignore_case: true` to `Regex.compile`"
                    } else {
                        "inline flag groups are not supported; pass `ignore_case: true` for case-insensitive matching"
                    };
                    return Err(RegexCompileError::new(
                        "inline flag groups are not supported in `Regex`",
                        Some(hint),
                    ));
                }
                _ => {
                    return Err(RegexCompileError::new(
                        "unsupported group syntax `(?...)` in `Regex`",
                        Some(
                            "use `(...)` for capturing groups or `(?:...)` for non-capturing groups",
                        ),
                    ));
                }
            }
        } else {
            let idx = self.next_group;
            self.next_group += 1;
            Some(idx)
        };

        let inner = self.parse_alt()?;
        if self.advance() != Some(')') {
            return Err(RegexCompileError::new(
                "unclosed `(` in `Regex` pattern",
                Some("add a matching `)`"),
            ));
        }
        Ok(AstNode::Group {
            index: group_idx,
            inner: Box::new(inner),
        })
    }

    fn parse_escape(&mut self, in_class: bool) -> Result<AstNode, RegexCompileError> {
        let ch = self.advance().ok_or_else(|| {
            RegexCompileError::new("trailing `\\` at end of `Regex` pattern", None)
        })?;
        match ch {
            '1'..='9' => Err(RegexCompileError::new(
                "backreferences are not supported in linear-time `Regex`",
                Some("capture the group and compare values in Noon"),
            )),
            'd' => Ok(AstNode::Class {
                neg: false,
                ranges: vec![(b'0' as u32, b'9' as u32)],
            }),
            'D' => Ok(AstNode::Class {
                neg: true,
                ranges: vec![(b'0' as u32, b'9' as u32)],
            }),
            'w' => Ok(AstNode::Class {
                neg: false,
                ranges: word_ranges(),
            }),
            'W' => Ok(AstNode::Class {
                neg: true,
                ranges: word_ranges(),
            }),
            's' => Ok(AstNode::Class {
                neg: false,
                ranges: space_ranges(),
            }),
            'S' => Ok(AstNode::Class {
                neg: true,
                ranges: space_ranges(),
            }),
            'b' if !in_class => Ok(AstNode::Assert(AssertKind::WordBoundary)),
            'B' if !in_class => Ok(AstNode::Assert(AssertKind::NonWordBoundary)),
            'n' => Ok(AstNode::Lit('\n')),
            't' => Ok(AstNode::Lit('\t')),
            'r' => Ok(AstNode::Lit('\r')),
            '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '^' | '$'
            | '/' | '-' => Ok(AstNode::Lit(ch)),
            other => Err(RegexCompileError::new(
                format!("unrecognized escape `\\{other}` in `Regex` pattern"),
                None,
            )),
        }
    }

    fn parse_class(&mut self) -> Result<AstNode, RegexCompileError> {
        let neg = if self.peek() == Some('^') {
            self.advance();
            true
        } else {
            false
        };

        #[derive(Clone, Debug)]
        enum ClassItem {
            Char(char),
            Shorthand(Vec<(u32, u32)>),
        }

        let mut raw_ranges: Vec<(u32, u32)> = Vec::new();
        let mut first = true;

        loop {
            let Some(ch) = self.peek() else {
                return Err(RegexCompileError::new(
                    "unclosed character class `[` in `Regex` pattern",
                    Some("add a closing `]`"),
                ));
            };
            if ch == ']' {
                if first {
                    return Err(RegexCompileError::new(
                        "empty character class `[]` in `Regex` pattern",
                        None,
                    ));
                }
                self.advance();
                break;
            }
            first = false;

            let item = if ch == '\\' {
                self.advance();
                match self.parse_escape(true)? {
                    AstNode::Lit(c) => ClassItem::Char(c),
                    AstNode::Class { neg: false, ranges } => ClassItem::Shorthand(ranges),
                    AstNode::Class { neg: true, ranges } => {
                        ClassItem::Shorthand(invert_ranges(&ranges))
                    }
                    _ => unreachable!(),
                }
            } else {
                self.advance();
                ClassItem::Char(ch)
            };

            // Check for range `a-z` (literal `-` at end before `]` is a plain char).
            if self.peek() == Some('-') && self.peek_at(1) != Some(']') && self.peek_at(1).is_some()
            {
                self.advance(); // consume '-'
                let start_ch = match item {
                    ClassItem::Char(c) => c,
                    ClassItem::Shorthand(_) => {
                        return Err(RegexCompileError::new(
                            "character class range cannot start with a shorthand escape",
                            None,
                        ));
                    }
                };
                let end_item = if self.peek() == Some('\\') {
                    self.advance();
                    match self.parse_escape(true)? {
                        AstNode::Lit(c) => ClassItem::Char(c),
                        AstNode::Class { .. } => {
                            return Err(RegexCompileError::new(
                                "character class range cannot end with a shorthand escape",
                                None,
                            ));
                        }
                        _ => unreachable!(),
                    }
                } else {
                    let c = self.advance().ok_or_else(|| {
                        RegexCompileError::new(
                            "unclosed character class `[` in `Regex` pattern",
                            None,
                        )
                    })?;
                    ClassItem::Char(c)
                };
                let ClassItem::Char(end_ch) = end_item else {
                    unreachable!();
                };
                let lo = start_ch as u32;
                let hi = end_ch as u32;
                if hi < lo {
                    return Err(RegexCompileError::new(
                        format!(
                            "reversed character class range `{start_ch}-{end_ch}` in `Regex` pattern"
                        ),
                        None,
                    ));
                }
                raw_ranges.push((lo, hi));
            } else {
                match item {
                    ClassItem::Char(c) => raw_ranges.push((c as u32, c as u32)),
                    ClassItem::Shorthand(rs) => raw_ranges.extend(rs),
                }
            }
        }

        // Apply ASCII `ignore_case` expansion BEFORE negation!
        if self.ignore_case {
            raw_ranges = expand_ascii_case(&raw_ranges);
        }
        let ranges = normalize_ranges(raw_ranges);
        Ok(AstNode::Class { neg, ranges })
    }

    fn parse_quantifier(&mut self, atom: AstNode) -> Result<AstNode, RegexCompileError> {
        let Some(ch) = self.peek() else {
            return Ok(atom);
        };
        let (min, max) = match ch {
            '*' => {
                self.advance();
                (0, None)
            }
            '+' => {
                self.advance();
                (1, None)
            }
            '?' => {
                self.advance();
                (0, Some(1))
            }
            '{' => self.parse_brace_quantifier()?,
            _ => return Ok(atom),
        };
        if matches!(atom, AstNode::Assert(_)) {
            return Err(RegexCompileError::new(
                "cannot apply a quantifier directly to an anchor/assertion in `Regex`",
                Some("remove the quantifier from `^`, `$`, `\\b`, or `\\B`"),
            ));
        }
        let greedy = if self.peek() == Some('?') {
            self.advance();
            false
        } else {
            true
        };
        // Reject double quantifiers like `a**`, `a+?+`, `a{2}*`, `a*{1}`.
        if matches!(self.peek(), Some('*' | '+' | '?' | '{')) {
            return Err(RegexCompileError::new(
                "nested or duplicate quantifier in `Regex` pattern",
                Some("wrap the repeated subexpression in `(?:...)` if repetition was intended"),
            ));
        }
        if min == 0 && max == Some(0) {
            return Ok(AstNode::Empty);
        }
        Ok(AstNode::Repeat {
            inner: Box::new(atom),
            min,
            max,
            greedy,
        })
    }

    fn parse_brace_quantifier(&mut self) -> Result<(usize, Option<usize>), RegexCompileError> {
        self.advance(); // '{'
        let min = self.parse_uint().ok_or_else(|| {
            RegexCompileError::new(
                "malformed `{...}` quantifier in `Regex` pattern",
                Some("write `{m}`, `{m,}`, or `{m,n}`, or escape a literal brace as `\\{`"),
            )
        })?;
        let max = match self.peek() {
            Some('}') => {
                self.advance();
                Some(min)
            }
            Some(',') => {
                self.advance();
                if self.peek() == Some('}') {
                    self.advance();
                    None
                } else {
                    let hi = self.parse_uint().ok_or_else(|| {
                        RegexCompileError::new(
                            "malformed `{m,n}` quantifier in `Regex` pattern",
                            Some("write `{m,n}` with non-negative integers"),
                        )
                    })?;
                    if self.advance() != Some('}') {
                        return Err(RegexCompileError::new(
                            "unclosed `{...}` quantifier in `Regex` pattern",
                            Some("add a closing `}` or escape a literal brace as `\\{`"),
                        ));
                    }
                    if hi < min {
                        return Err(RegexCompileError::new(
                            format!(
                                "inverted quantifier bounds `{{{min},{hi}}}` in `Regex` pattern"
                            ),
                            Some("maximum repeat count must be >= minimum repeat count"),
                        ));
                    }
                    Some(hi)
                }
            }
            _ => {
                return Err(RegexCompileError::new(
                    "malformed `{...}` quantifier in `Regex` pattern",
                    Some("write `{m}`, `{m,}`, or `{m,n}`, or escape a literal brace as `\\{`"),
                ));
            }
        };
        Ok((min, max))
    }

    fn parse_uint(&mut self) -> Option<usize> {
        let mut saw = false;
        let mut val: usize = 0;
        while let Some(c) = self.peek() {
            if let Some(d) = c.to_digit(10) {
                saw = true;
                val = val.saturating_mul(10).saturating_add(d as usize);
                self.advance();
            } else {
                break;
            }
        }
        if saw { Some(val) } else { None }
    }
}

fn word_ranges() -> Vec<(u32, u32)> {
    vec![
        (b'0' as u32, b'9' as u32),
        (b'A' as u32, b'Z' as u32),
        (b'_' as u32, b'_' as u32),
        (b'a' as u32, b'z' as u32),
    ]
}

fn space_ranges() -> Vec<(u32, u32)> {
    // [ \t\n\r\f\v]
    vec![(0x09, 0x0d), (0x20, 0x20)]
}

fn expand_ascii_case(ranges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = Vec::with_capacity(ranges.len() * 2);
    for &(lo, hi) in ranges {
        out.push((lo, hi));
        // Overlap with 'A'..'Z' (65..=90) -> add lowercase counterpart
        let up_lo = lo.max(b'A' as u32);
        let up_hi = hi.min(b'Z' as u32);
        if up_lo <= up_hi {
            out.push((up_lo + 32, up_hi + 32));
        }
        // Overlap with 'a'..'z' (97..=122) -> add uppercase counterpart
        let lw_lo = lo.max(b'a' as u32);
        let lw_hi = hi.min(b'z' as u32);
        if lw_lo <= lw_hi {
            out.push((lw_lo - 32, lw_hi - 32));
        }
    }
    out
}

fn normalize_ranges(mut ranges: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    if ranges.is_empty() {
        return ranges;
    }
    ranges.sort_unstable();
    let mut merged = Vec::with_capacity(ranges.len());
    let mut cur = ranges[0];
    for &(lo, hi) in &ranges[1..] {
        if lo <= cur.1.saturating_add(1) {
            cur.1 = cur.1.max(hi);
        } else {
            merged.push(cur);
            cur = (lo, hi);
        }
    }
    merged.push(cur);
    merged
}

fn invert_ranges(ranges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let norm = normalize_ranges(ranges.to_vec());
    let mut out = Vec::new();
    let mut cur: u32 = 0;
    for (lo, hi) in norm {
        if cur < lo {
            out.push((cur, lo - 1));
        }
        if hi == 0x10_FFFF {
            return out;
        }
        cur = hi + 1;
    }
    if cur <= 0x10_FFFF {
        out.push((cur, 0x10_FFFF));
    }
    out
}

struct Compiler {
    insts: Vec<Inst>,
    ignore_case: bool,
}

impl Compiler {
    fn emit(&mut self, inst: Inst) -> Result<usize, RegexCompileError> {
        if self.insts.len() >= MAX_REGEX_INSTRUCTIONS {
            return Err(RegexCompileError::new(
                format!("compiled `Regex` exceeds the {MAX_REGEX_INSTRUCTIONS}-instruction budget"),
                Some("simplify bounded repetitions like `{m,n}` to stay within the budget"),
            ));
        }
        let idx = self.insts.len();
        self.insts.push(inst);
        Ok(idx)
    }

    fn compile_node(&mut self, node: &AstNode) -> Result<(), RegexCompileError> {
        match node {
            AstNode::Empty => Ok(()),
            AstNode::Lit(ch) => {
                let cp = *ch as u32;
                if self.ignore_case && ch.is_ascii_alphabetic() {
                    let up = ch.to_ascii_uppercase() as u32;
                    let lw = ch.to_ascii_lowercase() as u32;
                    self.emit(Inst::Class {
                        neg: false,
                        ranges: vec![(up, up), (lw, lw)],
                    })?;
                } else {
                    self.emit(Inst::Lit(cp))?;
                }
                Ok(())
            }
            AstNode::Any => {
                self.emit(Inst::Any)?;
                Ok(())
            }
            AstNode::Class { neg, ranges } => {
                self.emit(Inst::Class {
                    neg: *neg,
                    ranges: ranges.clone(),
                })?;
                Ok(())
            }
            AstNode::Assert(k) => {
                self.emit(Inst::Assert(*k))?;
                Ok(())
            }
            AstNode::Group { index, inner } => {
                if let Some(g) = index {
                    self.emit(Inst::Save(g * 2))?;
                    self.compile_node(inner)?;
                    self.emit(Inst::Save(g * 2 + 1))?;
                } else {
                    self.compile_node(inner)?;
                }
                Ok(())
            }
            AstNode::Concat(xs) => {
                for x in xs {
                    self.compile_node(x)?;
                }
                Ok(())
            }
            AstNode::Alt(branches) => {
                if branches.is_empty() {
                    return Ok(());
                }
                if branches.len() == 1 {
                    return self.compile_node(&branches[0]);
                }
                let mut end_jmps = Vec::with_capacity(branches.len() - 1);
                for (i, branch) in branches.iter().enumerate() {
                    if i + 1 < branches.len() {
                        let split_pc = self.emit(Inst::Split(0, 0))?;
                        let b_start = self.insts.len();
                        self.compile_node(branch)?;
                        let jmp_pc = self.emit(Inst::Jmp(0))?;
                        end_jmps.push(jmp_pc);
                        let next_start = self.insts.len();
                        self.insts[split_pc] = Inst::Split(b_start, next_start);
                    } else {
                        self.compile_node(branch)?;
                    }
                }
                let end_pc = self.insts.len();
                for jmp_pc in end_jmps {
                    self.insts[jmp_pc] = Inst::Jmp(end_pc);
                }
                Ok(())
            }
            AstNode::Repeat {
                inner,
                min,
                max,
                greedy,
            } => {
                // Emit `min` mandatory copies.
                for _ in 0..*min {
                    self.compile_node(inner)?;
                }
                match max {
                    None => {
                        // Unbounded tail: 0 or more (`*` or `*?`).
                        let split_pc = self.emit(Inst::Split(0, 0))?;
                        let body_start = self.insts.len();
                        self.compile_node(inner)?;
                        self.emit(Inst::Jmp(split_pc))?;
                        let after = self.insts.len();
                        self.insts[split_pc] = if *greedy {
                            Inst::Split(body_start, after)
                        } else {
                            Inst::Split(after, body_start)
                        };
                    }
                    Some(hi) => {
                        // Emit `hi - min` optional copies (`?` or `??`).
                        for _ in *min..*hi {
                            let split_pc = self.emit(Inst::Split(0, 0))?;
                            let body_start = self.insts.len();
                            self.compile_node(inner)?;
                            let after = self.insts.len();
                            self.insts[split_pc] = if *greedy {
                                Inst::Split(body_start, after)
                            } else {
                                Inst::Split(after, body_start)
                            };
                        }
                    }
                }
                Ok(())
            }
        }
    }
}

pub fn compile_regex(pattern: &str, ignore_case: bool) -> Result<CompiledRegex, RegexCompileError> {
    let mut parser = Parser::new(pattern, ignore_case);
    let ast = parser.parse_alt()?;
    if let Some(extra) = parser.peek() {
        return Err(RegexCompileError::new(
            format!("unexpected `{extra}` in `Regex` pattern"),
            Some("check for unmatched `)`"),
        ));
    }
    let group_count = parser.next_group - 1;
    let mut compiler = Compiler {
        insts: Vec::new(),
        ignore_case,
    };
    compiler.emit(Inst::Save(0))?;
    compiler.compile_node(&ast)?;
    compiler.emit(Inst::Save(1))?;
    compiler.emit(Inst::Match)?;
    Ok(CompiledRegex {
        pattern: pattern.to_string(),
        ignore_case,
        group_count,
        insts: compiler.insts,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiles_basic_and_ignore_case_negated_class() {
        let re = compile_regex("[^a-z]", true).unwrap();
        assert_eq!(re.group_count, 0);
        // Save(0), Class(neg=true, [(65,90), (97,122)]), Save(1), Match
        assert_eq!(
            re.insts[1],
            Inst::Class {
                neg: true,
                ranges: vec![(65, 90), (97, 122)]
            }
        );
    }

    #[test]
    fn rejects_backrefs_lookarounds_inline_flags_and_budget_overflow() {
        let e1 = compile_regex("(a)\\1", false).unwrap_err();
        assert!(e1.message.contains("backreferences"));
        let e2 = compile_regex("(?=a)", false).unwrap_err();
        assert!(e2.message.contains("lookaround"));
        let e3 = compile_regex("(?i)abc", false).unwrap_err();
        assert!(e3.message.contains("inline flag"));
        let e4 = compile_regex("a{5000}", false).unwrap_err();
        assert!(e4.message.contains("4096"));
        let e5 = compile_regex("[z-a]", false).unwrap_err();
        assert!(e5.message.contains("reversed"));
        let e6 = compile_regex("a{3,1}", false).unwrap_err();
        assert!(e6.message.contains("inverted"));
        let e7 = compile_regex("a**", false).unwrap_err();
        assert!(e7.message.contains("quantifier"));
    }

    #[test]
    fn compiles_zero_bounded_repetition_to_epsilon() {
        let re = compile_regex("a{0}b{0,0}c", false).unwrap();
        // Save(0), Lit('c'), Save(1), Match
        assert_eq!(re.insts.len(), 4);
        assert_eq!(re.insts[1], Inst::Lit('c' as u32));
    }
}
