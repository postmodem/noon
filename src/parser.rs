//! Hand-written recursive-descent parser for Noon (`.noon`).

use crate::ast::*;
use crate::diag::Diagnostic;
use crate::lexer::{self, Kw, MAX_SAFE_INT, StrPiece, Token, TokenKind};
use crate::source::{FileId, Span};

type Parse<T> = Result<T, Diagnostic>;

pub fn parse(file: FileId, text: &str) -> Result<Program, Vec<Diagnostic>> {
    let tokens = lexer::lex(file, text)?;
    let mut parser = Parser::new(file, text, &tokens);
    let program = parser.parse_program();
    if parser.errors.is_empty() {
        Ok(program)
    } else {
        Err(parser.errors)
    }
}

const MAX_PARSE_DEPTH: usize = 32;

struct Parser<'a> {
    file: FileId,
    text: &'a str,
    tokens: &'a [Token],
    pos: usize,
    in_view: bool,
    in_group: bool,
    in_header_expr: bool,
    allow_percent_dim: bool,
    allow_method_block: bool,
    depth: usize,
    errors: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    fn new(file: FileId, text: &'a str, tokens: &'a [Token]) -> Parser<'a> {
        Parser {
            file,
            text,
            tokens,
            pos: 0,
            in_view: false,
            in_group: false,
            in_header_expr: false,
            allow_percent_dim: false,
            allow_method_block: true,
            depth: 0,
            errors: Vec::new(),
        }
    }

    fn with_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> Parse<T>) -> Parse<T> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(
                Diagnostic::new("nesting depth exceeds maximum limit", self.peek().span)
                    .label("reduce expression, block, or type nesting depth"),
            );
        }
        self.depth += 1;
        let res = f(self);
        self.depth -= 1;
        res
    }

    fn with_header_expr<T>(&mut self, f: impl FnOnce(&mut Self) -> Parse<T>) -> Parse<T> {
        let prev = self.in_header_expr;
        self.in_header_expr = true;
        let res = f(self);
        self.in_header_expr = prev;
        res
    }

    fn with_percent_dim<T>(
        &mut self,
        enabled: bool,
        f: impl FnOnce(&mut Self) -> Parse<T>,
    ) -> Parse<T> {
        let prev = self.allow_percent_dim;
        self.allow_percent_dim = enabled;
        let res = f(self);
        self.allow_percent_dim = prev;
        res
    }

    fn with_view<T>(&mut self, enabled: bool, f: impl FnOnce(&mut Self) -> Parse<T>) -> Parse<T> {
        let prev = self.in_view;
        self.in_view = enabled;
        let res = f(self);
        self.in_view = prev;
        res
    }

    /// Parses `open ... close` with `in_group = true` so newlines inside delimiters are skipped.
    fn with_group<T>(
        &mut self,
        open: TokenKind,
        close: TokenKind,
        expected_open: &str,
        expected_close: &str,
        f: impl FnOnce(&mut Self) -> Parse<T>,
    ) -> Parse<(Span, T, Span)> {
        if !self.at(&open) {
            return Err(self.unexpected(expected_open));
        }
        let open_span = self.peek().span;
        let prev = self.in_group;
        self.in_group = true;
        self.advance();
        let res = f(self);
        self.in_group = prev;
        let val = res?;
        if !self.at(&close) {
            return Err(self.unexpected(expected_close));
        }
        let close_span = self.advance().span;
        Ok((open_span, val, close_span))
    }

    /// Parses `{ ... }` with `in_group = false` so newlines separate statements inside braces.
    fn with_braces<T>(
        &mut self,
        expected_open: &str,
        f: impl FnOnce(&mut Self) -> Parse<T>,
    ) -> Parse<(Span, T, Span)> {
        if self.at_contextual("do") {
            return Err(
                Diagnostic::new("`do ... end` blocks are not supported", self.peek().span)
                    .label("use `{ ... }` blocks instead of `do`/`end`"),
            );
        }
        if !self.at(&TokenKind::LBrace) {
            return Err(self.unexpected(expected_open));
        }
        let open_span = self.peek().span;
        let prev_group = self.in_group;
        let prev_header = self.in_header_expr;
        self.in_group = false;
        self.in_header_expr = false;
        self.advance();
        let res = f(self);
        self.in_group = prev_group;
        self.in_header_expr = prev_header;
        let val = res?;
        if self.at_contextual("end") {
            return Err(Diagnostic::new("`end` is not supported", self.peek().span)
                .label("use `{ ... }` blocks instead of `do`/`end`"));
        }
        if !self.at(&TokenKind::RBrace) {
            return Err(self.unexpected("expected `}` to close block"));
        }
        let close_span = self.advance().span;
        Ok((open_span, val, close_span))
    }

    fn peek(&self) -> &'a Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_raw_at(&self, offset: usize) -> &'a Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_at(&self, offset: usize) -> &'a Token {
        if !self.in_group {
            return self.peek_raw_at(offset);
        }
        let mut idx = self.pos;
        let mut remaining = offset;
        while idx < self.tokens.len() {
            if self.tokens[idx].kind == TokenKind::Newline {
                idx += 1;
                continue;
            }
            if remaining == 0 {
                return &self.tokens[idx];
            }
            remaining -= 1;
            idx += 1;
        }
        self.tokens.last().unwrap()
    }

    fn peek_non_nl(&self) -> &'a Token {
        let mut idx = self.pos;
        while idx < self.tokens.len() && self.tokens[idx].kind == TokenKind::Newline {
            idx += 1;
        }
        self.tokens
            .get(idx)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            self.peek().span
        }
    }

    fn span_from(&self, start: Span) -> Span {
        start.to(self.prev_span())
    }

    fn advance(&mut self) -> &'a Token {
        let tok = self.peek();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        if self.in_group {
            self.skip_newlines();
        }
        tok
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn at_kw(&self, kw: Kw) -> bool {
        self.peek().kind == TokenKind::Kw(kw)
    }

    fn at_contextual(&self, name: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == name)
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, kw: Kw) -> bool {
        if self.at_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_contextual(&mut self, name: &str) -> bool {
        if self.at_contextual(name) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn skip_newlines(&mut self) {
        while self.at(&TokenKind::Newline) {
            if self.pos + 1 < self.tokens.len() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect(&mut self, kind: &TokenKind, expected: &str) -> Parse<Span> {
        if self.at(kind) {
            Ok(self.advance().span)
        } else {
            Err(self.unexpected(expected))
        }
    }

    fn expect_kw(&mut self, kw: Kw) -> Parse<Span> {
        if self.at_kw(kw) {
            Ok(self.advance().span)
        } else {
            Err(self.unexpected(&format!("expected `{}`", kw.as_str())))
        }
    }

    fn expect_contextual(&mut self, name: &str) -> Parse<Span> {
        if self.at_contextual(name) {
            Ok(self.advance().span)
        } else {
            Err(self.unexpected(&format!("expected `{name}`")))
        }
    }

    fn expect_ident(&mut self, what: &str) -> Parse<Ident> {
        let tok = self.peek();
        if let TokenKind::Ident(name) = &tok.kind {
            let span = tok.span;
            self.advance();
            Ok(Ident {
                name: name.clone(),
                span,
            })
        } else {
            Err(self.unexpected(what))
        }
    }

    fn expect_type_ident(&mut self, what: &str) -> Parse<Ident> {
        let tok = self.peek();
        if let TokenKind::TypeIdent(name) = &tok.kind {
            let span = tok.span;
            self.advance();
            Ok(Ident {
                name: name.clone(),
                span,
            })
        } else {
            Err(self.unexpected(what))
        }
    }

    fn expect_stmt_end(&mut self) -> Parse<()> {
        if self.at_kw(Kw::If) || self.at_contextual("unless") {
            return Err(Diagnostic::new(
                "postfix `if`/`unless` is not supported",
                self.peek().span,
            )
            .label("wrap in `if cond { ... }`"));
        }
        match self.peek().kind {
            TokenKind::Newline => {
                self.skip_newlines();
                Ok(())
            }
            TokenKind::Eof | TokenKind::InterpEnd | TokenKind::RBrace => Ok(()),
            _ => Err(self.unexpected("expected a newline or `}`")),
        }
    }

    fn unexpected(&self, expected: &str) -> Diagnostic {
        let tok = self.peek();
        let found = describe_token(&tok.kind);
        Diagnostic::new(format!("unexpected {found}"), tok.span).label(expected)
    }

    /// Returns true if the current `{` begins a parameterized closure `{ Ident (, Ident)* => ... }`.
    fn looks_like_closure_block(&self) -> bool {
        self.looks_like_closure_at(self.pos)
    }

    /// Returns true if the `{` at `pos` begins a parameterized closure `{ Ident (, Ident)* => ... }`.
    fn looks_like_closure_at(&self, pos: usize) -> bool {
        if !matches!(
            self.tokens.get(pos).map(|t| &t.kind),
            Some(TokenKind::LBrace)
        ) {
            return false;
        }
        let mut i = pos + 1;
        while i < self.tokens.len() && self.tokens[i].kind == TokenKind::Newline {
            i += 1;
        }
        if !matches!(
            self.tokens.get(i).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) {
            return false;
        }
        loop {
            i += 1; // consume Ident
            while i < self.tokens.len() && self.tokens[i].kind == TokenKind::Newline {
                i += 1;
            }
            if matches!(self.tokens.get(i).map(|t| &t.kind), Some(TokenKind::Comma)) {
                i += 1;
                while i < self.tokens.len() && self.tokens[i].kind == TokenKind::Newline {
                    i += 1;
                }
                if !matches!(
                    self.tokens.get(i).map(|t| &t.kind),
                    Some(TokenKind::Ident(_))
                ) {
                    return false;
                }
            } else {
                break;
            }
        }
        matches!(
            self.tokens.get(i).map(|t| &t.kind),
            Some(TokenKind::FatArrow)
        )
    }

    fn parse_closure_params(&mut self, what: &str) -> Parse<Vec<Ident>> {
        self.skip_newlines();
        let mut params = Vec::new();
        loop {
            params.push(self.expect_ident(what)?);
            self.skip_newlines();
            if self.eat(&TokenKind::Comma) {
                self.skip_newlines();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::FatArrow, "expected `=>` after block parameters")?;
        self.skip_newlines();
        Ok(params)
    }

    fn parse_program(&mut self) -> Program {
        let mut requires = Vec::new();
        let mut items = Vec::new();
        self.skip_newlines();
        while self.at_kw(Kw::Require) {
            match self.parse_require() {
                Ok(req) => requires.push(req),
                Err(diag) => {
                    self.errors.push(diag);
                    while !self.at(&TokenKind::Newline) && !self.at(&TokenKind::Eof) {
                        self.advance();
                    }
                }
            }
            self.skip_newlines();
        }
        while !self.at(&TokenKind::Eof) {
            if self.at_kw(Kw::Require) {
                let start = self.peek().span;
                self.errors.push(
                    Diagnostic::new(
                        "`require` declarations must appear at the top of the file",
                        start,
                    )
                    .label("move `require` declarations above other declarations"),
                );
                let _ = self.parse_require();
                self.skip_newlines();
                continue;
            }
            match self.parse_item() {
                Ok(item) => items.push(item),
                Err(diag) => {
                    self.errors.push(diag);
                    self.recover_top_level();
                }
            }
            self.skip_newlines();
        }
        Program { requires, items }
    }

    fn parse_require(&mut self) -> Parse<RequireDecl> {
        let start = self.expect_kw(Kw::Require)?;
        if self.at(&TokenKind::LParen) {
            let lp_span = self.peek().span;
            let sample = if let TokenKind::Str(pieces) = &self.peek_at(1).kind
                && pieces.len() == 1
                && let StrPiece::Lit(s) = &pieces[0]
            {
                s.clone()
            } else {
                "schema".to_string()
            };
            return Err(Diagnostic::new("unexpected `(` after `require`", lp_span)
                .label(format!("write `require \"{sample}\"` without parentheses")));
        }
        let tok = self.peek();
        let path_span = tok.span;
        let path = match &tok.kind {
            TokenKind::Str(pieces) => {
                if pieces.len() == 1
                    && let StrPiece::Lit(s) = &pieces[0]
                {
                    let s = s.clone();
                    self.advance();
                    s
                } else {
                    return Err(Diagnostic::new(
                        "`require` path cannot contain string interpolation",
                        path_span,
                    )
                    .label("use a plain string literal like `require \"schema\"`"));
                }
            }
            _ => {
                return Err(self.unexpected("expected a quoted file path after `require`"));
            }
        };
        let span = self.span_from(start);
        self.expect_stmt_end()?;
        Ok(RequireDecl {
            path,
            path_span,
            span,
        })
    }

    fn recover_top_level(&mut self) {
        self.in_group = false;
        self.in_header_expr = false;
        self.allow_percent_dim = false;
        self.in_view = false;
        self.advance();
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::Newline) {
                self.skip_newlines();
                if self.starts_top_level() {
                    break;
                }
            } else {
                self.advance();
            }
        }
    }

    fn starts_top_level(&self) -> bool {
        match &self.peek().kind {
            TokenKind::ConstIdent(_)
            | TokenKind::Kw(
                Kw::Auth
                | Kw::Derive
                | Kw::Enum
                | Kw::Function
                | Kw::Mutation
                | Kw::Policy
                | Kw::Predicate
                | Kw::Require
                | Kw::Route
                | Kw::Scope
                | Kw::Struct
                | Kw::Style
                | Kw::Theme
                | Kw::View,
            ) => true,
            TokenKind::Ident(s) => {
                matches!(
                    s.as_str(),
                    "synced"
                        | "server"
                        | "client"
                        | "local"
                        | "query"
                        | "page"
                        | "seed"
                        | "bootstrap"
                        | "action"
                        | "def"
                        | "fn"
                        | "import"
                        | "use"
                        | "include"
                        | "mod"
                        | "migration"
                )
            }
            _ => false,
        }
    }

    fn parse_item(&mut self) -> Parse<Item> {
        let start = self.peek().span;
        let kind = match &self.peek().kind {
            TokenKind::ConstIdent(_) => ItemKind::Const(self.parse_const()?),
            TokenKind::TypeIdent(name)
                if is_heading_name(name)
                    && matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon) =>
            {
                let name = name.clone();
                return Err(Diagnostic::new(
                    format!("cannot redeclare built-in name `{name}`"),
                    start,
                )
                .label("`H1`..`H6` are built-in view elements"));
            }
            TokenKind::Kw(Kw::Enum) => ItemKind::Enum(self.parse_enum()?),
            TokenKind::Kw(Kw::Struct) => ItemKind::Struct(self.parse_struct()?),
            TokenKind::Kw(Kw::Auth) => ItemKind::Auth(self.parse_auth()?),
            TokenKind::Kw(Kw::Scope) => ItemKind::Scope(self.parse_scope()?),
            TokenKind::Kw(Kw::Policy) => ItemKind::Policy(self.parse_policy_decl()?),
            TokenKind::Kw(Kw::Predicate) => ItemKind::Predicate(self.parse_predicate()?),
            TokenKind::Kw(Kw::Derive) => ItemKind::Derive(self.parse_derive()?),
            TokenKind::Kw(Kw::Function) => ItemKind::Def(self.parse_fn(DefTier::Shared)?),
            TokenKind::Kw(Kw::Mutation) => ItemKind::Mutation(self.parse_mutation()?),
            TokenKind::Kw(Kw::Theme) => ItemKind::Theme(self.parse_theme()?),
            TokenKind::Kw(Kw::Style) => ItemKind::Style(self.parse_style()?),
            TokenKind::Kw(Kw::Route) => ItemKind::Route(self.parse_route()?),
            TokenKind::Kw(Kw::View) => ItemKind::View(self.parse_view()?),
            TokenKind::Ident(s) => match s.as_str() {
                "synced" => {
                    self.advance();
                    self.parse_tiered_item(StorageTier::Synced)?
                }
                "server" => {
                    self.advance();
                    self.parse_tiered_item(StorageTier::Server)?
                }
                "client" => {
                    self.advance();
                    self.parse_client_item()?
                }
                "local" => {
                    let local_span = self.advance().span;
                    return Err(self.local_migration_error(local_span));
                }
                "query" => ItemKind::Query(self.parse_query()?),
                "page" => ItemKind::Page(self.parse_page()?),
                "seed" => {
                    self.advance();
                    ItemKind::Seed(self.parse_seed(false)?)
                }
                "bootstrap" => {
                    self.advance();
                    if !self.eat_contextual("seed") {
                        return Err(Diagnostic::new(
                            "expected `seed` after `bootstrap`",
                            self.peek().span,
                        )
                        .label("write `bootstrap seed Name() { ... }`"));
                    }
                    ItemKind::Seed(self.parse_seed(true)?)
                }
                "action" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(
                        "`action` must be declared with `server action`",
                        span,
                    )
                    .label("write `server action Name(...) { ... }`"));
                }
                "def" | "fn" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(format!("unexpected `{s}`"), span)
                        .label("use `function` to declare a function"));
                }
                "class" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new("unexpected `class`", span)
                        .label("use `scope`, `synced entity`, `struct`, or `style`"));
                }
                "let" | "const" | "var" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(format!("unexpected `{s}`"), span)
                        .label("declare top-level constants as `UPPER_CASE = value`"));
                }
                "import" | "use" | "include" | "mod" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(
                        format!(
                            "unknown declaration `{s}`; Noon loads other files with `require \"path\"`"
                        ),
                        span,
                    )
                    .label("write `require \"path\"` at the top of the file"));
                }
                "migration" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(
                        "migrations are loaded automatically from `migrations/`; do not `require` them",
                        span,
                    )
                    .label("place migration files in `migrations/NNNN_name.noon`"));
                }
                "end" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new("unexpected `end`", span)
                        .label("use `{ ... }` blocks instead of `do`/`end`"));
                }
                _ => {
                    return Err(self.unexpected("expected a top-level declaration"));
                }
            },
            _ => return Err(self.unexpected("expected a top-level declaration")),
        };
        Ok(Item {
            kind,
            span: self.span_from(start),
        })
    }

    fn parse_tiered_item(&mut self, tier: StorageTier) -> Parse<ItemKind> {
        if self.eat_contextual("entity") {
            Ok(ItemKind::Entity(self.parse_entity(tier)?))
        } else if self.eat_contextual("component") {
            Ok(ItemKind::Component(self.parse_component(tier)?))
        } else if tier == StorageTier::Synced && self.eat_contextual("tag") {
            Ok(ItemKind::Tag(self.parse_tag(TagTier::Synced)?))
        } else if tier == StorageTier::Server && self.at_kw(Kw::Function) {
            Ok(ItemKind::Def(self.parse_fn(DefTier::Server)?))
        } else if tier == StorageTier::Server
            && (self.at_contextual("def") || self.at_contextual("fn"))
        {
            let span = self.peek().span;
            Err(
                Diagnostic::new("unexpected function keyword after `server`", span)
                    .label("use `server function` instead"),
            )
        } else if self.at_contextual("action") {
            if tier == StorageTier::Server {
                self.advance();
                Ok(ItemKind::ServerAction(self.parse_server_action()?))
            } else {
                let span = self.peek().span;
                Err(
                    Diagnostic::new("`action` must be declared with `server action`", span)
                        .label("write `server action Name(...) { ... }`"),
                )
            }
        } else {
            let expected = match tier {
                StorageTier::Synced => "expected `entity`, `component`, or `tag` after `synced`",
                StorageTier::Server => {
                    "expected `entity`, `component`, `action`, or `function` after `server`"
                }
            };
            Err(self.unexpected(expected))
        }
    }

    fn parse_client_item(&mut self) -> Parse<ItemKind> {
        if self.eat_contextual("tag") {
            Ok(ItemKind::Tag(self.parse_tag(TagTier::Client)?))
        } else if self.eat_contextual("resource") {
            Ok(ItemKind::ClientResource(self.parse_client_resource()?))
        } else if self.at_kw(Kw::Function) {
            Ok(ItemKind::Def(self.parse_fn(DefTier::Client)?))
        } else if self.at_contextual("def") || self.at_contextual("fn") {
            let span = self.peek().span;
            Err(
                Diagnostic::new("unexpected function keyword after `client`", span)
                    .label("use `client function` instead"),
            )
        } else if self.at_contextual("action") {
            let span = self.peek().span;
            Err(
                Diagnostic::new("`action` must be declared with `server action`", span)
                    .label("write `server action Name(...) { ... }`"),
            )
        } else {
            Err(self.unexpected("expected `tag`, `resource`, or `function` after `client`"))
        }
    }

    fn local_migration_error(&self, local_span: Span) -> Diagnostic {
        match &self.peek().kind {
            TokenKind::Ident(s) if s == "tag" => Diagnostic::new(
                "`local tag` is not supported",
                local_span.to(self.peek().span),
            )
            .label("use `client tag` instead"),
            TokenKind::Ident(s) if s == "resource" => Diagnostic::new(
                "`local resource` is not supported",
                local_span.to(self.peek().span),
            )
            .label("use `client resource` instead"),
            TokenKind::Kw(Kw::Function) => Diagnostic::new(
                "`local function` is not supported",
                local_span.to(self.peek().span),
            )
            .label("use `client function` instead"),
            TokenKind::Ident(s) if s == "def" || s == "fn" => Diagnostic::new(
                format!("`local {s}` is not supported"),
                local_span.to(self.peek().span),
            )
            .label("use `client function` instead"),
            _ => Diagnostic::new("unexpected `local`", local_span)
                .label("use `client tag`, `client resource`, or `client function`"),
        }
    }

    fn parse_const(&mut self) -> Parse<ConstDecl> {
        let tok = self.advance();
        let TokenKind::ConstIdent(name) = &tok.kind else {
            unreachable!();
        };
        let name = Ident {
            name: name.clone(),
            span: tok.span,
        };
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "expected `=` in constant declaration")?;
        self.skip_newlines();
        let value = self.parse_expr()?;
        self.expect_stmt_end()?;
        Ok(ConstDecl { name, ty, value })
    }

    fn parse_enum(&mut self) -> Parse<EnumDecl> {
        self.expect_kw(Kw::Enum)?;
        let name = self.expect_type_ident("expected `PascalCase` enum name")?;
        let (_, variants, _) = self.with_braces("expected `{` to open `enum` body", |p| {
            p.skip_newlines();
            let mut variants = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                let v_start = p.peek().span;
                let v_name = p.expect_type_ident("expected `PascalCase` variant name")?;
                let (fields, empty_parens) = if p.at(&TokenKind::LParen) {
                    let (lparen, fs, rparen) = p.with_group(
                        TokenKind::LParen,
                        TokenKind::RParen,
                        "expected `(`",
                        "expected `)` after variant fields",
                        |p| {
                            let mut fs = Vec::new();
                            while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                                let f_start = p.peek().span;
                                let f_name = p.expect_ident("expected `snake_case` field name")?;
                                p.expect(&TokenKind::Colon, "expected `:` after field name")?;
                                let ty = p.parse_type()?;
                                let default = if p.eat(&TokenKind::Eq) {
                                    Some(p.parse_expr()?)
                                } else {
                                    None
                                };
                                fs.push(FieldDecl {
                                    name: f_name,
                                    ty,
                                    default,
                                    span: p.span_from(f_start),
                                });
                                if !p.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            Ok(fs)
                        },
                    )?;
                    let ep = if fs.is_empty() {
                        Some(lparen.to(rparen))
                    } else {
                        None
                    };
                    (fs, ep)
                } else {
                    (Vec::new(), None)
                };
                p.expect_stmt_end()?;
                variants.push(EnumVariant {
                    name: v_name,
                    fields,
                    empty_parens,
                    span: p.span_from(v_start),
                });
                p.skip_newlines();
            }
            Ok(variants)
        })?;
        Ok(EnumDecl { name, variants })
    }

    fn parse_struct(&mut self) -> Parse<StructDecl> {
        self.expect_kw(Kw::Struct)?;
        let name = self.expect_type_ident("expected `PascalCase` struct name")?;
        let (_, fields, _) = self.with_braces("expected `{` to open `struct` body", |p| {
            p.skip_newlines();
            let mut fields = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                fields.push(p.parse_field_decl()?);
                p.skip_newlines();
            }
            Ok(fields)
        })?;
        Ok(StructDecl { name, fields })
    }

    fn parse_field_decl(&mut self) -> Parse<FieldDecl> {
        let start = self.peek().span;
        let name = self.expect_ident("expected `snake_case` field name")?;
        self.expect(&TokenKind::Colon, "expected `:` after field name")?;
        let ty = self.parse_type()?;
        let default = if self.eat(&TokenKind::Eq) {
            self.skip_newlines();
            Some(self.parse_expr()?)
        } else {
            None
        };
        self.expect_stmt_end()?;
        Ok(FieldDecl {
            name,
            ty,
            default,
            span: self.span_from(start),
        })
    }

    fn parse_auth(&mut self) -> Parse<AuthDecl> {
        self.expect_kw(Kw::Auth)?;
        let entity = self.expect_type_ident("expected `PascalCase` user entity name")?;
        self.expect_stmt_end()?;
        Ok(AuthDecl { entity })
    }

    fn parse_scope(&mut self) -> Parse<ScopeDecl> {
        self.expect_kw(Kw::Scope)?;
        let name = self.expect_type_ident("expected `PascalCase` scope name")?;
        let (columns, indexes) = self.parse_table_body()?;
        Ok(ScopeDecl {
            name,
            columns,
            indexes,
            policy: None,
        })
    }

    fn parse_entity(&mut self, tier: StorageTier) -> Parse<EntityDecl> {
        let name = self.expect_type_ident("expected `PascalCase` entity name")?;
        let scope = if self.eat_contextual("in") {
            if self.at(&TokenKind::Colon) {
                return Err(Diagnostic::new(
                    "unexpected `:` after `in` in entity header",
                    self.peek().span,
                )
                .label(format!(
                    "omit comma and colon: `synced entity {} in Scope {{ ... }}`",
                    name.name
                )));
            }
            Some(self.expect_type_ident("expected `PascalCase` scope name after `in`")?)
        } else if self.at(&TokenKind::Comma) {
            return Err(
                Diagnostic::new("unexpected `,` in entity header", self.peek().span).label(
                    format!(
                        "omit comma and colon: `synced entity {} in Scope {{ ... }}`",
                        name.name
                    ),
                ),
            );
        } else {
            None
        };
        let (columns, indexes) = self.parse_table_body()?;
        Ok(EntityDecl {
            tier,
            name,
            scope,
            columns,
            indexes,
            policy: None,
        })
    }

    fn parse_component(&mut self, tier: StorageTier) -> Parse<ComponentDecl> {
        let name = self.expect_type_ident("expected `PascalCase` component name")?;
        let tier_kw = match tier {
            StorageTier::Synced => "synced",
            StorageTier::Server => "server",
        };
        let target = if self.eat_contextual("on") {
            if self.at(&TokenKind::Colon) {
                return Err(Diagnostic::new(
                    "unexpected `:` after `on` in component header",
                    self.peek().span,
                )
                .label(format!(
                    "omit comma and colon: `{tier_kw} component {} on Target {{ ... }}`",
                    name.name
                )));
            }
            self.expect_type_ident("expected `PascalCase` target name after `on`")?
        } else if self.at(&TokenKind::Comma) {
            return Err(
                Diagnostic::new("unexpected `,` in component header", self.peek().span).label(
                    format!(
                        "omit comma and colon: `{tier_kw} component {} on Target {{ ... }}`",
                        name.name
                    ),
                ),
            );
        } else {
            return Err(self.unexpected("expected `on Target` after component name"));
        };
        let (columns, indexes) = self.parse_table_body()?;
        Ok(ComponentDecl {
            tier,
            name,
            target,
            columns,
            indexes,
            policy: None,
        })
    }

    fn parse_tag(&mut self, tier: TagTier) -> Parse<TagDecl> {
        let name = self.expect_type_ident("expected `PascalCase` tag name")?;
        let tier_kw = match tier {
            TagTier::Synced => "synced",
            TagTier::Client => "client",
        };
        let target = if self.eat_contextual("on") {
            if self.at(&TokenKind::Colon) {
                return Err(Diagnostic::new(
                    "unexpected `:` after `on` in tag header",
                    self.peek().span,
                )
                .label(format!(
                    "omit comma and colon: `{tier_kw} tag {} on Target`",
                    name.name
                )));
            }
            self.expect_type_ident("expected `PascalCase` target name after `on`")?
        } else if self.at(&TokenKind::Comma) {
            return Err(
                Diagnostic::new("unexpected `,` in tag header", self.peek().span).label(format!(
                    "omit comma and colon: `{tier_kw} tag {} on Target`",
                    name.name
                )),
            );
        } else {
            return Err(self.unexpected("expected `on Target` after tag name"));
        };
        self.expect_stmt_end()?;
        Ok(TagDecl {
            tier,
            name,
            target,
            policy: None,
        })
    }

    fn parse_client_resource(&mut self) -> Parse<ClientResourceDecl> {
        let name = self.expect_type_ident("expected `PascalCase` client resource name")?;
        let (_, fields, _) =
            self.with_braces("expected `{` to open `client resource` body", |p| {
                p.skip_newlines();
                let mut fields = Vec::new();
                while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                    fields.push(p.parse_field_decl()?);
                    p.skip_newlines();
                }
                Ok(fields)
            })?;
        Ok(ClientResourceDecl { name, fields })
    }

    fn parse_table_body(&mut self) -> Parse<(Vec<ColumnDecl>, Vec<IndexDecl>)> {
        let (_, res, _) = self.with_braces("expected `{` to open table body", |p| {
            p.skip_newlines();
            let mut columns = Vec::new();
            let mut indexes = Vec::new();

            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                if p.at_kw(Kw::Policy) {
                    return Err(Diagnostic::new(
                        "nested `policy` blocks are not supported",
                        p.peek().span,
                    )
                    .label("write a top-level `policy Target { ... }` declaration instead"));
                } else if p.at_contextual("unique") && p.peek_at(1).kind != TokenKind::Colon {
                    let start = p.advance().span;
                    indexes.push(p.parse_index_decl(true, Some(start))?);
                } else if p.at_contextual("index") && p.peek_at(1).kind != TokenKind::Colon {
                    indexes.push(p.parse_index_decl(false, None)?);
                } else {
                    columns.push(p.parse_column_decl()?);
                }
                p.skip_newlines();
            }
            Ok((columns, indexes))
        })?;
        Ok(res)
    }

    fn parse_column_decl(&mut self) -> Parse<ColumnDecl> {
        let start = self.peek().span;
        let modifier = if self.at_contextual("server") && self.peek_at(1).kind != TokenKind::Colon {
            self.advance();
            ColumnModifier::Server
        } else if self.at_contextual("stamped") && self.peek_at(1).kind != TokenKind::Colon {
            self.advance();
            ColumnModifier::Stamped
        } else {
            ColumnModifier::None
        };
        let name = self.expect_ident("expected `snake_case` column name")?;
        self.expect(&TokenKind::Colon, "expected `:` after column name")?;
        let ty = self.parse_type()?;
        let default = if self.eat(&TokenKind::Eq) {
            self.skip_newlines();
            Some(self.parse_expr()?)
        } else {
            None
        };
        self.expect_stmt_end()?;
        Ok(ColumnDecl {
            modifier,
            name,
            ty,
            default,
            span: self.span_from(start),
        })
    }

    fn parse_index_columns(&mut self) -> Parse<(Vec<Ident>, Span)> {
        let (lb, columns, rb) = self.with_group(
            TokenKind::LBracket,
            TokenKind::RBracket,
            "expected `[` before index columns",
            "expected `]` after index columns",
            |p| {
                let mut columns = Vec::new();
                while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                    let col = if p.at_kw(Kw::Scope) {
                        let span = p.advance().span;
                        Ident {
                            name: "scope".into(),
                            span,
                        }
                    } else {
                        p.expect_ident("expected `snake_case` column name in index")?
                    };
                    columns.push(col);
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok(columns)
            },
        )?;
        let list_span = lb.to(rb);
        if columns.is_empty() {
            return Err(
                Diagnostic::new("empty index column list is not allowed", list_span)
                    .label("list at least one column, e.g. `index [col]`"),
            );
        }
        Ok((columns, list_span))
    }

    fn parse_index_decl(&mut self, unique: bool, unique_start: Option<Span>) -> Parse<IndexDecl> {
        let idx_span = self.expect_contextual("index")?;
        let start = unique_start.unwrap_or(idx_span);
        if let TokenKind::Ident(_) = &self.peek().kind {
            let prefix = if unique { "unique index" } else { "index" };
            return Err(
                Diagnostic::new("named indexes are not supported", self.peek().span).label(
                    format!("write `{prefix} [col1, col2]` without an index name"),
                ),
            );
        }
        let (columns, list_span) = self.parse_index_columns()?;
        if !unique && self.at_contextual("unique") {
            return Err(Diagnostic::new(
                "trailing `unique` on `index` is not supported",
                self.peek().span,
            )
            .label("write `unique index [...]` instead"));
        }
        self.expect_stmt_end()?;
        let derived = derive_index_name(&columns);
        Ok(IndexDecl {
            name: Ident {
                name: derived,
                span: list_span,
            },
            columns,
            unique,
            span: self.span_from(start),
        })
    }

    fn parse_policy_decl(&mut self) -> Parse<PolicyDecl> {
        let start = self.expect_kw(Kw::Policy)?;
        if self.at(&TokenKind::Newline) {
            return Err(
                Diagnostic::new("nested `policy` blocks are not supported", start)
                    .label("write a top-level `policy Target { ... }` declaration"),
            );
        }
        let target = self.expect_type_ident("expected `PascalCase` policy target name")?;
        let (_, rules, _) = self.with_braces("expected `{` to open `policy` body", |p| {
            p.skip_newlines();
            let mut rules = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                rules.push(p.parse_policy_rule()?);
                p.skip_newlines();
            }
            Ok(rules)
        })?;
        Ok(PolicyDecl {
            target,
            rules,
            span: self.span_from(start),
        })
    }

    fn parse_policy_rule(&mut self) -> Parse<PolicyRule> {
        let r_start = self.peek().span;
        let effect = if self.eat_contextual("allow") {
            PolicyEffect::Allow
        } else if self.eat_contextual("forbid") {
            PolicyEffect::Forbid
        } else {
            return Err(self.unexpected("expected `allow` or `forbid` in `policy` declaration"));
        };

        if !self.at(&TokenKind::LBracket) {
            let eff_word = if effect == PolicyEffect::Allow {
                "allow"
            } else {
                "forbid"
            };
            return Err(Diagnostic::new(
                "policy actions must be wrapped in `[...]`",
                self.peek().span,
            )
            .label(format!(
                "wrap items in `[...]`: `{eff_word} [Action::Read] for Viewer`"
            )));
        }

        let (lb, (actions, action_spans, action_empty_parens), rb) = self.with_group(
            TokenKind::LBracket,
            TokenKind::RBracket,
            "expected `[`",
            "expected `]` after policy actions",
            |p| {
                let mut actions = Vec::new();
                let mut action_spans = Vec::new();
                let mut action_empty_parens = Vec::new();
                while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                    let (action, span, ep) = p.parse_policy_action()?;
                    actions.push(action);
                    action_spans.push(span);
                    action_empty_parens.push(ep);
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok((actions, action_spans, action_empty_parens))
            },
        )?;
        if actions.is_empty() {
            return Err(
                Diagnostic::new("empty policy action list is not allowed", lb.to(rb))
                    .label("list at least one `Action::*` variant"),
            );
        }

        if self.at(&TokenKind::Comma) {
            return Err(Diagnostic::new(
                "unexpected `,` before `for` in policy rule",
                self.peek().span,
            )
            .label("omit comma and colon: `for Viewer` / `for Public` / `for Any`"));
        }

        if !self.eat_contextual("for") {
            let hint = if effect == PolicyEffect::Forbid {
                "add `for Any` or `for Viewer`"
            } else {
                "add `for Viewer` or `for Public`"
            };
            return Err(Diagnostic::new(
                "missing `for <Principal>` clause in policy rule",
                self.peek().span,
            )
            .label(hint));
        }

        if self.at(&TokenKind::Colon) {
            return Err(Diagnostic::new(
                "unexpected `:` after `for` in policy rule",
                self.peek().span,
            )
            .label("omit colon: `for Viewer` / `for Public` / `for Any`"));
        }

        let audience = match &self.peek().kind {
            TokenKind::TypeIdent(s) if s == "Viewer" => {
                self.advance();
                PolicyAudience::User
            }
            TokenKind::TypeIdent(s) if s == "Public" => {
                self.advance();
                PolicyAudience::Public
            }
            TokenKind::TypeIdent(s) if s == "Any" => {
                let any_span = self.advance().span;
                if effect == PolicyEffect::Allow {
                    return Err(Diagnostic::new(
                        "`for Any` is only valid on `forbid` rules",
                        any_span,
                    )
                    .label("use `for Viewer` or `for Public` on `allow`"));
                }
                PolicyAudience::Any
            }
            TokenKind::Ident(s) if s == "user" => {
                return Err(Diagnostic::new(
                    "unexpected `user` in `policy` principal",
                    self.peek().span,
                )
                .label("use `for Viewer` instead of `for user`"));
            }
            TokenKind::Ident(s) if s == "public" => {
                return Err(Diagnostic::new(
                    "unexpected `public` in `policy` principal",
                    self.peek().span,
                )
                .label("use `for Public` instead of `for public`"));
            }
            TokenKind::Ident(s) if s == "any" => {
                return Err(Diagnostic::new(
                    "unexpected `any` in `policy` principal",
                    self.peek().span,
                )
                .label("use `for Any` instead of `for any`"));
            }
            _ => {
                return Err(self.unexpected("expected `Viewer`, `Public`, or `Any` after `for`"));
            }
        };

        if self.at_kw(Kw::When) {
            return Err(Diagnostic::new(
                "`when` clauses in `policy` are not supported",
                self.peek().span,
            )
            .label("use `{ user, row => ... }` or `{ row => ... }`"));
        }

        if self.at_contextual("do") {
            return Err(
                Diagnostic::new("`do ... end` blocks are not supported", self.peek().span)
                    .label("use `{ user, row => ... }` instead of `do |user, row| ... end`"),
            );
        }

        let (has_block, params, condition) = if self.at(&TokenKind::LBrace) {
            let has_params = self.looks_like_closure_block();
            let (_, (params, expr), _) =
                self.with_braces("expected `{` for policy condition", |p| {
                    p.skip_newlines();
                    let params = if has_params {
                        p.parse_closure_params("expected `snake_case` policy parameter name")?
                    } else {
                        Vec::new()
                    };
                    let expr = p.parse_expr()?;
                    p.skip_newlines();
                    Ok((params, expr))
                })?;
            (true, params, Some(expr))
        } else {
            (false, Vec::new(), None)
        };

        self.expect_stmt_end()?;
        Ok(PolicyRule {
            effect,
            actions,
            action_spans,
            action_empty_parens,
            audience,
            has_block,
            params,
            condition,
            span: self.span_from(r_start),
        })
    }

    fn parse_policy_action(&mut self) -> Parse<(PolicyAction, Span, Option<Span>)> {
        if let TokenKind::Ident(s) = &self.peek().kind
            && let Some(variant) = match s.as_str() {
                "read" => Some("Read"),
                "insert" => Some("Insert"),
                "update" => Some("Update"),
                "delete" => Some("Delete"),
                "call" => Some("Call"),
                _ => None,
            }
        {
            return Err(Diagnostic::new(
                format!("bare policy action `{s}` is not supported"),
                self.peek().span,
            )
            .label(format!("use `Action::{variant}` instead")));
        }

        let ev = self.parse_enum_variant_ref(
            "expected `Action::Read`, `Action::Insert`, `Action::Update`, `Action::Delete`, or `Action::Call`",
        )?;
        if ev.enum_name.name != "Action" {
            return Err(Diagnostic::new(
                format!("expected `Action::*`, found `{}::{}`", ev.enum_name.name, ev.variant.name),
                ev.span,
            )
            .label("valid policy actions are `Action::Read`, `Action::Insert`, `Action::Update`, `Action::Delete`, and `Action::Call`"));
        }
        let action = match ev.variant.name.as_str() {
            "Read" => PolicyAction::Read,
            "Insert" => PolicyAction::Insert,
            "Update" => PolicyAction::Update,
            "Delete" => PolicyAction::Delete,
            "Call" => PolicyAction::Call,
            "Execute" => {
                return Err(
                    Diagnostic::new("`Action::Execute` is not supported", ev.span)
                        .label("use `Action::Call` on a `server action` policy instead"),
                );
            }
            other => {
                return Err(Diagnostic::new(
                    format!("unknown policy action `Action::{other}`"),
                    ev.span,
                )
                .label("valid policy actions are `Action::Read`, `Action::Insert`, `Action::Update`, `Action::Delete`, and `Action::Call`"));
            }
        };
        Ok((action, ev.span, ev.empty_parens))
    }

    fn parse_enum_variant_ref(&mut self, expected: &str) -> Parse<EnumVariantRef> {
        let start = self.peek().span;
        let enum_name = self.expect_type_ident(expected)?;
        if self.at(&TokenKind::Dot) {
            let dot_span = self.peek().span;
            return Err(Diagnostic::new(
                "expected `::` for enum variant",
                enum_name.span.to(dot_span),
            )
            .label(format!(
                "write `{}::Variant` instead of `{}.Variant`",
                enum_name.name, enum_name.name
            )));
        }
        self.expect(&TokenKind::ColonColon, "expected `::` before variant name")?;
        let variant = self.expect_type_ident("expected `PascalCase` variant name after `::`")?;
        let empty_parens =
            if self.at(&TokenKind::LParen) && self.peek_at(1).kind == TokenKind::RParen {
                let lparen = self.advance().span;
                let rparen = self.advance().span;
                Some(lparen.to(rparen))
            } else {
                None
            };
        Ok(EnumVariantRef {
            enum_name,
            variant,
            empty_parens,
            span: self.span_from(start),
        })
    }

    fn parse_overlay_conds(&mut self) -> Parse<Vec<EnumVariantRef>> {
        let mut conds = Vec::new();
        loop {
            if let TokenKind::Ident(s) = &self.peek().kind
                && let Some(hint) = match s.as_str() {
                    "hover" => Some("State::Hover"),
                    "focus" => Some("State::Focus"),
                    "active" => Some("State::Active"),
                    "disabled" => Some("State::Disabled"),
                    "print" => Some("Media::Print"),
                    "dark" => Some("Media::Dark"),
                    _ => None,
                }
            {
                return Err(Diagnostic::new(
                    format!("bare overlay condition `{s}` is not supported"),
                    self.peek().span,
                )
                .label(format!("use `{hint}` instead")));
            }
            conds.push(self.parse_enum_variant_ref(
                "expected `State::*` or `Media::*` condition after `when`",
            )?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(conds)
    }

    fn parse_params(&mut self) -> Parse<(Vec<Param>, Option<Span>)> {
        let (lparen, params, rparen) = self.with_group(
            TokenKind::LParen,
            TokenKind::RParen,
            "expected `(`",
            "expected `)` after parameters",
            |p| {
                let mut params = Vec::new();
                while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                    let p_start = p.peek().span;
                    let name = p.expect_ident("expected `snake_case` parameter name")?;
                    p.expect(&TokenKind::Colon, "expected `:` after parameter name")?;
                    let ty = p.parse_type()?;
                    if p.at(&TokenKind::Eq) {
                        return Err(Diagnostic::new(
                            "default parameter values are not supported",
                            p.peek().span,
                        )
                        .label("remove the default value from this parameter"));
                    }
                    params.push(Param {
                        name,
                        ty,
                        span: p.span_from(p_start),
                    });
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok(params)
            },
        )?;
        let empty_parens = if params.is_empty() {
            Some(lparen.to(rparen))
        } else {
            None
        };
        Ok((params, empty_parens))
    }

    fn parse_required_params(
        &mut self,
        what: &str,
        name: &Ident,
    ) -> Parse<(Vec<Param>, Option<Span>)> {
        if !self.at(&TokenKind::LParen) {
            return Err(Diagnostic::new(
                format!("`{what} {}` requires a parameter list `(...)`", name.name),
                name.span,
            )
            .label(format!(
                "write `{what} {}()` when there are no parameters",
                name.name
            )));
        }
        self.parse_params()
    }

    /// Route parameters: `name: Type` with an optional `= <expr>` default.
    fn parse_route_params(&mut self) -> Parse<(Vec<RouteParam>, Option<Span>)> {
        if !self.at(&TokenKind::LParen) {
            return Ok((Vec::new(), None));
        }
        let (lparen, params, rparen) = self.with_group(
            TokenKind::LParen,
            TokenKind::RParen,
            "expected `(`",
            "expected `)` after parameters",
            |p| {
                let mut params = Vec::new();
                while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                    let p_start = p.peek().span;
                    let name = p.expect_ident("expected `snake_case` parameter name")?;
                    p.expect(&TokenKind::Colon, "expected `:` after parameter name")?;
                    let ty = p.parse_type()?;
                    let default = if p.eat(&TokenKind::Eq) {
                        Some(p.parse_expr()?)
                    } else {
                        None
                    };
                    params.push(RouteParam {
                        name,
                        ty,
                        default,
                        span: p.span_from(p_start),
                    });
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok(params)
            },
        )?;
        let empty_parens = if params.is_empty() {
            Some(lparen.to(rparen))
        } else {
            None
        };
        Ok((params, empty_parens))
    }

    fn parse_optional_params(&mut self) -> Parse<(Vec<Param>, Option<Span>)> {
        if self.at(&TokenKind::LParen) {
            self.parse_params()
        } else {
            Ok((Vec::new(), None))
        }
    }

    fn parse_predicate(&mut self) -> Parse<PredicateDecl> {
        self.expect_kw(Kw::Predicate)?;
        let name = self.expect_ident("expected `snake_case` predicate name")?;
        let (params, empty_parens) = self.parse_required_params("predicate", &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `predicate` body")?;
        Ok(PredicateDecl {
            name,
            params,
            empty_parens,
            ret,
            body,
        })
    }

    fn parse_derive(&mut self) -> Parse<DeriveDecl> {
        self.expect_kw(Kw::Derive)?;
        let name = self.expect_type_ident("expected `PascalCase` derive name")?;
        let (params, empty_parens) = self.parse_required_params("derive", &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `derive` body")?;
        Ok(DeriveDecl {
            name,
            params,
            empty_parens,
            ret,
            body,
        })
    }

    fn parse_query(&mut self) -> Parse<QueryDecl> {
        self.expect_contextual("query")?;
        if let TokenKind::Ident(s) = &self.peek().kind {
            return Err(Diagnostic::new(
                format!("query name `{s}` must be `PascalCase`"),
                self.peek().span,
            )
            .label("use `PascalCase` for `query` declarations"));
        }
        let name = self.expect_type_ident("expected `PascalCase` query name")?;
        let (params, empty_parens) = self.parse_required_params("query", &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `query` body")?;
        Ok(QueryDecl {
            name,
            params,
            empty_parens,
            ret,
            policy: None,
            body,
        })
    }

    fn parse_fn(&mut self, tier: DefTier) -> Parse<DefDecl> {
        self.expect_kw(Kw::Function)?;
        let name = self.expect_ident("expected `snake_case` function name")?;
        let what = match tier {
            DefTier::Shared => "function",
            DefTier::Client => "client function",
            DefTier::Server => "server function",
        };
        let (params, empty_parens) = self.parse_required_params(what, &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `function` body")?;
        Ok(DefDecl {
            tier,
            name,
            params,
            empty_parens,
            ret,
            body,
        })
    }

    fn parse_mutation(&mut self) -> Parse<MutationDecl> {
        self.expect_kw(Kw::Mutation)?;
        if let TokenKind::Ident(s) = &self.peek().kind {
            return Err(Diagnostic::new(
                format!("mutation name `{s}` must be `PascalCase`"),
                self.peek().span,
            )
            .label("use `PascalCase` for `mutation` declarations"));
        }
        let name = self.expect_type_ident("expected `PascalCase` mutation name")?;
        let (params, empty_parens) = self.parse_required_params("mutation", &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `mutation` body")?;
        Ok(MutationDecl {
            name,
            params,
            empty_parens,
            ret,
            body,
        })
    }

    fn parse_server_action(&mut self) -> Parse<ServerActionDecl> {
        if let TokenKind::Ident(s) = &self.peek().kind {
            return Err(Diagnostic::new(
                format!("server action name `{s}` must be `PascalCase`"),
                self.peek().span,
            )
            .label("use `PascalCase` for `server action` declarations"));
        }
        let name = self.expect_type_ident("expected `PascalCase` server action name")?;
        let (params, empty_parens) = self.parse_required_params("server action", &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        // Allow newline before `reveals [...]` or before `{` on multi-line server action headers.
        if matches!(
            &self.peek_non_nl().kind,
            TokenKind::Ident(s) if s == "reveals"
        ) || (self.peek_non_nl().kind == TokenKind::Comma)
            || self.peek_non_nl().kind == TokenKind::LBrace
        {
            self.skip_newlines();
        }
        let reveals = if self.at_contextual("reveals") || self.at_old_reveals_clause() {
            Some(self.parse_reveals_clause()?)
        } else {
            None
        };
        if self.peek_non_nl().kind == TokenKind::LBrace {
            self.skip_newlines();
        }
        let body = self.parse_brace_block("expected `{` to open `server action` body")?;
        Ok(ServerActionDecl {
            name,
            params,
            empty_parens,
            ret,
            reveals,
            body,
        })
    }

    fn at_old_reveals_clause(&self) -> bool {
        self.at(&TokenKind::Comma)
            && matches!(&self.peek_at(1).kind, TokenKind::Ident(s) if s == "reveals")
    }

    /// `reveals [Table, Table.column, ...]` (no comma or colon).
    fn parse_reveals_clause(&mut self) -> Parse<RevealsClause> {
        if self.at(&TokenKind::Comma) {
            return Err(
                Diagnostic::new("unexpected `,` before `reveals`", self.peek().span)
                    .label("omit comma and colon: `reveals [Table.column]`"),
            );
        }
        let start = self.expect_contextual("reveals")?;
        if self.at(&TokenKind::Colon) {
            return Err(
                Diagnostic::new("unexpected `:` after `reveals`", self.peek().span)
                    .label("omit colon: `reveals [Table.column]`"),
            );
        }
        if !self.at(&TokenKind::LBracket) {
            return Err(self.unexpected("write the entries as a list: `reveals [Table.column]`"));
        }
        let (_, entries, close) = self.with_group(
            TokenKind::LBracket,
            TokenKind::RBracket,
            "expected `[`",
            "expected `]` after `reveals` entries",
            |p| {
                let mut entries = Vec::new();
                while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                    let table =
                        p.expect_type_ident("expected `Table` or `Table.column` in `reveals`")?;
                    let column = if p.eat(&TokenKind::Dot) {
                        Some(p.expect_ident("expected a `snake_case` column name after `.`")?)
                    } else {
                        None
                    };
                    let span = match &column {
                        Some(c) => table.span.to(c.span),
                        None => table.span,
                    };
                    entries.push(RevealEntry {
                        table,
                        column,
                        span,
                    });
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok(entries)
            },
        )?;
        let span = start.to(close);
        if entries.is_empty() {
            return Err(Diagnostic::new("`reveals` lists no entries", span)
                .label("name a `server` column or table, or remove the clause"));
        }
        Ok(RevealsClause { entries, span })
    }

    fn reject_reveals_clause(&mut self) -> Parse<()> {
        if self.at_contextual("reveals") || self.at_old_reveals_clause() {
            let start = self.peek().span;
            let span = match self.parse_reveals_clause() {
                Ok(clause) => clause.span,
                Err(_) => {
                    let mut end = self.peek().span;
                    while !self.at(&TokenKind::Newline)
                        && !self.at(&TokenKind::Eof)
                        && !self.at(&TokenKind::LBrace)
                        && !self.at(&TokenKind::RBracket)
                    {
                        end = self.peek().span;
                        self.advance();
                    }
                    if self.eat(&TokenKind::RBracket) {
                        end = self.tokens[self.pos.saturating_sub(1)].span;
                    }
                    start.to(end)
                }
            };
            self.errors.push(
                Diagnostic::new("`reveals` is only valid on a `server action`", span)
                    .label("only a `server action` declares what it reveals; remove the clause"),
            );
        }
        Ok(())
    }

    fn parse_seed(&mut self, is_bootstrap: bool) -> Parse<SeedDecl> {
        if let TokenKind::Ident(s) = &self.peek().kind {
            return Err(Diagnostic::new(
                format!("seed name `{s}` must be `PascalCase`"),
                self.peek().span,
            )
            .label("use `PascalCase` for `seed` declarations"));
        }
        let name = self.expect_type_ident("expected `PascalCase` seed name")?;
        let what = if is_bootstrap {
            "bootstrap seed"
        } else {
            "seed"
        };
        let (params, empty_parens) = self.parse_required_params(what, &name)?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.skip_newlines();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_brace_block("expected `{` to open `seed` body")?;
        Ok(SeedDecl {
            is_bootstrap,
            name,
            params,
            empty_parens,
            ret,
            body,
        })
    }

    fn parse_theme(&mut self) -> Parse<ThemeDecl> {
        self.expect_kw(Kw::Theme)?;
        let name = self.expect_type_ident("expected `PascalCase` theme name")?;
        if self.at(&TokenKind::Comma) {
            return Err(Diagnostic::new(
                "flat `theme Name, when: ...` overlays are not supported",
                self.peek().span,
            )
            .label("nest `when Media::Dark { color { ... } }` inside the `theme` block"));
        }
        let (_, (sections, overlays), _) =
            self.with_braces("expected `{` to open `theme` body", |p| {
                p.skip_newlines();
                let mut sections = Vec::new();
                let mut overlays = Vec::new();
                while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                    if p.eat_kw(Kw::When) {
                        let o_start = p.prev_span();
                        let conds = p.parse_overlay_conds()?;
                        let (_, o_sections, _) =
                            p.with_braces("expected `{` to open `theme` overlay", |p| {
                                p.skip_newlines();
                                let mut o_sections = Vec::new();
                                while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                                    o_sections.push(p.parse_theme_section()?);
                                    p.skip_newlines();
                                }
                                Ok(o_sections)
                            })?;
                        overlays.push(ThemeOverlay {
                            when: conds,
                            sections: o_sections,
                            span: p.span_from(o_start),
                        });
                    } else {
                        sections.push(p.parse_theme_section()?);
                    }
                    p.skip_newlines();
                }
                Ok((sections, overlays))
            })?;
        Ok(ThemeDecl {
            name,
            when: Vec::new(),
            sections,
            overlays,
        })
    }

    fn parse_theme_section(&mut self) -> Parse<ThemeSection> {
        let s_start = self.peek().span;
        let kind = if self.eat_contextual("color") {
            ThemeSectionKind::Color
        } else if self.at_contextual("dark") {
            return Err(Diagnostic::new(
                "nested `dark` section in `theme` is not supported",
                self.peek().span,
            )
            .label("use `when Media::Dark { color { ... } }` inside `theme`"));
        } else if self.eat_contextual("space") {
            ThemeSectionKind::Space
        } else if self.eat_contextual("radius") {
            ThemeSectionKind::Radius
        } else if self.eat_contextual("font") {
            ThemeSectionKind::Font
        } else {
            return Err(self.unexpected(
                "expected `color`, `space`, `radius`, `font`, or `when Media::Dark` in `theme`",
            ));
        };
        let (_, entries, _) = self.with_braces("expected `{` to open theme section", |p| {
            p.skip_newlines();
            let mut entries = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                let e_start = p.peek().span;
                let e_name = p.expect_ident("expected `snake_case` token name")?;
                let colon_span = p.expect(&TokenKind::Colon, "expected `:` after token name")?;
                let value = match kind {
                    ThemeSectionKind::Color | ThemeSectionKind::Dark => {
                        if matches!(
                            p.peek().kind,
                            TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
                        ) {
                            return Err(Diagnostic::new(
                                "missing color value after `:`",
                                colon_span,
                            )
                            .label("`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color.rgb(r, g, b)`"));
                        }
                        ThemeValue::ColorExpr(p.parse_expr()?)
                    }
                    ThemeSectionKind::Space | ThemeSectionKind::Radius => {
                        let (dim, span) = p.parse_dim_lit_allow_percent()?;
                        ThemeValue::Dim(dim, span)
                    }
                    ThemeSectionKind::Font => {
                        if !p.at(&TokenKind::LBracket) {
                            return Err(Diagnostic::new(
                                "font stacks must be wrapped in `[...]`",
                                p.peek().span,
                            )
                            .label(
                                "wrap font stack in `[...]`, e.g. `[\"Inter\", Font::SystemSans]`",
                            ));
                        }
                        let (_, stack, _) = p.with_group(
                            TokenKind::LBracket,
                            TokenKind::RBracket,
                            "expected `[`",
                            "expected `]` after font stack",
                            |p| {
                                let mut stack = Vec::new();
                                while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                                    let tok = p.peek();
                                    match &tok.kind {
                                        TokenKind::Str(pieces) => {
                                            let span = tok.span;
                                            let family = extract_static_string(pieces, span)?;
                                            p.advance();
                                            stack.push(FontItem::Family(family, span));
                                        }
                                        TokenKind::TypeIdent(_) => {
                                            let ev = p.parse_enum_variant_ref(
                                                "expected `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, or `Font::Monospace`",
                                            )?;
                                            stack.push(FontItem::EnumVariant(ev));
                                        }
                                        TokenKind::Ident(g) => {
                                            let span = tok.span;
                                            let g = g.clone();
                                            p.advance();
                                            stack.push(FontItem::Generic(Ident { name: g, span }));
                                        }
                                        _ => {
                                            return Err(p.unexpected(
                                                "expected quoted font family or `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, `Font::Monospace`",
                                            ));
                                        }
                                    }
                                    if !p.eat(&TokenKind::Comma) {
                                        break;
                                    }
                                }
                                Ok(stack)
                            },
                        )?;
                        ThemeValue::FontStack(stack)
                    }
                };
                p.expect_stmt_end()?;
                entries.push(ThemeEntry {
                    name: e_name,
                    value,
                    span: p.span_from(e_start),
                });
                p.skip_newlines();
            }
            Ok(entries)
        })?;
        Ok(ThemeSection {
            kind,
            entries,
            span: self.span_from(s_start),
        })
    }

    fn parse_dim_lit_allow_percent(&mut self) -> Parse<(DimLit, Span)> {
        let tok = self.peek();
        let start = tok.span;
        match &tok.kind {
            TokenKind::Dim { value, raw, unit } => {
                let dim = DimLit {
                    value: *value,
                    raw: raw.clone(),
                    unit: *unit,
                };
                self.advance();
                Ok((dim, start))
            }
            TokenKind::Int(v)
                if self.peek_raw_at(1).kind == TokenKind::Percent
                    && start.end == self.peek_raw_at(1).span.start =>
            {
                let v = *v;
                self.advance();
                let pct = self.advance().span;
                let span = start.to(pct);
                let raw: String = self.text[span.start as usize..span.end as usize]
                    .chars()
                    .filter(|&c| c != '_')
                    .collect();
                Ok((
                    DimLit {
                        value: v as f64,
                        raw,
                        unit: DimUnit::Percent,
                    },
                    span,
                ))
            }
            TokenKind::Float(v)
                if self.peek_raw_at(1).kind == TokenKind::Percent
                    && start.end == self.peek_raw_at(1).span.start =>
            {
                let v = *v;
                self.advance();
                let pct = self.advance().span;
                let span = start.to(pct);
                let raw: String = self.text[span.start as usize..span.end as usize]
                    .chars()
                    .filter(|&c| c != '_')
                    .collect();
                Ok((
                    DimLit {
                        value: v,
                        raw,
                        unit: DimUnit::Percent,
                    },
                    span,
                ))
            }
            _ => Err(self.unexpected("expected dimension literal such as `8px` or `1rem`")),
        }
    }

    fn parse_page(&mut self) -> Parse<PageDecl> {
        self.expect_contextual("page")?;
        let name = self.expect_type_ident("expected `PascalCase` page name")?;
        let (_, props, _) = self.with_braces("expected `{` to open `page` body", |p| {
            p.skip_newlines();
            let mut props = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                props.push(p.parse_style_prop()?);
                p.skip_newlines();
            }
            Ok(props)
        })?;
        Ok(PageDecl { name, props })
    }

    fn parse_style(&mut self) -> Parse<StyleDecl> {
        self.expect_kw(Kw::Style)?;
        let name = self.expect_type_ident("expected `PascalCase` style name")?;
        let (params, empty_parens) = self.parse_optional_params()?;
        if self.at(&TokenKind::Comma) {
            return Err(Diagnostic::new(
                "flat `style Name, when: ...` overlays are not supported",
                self.peek().span,
            )
            .label("nest `when ... { ... }` inside the `style` block"));
        }
        let (_, entries, _) = self.with_braces("expected `{` to open `style` body", |p| {
            p.skip_newlines();
            p.parse_style_entries(true)
        })?;
        Ok(StyleDecl {
            name,
            params,
            empty_parens,
            when: Vec::new(),
            entries,
        })
    }

    fn parse_style_entries(&mut self, allow_when: bool) -> Parse<Vec<StyleEntry>> {
        let mut entries = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            if self.at_kw(Kw::When) {
                if !allow_when {
                    return Err(Diagnostic::new(
                        "`when` overlays are only allowed at the top level of a `style` block",
                        self.peek().span,
                    )
                    .label(
                        "move `when ... { ... }` out of nested `if`, `match`, or `when` blocks",
                    ));
                }
                let start = self.advance().span;
                let conds = self.parse_overlay_conds()?;
                let (_, overlay_entries, _) =
                    self.with_braces("expected `{` to open `when` overlay", |p| {
                        p.skip_newlines();
                        p.parse_style_entries(false)
                    })?;
                entries.push(StyleEntry::Overlay {
                    conds,
                    entries: overlay_entries,
                    span: self.span_from(start),
                });
            } else if self.at_kw(Kw::If) {
                entries.push(self.parse_style_if()?);
            } else if self.at_kw(Kw::Match) {
                entries.push(self.parse_style_match()?);
            } else if self.at_contextual("case") && self.peek_at(1).kind != TokenKind::Colon {
                return Err(Diagnostic::new("`case` is not supported", self.peek().span)
                    .label("use `match expr { Pat { ... } }` instead of `case`"));
            } else if let Some((kw_name, suggested)) = self.peek_nested_style_state() {
                return Err(Diagnostic::new(
                    format!("bare `{kw_name}` block in `style` is not supported"),
                    self.peek().span,
                )
                .label(format!("use `when {suggested} {{ ... }}` instead")));
            } else {
                entries.push(StyleEntry::Prop(self.parse_style_prop()?));
            }
            self.skip_newlines();
        }
        Ok(entries)
    }

    fn peek_nested_style_state(&self) -> Option<(&'static str, &'static str)> {
        if self.peek_at(1).kind == TokenKind::Colon {
            return None;
        }
        match &self.peek().kind {
            TokenKind::Ident(s) => match s.as_str() {
                "hover" => Some(("hover", "State::Hover")),
                "focus" => Some(("focus", "State::Focus")),
                "active" => Some(("active", "State::Active")),
                "disabled" => Some(("disabled", "State::Disabled")),
                "print" => Some(("print", "Media::Print")),
                _ => None,
            },
            _ => None,
        }
    }

    fn parse_style_if(&mut self) -> Parse<StyleEntry> {
        let start = self.expect_kw(Kw::If)?;
        let cond = self.with_header_expr(|p| p.parse_expr())?;
        let (_, then_entries, _) = self.with_braces("expected `{` after `if` condition", |p| {
            p.skip_newlines();
            p.parse_style_entries(false)
        })?;
        let else_entries = if self.at_contextual("elsif") {
            return Err(
                Diagnostic::new("`elsif` is not supported", self.peek().span)
                    .label("use `else if` instead of `elsif`"),
            );
        } else if self.eat_kw(Kw::Else) {
            if self.at_kw(Kw::If) {
                Some(vec![self.parse_style_if()?])
            } else {
                let (_, entries, _) = self.with_braces("expected `{` after `else`", |p| {
                    p.skip_newlines();
                    p.parse_style_entries(false)
                })?;
                Some(entries)
            }
        } else {
            None
        };
        Ok(StyleEntry::If {
            cond,
            then_entries,
            else_entries,
            span: self.span_from(start),
        })
    }

    fn parse_style_match(&mut self) -> Parse<StyleEntry> {
        let start = self.expect_kw(Kw::Match)?;
        let subject = self.with_header_expr(|p| p.parse_expr())?;
        let (_, arms, _) = self.with_braces("expected `{` after `match` subject", |p| {
            p.skip_newlines();
            let mut arms = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                if p.at_kw(Kw::When) {
                    return Err(Diagnostic::new(
                        "`when` is not used in `match` arms",
                        p.peek().span,
                    )
                    .label("write `Pat { ... }` directly without `when`"));
                }
                if p.at_kw(Kw::Else) {
                    return Err(
                        Diagnostic::new("`else` is not used in `match`", p.peek().span)
                            .label("use `_ { ... }` as the catch-all arm"),
                    );
                }
                let a_start = p.peek().span;
                let patterns = p.parse_pattern_list()?;
                if p.at_contextual("then") {
                    return Err(Diagnostic::new("`then` is not supported", p.peek().span)
                        .label("use `{ ... }` instead of `then`"));
                }
                let (_, arm_entries, _) =
                    p.with_braces("expected `{` after `match` pattern", |p| {
                        p.skip_newlines();
                        p.parse_style_entries(false)
                    })?;
                arms.push(StyleCaseArm {
                    patterns,
                    entries: arm_entries,
                    span: p.span_from(a_start),
                });
                p.skip_newlines();
            }
            Ok(arms)
        })?;
        Ok(StyleEntry::Case {
            subject,
            arms,
            else_entries: None,
            span: self.span_from(start),
        })
    }

    fn parse_style_prop(&mut self) -> Parse<StyleProp> {
        let start = self.peek().span;
        let name = self.expect_ident("expected `snake_case` style property name")?;
        let colon_span =
            self.expect(&TokenKind::Colon, "expected `:` after style property name")?;
        if is_color_style_prop(&name.name)
            && matches!(
                self.peek().kind,
                TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
            )
        {
            return Err(
                Diagnostic::new("missing color value after `:`", colon_span).label(
                    "`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color.rgb(r, g, b)`",
                ),
            );
        }
        let value = self.with_percent_dim(true, |p| p.parse_expr())?;
        self.expect_stmt_end()?;
        Ok(StyleProp {
            name,
            value,
            span: self.span_from(start),
        })
    }

    fn parse_route(&mut self) -> Parse<RouteDecl> {
        self.expect_kw(Kw::Route)?;
        let path_tok = self.peek();
        let (path, path_span) = match &path_tok.kind {
            TokenKind::Str(pieces) => {
                let span = path_tok.span;
                let s = extract_static_string(pieces, span)?;
                self.advance();
                (s, span)
            }
            _ => return Err(self.unexpected("expected static route path string literal")),
        };
        if self.at(&TokenKind::Arrow) {
            return Err(
                Diagnostic::new("unexpected `->` in `route` header", self.peek().span)
                    .label("use `to` instead of `->`: `route \"/path\" to ViewName { ... }`"),
            );
        }
        self.expect_contextual("to")?;
        let view = self.expect_type_ident("expected `PascalCase` view name after `to`")?;
        let (params, empty_parens) = self.parse_route_params()?;

        let (_, (auth_gates, loading, not_found), _) =
            self.with_braces("expected `{` to open `route` body", |p| {
                p.skip_newlines();
                let mut loading = None;
                let mut not_found = None;
                let mut auth_gates = Vec::new();
                while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                    if p.eat_kw(Kw::When) {
                        let w_start = p.prev_span();
                        let ev = p.parse_enum_variant_ref(
                            "expected `Route::Authenticated`, `Route::Unauthenticated`, `Route::Loading`, or `Route::NotFound` after `when`",
                        )?;
                        if ev.enum_name.name != "Route" {
                            return Err(Diagnostic::new(
                                format!(
                                    "expected `Route::*` in `route` overlay, found `{}::{}`",
                                    ev.enum_name.name, ev.variant.name
                                ),
                                ev.span,
                            )
                            .label("valid route overlays are `Route::Authenticated`, `Route::Unauthenticated`, `Route::Loading`, and `Route::NotFound`"));
                        }
                        if let Some(ep) = ev.empty_parens {
                            return Err(Diagnostic::new(
                                format!("unexpected `()` on `Route::{}`", ev.variant.name),
                                ep,
                            )
                            .label(format!("omit `()` on `Route::{}`", ev.variant.name)));
                        }
                        match ev.variant.name.as_str() {
                            "Loading" => {
                                if loading.is_some() {
                                    return Err(Diagnostic::new(
                                        "duplicate `when Route::Loading` block",
                                        ev.span,
                                    ));
                                }
                                let block = p.with_view(true, |p| {
                                    p.parse_brace_block(
                                        "expected `{` after `when Route::Loading`",
                                    )
                                })?;
                                loading = Some(block);
                            }
                            "NotFound" => {
                                if not_found.is_some() {
                                    return Err(Diagnostic::new(
                                        "duplicate `when Route::NotFound` block",
                                        ev.span,
                                    ));
                                }
                                let block = p.with_view(true, |p| {
                                    p.parse_brace_block(
                                        "expected `{` after `when Route::NotFound`",
                                    )
                                })?;
                                not_found = Some(block);
                            }
                            "Authenticated" | "Unauthenticated" => {
                                let kind = if ev.variant.name == "Authenticated" {
                                    RouteAuthGateKind::Authenticated
                                } else {
                                    RouteAuthGateKind::Unauthenticated
                                };
                                let variant_name = ev.variant.name.clone();
                                let cond = if p.eat_kw(Kw::If) {
                                    Some(p.with_header_expr(|p| p.parse_expr())?)
                                } else {
                                    None
                                };
                                let (_, target, _) = p.with_braces(
                                    "expected `{ goto Routes::Target }` in route auth overlay",
                                    |p| {
                                        p.skip_newlines();
                                        if !p.eat_contextual("goto") {
                                            return Err(Diagnostic::new(
                                                format!(
                                                    "expected `goto Routes::Target` inside `when Route::{variant_name}`"
                                                ),
                                                p.peek().span,
                                            )
                                            .label(format!(
                                                "write `when Route::{variant_name} {{ goto Routes::Target }}`"
                                            )));
                                        }
                                        let target = p.parse_expr()?;
                                        p.skip_newlines();
                                        if !p.at(&TokenKind::RBrace) {
                                            return Err(Diagnostic::new(
                                                "route auth overlay may contain only a single `goto` statement",
                                                p.peek().span,
                                            )
                                            .label(format!(
                                                "write `when Route::{variant_name} {{ goto Routes::Target }}`"
                                            )));
                                        }
                                        Ok(target)
                                    },
                                )?;
                                auth_gates.push(RouteAuthGate {
                                    kind,
                                    cond,
                                    target,
                                    span: p.span_from(w_start),
                                });
                            }
                            other => {
                                return Err(Diagnostic::new(
                                    format!("unknown route overlay `Route::{other}`"),
                                    ev.span,
                                )
                                .label("valid route overlays are `Route::Authenticated`, `Route::Unauthenticated`, `Route::Loading`, and `Route::NotFound`"));
                            }
                        }
                    } else if p.at_contextual("loading") {
                        return Err(Diagnostic::new(
                            "bare `loading` block in `route` is not supported",
                            p.peek().span,
                        )
                        .label("use `when Route::Loading { ... }`"));
                    } else if p.at_contextual("not_found") {
                        return Err(Diagnostic::new(
                            "bare `not_found` block in `route` is not supported",
                            p.peek().span,
                        )
                        .label("use `when Route::NotFound { ... }`"));
                    } else if p.at_contextual("authenticated") {
                        return Err(Diagnostic::new(
                            "`authenticated:` is not supported in `route`",
                            p.peek().span,
                        )
                        .label("use `when Route::Authenticated { goto Routes::... }`"));
                    } else if p.at_contextual("unauthenticated") {
                        return Err(Diagnostic::new(
                            "`unauthenticated:` is not supported in `route`",
                            p.peek().span,
                        )
                        .label("use `when Route::Unauthenticated { goto Routes::... }`"));
                    } else {
                        return Err(p.unexpected(
                            "expected `when Route::* { ... }` overlay in `route`",
                        ));
                    }
                    p.skip_newlines();
                }
                Ok((auth_gates, loading, not_found))
            })?;
        Ok(RouteDecl {
            path,
            path_span,
            view,
            params,
            empty_parens,
            auth_gates,
            loading,
            not_found,
        })
    }

    fn parse_view(&mut self) -> Parse<ViewDecl> {
        self.expect_kw(Kw::View)?;
        let name = self.expect_type_ident("expected `PascalCase` view name")?;
        let (params, empty_parens) = self.parse_optional_params()?;
        self.reject_reveals_clause()?;
        let body = self.with_view(true, |p| {
            p.parse_brace_block("expected `{` to open `view` body")
        })?;
        Ok(ViewDecl {
            name,
            params,
            empty_parens,
            body,
        })
    }

    fn parse_type(&mut self) -> Parse<TypeExpr> {
        self.with_depth(|p| p.parse_type_inner())
    }

    fn parse_type_inner(&mut self) -> Parse<TypeExpr> {
        let start = self.peek().span;
        let kind = match &self.peek().kind {
            TokenKind::TypeIdent(name) => {
                let name = name.clone();
                self.advance();
                if self.eat(&TokenKind::Lt) {
                    let mut args = Vec::new();
                    self.skip_newlines();
                    while !self.at(&TokenKind::Gt) && !self.at(&TokenKind::Eof) {
                        args.push(self.parse_type()?);
                        self.skip_newlines();
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                        self.skip_newlines();
                    }
                    self.expect(
                        &TokenKind::Gt,
                        "expected `>` to close generic type arguments",
                    )?;
                    TypeKind::Generic { name, args }
                } else {
                    TypeKind::Named(name)
                }
            }
            TokenKind::LBracket => {
                let (_, inner, _) = self.with_group(
                    TokenKind::LBracket,
                    TokenKind::RBracket,
                    "expected `[`",
                    "expected `]` to close list type",
                    |p| p.parse_type(),
                )?;
                TypeKind::List(Box::new(inner))
            }
            TokenKind::LParen => {
                let (_, fields, _) = self.with_group(
                    TokenKind::LParen,
                    TokenKind::RParen,
                    "expected `(`",
                    "expected `)` to close tuple type",
                    |p| {
                        let mut fields = Vec::new();
                        while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                            let f_name =
                                p.expect_ident("expected `snake_case` tuple field name")?;
                            p.expect(&TokenKind::Colon, "expected `:` in named tuple type")?;
                            let f_ty = p.parse_type()?;
                            fields.push((f_name, f_ty));
                            if !p.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        Ok(fields)
                    },
                )?;
                TypeKind::NamedTuple(fields)
            }
            _ => return Err(self.unexpected("expected a type name")),
        };
        Ok(TypeExpr {
            kind,
            span: self.span_from(start),
        })
    }

    fn parse_brace_block(&mut self, expected_open: &str) -> Parse<Block> {
        let (open_span, stmts, close_span) =
            self.with_braces(expected_open, |p| p.with_depth(|p| p.parse_block_stmts()))?;
        let span = if stmts.is_empty() {
            open_span.to(close_span)
        } else {
            stmts.first().unwrap().span.to(stmts.last().unwrap().span)
        };
        Ok(Block { stmts, span })
    }

    fn parse_block_stmts(&mut self) -> Parse<Vec<Stmt>> {
        self.skip_newlines();
        let mut stmts = Vec::new();
        while !matches!(
            self.peek().kind,
            TokenKind::RBrace | TokenKind::Eof | TokenKind::InterpEnd
        ) {
            stmts.push(self.parse_stmt()?);
            self.skip_newlines();
        }
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Parse<Stmt> {
        let start = self.peek().span;

        // Safe foreign-idiom guards (never reject valid `snake_case` locals like `case`, `def`, `fn`, `continue`, `not`).
        if let TokenKind::Ident(s) = &self.peek().kind
            && matches!(s.as_str(), "let" | "var" | "const" | "mut")
            && matches!(self.peek_raw_at(1).kind, TokenKind::Ident(_))
        {
            return Err(Diagnostic::new(format!("unexpected `{s}`"), start)
                .label("declare locals with `name = value` (or `name <- value` if mutable)"));
        }
        if self.at_contextual("every")
            && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_))
        {
            return Err(Diagnostic::new("`every` is not supported", start)
                .label("define a `query` and iterate with `.each { x => ... }`"));
        }
        if self.at_contextual("unless") && starts_expr_token(&self.peek_raw_at(1).kind) {
            return Err(Diagnostic::new("`unless` is not supported", start)
                .label("use `if !...` instead of `unless`"));
        }
        if self.at_contextual("case") && starts_expr_token(&self.peek_raw_at(1).kind) {
            return Err(Diagnostic::new("`case` is not supported", start)
                .label("use `match expr { Pat { ... } }` instead of `case`"));
        }
        if self.at_contextual("each")
            && matches!(
                self.peek_raw_at(1).kind,
                TokenKind::Ident(_) | TokenKind::TypeIdent(_) | TokenKind::LBracket
            )
        {
            return Err(
                Diagnostic::new("prefix `each` loop is not supported", start)
                    .label("use `collection.each { item => ... }`"),
            );
        }
        if self.at_contextual("commit")
            && matches!(&self.peek_raw_at(1).kind, TokenKind::TypeIdent(s) if s == "Error" || s == "Err")
            && self.peek_raw_at(2).kind == TokenKind::LParen
        {
            return Err(Diagnostic::new("`commit` must follow `return`", start)
                .label("write `return commit Error(...)`"));
        }

        // Control statements.
        if self.eat_kw(Kw::Return) {
            let (commit, val) =
                if self.at_contextual("commit") && starts_expr_token(&self.peek_raw_at(1).kind) {
                    self.advance(); // 'commit'
                    (true, Some(self.parse_expr()?))
                } else if matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof | TokenKind::InterpEnd
                ) {
                    (false, None)
                } else {
                    (false, Some(self.parse_expr()?))
                };
            let stmt = Stmt {
                kind: StmtKind::Return { commit, value: val },
                span: self.span_from(start),
            };
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::Break) {
            let stmt = Stmt {
                kind: StmtKind::Break,
                span: self.span_from(start),
            };
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::Next) {
            let stmt = Stmt {
                kind: StmtKind::Next,
                span: self.span_from(start),
            };
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::While) {
            let cond = self.with_header_expr(|p| p.parse_expr())?;
            let body = self.parse_brace_block("expected `{` after `while` condition")?;
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::While { cond, body },
                span: self.span_from(start),
            });
        }

        // Local assignment: `x = expr`, `x: Type = expr`, `x <- expr`, `x: Type <- expr`.
        if let TokenKind::Ident(_) = &self.peek().kind {
            if self.peek_raw_at(1).kind == TokenKind::Colon {
                let name = self.expect_ident("expected local name")?;
                self.advance(); // ':'
                let ty = self.parse_type()?;
                let op = if self.eat(&TokenKind::Eq) {
                    AssignOp::Assign
                } else if self.eat(&TokenKind::LeftArrow) {
                    AssignOp::MutAssign
                } else {
                    return Err(self.unexpected("expected `=` or `<-` after local type annotation"));
                };
                self.skip_newlines();
                let value = self.parse_expr()?;
                let stmt = Stmt {
                    kind: StmtKind::Assign {
                        target: AssignTarget::Local(name),
                        ty: Some(ty),
                        op,
                        value,
                    },
                    span: self.span_from(start),
                };
                self.expect_stmt_end()?;
                return Ok(stmt);
            }
            if let Some(op) = assign_op_of(&self.peek_raw_at(1).kind) {
                let name = self.expect_ident("expected local name")?;
                self.advance();
                self.skip_newlines();
                let value = self.parse_expr()?;
                let stmt = Stmt {
                    kind: StmtKind::Assign {
                        target: AssignTarget::Local(name),
                        ty: None,
                        op,
                        value,
                    },
                    span: self.span_from(start),
                };
                self.expect_stmt_end()?;
                return Ok(stmt);
            }
        }

        // Client resource field assignment: `Resource.field <- expr` (or `=` for teaching hint).
        if let TokenKind::TypeIdent(_) = &self.peek().kind
            && self.peek_raw_at(1).kind == TokenKind::Dot
            && matches!(self.peek_raw_at(2).kind, TokenKind::Ident(_))
            && assign_op_of(&self.peek_raw_at(3).kind).is_some()
        {
            let resource = self.expect_type_ident("expected resource name")?;
            self.advance(); // '.'
            let field = self.expect_ident("expected field name")?;
            let op = assign_op_of(&self.advance().kind).unwrap();
            self.skip_newlines();
            let value = self.parse_expr()?;
            let stmt = Stmt {
                kind: StmtKind::Assign {
                    target: AssignTarget::ResourceField { resource, field },
                    ty: None,
                    op,
                    value,
                },
                span: self.span_from(start),
            };
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // Contextual navigation statement: `goto <RouteTarget>` (and `navigate(...)` hint).
        if let Some(stmt) = self.try_parse_action_stmt()? {
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // View elements and `on_key` directives inside `view`, `when Route::Loading`, and `when Route::NotFound`.
        if self.in_view {
            if self.at_contextual("on_key")
                && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_))
            {
                self.advance(); // 'on_key'
                let key = self.with_header_expr(|p| p.parse_expr())?;
                let (mods, with_span) = if self.at_contextual("with") {
                    let w_start = self.advance().span;
                    let (_, list, rb) = self.with_group(
                        TokenKind::LBracket,
                        TokenKind::RBracket,
                        "expected `[` after `with`",
                        "expected `]` after `with` modifiers",
                        |p| {
                            let mut list = Vec::new();
                            while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                                list.push(p.parse_expr()?);
                                if !p.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            Ok(list)
                        },
                    )?;
                    (Some(list), Some(w_start.to(rb)))
                } else {
                    (None, None)
                };
                let body = self.parse_handler_arg()?;
                self.expect_stmt_end()?;
                return Ok(Stmt {
                    kind: StmtKind::OnKey {
                        key,
                        mods,
                        with_span,
                        body,
                    },
                    span: self.span_from(start),
                });
            }
            if let TokenKind::TypeIdent(s) = &self.peek().kind
                && s == "Textarea"
                && matches!(
                    self.peek_raw_at(1).kind,
                    TokenKind::LParen | TokenKind::LBrace
                )
            {
                return Err(Diagnostic::new("unknown view element `Textarea`", start)
                    .label("use `TextArea` instead of `Textarea`"));
            }
            if let TokenKind::Ident(s) = &self.peek().kind
                && let Some(pascal) = old_lowercase_element_to_pascal(s)
                && (matches!(
                    self.peek_raw_at(1).kind,
                    TokenKind::LParen | TokenKind::LBrace
                ) || (s == "spacer"
                    && matches!(
                        self.peek_raw_at(1).kind,
                        TokenKind::Newline | TokenKind::RBrace
                    )))
            {
                return Err(Diagnostic::new(
                    format!("view elements must be `PascalCase` (`{s}`)"),
                    start,
                )
                .label(format!("use `{pascal}` instead of `{s}`")));
            }
            if self.looks_like_view_element() {
                let name = self.expect_type_ident("expected `PascalCase` element name")?;
                let (args, empty_parens) = if self.at(&TokenKind::LParen) {
                    self.parse_call_args(true)?
                } else {
                    (Vec::new(), None)
                };
                if self.at_contextual("do") {
                    return Err(Diagnostic::new(
                        "`do ... end` blocks are not supported",
                        self.peek().span,
                    )
                    .label("use `{ ... }` blocks instead of `do`/`end`"));
                }
                let body = if self.at(&TokenKind::LBrace) {
                    Some(self.parse_brace_block("expected `{` to open view element body")?)
                } else {
                    None
                };
                self.expect_stmt_end()?;
                return Ok(Stmt {
                    kind: StmtKind::Element {
                        name,
                        args,
                        empty_parens,
                        body,
                    },
                    span: self.span_from(start),
                });
            }
        }

        // Expression statement (or `.each` loop statement).
        let expr = self.parse_expr()?;
        if let ExprKind::Each {
            collection,
            key,
            empty_parens,
            binding,
            body,
        } = expr.kind
        {
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Each {
                    collection: *collection,
                    key: key.map(|k| *k),
                    empty_parens,
                    binding,
                    body,
                },
                span: expr.span,
            });
        }

        let stmt = Stmt {
            span: expr.span,
            kind: StmtKind::Expr(expr),
        };
        self.expect_stmt_end()?;
        Ok(stmt)
    }

    /// Parses contextual statement-only forms (`goto <RouteTarget>`, `navigate(...)` hint).
    fn try_parse_action_stmt(&mut self) -> Parse<Option<Stmt>> {
        let start = self.peek().span;
        if self.at_contextual("goto") {
            let next = self.peek_raw_at(1);
            let starts_route_expr = match &next.kind {
                TokenKind::TypeIdent(_)
                | TokenKind::Ident(_)
                | TokenKind::ConstIdent(_)
                | TokenKind::Kw(Kw::If | Kw::Match) => true,
                TokenKind::LParen => next.space_before,
                _ => false,
            };
            if starts_route_expr {
                self.advance(); // 'goto'
                let target = self.parse_expr()?;
                return Ok(Some(Stmt {
                    kind: StmtKind::Navigate { target },
                    span: self.span_from(start),
                }));
            }
        }

        if self.at_contextual("navigate") && self.peek_raw_at(1).kind == TokenKind::LParen {
            return Err(Diagnostic::new("`navigate(...)` is not supported", start)
                .label("use `goto Routes::...` instead of `navigate(...)`"));
        }

        Ok(None)
    }

    fn looks_like_view_element(&self) -> bool {
        let TokenKind::TypeIdent(name) = &self.peek().kind else {
            return false;
        };
        if !is_view_element_name(name) {
            return match &self.peek_raw_at(1).kind {
                TokenKind::LBrace => !self.looks_like_closure_at(self.pos + 1),
                TokenKind::LParen => {
                    let mut i = self.pos + 1;
                    let mut depth = 0usize;
                    while i < self.tokens.len() {
                        match self.tokens[i].kind {
                            TokenKind::LParen => depth += 1,
                            TokenKind::RParen => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            TokenKind::Eof => return false,
                            _ => {}
                        }
                        i += 1;
                    }
                    if depth != 0 {
                        return false;
                    }
                    let after = i + 1;
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::LBrace)
                    ) && !self.looks_like_closure_at(after)
                }
                _ => false,
            };
        }
        match &self.peek_raw_at(1).kind {
            // (a) immediately followed by `{` (or legacy `do` for teaching hint)
            TokenKind::LBrace => true,
            TokenKind::Ident(s) if s == "do" => true,
            // (b) followed by `(...)` whose matching `)` is followed neither by `[` nor (skipping newlines) by `.`
            TokenKind::LParen => {
                let mut i = self.pos + 1;
                let mut depth = 0usize;
                while i < self.tokens.len() {
                    match self.tokens[i].kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        TokenKind::Eof => return true,
                        _ => {}
                    }
                    i += 1;
                }
                let after = i + 1;
                if matches!(
                    self.tokens.get(after).map(|t| &t.kind),
                    Some(TokenKind::LBracket)
                ) {
                    return false;
                }
                let mut j = after;
                while j < self.tokens.len() && self.tokens[j].kind == TokenKind::Newline {
                    j += 1;
                }
                !matches!(self.tokens.get(j).map(|t| &t.kind), Some(TokenKind::Dot))
            }
            // (c) bare: next token is Newline, `}`, or Eof, and next non-newline token is neither `.` nor `::`
            TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof => {
                let mut j = self.pos + 1;
                while j < self.tokens.len() && self.tokens[j].kind == TokenKind::Newline {
                    j += 1;
                }
                !matches!(
                    self.tokens.get(j).map(|t| &t.kind),
                    Some(TokenKind::Dot | TokenKind::ColonColon)
                )
            }
            _ => false,
        }
    }

    fn parse_expr(&mut self) -> Parse<Expr> {
        self.with_depth(|p| p.parse_expr_inner())
    }

    fn parse_expr_inner(&mut self) -> Parse<Expr> {
        if self.at_contextual("from") && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_))
        {
            return Err(Diagnostic::new(
                "`from ... as` queries are not supported",
                self.peek().span,
            )
            .label("use relational combinators such as `Entity.in(scope)` or `Entity.all()`"));
        }
        self.parse_ternary()
    }

    fn parse_ternary(&mut self) -> Parse<Expr> {
        let cond = self.parse_binary(1)?;
        if self.peek_non_nl().kind == TokenKind::Question {
            self.skip_newlines();
            self.advance(); // '?'
            self.skip_newlines();
            let then_expr = self.parse_ternary()?;
            if self.peek_non_nl().kind == TokenKind::Colon {
                self.skip_newlines();
            }
            self.expect(
                &TokenKind::Colon,
                "expected `:` in ternary conditional expression",
            )?;
            self.skip_newlines();
            let else_expr = self.parse_ternary()?;
            let span = cond.span.to(else_expr.span);
            return Ok(Expr {
                kind: ExprKind::Ternary {
                    cond: Box::new(cond),
                    then_expr: Box::new(then_expr),
                    else_expr: Box::new(else_expr),
                },
                span,
            });
        }
        Ok(cond)
    }

    fn parse_binary(&mut self, min_prec: u8) -> Parse<Expr> {
        let mut left = self.parse_unary()?;
        loop {
            if min_prec <= 1 && self.at_contextual("or") {
                return Err(Diagnostic::new("unexpected `or`", self.peek().span)
                    .label("use `||` for logical or"));
            }
            if min_prec <= 2 && self.at_contextual("and") {
                return Err(Diagnostic::new("unexpected `and`", self.peek().span)
                    .label("use `&&` for logical and"));
            }
            let (op, prec) = match self.peek().kind {
                TokenKind::OrOr => (BinaryOp::Or, 1),
                TokenKind::AndAnd => (BinaryOp::And, 2),
                TokenKind::EqEq => (BinaryOp::Eq, 3),
                TokenKind::BangEq => (BinaryOp::Ne, 3),
                TokenKind::Lt => (BinaryOp::Lt, 4),
                TokenKind::LtEq => (BinaryOp::Le, 4),
                TokenKind::Gt => (BinaryOp::Gt, 4),
                TokenKind::GtEq => (BinaryOp::Ge, 4),
                TokenKind::Plus => (BinaryOp::Add, 5),
                TokenKind::Minus => (BinaryOp::Sub, 5),
                TokenKind::Star => (BinaryOp::Mul, 6),
                TokenKind::Slash => (BinaryOp::Div, 6),
                TokenKind::Percent => (BinaryOp::Rem, 6),
                _ => break,
            };
            if prec < min_prec {
                break;
            }
            self.advance();
            self.skip_newlines();
            let right = self.parse_binary(prec + 1)?;
            let span = left.span.to(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Parse<Expr> {
        let start = self.peek().span;
        if self.at_contextual("not") && starts_not_operand(&self.peek_raw_at(1).kind) {
            return Err(Diagnostic::new("unexpected `not`", start).label("use `!` for logical not"));
        }
        if self.eat(&TokenKind::Bang) {
            let expr = self.with_depth(|p| p.parse_unary())?;
            let span = start.to(expr.span);
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.eat(&TokenKind::Minus) {
            if let TokenKind::Int(mag) = self.peek().kind
                && !(self.allow_percent_dim
                    && self.peek_raw_at(1).kind == TokenKind::Percent
                    && self.peek().span.end == self.peek_raw_at(1).span.start)
            {
                let lit_span = self.advance().span;
                if mag > MAX_SAFE_INT {
                    return Err(lexer::int_too_large(start.to(lit_span)));
                }
                return Ok(Expr {
                    kind: ExprKind::Int(-(mag as i64)),
                    span: start.to(lit_span),
                });
            }
            let expr = self.with_depth(|p| p.parse_unary())?;
            let span = start.to(expr.span);
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Parse<Expr> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::ColonColon) {
                let ExprKind::TypeRef(enum_name) = expr.kind else {
                    return Err(Diagnostic::new(
                        "expected `PascalCase` enum name before `::`",
                        expr.span,
                    ));
                };
                let enum_ident = Ident {
                    name: enum_name,
                    span: expr.span,
                };
                let variant =
                    self.expect_type_ident("expected `PascalCase` variant name after `::`")?;
                let (args, empty_parens) = if self.at(&TokenKind::LParen) {
                    self.parse_call_args(false)?
                } else {
                    (Vec::new(), None)
                };
                let span = enum_ident.span.to(self.prev_span());
                expr = Expr {
                    kind: ExprKind::EnumVariant {
                        enum_name: enum_ident,
                        variant,
                        args,
                        empty_parens,
                    },
                    span,
                };
            } else if self.peek_non_nl().kind == TokenKind::Dot {
                self.skip_newlines();
                self.advance(); // '.'
                let member = match &self.peek().kind {
                    TokenKind::Ident(s) | TokenKind::TypeIdent(s) => {
                        let span = self.peek().span;
                        let name = s.clone();
                        self.advance();
                        Ident { name, span }
                    }
                    TokenKind::Kw(Kw::Scope) => {
                        let span = self.advance().span;
                        Ident {
                            name: "scope".into(),
                            span,
                        }
                    }
                    TokenKind::Kw(Kw::Match)
                        if self.peek_raw_at(1).kind == TokenKind::Question
                            && self.peek().span.end == self.peek_raw_at(1).span.start =>
                    {
                        let mspan = self.advance().span;
                        let qspan = self.advance().span;
                        Ident {
                            name: "match?".into(),
                            span: mspan.to(qspan),
                        }
                    }
                    _ => {
                        return Err(self.unexpected("expected field or method name after `.`"));
                    }
                };

                // Ordered collection iteration: `collection.each[(key: { x => ... })] { x => ... }`.
                if member.name == "each" && self.allow_method_block {
                    if self.at_contextual("do") {
                        return Err(Diagnostic::new(
                            "`do ... end` blocks are not supported",
                            self.peek().span,
                        )
                        .label("use `.each { item => ... }` instead of `do |item| ... end`"));
                    }
                    let is_each_paren_then_block =
                        self.at(&TokenKind::LParen) && self.looks_like_each_args_before_block();
                    let is_each_direct_block = self.at(&TokenKind::LBrace)
                        && (self.looks_like_closure_block() || !self.in_header_expr);

                    if is_each_paren_then_block || is_each_direct_block {
                        let (key, empty_parens) = if self.at(&TokenKind::LParen) {
                            let (lparen, k, rparen) = self.with_group(
                                TokenKind::LParen,
                                TokenKind::RParen,
                                "expected `(`",
                                "expected `)` after `.each` arguments",
                                |p| {
                                    if !p.at(&TokenKind::RParen) {
                                        let k_start = p.expect_contextual("key")?;
                                        p.expect(&TokenKind::Colon, "expected `:` after `key`")?;
                                        let (_, (param, key_expr), _) = p.with_braces(
                                            "expected `{ item => ... }` key extractor",
                                            |p| {
                                                let mut ps = p.parse_closure_params(
                                                    "expected `snake_case` key parameter name",
                                                )?;
                                                if ps.len() != 1 {
                                                    return Err(Diagnostic::new(
                                                        "`.each` `key:` extractor takes exactly one parameter",
                                                        ps[1].span,
                                                    ));
                                                }
                                                let param = ps.remove(0);
                                                let key_expr = p.parse_expr()?;
                                                p.skip_newlines();
                                                Ok((param, key_expr))
                                            },
                                        )?;
                                        p.eat(&TokenKind::Comma);
                                        Ok(Some(Box::new(EachKey {
                                            param,
                                            expr: key_expr,
                                            span: p.span_from(k_start),
                                        })))
                                    } else {
                                        Ok(None)
                                    }
                                },
                            )?;
                            let ep = if k.is_none() {
                                Some(lparen.to(rparen))
                            } else {
                                None
                            };
                            (k, ep)
                        } else {
                            (None, None)
                        };

                        if self.at_contextual("do") {
                            return Err(Diagnostic::new(
                                "`do ... end` blocks are not supported",
                                self.peek().span,
                            )
                            .label("use `.each { item => ... }` instead of `do |item| ... end`"));
                        }
                        if !self.looks_like_closure_block() {
                            return Err(Diagnostic::new(
                                "missing block parameter in `.each { ... }`",
                                self.peek().span,
                            )
                            .label("write `.each { item => ... }`"));
                        }
                        let (open_span, (binding, stmts), close_span) =
                            self.with_braces("expected `{ item => ... }` after `.each`", |p| {
                                let mut ps = p.parse_closure_params(
                                    "expected `snake_case` loop binding name",
                                )?;
                                if ps.len() != 1 {
                                    return Err(Diagnostic::new(
                                        "`.each` takes exactly one binding parameter",
                                        ps[1].span,
                                    ));
                                }
                                let binding = ps.remove(0);
                                let stmts = p.with_depth(|p| p.parse_block_stmts())?;
                                Ok((binding, stmts))
                            })?;
                        let body_span = if stmts.is_empty() {
                            open_span.to(close_span)
                        } else {
                            stmts.first().unwrap().span.to(stmts.last().unwrap().span)
                        };
                        let span = expr.span.to(close_span);
                        expr = Expr {
                            kind: ExprKind::Each {
                                collection: Box::new(expr),
                                key,
                                empty_parens,
                                binding,
                                body: Block {
                                    stmts,
                                    span: body_span,
                                },
                            },
                            span,
                        };
                        break;
                    }
                }

                let call_args = if self.at(&TokenKind::LParen) {
                    Some(self.parse_call_args(false)?)
                } else {
                    None
                };

                if is_combinator_block_method(&member.name) && self.allow_method_block {
                    if self.at_contextual("do") {
                        return Err(Diagnostic::new(
                            "`do ... end` blocks are not supported",
                            self.peek().span,
                        )
                        .label(format!(
                            "use `.{} {{ x => ... }}` instead of `do |x| ... end`",
                            member.name
                        )));
                    }
                    if self.at(&TokenKind::LBrace) {
                        if self.looks_like_closure_block() {
                            let (_, (params, body), close_span) = self.with_braces(
                                "expected `{ x => ... }` combinator block",
                                |p| {
                                    let params = p.parse_closure_params(
                                        "expected `snake_case` block parameter name",
                                    )?;
                                    let prev_allow = p.allow_method_block;
                                    p.allow_method_block = true;
                                    let body = p.parse_expr();
                                    p.allow_method_block = prev_allow;
                                    let body = body?;
                                    p.skip_newlines();
                                    Ok((params, body))
                                },
                            )?;
                            let span = expr.span.to(close_span);
                            let (args, empty_parens) = call_args.unwrap_or((Vec::new(), None));
                            expr = Expr {
                                kind: ExprKind::MethodBlock {
                                    target: Box::new(expr),
                                    method: member,
                                    args,
                                    empty_parens,
                                    params,
                                    body: Box::new(body),
                                },
                                span,
                            };
                            continue;
                        } else if !self.in_header_expr {
                            return Err(Diagnostic::new(
                                format!("missing block parameters in `.{} {{ ... }}`", member.name),
                                self.peek().span,
                            )
                            .label(format!("write `.{} {{ x => ... }}`", member.name)));
                        }
                    }
                }

                if let Some((args, empty_parens)) = call_args {
                    let span = expr.span.to(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            target: Box::new(expr),
                            method: member,
                            args,
                            empty_parens,
                        },
                        span,
                    };
                } else {
                    let span = expr.span.to(member.span);
                    expr = Expr {
                        kind: ExprKind::Field {
                            target: Box::new(expr),
                            field: member,
                        },
                        span,
                    };
                }
            } else if self.at(&TokenKind::LParen) {
                // Scoped parser view-prop handling: `allow_view_props` is enabled ONLY on built-in
                // view element statements, never on arbitrary calls inside a view body.
                let (args, empty_parens) = self.parse_call_args(false)?;
                let span = expr.span.to(self.prev_span());
                expr = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(expr),
                        args,
                        empty_parens,
                    },
                    span,
                };
            } else if self.at(&TokenKind::LBracket) {
                let (_, index, end) = self.with_group(
                    TokenKind::LBracket,
                    TokenKind::RBracket,
                    "expected `[`",
                    "expected `]`",
                    |p| p.parse_expr(),
                )?;
                let span = expr.span.to(end);
                expr = Expr {
                    kind: ExprKind::Index {
                        target: Box::new(expr),
                        index: Box::new(index),
                    },
                    span,
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    /// Lookahead for `.each(...) { ... }` (either `.each(key: ...)` or `.each() { ... }`).
    fn looks_like_each_args_before_block(&self) -> bool {
        if !self.at(&TokenKind::LParen) {
            return false;
        }
        let mut i = self.pos + 1;
        let mut depth = 1usize;
        while i < self.tokens.len() && depth > 0 {
            match self.tokens[i].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        if depth != 0 {
            return false;
        }
        match self.tokens.get(i).map(|t| &t.kind) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::Ident(s)) if s == "do" => true,
            _ => false,
        }
    }

    fn parse_primary(&mut self) -> Parse<Expr> {
        let tok = self.peek();
        let start = tok.span;
        match &tok.kind {
            TokenKind::Int(v) => {
                let v = *v;
                self.advance();
                if self.allow_percent_dim
                    && self.peek().kind == TokenKind::Percent
                    && start.end == self.peek().span.start
                {
                    let pct = self.advance().span;
                    let span = start.to(pct);
                    let raw: String = self.text[span.start as usize..span.end as usize]
                        .chars()
                        .filter(|&c| c != '_')
                        .collect();
                    return Ok(Expr {
                        kind: ExprKind::Dim(DimLit {
                            value: v as f64,
                            raw,
                            unit: DimUnit::Percent,
                        }),
                        span,
                    });
                }
                if v > MAX_SAFE_INT {
                    return Err(lexer::int_too_large(start));
                }
                Ok(Expr {
                    kind: ExprKind::Int(v as i64),
                    span: start,
                })
            }
            TokenKind::Float(v) => {
                let v = *v;
                self.advance();
                if self.allow_percent_dim
                    && self.peek().kind == TokenKind::Percent
                    && start.end == self.peek().span.start
                {
                    let pct = self.advance().span;
                    let span = start.to(pct);
                    let raw: String = self.text[span.start as usize..span.end as usize]
                        .chars()
                        .filter(|&c| c != '_')
                        .collect();
                    return Ok(Expr {
                        kind: ExprKind::Dim(DimLit {
                            value: v,
                            raw,
                            unit: DimUnit::Percent,
                        }),
                        span,
                    });
                }
                Ok(Expr {
                    kind: ExprKind::Float(v),
                    span: start,
                })
            }
            TokenKind::Dim { value, raw, unit } => {
                let dim = DimLit {
                    value: *value,
                    raw: raw.clone(),
                    unit: *unit,
                };
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Dim(dim),
                    span: start,
                })
            }
            TokenKind::Kw(Kw::True) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Bool(true),
                    span: start,
                })
            }
            TokenKind::Kw(Kw::False) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Bool(false),
                    span: start,
                })
            }
            TokenKind::Str(pieces) => {
                let pieces = pieces.clone();
                self.advance();
                let parts = self.parse_str_parts(&pieces)?;
                Ok(Expr {
                    kind: ExprKind::Str(parts),
                    span: start,
                })
            }
            TokenKind::Ident(s)
                if s == "unless" && starts_expr_token(&self.peek_raw_at(1).kind) =>
            {
                Err(Diagnostic::new("`unless` is not supported", start)
                    .label("use `if !...` instead of `unless`"))
            }
            TokenKind::Ident(s) if s == "case" && starts_expr_token(&self.peek_raw_at(1).kind) => {
                Err(Diagnostic::new("`case` is not supported", start)
                    .label("use `match expr { Pat { ... } }` instead of `case`"))
            }
            TokenKind::Ident(s)
                if s == "call" && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` server action name")?;
                if !self.at(&TokenKind::LParen) {
                    return Err(Diagnostic::new(
                        format!("`call {}` requires `()`", name.name),
                        name.span,
                    )
                    .label(format!("write `call {}()`", name.name)));
                }
                let (args, empty_parens) = self.parse_call_args(false)?;
                Ok(Expr {
                    kind: ExprKind::CallAction {
                        name,
                        args,
                        empty_parens,
                    },
                    span: self.span_from(start),
                })
            }
            TokenKind::Ident(s)
                if s == "run" && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` mutation or seed name")?;
                if !self.at(&TokenKind::LParen) {
                    return Err(Diagnostic::new(
                        format!("`run {}` requires `()`", name.name),
                        name.span,
                    )
                    .label(format!("write `run {}()`", name.name)));
                }
                let (args, empty_parens) = self.parse_call_args(false)?;
                Ok(Expr {
                    kind: ExprKind::Run {
                        name,
                        args,
                        empty_parens,
                    },
                    span: self.span_from(start),
                })
            }
            TokenKind::Ident(s)
                if s == "run"
                    && matches!(self.peek_raw_at(1).kind, TokenKind::Ident(_))
                    && self.peek_raw_at(2).kind == TokenKind::LParen =>
            {
                Err(Diagnostic::new(
                    "target name after `run` must be `PascalCase`",
                    self.peek_raw_at(1).span,
                )
                .label("use `PascalCase` for `mutation` and `seed` declarations"))
            }
            TokenKind::Ident(s)
                if s == "apply" && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                let seed_name = match &self.peek_raw_at(1).kind {
                    TokenKind::TypeIdent(n) => n.clone(),
                    _ => unreachable!(),
                };
                Err(
                    Diagnostic::new("`apply` is not supported", start).label(format!(
                        "use `run {seed_name}()` instead of `apply {seed_name}`"
                    )),
                )
            }
            TokenKind::Ident(s)
                if s == "spawn" && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let target =
                    self.expect_type_ident("expected `PascalCase` entity or scope name")?;
                let (args, _) = self.parse_call_args(false)?;
                if self.at_contextual("in") {
                    return Err(Diagnostic::new(
                        "trailing `in` on `spawn` is not supported",
                        self.peek().span,
                    )
                    .label(format!(
                        "pass `scope: <expr>` inside `spawn {}(...)`",
                        target.name
                    )));
                }
                Ok(Expr {
                    kind: ExprKind::Spawn { target, args },
                    span: self.span_from(start),
                })
            }
            TokenKind::Ident(s)
                if s == "ensure" && matches!(self.peek_raw_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let target =
                    self.expect_type_ident("expected `PascalCase` entity or scope name")?;
                if self.at(&TokenKind::Comma) || self.at(&TokenKind::LParen) {
                    return Err(Diagnostic::new(
                        format!("missing `by [...]` clause in `ensure {}`", target.name),
                        self.peek().span,
                    )
                    .label(format!(
                        "write `ensure {} by [col] (...)` with lookup columns before `(...)`",
                        target.name
                    )));
                }
                self.expect_contextual("by")?;
                if self.at(&TokenKind::Colon) {
                    return Err(Diagnostic::new(
                        "unexpected `:` after `by` in `ensure`",
                        self.peek().span,
                    )
                    .label(format!(
                        "omit colon: `ensure {} by [col] (...)`",
                        target.name
                    )));
                }
                if !self.at(&TokenKind::LBracket) {
                    return Err(Diagnostic::new(
                        "`ensure ... by` requires a `[...]` column list",
                        self.peek().span,
                    )
                    .label(format!(
                        "write `ensure {} by [id] (...)` or `ensure {} by [col] (...)`",
                        target.name, target.name
                    )));
                }
                let (by, by_span) = self.parse_index_columns()?;
                let (args, _) = self.parse_call_args(false)?;
                Ok(Expr {
                    kind: ExprKind::Ensure {
                        target,
                        by,
                        by_span,
                        args,
                    },
                    span: self.span_from(start),
                })
            }
            TokenKind::Ident(s) => {
                let name = s.clone();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Var(name),
                    span: start,
                })
            }
            TokenKind::ConstIdent(s) => {
                let name = s.clone();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Const(name),
                    span: start,
                })
            }
            TokenKind::TypeIdent(s) => {
                let name = s.clone();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::TypeRef(name),
                    span: start,
                })
            }
            TokenKind::LBracket => {
                let (_, items, end) = self.with_group(
                    TokenKind::LBracket,
                    TokenKind::RBracket,
                    "expected `[`",
                    "expected `]`",
                    |p| {
                        let mut items = Vec::new();
                        while !p.at(&TokenKind::RBracket) && !p.at(&TokenKind::Eof) {
                            items.push(p.parse_expr()?);
                            if !p.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        Ok(items)
                    },
                )?;
                Ok(Expr {
                    kind: ExprKind::List(items),
                    span: start.to(end),
                })
            }
            TokenKind::LParen => self.parse_paren_or_tuple(),
            TokenKind::Kw(Kw::If) => self.parse_if_expr(),
            TokenKind::Kw(Kw::Match) => self.parse_match_expr(),
            _ => Err(self.unexpected("expected an expression")),
        }
    }

    fn parse_str_parts(&self, pieces: &[StrPiece]) -> Parse<Vec<StrPart>> {
        let mut parts = Vec::new();
        for piece in pieces {
            match piece {
                StrPiece::Lit(text) => parts.push(StrPart::Lit(text.clone())),
                StrPiece::Interp(tokens, span) => {
                    let mut sub = Parser::new(self.file, self.text, tokens);
                    sub.skip_newlines();
                    let expr = sub.parse_expr()?;
                    sub.skip_newlines();
                    if !sub.at(&TokenKind::InterpEnd) {
                        return Err(sub.unexpected("expected `}` after interpolated expression"));
                    }
                    parts.push(StrPart::Expr(expr, *span));
                }
            }
        }
        Ok(parts)
    }

    fn parse_paren_or_tuple(&mut self) -> Parse<Expr> {
        let (start, res, end) = self.with_group(
            TokenKind::LParen,
            TokenKind::RParen,
            "expected `(`",
            "expected `)`",
            |p| {
                if p.at(&TokenKind::RParen) {
                    return Err(Diagnostic::new(
                        "empty tuple `()` is not valid",
                        p.peek().span,
                    )
                    .label("use at least two named fields for a tuple value"));
                }

                // Named tuple: `(field: expr, ...)`
                if matches!(p.peek().kind, TokenKind::Ident(_))
                    && p.peek_at(1).kind == TokenKind::Colon
                {
                    let mut fields = Vec::new();
                    while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                        let name = p.expect_ident("expected `snake_case` tuple field name")?;
                        p.expect(&TokenKind::Colon, "expected `:` after tuple field name")?;
                        let value = p.parse_expr()?;
                        fields.push((name, value));
                        if !p.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    return Ok(ExprKind::NamedTuple(fields));
                }

                let first = p.parse_expr()?;
                if p.at(&TokenKind::Comma) {
                    return Err(Diagnostic::new(
                        "positional tuples are not supported",
                        p.peek().span,
                    )
                    .label(
                        "use named tuple fields such as `(width: 1px, line: Line::Solid, color: Theme.color.border)`",
                    ));
                }
                Ok(first.kind)
            },
        )?;
        Ok(Expr {
            kind: res,
            span: start.to(end),
        })
    }

    fn parse_call_args(&mut self, allow_view_props: bool) -> Parse<(Vec<CallArg>, Option<Span>)> {
        let (lparen, args, rparen) = self.with_group(
            TokenKind::LParen,
            TokenKind::RParen,
            "expected `(`",
            "expected `)` after arguments",
            |p| {
                let mut args = Vec::new();
                while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                    let a_start = p.peek().span;
                    if p.at_kw(Kw::When) && p.peek_at(1).kind == TokenKind::Colon {
                        return Err(Diagnostic::new(
                            "`when:` prop is not supported",
                            p.peek().span,
                        )
                        .label("wrap the element in `if cond { ... }`"));
                    }
                    let (named_key, colon_span) = match &p.peek().kind {
                        TokenKind::Ident(s) if p.peek_at(1).kind == TokenKind::Colon => {
                            let span = p.peek().span;
                            let name = s.clone();
                            p.advance();
                            let cs = p.advance().span; // ':'
                            (Some(Ident { name, span }), Some(cs))
                        }
                        TokenKind::Kw(Kw::Scope) if p.peek_at(1).kind == TokenKind::Colon => {
                            let span = p.advance().span;
                            let cs = p.advance().span; // ':'
                            (
                                Some(Ident {
                                    name: "scope".into(),
                                    span,
                                }),
                                Some(cs),
                            )
                        }
                        TokenKind::Kw(Kw::Style)
                            if allow_view_props && p.peek_at(1).kind == TokenKind::Colon =>
                        {
                            let span = p.advance().span;
                            let cs = p.advance().span; // ':'
                            (
                                Some(Ident {
                                    name: "style".into(),
                                    span,
                                }),
                                Some(cs),
                            )
                        }
                        _ => (None, None),
                    };

                    let value = if let Some(ref key) = named_key {
                        if allow_view_props && key.name.starts_with("on_") {
                            p.parse_handler_arg()?
                        } else if allow_view_props
                            && matches!(key.name.as_str(), "ink" | "bg" | "border" | "outline")
                            && (colon_span.is_some_and(|cs| {
                                let rest = &p.text[(cs.end as usize).min(p.text.len())..];
                                let line = rest.split('\n').next().unwrap_or("");
                                line.trim_start().starts_with('#')
                            }) || matches!(
                                p.peek().kind,
                                TokenKind::RParen
                                    | TokenKind::RBrace
                                    | TokenKind::Comma
                                    | TokenKind::Eof
                            ) || (matches!(
                                p.peek().kind,
                                TokenKind::Ident(_) | TokenKind::Kw(Kw::Style)
                            ) && p.peek_at(1).kind == TokenKind::Colon))
                        {
                            return Err(Diagnostic::new(
                                "missing color value after `:`",
                                colon_span.unwrap_or(key.span),
                            )
                            .label(
                                "`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color.rgb(r, g, b)`",
                            ));
                        } else if allow_view_props
                            && matches!(key.name.as_str(), "align" | "justify" | "align_self")
                            && p.at_contextual("end")
                        {
                            let hint = if key.name == "justify" {
                                "use `Justify::End` instead of bare `end`"
                            } else {
                                "use `Align::End` instead of bare `end`"
                            };
                            return Err(Diagnostic::new(
                                "bare `end` alignment value is not supported",
                                p.peek().span,
                            )
                            .label(hint));
                        } else if allow_view_props
                            && matches!(
                                key.name.as_str(),
                                "width" | "height" | "min_height" | "max_width" | "pad" | "gap"
                            )
                        {
                            p.with_percent_dim(true, |p| p.parse_expr())?
                        } else {
                            p.with_percent_dim(false, |p| p.parse_expr())?
                        }
                    } else {
                        p.with_percent_dim(false, |p| p.parse_expr())?
                    };

                    args.push(CallArg {
                        name: named_key,
                        value,
                        span: p.span_from(a_start),
                    });
                    if !p.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                Ok(args)
            },
        )?;
        let empty_parens = if args.is_empty() {
            Some(lparen.to(rparen))
        } else {
            None
        };
        Ok((args, empty_parens))
    }

    fn parse_handler_arg(&mut self) -> Parse<Expr> {
        let start = self.peek().span;
        if self.at_contextual("do") {
            return Err(
                Diagnostic::new("`do ... end` blocks are not supported", start)
                    .label("use `{ ... }` blocks instead of `do`/`end`"),
            );
        }
        if !self.at(&TokenKind::LBrace) {
            return Err(
                Diagnostic::new("event handler must be a `{ ... }` block", start)
                    .label("wrap event handler in `{ ... }`"),
            );
        }
        let has_params = self.looks_like_closure_block();
        let (open_span, (param, stmts), close_span) =
            self.with_braces("expected `{ ... }` event handler", |p| {
                let param = if has_params {
                    let mut ps =
                        p.parse_closure_params("expected `snake_case` event parameter name")?;
                    if ps.len() != 1 {
                        return Err(Diagnostic::new(
                            "event handler accepts at most one parameter",
                            ps[1].span,
                        ));
                    }
                    Some(ps.remove(0))
                } else {
                    None
                };
                let stmts = p.with_view(false, |p| p.with_depth(|p| p.parse_block_stmts()))?;
                Ok((param, stmts))
            })?;
        let body_span = if stmts.is_empty() {
            open_span.to(close_span)
        } else {
            stmts.first().unwrap().span.to(stmts.last().unwrap().span)
        };
        Ok(Expr {
            kind: ExprKind::HandlerBlock {
                param,
                body: Block {
                    stmts,
                    span: body_span,
                },
            },
            span: self.span_from(start),
        })
    }

    fn parse_if_expr(&mut self) -> Parse<Expr> {
        let start = self.expect_kw(Kw::If)?;

        // Check accidental `if x = expr` or irrefutable `if _ = expr`.
        if let TokenKind::Ident(s) = &self.peek().kind
            && self.peek_raw_at(1).kind == TokenKind::Eq
        {
            let id_span = self.peek().span;
            if s == "_" {
                return Err(
                    Diagnostic::new("irrefutable pattern `_` in `if _ = ...`", id_span)
                        .label("`_` always matches; omit `if _ =`"),
                );
            }
            return Err(Diagnostic::new(
                format!("unexpected `=` after `{s}` in `if` condition"),
                self.peek_raw_at(1).span,
            )
            .label(format!(
                "use `{s} = expr` to bind a local, or `==` to compare"
            )));
        }

        // Try refutable single-pattern guard: `if Pat = expr { ... }`.
        let saved_pos = self.pos;
        if let Ok(pattern) = self.parse_pattern()
            && self.eat(&TokenKind::Eq)
        {
            self.skip_newlines();
            let value = Box::new(self.with_header_expr(|p| p.parse_expr())?);
            let body = self.parse_brace_block("expected `{` after `if Pat = expr`")?;
            if self.at_kw(Kw::Else) || self.at_contextual("elsif") {
                return Err(Diagnostic::new(
                    "`else` is not allowed on `if Pat = expr`",
                    self.peek().span,
                )
                .label("use `match` for multi-branch pattern matching"));
            }
            return Ok(Expr {
                kind: ExprKind::IfLet {
                    pattern,
                    value,
                    body,
                },
                span: self.span_from(start),
            });
        }
        self.pos = saved_pos;

        self.parse_bool_if_rest(start)
    }

    fn parse_bool_if_rest(&mut self, start: Span) -> Parse<Expr> {
        let cond = Box::new(self.with_header_expr(|p| p.parse_expr())?);
        if self.at_contextual("then") {
            return Err(
                Diagnostic::new("inline `if ... then` is not supported", self.peek().span)
                    .label("use `{ ... }` blocks instead of `then`, or `cond ? a : b`"),
            );
        }
        let then_block = self.parse_brace_block("expected `{` after `if` condition")?;

        let else_block = if self.at_contextual("elsif") {
            return Err(
                Diagnostic::new("`elsif` is not supported", self.peek().span)
                    .label("use `else if` instead of `elsif`"),
            );
        } else if self.eat_kw(Kw::Else) {
            if self.at_kw(Kw::If) {
                let nested = self.parse_if_expr()?;
                if matches!(nested.kind, ExprKind::IfLet { .. }) {
                    return Err(Diagnostic::new(
                        "`else if Pat = expr` is not allowed",
                        nested.span,
                    )
                    .label("use `match` for multi-branch pattern matching"));
                }
                let span = nested.span;
                Some(Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Expr(nested),
                        span,
                    }],
                    span,
                })
            } else {
                Some(self.parse_brace_block("expected `{` after `else`")?)
            }
        } else {
            None
        };

        Ok(Expr {
            kind: ExprKind::If {
                cond,
                then_block,
                else_block,
            },
            span: self.span_from(start),
        })
    }

    fn parse_match_expr(&mut self) -> Parse<Expr> {
        let start = self.expect_kw(Kw::Match)?;
        let subject = Box::new(self.with_header_expr(|p| p.parse_expr())?);
        let (_, arms, _) = self.with_braces("expected `{` after `match` subject", |p| {
            p.skip_newlines();
            let mut arms = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                if p.at_kw(Kw::When) {
                    return Err(Diagnostic::new(
                        "`when` is not used in `match` arms",
                        p.peek().span,
                    )
                    .label("write `Pat { ... }` directly without `when`"));
                }
                if p.at_kw(Kw::Else) {
                    return Err(
                        Diagnostic::new("`else` is not used in `match`", p.peek().span)
                            .label("use `_ { ... }` as the catch-all arm"),
                    );
                }
                let a_start = p.peek().span;
                let patterns = p.parse_pattern_list()?;
                if p.at_contextual("then") {
                    return Err(Diagnostic::new("`then` is not supported", p.peek().span)
                        .label("use `{ ... }` instead of `then`"));
                }
                let body = p.parse_brace_block("expected `{` after `match` pattern")?;
                arms.push(CaseArm {
                    patterns,
                    body,
                    span: p.span_from(a_start),
                });
                p.skip_newlines();
            }
            Ok(arms)
        })?;
        Ok(Expr {
            kind: ExprKind::Case {
                subject,
                arms,
                else_block: None,
            },
            span: self.span_from(start),
        })
    }

    fn parse_pattern_list(&mut self) -> Parse<Vec<Pattern>> {
        let mut patterns = Vec::new();
        loop {
            patterns.push(self.parse_pattern()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(patterns)
    }

    fn parse_pattern(&mut self) -> Parse<Pattern> {
        let tok = self.peek();
        let start = tok.span;
        let kind = match &tok.kind {
            TokenKind::Ident(s) if s == "_" => {
                self.advance();
                PatternKind::Wildcard
            }
            TokenKind::Kw(Kw::True) => {
                self.advance();
                PatternKind::Bool(true)
            }
            TokenKind::Kw(Kw::False) => {
                self.advance();
                PatternKind::Bool(false)
            }
            TokenKind::Int(v) => {
                let v = *v;
                self.advance();
                if v > MAX_SAFE_INT {
                    return Err(lexer::int_too_large(start));
                }
                PatternKind::Int(v as i64)
            }
            TokenKind::Minus => {
                self.advance();
                if let TokenKind::Int(v) = self.peek().kind {
                    let end = self.advance().span;
                    if v > MAX_SAFE_INT {
                        return Err(lexer::int_too_large(start.to(end)));
                    }
                    PatternKind::Int(-(v as i64))
                } else {
                    return Err(self.unexpected("expected integer literal after `-` in pattern"));
                }
            }
            TokenKind::Str(pieces) => {
                let s = extract_static_string(pieces, start)?;
                self.advance();
                PatternKind::Str(s)
            }
            TokenKind::TypeIdent(name) => {
                let name = name.clone();
                self.advance();
                if self.eat(&TokenKind::ColonColon) {
                    let variant =
                        self.expect_type_ident("expected `PascalCase` variant name after `::`")?;
                    let (fields, positional, empty_parens) = if self.at(&TokenKind::LParen) {
                        let (lparen, (fs, pos_b), rparen) = self.with_group(
                            TokenKind::LParen,
                            TokenKind::RParen,
                            "expected `(`",
                            "expected `)` after payload pattern",
                            |p| {
                                if p.at(&TokenKind::RParen) {
                                    Ok((Vec::new(), None))
                                } else if matches!(p.peek().kind, TokenKind::Ident(_))
                                    && p.peek_at(1).kind == TokenKind::Colon
                                {
                                    let mut fs = Vec::new();
                                    while !p.at(&TokenKind::RParen) && !p.at(&TokenKind::Eof) {
                                        let f_name =
                                            p.expect_ident("expected payload field name")?;
                                        p.expect(
                                            &TokenKind::Colon,
                                            "expected `:` in payload pattern",
                                        )?;
                                        let binding = p.parse_pattern_binding()?;
                                        fs.push((f_name, binding));
                                        if !p.eat(&TokenKind::Comma) {
                                            break;
                                        }
                                    }
                                    Ok((fs, None))
                                } else {
                                    let binding = p.parse_pattern_binding()?;
                                    p.eat(&TokenKind::Comma);
                                    Ok((Vec::new(), Some(binding)))
                                }
                            },
                        )?;
                        let ep = if fs.is_empty() && pos_b.is_none() {
                            Some(lparen.to(rparen))
                        } else {
                            None
                        };
                        (fs, pos_b, ep)
                    } else {
                        (Vec::new(), None, None)
                    };
                    PatternKind::EnumVariant {
                        enum_name: Ident { name, span: start },
                        variant,
                        fields,
                        positional,
                        empty_parens,
                    }
                } else if self.at(&TokenKind::Dot) {
                    return Err(Diagnostic::new(
                        "expected `::` for enum variant pattern",
                        start.to(self.peek().span),
                    )
                    .label(format!(
                        "write `{name}::Variant` instead of `{name}.Variant`"
                    )));
                } else if self.at(&TokenKind::LParen) {
                    let (lparen, binding, rparen) = self.with_group(
                        TokenKind::LParen,
                        TokenKind::RParen,
                        "expected `(`",
                        "expected `)` after payload binding",
                        |p| {
                            if p.at(&TokenKind::RParen) {
                                Ok(None)
                            } else {
                                let b = p.parse_pattern_binding()?;
                                p.eat(&TokenKind::Comma);
                                Ok(Some(b))
                            }
                        },
                    )?;
                    match binding {
                        None => PatternKind::PreludeUnit {
                            name,
                            empty_parens: Some(lparen.to(rparen)),
                        },
                        Some(b) => PatternKind::PreludePayload {
                            variant: name,
                            binding: b,
                        },
                    }
                } else {
                    PatternKind::PreludeUnit {
                        name,
                        empty_parens: None,
                    }
                }
            }
            _ => return Err(self.unexpected("expected a pattern")),
        };
        Ok(Pattern {
            kind,
            span: self.span_from(start),
        })
    }

    fn parse_pattern_binding(&mut self) -> Parse<PatternBinding> {
        let ident = self.expect_ident("expected `_` or `snake_case` binding name")?;
        if ident.name == "_" {
            Ok(PatternBinding::Wildcard(ident.span))
        } else {
            Ok(PatternBinding::Ident(ident))
        }
    }
}

fn assign_op_of(kind: &TokenKind) -> Option<AssignOp> {
    Some(match kind {
        TokenKind::Eq => AssignOp::Assign,
        TokenKind::LeftArrow => AssignOp::MutAssign,
        _ => return None,
    })
}

fn starts_not_operand(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::TypeIdent(_)
            | TokenKind::ConstIdent(_)
            | TokenKind::Int(_)
            | TokenKind::Float(_)
            | TokenKind::Str(_)
            | TokenKind::LParen
            | TokenKind::Kw(Kw::True | Kw::False)
            | TokenKind::Bang
    )
}

fn starts_expr_token(kind: &TokenKind) -> bool {
    starts_not_operand(kind) || matches!(kind, TokenKind::Minus)
}

fn is_heading_name(name: &str) -> bool {
    matches!(name, "H1" | "H2" | "H3" | "H4" | "H5" | "H6")
}

fn is_combinator_block_method(name: &str) -> bool {
    matches!(
        name,
        "where"
            | "any?"
            | "all?"
            | "filter"
            | "map"
            | "group_by"
            | "sort_by"
            | "join"
            | "order"
            | "then_order"
            | "select"
    )
}

fn is_color_style_prop(name: &str) -> bool {
    matches!(
        name,
        "bg" | "ink"
            | "border"
            | "border_top"
            | "border_right"
            | "border_bottom"
            | "border_left"
            | "outline"
    )
}

pub fn is_view_element_name(name: &str) -> bool {
    matches!(
        name,
        "Main"
            | "Header"
            | "Nav"
            | "Section"
            | "Article"
            | "Aside"
            | "Footer"
            | "Form"
            | "Label"
            | "Button"
            | "Link"
            | "Column"
            | "Row"
            | "Wrap"
            | "Grid"
            | "Box"
            | "H1"
            | "H2"
            | "H3"
            | "H4"
            | "H5"
            | "H6"
            | "P"
            | "Span"
            | "Input"
            | "TextArea"
            | "Spacer"
            | "Img"
            | "Table"
            | "Thead"
            | "Tbody"
            | "Tr"
            | "Th"
            | "Td"
            | "Ul"
            | "Ol"
            | "Li"
            | "Pre"
            | "Kbd"
            | "Strong"
            | "Code"
            | "Select"
            | "SelectOption"
            | "Dialog"
    )
}

fn old_lowercase_element_to_pascal(name: &str) -> Option<&'static str> {
    Some(match name {
        "main" => "Main",
        "header" => "Header",
        "nav" => "Nav",
        "section" => "Section",
        "article" => "Article",
        "aside" => "Aside",
        "footer" => "Footer",
        "form" => "Form",
        "label" => "Label",
        "button" => "Button",
        "link" => "Link",
        "column" => "Column",
        "row" => "Row",
        "wrap" => "Wrap",
        "grid" => "Grid",
        "box" => "Box",
        "h1" => "H1",
        "h2" => "H2",
        "h3" => "H3",
        "h4" => "H4",
        "h5" => "H5",
        "h6" => "H6",
        "p" => "P",
        "span" => "Span",
        "input" => "Input",
        "textarea" => "TextArea",
        "spacer" => "Spacer",
        _ => return None,
    })
}

fn extract_static_string(pieces: &[StrPiece], span: Span) -> Parse<String> {
    let mut out = String::new();
    for piece in pieces {
        match piece {
            StrPiece::Lit(s) => out.push_str(s),
            StrPiece::Interp(..) => {
                return Err(Diagnostic::new(
                    "interpolation is not allowed in this string literal",
                    span,
                )
                .label("use a static string literal without `#{...}`"));
            }
        }
    }
    Ok(out)
}

fn describe_token(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Kw(kw) => format!("`{}`", kw.as_str()),
        TokenKind::Ident(s) | TokenKind::TypeIdent(s) | TokenKind::ConstIdent(s) => {
            format!("`{s}`")
        }
        TokenKind::Int(_) => "integer literal".into(),
        TokenKind::Float(_) => "float literal".into(),
        TokenKind::Dim { raw, .. } => format!("dimension `{raw}`"),
        TokenKind::Str(_) => "string literal".into(),
        TokenKind::LParen => "`(`".into(),
        TokenKind::RParen => "`)`".into(),
        TokenKind::LBracket => "`[`".into(),
        TokenKind::RBracket => "`]`".into(),
        TokenKind::LBrace => "`{`".into(),
        TokenKind::RBrace => "`}`".into(),
        TokenKind::Comma => "`,`".into(),
        TokenKind::Colon => "`:`".into(),
        TokenKind::ColonColon => "`::`".into(),
        TokenKind::Question => "`?`".into(),
        TokenKind::Dot => "`.`".into(),
        TokenKind::Arrow => "`->`".into(),
        TokenKind::FatArrow => "`=>`".into(),
        TokenKind::LeftArrow => "`<-`".into(),
        TokenKind::Plus => "`+`".into(),
        TokenKind::Minus => "`-`".into(),
        TokenKind::Star => "`*`".into(),
        TokenKind::Slash => "`/`".into(),
        TokenKind::Percent => "`%`".into(),
        TokenKind::Eq => "`=`".into(),
        TokenKind::EqEq => "`==`".into(),
        TokenKind::Bang => "`!`".into(),
        TokenKind::BangEq => "`!=`".into(),
        TokenKind::Lt => "`<`".into(),
        TokenKind::LtEq => "`<=`".into(),
        TokenKind::Gt => "`>`".into(),
        TokenKind::GtEq => "`>=`".into(),
        TokenKind::AndAnd => "`&&`".into(),
        TokenKind::OrOr => "`||`".into(),
        TokenKind::Newline => "newline".into(),
        TokenKind::InterpEnd => "`}`".into(),
        TokenKind::Eof => "end of file".into(),
    }
}

pub fn parse_migration(
    file: FileId,
    text: &str,
) -> Result<crate::migrate::MigrationDecl, Vec<Diagnostic>> {
    let tokens = lexer::lex(file, text)?;
    let mut parser = Parser::new(file, text, &tokens);
    match parser.parse_migration_file() {
        Ok(decl) if parser.errors.is_empty() => Ok(decl),
        Ok(_) => Err(parser.errors),
        Err(diag) => {
            parser.errors.push(diag);
            Err(parser.errors)
        }
    }
}

impl<'a> Parser<'a> {
    fn parse_migration_file(&mut self) -> Parse<crate::migrate::MigrationDecl> {
        use crate::migrate::{MigrationDecl, MigrationStep};
        self.skip_newlines();
        let start = self.peek().span;
        if self.at_kw(Kw::Require) {
            return Err(
                Diagnostic::new("`require` is not allowed inside migration files", start)
                    .label("migration files must be self-contained"),
            );
        }
        if !self.eat_contextual("migration") {
            return Err(self.unexpected("expected `migration NNNN \"...\" { ... }` declaration"));
        }

        // Strict 4-digit ASCII source-slice validation (`0001..=9999`, rejecting `0000`, `2`, `00_02`, `0x02`).
        let ver_tok = self.peek();
        let version_span = ver_tok.span;
        let raw_slice = self
            .text
            .get(version_span.start as usize..version_span.end as usize)
            .unwrap_or("");
        let (version_raw, version_num) = match &ver_tok.kind {
            TokenKind::Int(_)
                if raw_slice.len() == 4
                    && raw_slice.bytes().all(|b| b.is_ascii_digit())
                    && raw_slice != "0000" =>
            {
                let num: u16 = raw_slice.parse().unwrap_or(0);
                self.advance();
                (raw_slice.to_string(), num)
            }
            _ => {
                return Err(Diagnostic::new(
                    format!(
                        "invalid migration version `{raw_slice}`; expected a 4-digit decimal version in `0001..=9999`"
                    ),
                    version_span,
                )
                .label("write a 4-digit version like `migration 0001 \"initial\" { ... }`"));
            }
        };

        if self.at(&TokenKind::Comma) {
            return Err(
                Diagnostic::new("unexpected `,` in migration header", self.peek().span).label(
                    format!(
                        "omit comma and colon: `migration {version_raw} \"initial\" {{ ... }}`"
                    ),
                ),
            );
        }
        let name_tok = self.peek();
        let (name, name_span) = match &name_tok.kind {
            TokenKind::Str(pieces) => {
                let sp = name_tok.span;
                let s = extract_static_string(pieces, sp)?;
                self.advance();
                (s, sp)
            }
            _ => {
                return Err(self.unexpected(
                    "expected static string literal for migration name, e.g. `migration 0001 \"init\" { ... }`",
                ));
            }
        };
        if !crate::migrate::is_valid_migration_slug(&name) {
            return Err(
                Diagnostic::new(format!("invalid migration name `{name}`"), name_span)
                    .label("migration names must match `^[a-z][a-z0-9_]*$`"),
            );
        }

        let (_, steps, _) = self.with_braces("expected `{` to open `migration` body", |p| {
            p.skip_newlines();
            let mut steps: Vec<MigrationStep> = Vec::new();
            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                steps.push(p.parse_migration_step()?);
                p.skip_newlines();
            }
            Ok(steps)
        })?;
        let decl_span = self.span_from(start);
        self.skip_newlines();
        if !self.at(&TokenKind::Eof) {
            return Err(self.unexpected(
                "migration file must contain exactly one `migration ... { ... }` block",
            ));
        }
        Ok(MigrationDecl {
            version_raw,
            version_num,
            version_span,
            name,
            name_span,
            steps,
            span: decl_span,
        })
    }

    fn parse_migration_step(&mut self) -> Parse<crate::migrate::MigrationStep> {
        use crate::migrate::{MigrationStep, MigrationStepKind};
        let start = self.peek().span;
        let kw = match &self.peek().kind {
            TokenKind::Ident(s) => s.clone(),
            _ => {
                return Err(self.unexpected("expected a migration step inside `migration { ... }`"));
            }
        };
        let kind = match kw.as_str() {
            "create" => {
                self.advance();
                if self.eat_kw(Kw::Enum) {
                    let name = self.expect_type_ident("expected `PascalCase` enum name")?;
                    let (_, variants, _) =
                        self.with_braces("expected `{` to open `create enum` body", |p| {
                            p.skip_newlines();
                            let mut variants = Vec::new();
                            while !p.at(&TokenKind::RBrace) && !p.at(&TokenKind::Eof) {
                                let v_start = p.peek().span;
                                let v_name = p.expect_type_ident(
                                    "expected `PascalCase` variant name",
                                )?;
                                if p.at(&TokenKind::LParen) {
                                    return Err(Diagnostic::new(
                                        "migration `create enum` supports unit enums only",
                                        p.peek().span,
                                    )
                                    .label("payload enums are not column-backed and do not appear in migrations"));
                                }
                                p.expect_stmt_end()?;
                                variants.push(EnumVariant {
                                    name: v_name,
                                    fields: Vec::new(),
                                    empty_parens: None,
                                    span: p.span_from(v_start),
                                });
                                p.skip_newlines();
                            }
                            Ok(variants)
                        })?;
                    MigrationStepKind::CreateEnum(EnumDecl { name, variants })
                } else if self.eat_kw(Kw::Scope) {
                    let name = self.expect_type_ident("expected `PascalCase` scope name")?;
                    let (columns, indexes) = self.parse_table_body()?;
                    MigrationStepKind::CreateScope(ScopeDecl {
                        name,
                        columns,
                        indexes,
                        policy: None,
                    })
                } else if self.eat_contextual("synced") {
                    if self.eat_contextual("entity") {
                        MigrationStepKind::CreateEntity(self.parse_entity(StorageTier::Synced)?)
                    } else if self.eat_contextual("component") {
                        MigrationStepKind::CreateComponent(
                            self.parse_component(StorageTier::Synced)?,
                        )
                    } else if self.eat_contextual("tag") {
                        MigrationStepKind::CreateTag(self.parse_tag(TagTier::Synced)?)
                    } else {
                        return Err(self.unexpected(
                            "expected `entity`, `component`, or `tag` after `create synced`",
                        ));
                    }
                } else if self.eat_contextual("server") {
                    if self.eat_contextual("entity") {
                        MigrationStepKind::CreateEntity(self.parse_entity(StorageTier::Server)?)
                    } else if self.eat_contextual("component") {
                        MigrationStepKind::CreateComponent(
                            self.parse_component(StorageTier::Server)?,
                        )
                    } else {
                        return Err(self
                            .unexpected("expected `entity` or `component` after `create server`"));
                    }
                } else {
                    return Err(self.unexpected(
                        "expected `enum`, `scope`, `synced`, or `server` after `create`",
                    ));
                }
            }
            "create_enum" => {
                return Err(Diagnostic::new("`create_enum` is not supported", start)
                    .label("use `create enum Name { ... }`"));
            }
            "create_scope" => {
                return Err(Diagnostic::new("`create_scope` is not supported", start)
                    .label("use `create scope Name { ... }`"));
            }
            "create_entity" => {
                return Err(Diagnostic::new("`create_entity` is not supported", start)
                    .label("use `create synced entity` or `create server entity`"));
            }
            "create_component" => {
                return Err(
                    Diagnostic::new("`create_component` is not supported", start)
                        .label("use `create synced component` or `create server component`"),
                );
            }
            "create_tag" => {
                return Err(Diagnostic::new("`create_tag` is not supported", start)
                    .label("use `create synced tag Name on Target`"));
            }
            "drop_enum" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` enum name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropEnum(name)
            }
            "add_enum_variant" => {
                self.advance();
                let enum_name = self.expect_type_ident("expected `PascalCase` enum name")?;
                self.expect(&TokenKind::ColonColon, "expected `::` before variant name")?;
                let variant = self.expect_type_ident("expected `PascalCase` variant name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::AddEnumVariant { enum_name, variant }
            }
            "rename_enum_variant" => {
                self.advance();
                let enum_name = self.expect_type_ident("expected `PascalCase` enum name")?;
                self.expect(&TokenKind::ColonColon, "expected `::` before variant name")?;
                let old_variant = self.expect_type_ident("expected `PascalCase` variant name")?;
                self.expect_migration_preposition("to")?;
                let new_enum = self.expect_type_ident("expected `Enum::New` after `to`")?;
                if !self.eat(&TokenKind::ColonColon) {
                    return Err(Diagnostic::new(
                        "unqualified variant name in `rename_enum_variant`",
                        new_enum.span,
                    )
                    .label(format!(
                        "qualify both variants: `rename_enum_variant {}::{} to {}::{}`",
                        enum_name.name, old_variant.name, enum_name.name, new_enum.name
                    )));
                }
                if new_enum.name != enum_name.name {
                    return Err(Diagnostic::new(
                        format!(
                            "mismatched enum name `{}` in `rename_enum_variant`",
                            new_enum.name
                        ),
                        new_enum.span,
                    )
                    .label(format!("expected `{}::...`", enum_name.name)));
                }
                let new_variant =
                    self.expect_type_ident("expected `PascalCase` new variant name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::RenameEnumVariant {
                    enum_name,
                    old_variant,
                    new_variant,
                }
            }
            "drop_enum_variant" => {
                self.advance();
                let enum_name = self.expect_type_ident("expected `PascalCase` enum name")?;
                self.expect(&TokenKind::ColonColon, "expected `::` before variant name")?;
                let old_variant = self.expect_type_ident("expected `PascalCase` variant name")?;
                let map_to = if self.at(&TokenKind::Comma) || self.at_contextual("map_to") {
                    self.expect_migration_preposition("map_to")?;
                    let target_enum =
                        self.expect_type_ident("expected `Enum::Variant` after `map_to`")?;
                    self.expect(
                        &TokenKind::ColonColon,
                        "expected `::` in `map_to Enum::New`",
                    )?;
                    let target_var =
                        self.expect_type_ident("expected `PascalCase` replacement variant name")?;
                    Some((target_enum, target_var))
                } else {
                    None
                };
                self.expect_stmt_end()?;
                MigrationStepKind::DropEnumVariant {
                    enum_name,
                    old_variant,
                    map_to,
                }
            }
            "drop_scope" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` scope name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropScope(name)
            }
            "drop_entity" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` entity name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropEntity(name)
            }
            "drop_component" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` component name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropComponent(name)
            }
            "drop_tag" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` tag name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropTag(name)
            }
            "rename_table" => {
                self.advance();
                let old = self.expect_type_ident("expected `PascalCase` existing table name")?;
                self.expect_migration_preposition("to")?;
                let new = self.expect_type_ident("expected `PascalCase` new table name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::RenameTable { old, new }
            }
            "change_tier" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect_migration_preposition("to")?;
                let to = self.parse_migration_storage_tier()?;
                self.expect_stmt_end()?;
                MigrationStepKind::ChangeTier { table, to }
            }
            "add_column" => {
                self.advance();
                let modifier = if self.at_contextual("server") {
                    self.advance();
                    ColumnModifier::Server
                } else if self.at_contextual("stamped") {
                    self.advance();
                    ColumnModifier::Stamped
                } else {
                    ColumnModifier::None
                };
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                if (self.at_contextual("server") || self.at_contextual("stamped"))
                    && self.peek_raw_at(1).kind != TokenKind::Colon
                {
                    let mod_word = match &self.peek().kind {
                        TokenKind::Ident(s) => s.clone(),
                        _ => unreachable!(),
                    };
                    return Err(Diagnostic::new(
                        format!(
                            "column modifier `{mod_word}` must appear before `{}`",
                            table.name
                        ),
                        self.peek().span,
                    )
                    .label(format!(
                        "put modifier before table: `add_column {mod_word} {}.col: Type`",
                        table.name
                    )));
                }
                let col_start = self.peek().span;
                let col_name = self.expect_ident("expected `snake_case` column name")?;
                self.expect(&TokenKind::Colon, "expected `:` after column name")?;
                let ty = self.parse_type()?;
                let default = if self.eat(&TokenKind::Eq) {
                    self.skip_newlines();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let col_span = self.span_from(col_start);
                let fill = if self.at(&TokenKind::Comma) || self.at_contextual("fill") {
                    self.expect_migration_preposition("fill")?;
                    Some(self.parse_fill_expr()?)
                } else {
                    None
                };
                self.expect_stmt_end()?;
                MigrationStepKind::AddColumn {
                    table,
                    col: ColumnDecl {
                        modifier,
                        name: col_name,
                        ty,
                        default,
                        span: col_span,
                    },
                    fill,
                }
            }
            "drop_column" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let col = self.expect_ident("expected `snake_case` column name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropColumn { table, col }
            }
            "rename_column" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let old = self.expect_ident("expected `snake_case` column name")?;
                self.expect_migration_preposition("to")?;
                let new = self.expect_ident("expected `snake_case` new column name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::RenameColumn { table, old, new }
            }
            "alter_column" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let col = self.expect_ident("expected `snake_case` column name")?;
                self.expect(&TokenKind::Colon, "expected `:` after column name")?;
                let new_ty = self.parse_type()?;
                let default = if self.eat(&TokenKind::Eq) {
                    self.skip_newlines();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let using = if self.at(&TokenKind::Comma) || self.at_contextual("using") {
                    self.expect_migration_preposition("using")?;
                    Some(self.parse_fill_expr()?)
                } else {
                    None
                };
                self.expect_stmt_end()?;
                MigrationStepKind::AlterColumn {
                    table,
                    col,
                    new_ty,
                    default,
                    using,
                }
            }
            "change_column_modifier" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let col = self.expect_ident("expected `snake_case` column name")?;
                self.expect_migration_preposition("to")?;
                let to = if self.eat_contextual("synced") {
                    ColumnModifier::None
                } else if self.eat_contextual("server") {
                    ColumnModifier::Server
                } else if self.eat_contextual("stamped") {
                    ColumnModifier::Stamped
                } else {
                    return Err(self.unexpected("expected `synced`, `server`, or `stamped`"));
                };
                self.expect_stmt_end()?;
                MigrationStepKind::ChangeColumnModifier { table, col, to }
            }
            "add_index" | "add_unique_index" => {
                let unique = kw == "add_unique_index";
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                if self.at(&TokenKind::Dot) {
                    return Err(Diagnostic::new(
                        "named indexes are not supported",
                        self.peek().span,
                    )
                    .label(format!(
                        "write `{kw} {} [col1, col2]` without an index name",
                        table.name
                    )));
                }
                let (columns, list_span) = self.parse_index_columns()?;
                self.expect_stmt_end()?;
                let name = Ident {
                    name: derive_index_name(&columns),
                    span: list_span,
                };
                MigrationStepKind::AddIndex {
                    table,
                    unique,
                    name,
                    columns,
                }
            }
            "drop_index" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                if self.at(&TokenKind::Dot) {
                    return Err(Diagnostic::new(
                        "named indexes are not supported",
                        self.peek().span,
                    )
                    .label(format!(
                        "write `drop_index {} [col1, col2]` with the index columns",
                        table.name
                    )));
                }
                let (columns, list_span) = self.parse_index_columns()?;
                self.expect_stmt_end()?;
                let name = Ident {
                    name: derive_index_name(&columns),
                    span: list_span,
                };
                MigrationStepKind::DropIndex {
                    table,
                    name,
                    columns,
                }
            }
            "set_auth" => {
                self.advance();
                let entity = self.expect_type_ident("expected `PascalCase` user entity name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::SetAuth(entity)
            }
            "drop_auth" => {
                self.advance();
                self.expect_stmt_end()?;
                MigrationStepKind::DropAuth
            }
            "backfill" => {
                self.advance();
                let body = self.parse_brace_block("expected `{` to open `backfill` body")?;
                self.expect_stmt_end()?;
                MigrationStepKind::Backfill { body }
            }
            _ => {
                return Err(
                    Diagnostic::new(format!("unknown migration operator `{kw}`"), start)
                        .label("use a valid Noon schema operator or `backfill { ... }`"),
                );
            }
        };
        Ok(MigrationStep {
            kind,
            span: self.span_from(start),
        })
    }

    fn expect_migration_preposition(&mut self, prep: &str) -> Parse<()> {
        if self.at(&TokenKind::Comma) {
            return Err(Diagnostic::new(
                format!("unexpected `,` before `{prep}`"),
                self.peek().span,
            )
            .label(format!("use `{prep}` without comma or colon")));
        }
        self.expect_contextual(prep)?;
        if self.at(&TokenKind::Colon) {
            return Err(Diagnostic::new(
                format!("unexpected `:` after `{prep}`"),
                self.peek().span,
            )
            .label(format!("use `{prep}` without comma or colon")));
        }
        Ok(())
    }

    fn parse_migration_storage_tier(&mut self) -> Parse<StorageTier> {
        if self.eat_contextual("synced") {
            Ok(StorageTier::Synced)
        } else if self.eat_contextual("server") {
            Ok(StorageTier::Server)
        } else {
            Err(self.unexpected("expected `synced` or `server`"))
        }
    }

    fn parse_fill_expr(&mut self) -> Parse<crate::migrate::FillExpr> {
        let start = self.peek().span;
        if self.at(&TokenKind::LBrace) {
            let (_, (param, body), close) =
                self.with_braces("expected `{ r => ... }` row block", |p| {
                    let mut ps = p.parse_closure_params("expected row parameter name")?;
                    if ps.len() != 1 {
                        return Err(Diagnostic::new(
                            "row expression takes exactly one parameter",
                            ps[1].span,
                        ));
                    }
                    let param = ps.remove(0);
                    let body = p.parse_expr()?;
                    p.skip_newlines();
                    Ok((param, body))
                })?;
            Ok(crate::migrate::FillExpr::RowLambda {
                param,
                body,
                span: start.to(close),
            })
        } else {
            let expr = self.parse_expr()?;
            Ok(crate::migrate::FillExpr::Pure(expr))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_ok(src: &str) -> Program {
        parse(FileId(0), src).unwrap_or_else(|errs| {
            panic!("expected parse success, got errors: {errs:#?}");
        })
    }

    #[test]
    fn parses_full_v09_screenplay_program() {
        let src = r##"
# Multi-tenant screenplay workspace
MAX_BLOCKS = 10_000

enum Role {
  Owner
  Writer
  Reader
}

enum BlockKind {
  SceneHeading
  Action
  Character
  Parenthetical
  Dialogue
  Transition
}

enum BadgeTone {
  Warning
  Pending
  Saved
}

synced entity User {
  email: String
  display_name: String
  server password_hash: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { user, u => u.id == user.id }
}

auth User

scope Screenplay {
  title: String
  stamped updated_at: Instant
}

policy Screenplay {
  allow [Action::Read] for Viewer { user, s => member?(user, s) }
  allow [Action::Insert] for Viewer
  allow [Action::Update] for Viewer { user, s => can_edit?(user, s) }
  allow [Action::Delete] for Viewer { user, s => owner?(user, s) }
  forbid [Action::Update, Action::Delete] for Any { s => s.has?(Archived) }
}

synced entity Membership {
  screenplay: Id<Screenplay>
  user: Id<User>
  role: Role

  unique index [screenplay, user]
}

policy Membership {
  allow [Action::Read] for Viewer { user, m =>
    m.user == user.id || member?(user, m.screenplay)
  }
  allow [Action::Insert, Action::Update, Action::Delete] for Viewer { user, m =>
    owner?(user, m.screenplay)
  }
}

synced entity Block in Screenplay {
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index [order_key, id]
}

synced tag Archived on Screenplay

synced component BeatNote on Block {
  summary: String
}

server component Moderation on Block {
  flag: Bool = false
  reason: String = ""
}

client tag Selected on Block

client resource EditorState {
  show_outline: Bool = true
}

server entity AuditLog {
  actor: Id<User>
  event: String
  created_at: Instant
}

predicate member?(user: Viewer, script: Screenplay) {
  Membership.all().where { m => m.screenplay == script && m.user == user.id }.any?()
}

predicate can_edit?(user: Viewer, script: Screenplay) {
  Membership.all().where { m =>
    m.screenplay == script && m.user == user.id &&
      (m.role == Role::Owner || m.role == Role::Writer)
  }.any?()
}

predicate owner?(user: Viewer, script: Screenplay) {
  Membership.all().where { m =>
    m.screenplay == script && m.user == user.id && m.role == Role::Owner
  }.any?()
}

query OrderedBlocks(script: Screenplay) {
  Block.in(script).order { b => b.order_key }
}

query Scenes(script: Screenplay) {
  OrderedBlocks(script: script).where { b => b.kind == BlockKind::SceneHeading }
}

query AnnotatedBlocks(script: Screenplay) {
  Block.in(script, with: [BeatNote]).order { b => b.order_key }
}

derive ScriptMetrics(script: Screenplay) {
  blocks = OrderedBlocks(script: script)
  scenes = Scenes(script: script)
  (scenes: scenes.length(), blocks: blocks.length())
}

function next_block_kind(kind: BlockKind) -> BlockKind {
  match kind {
    BlockKind::SceneHeading { BlockKind::Action }
    BlockKind::Character, BlockKind::Parenthetical { BlockKind::Dialogue }
    BlockKind::Transition { BlockKind::SceneHeading }
    _ { kind }
  }
}

function greet() -> String {
  "hi"
}

function next_order_key(blocks: [Block], current: Block) -> OrderKey {
  found <- false
  blocks.each { b =>
    if found { return OrderKey.between(current.order_key, b.order_key) }
    if b == current { found <- true }
  }
  OrderKey.after(current.order_key)
}

mutation UpdateBlockText(block: Block, text: String) {
  block.update!(text: text)
}

mutation SplitBlock(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
) {
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.length())
  block.update!(text: head)
  spawn Block(
    id: new_id,
    scope: block.scope,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  )
}

mutation ArchiveScreenplay(script: Screenplay) {
  script.add!(Archived)
}

server function record_audit!(actor: Id<User>, event: String) {
  spawn AuditLog(id: Id.new(), actor: actor, event: event, created_at: Instant.now())
}

server action Login(email: String, password: String) -> Result<User, AuthError>
  reveals [User.banned]
{
  norm = email.trim().to_lower()
  found = User.all().where { u => u.email == norm }.first()
  stored = found.map { u => u.password_hash }
  if !Password.verify?(password, stored) {
    if Some(u) = found {
      record_audit!(u.id, "login_failed")
    }
    return commit Error(AuthError::InvalidCredentials)
  }
  match found {
    Some(u) {
      record_audit!(u.id, "login")
      Session.create!(u)
      Ok(u)
    }
    None { Error(AuthError::InvalidCredentials) }
  }
}

client function select_only!(target: Block) {
  Selected.clear!()
  target.add!(Selected)
}

client function reset!() {
  Selected.clear!()
}

theme Paper {
  color {
    bg: Color.hex("#f6f4ef")
    surface: Color.rgb(255, 255, 255)
    ink: Color.hex("#1c1917")
    muted: Color.hex("#6b6560")
    border: Color.hex("#e2ddd5")
    accent: Color.hex("#b45309")
  }
  space {
    xs: 4px
    sm: 8px
    md: 16px
    lg: 24px
  }
  radius {
    sm: 4px
    md: 8px
  }
  font {
    ui: ["Inter", Font::SystemSans]
    script: ["Courier Prime", "Courier New", Font::Monospace]
  }
  when Media::Dark {
    color {
      bg: Color.hex("#141312")
      surface: Color.hex("#1e1c1a")
      ink: Color.hex("#f5f2eb")
    }
  }
}

page ScriptPrint {
  size: Paper::Letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
}

style Badge(tone: BadgeTone) {
  font_size: 12px
  weight: Weight::Medium
  radius: Theme.radius.sm
  pad: (y: 2px, x: Theme.space.sm)
  match tone {
    BadgeTone::Warning {
      bg: Theme.color.accent
      ink: Theme.color.surface
    }
    BadgeTone::Pending {
      bg: Theme.color.border
      ink: Theme.color.muted
    }
    BadgeTone::Saved {
      bg: Theme.color.surface
      ink: Theme.color.ink
    }
  }
}

style OutlineItem(selected: Bool) {
  border: (width: 1px, line: Line::Solid, color: Theme.color.border)
  if selected {
    bg: Theme.color.border
    ink: Theme.color.ink
  } else {
    bg: Color::Transparent
    ink: Theme.color.muted
  }
  when State::Hover, State::Focus {
    bg: Theme.color.border
    ink: Theme.color.ink
  }
  when Media::Print {
    hide: true
  }
}

route "/login" to LoginPage {
  when Route::Authenticated { goto Routes::WorkspaceHome }
}

route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Unauthenticated { goto Routes::LoginPage }
  when Route::Loading {
    P("Loading script...", pad: Theme.space.lg)
  }
  when Route::NotFound {
    P("Screenplay not found or access denied.", pad: Theme.space.lg)
  }
}

view ScriptWorkspace(script: Screenplay) {
  Main(layout: Layout::Column, width: Size::Fill, min_height: 100vh) {
    Header(layout: Layout::Row, width: Size::Fill, align: Align::Center, justify: Justify::Between, pad: (y: Theme.space.md, x: Theme.space.lg)) {
      H1(script.title)
      if script.has?(Archived) {
        Span("Archived", style: Badge(tone: BadgeTone::Warning))
      }
      Button("Archive", align_self: Align::End, on_click: { run ArchiveScreenplay(script: script) })
      Button("Reset", on_click: { reset!() })
      Spacer
    }
    Row(width: Size::Fill, grow: 1) {
      if EditorState.show_outline {
        Aside(layout: Layout::Column, width: 240px, gap: Theme.space.xs) {
          H2("SCENES")
          Scenes(script: script).each { scene =>
            Button(
              scene.text,
              width: Size::Fill,
              align: Align::Start,
              style: OutlineItem(selected: scene.has?(Selected)),
              on_click: { select_only!(scene) },
            )
          }
        }
      }
      Section(layout: Layout::Column, grow: 1) {
        AnnotatedBlocks(script: script).each(key: { b => b.id }) { block =>
          Article {
            TextArea(
              value: block.text,
              aria_label: "Block text",
              on_input: { val =>
                if val.length() > 0 {
                  run UpdateBlockText(block: block, text: val)
                }
              },
            )
          }
        }
      }
    }
  }
}

seed DemoUsers() -> (alice: User, bob: User) {
  alice = ensure User by [email] (
    email: "alice@example.com",
    display_name: "Alice",
    password_hash: Password.hash("pass"),
  )
  bob = ensure User by [id] (
    id: Id.named("bob"),
    email: "bob@example.com",
    display_name: "Bob",
    password_hash: Password.hash("pass"),
  )
  (alice: alice, bob: bob)
}
"##;
        let program = parse_ok(src);
        assert!(program.items.len() >= 30);
    }

    #[test]
    fn migration_and_foreign_idiom_hints() {
        for (src, needle) in [
            (
                "function f() -> Int {\n  let x = 1\n  x\n}\n",
                "declare locals",
            ),
            ("def foo() -> Int {\n  1\n}\n", "use `function`"),
            ("fn foo() -> Int {\n  1\n}\n", "use `function`"),
            ("client def foo() {}\n", "client function"),
            ("server fn foo() {}\n", "server function"),
            (
                "function f(x: Bool) -> Int {\n  if x {\n    1\n  } elsif x {\n    2\n  }\n}\n",
                "else if",
            ),
            (
                "function f(x: Bool) -> Int {\n  if x then 1 else 2\n}\n",
                "use `{ ... }`",
            ),
            (
                "function f(x: Bool) {\n  unless x { return }\n}\n",
                "if !...",
            ),
            (
                "function f(x: Int) -> Int {\n  case x {\n    1 { 2 }\n  }\n}\n",
                "match",
            ),
            (
                "function f(x: Int) -> Int {\n  match x {\n    when 1 { 2 }\n  }\n}\n",
                "without `when`",
            ),
            (
                "function f(x: Int) -> Int {\n  match x {\n    1 { 2 }\n    else { 3 }\n  }\n}\n",
                "_ { ... }",
            ),
            (
                "function f(a: Bool, b: Bool) -> Bool {\n  a and b\n}\n",
                "`&&`",
            ),
            (
                "function f(a: Bool, b: Bool) -> Bool {\n  a or b\n}\n",
                "`||`",
            ),
            ("function f(a: Bool) -> Bool {\n  not a\n}\n", "`!`"),
            ("H1 = 1\n", "cannot redeclare built-in name"),
            (
                "synced entity Block, in: Screenplay {\n  x: Int\n}\n",
                "omit comma and colon",
            ),
            (
                "synced tag Archived, on: Screenplay\n",
                "omit comma and colon",
            ),
            (
                "synced entity U {\n  index by_x(x)\n}\n",
                "named indexes are not supported",
            ),
            ("synced entity U {\n  index [x] unique\n}\n", "unique index"),
            ("mutation update_text(x: Int) {\n  x\n}\n", "PascalCase"),
            ("query find_items(x: Int) {\n  x\n}\n", "PascalCase"),
            (
                "policy U {\n  allow Action::Read for Viewer\n}\n",
                "wrap items in `[...]`",
            ),
            (
                "policy U {\n  forbid [Action::Read] { s => true }\n}\n",
                "for Any",
            ),
            (
                "policy U {\n  allow [Action::Read] for Any\n}\n",
                "for Viewer",
            ),
            (
                "theme T {\n  color {\n    bg: #f6f4ef\n  }\n}\n",
                "Color.hex",
            ),
            ("style S {\n  bg: #f6f4ef\n}\n", "Color.hex"),
            ("view V {\n  P(\"hi\", ink: #f6f4ef)\n}\n", "Color.hex"),
            (
                "style S {\n  hover {\n    bg: Theme.color.bg\n  }\n}\n",
                "State::Hover",
            ),
            (
                "style S, when: State::Hover {\n  bg: Theme.color.bg\n}\n",
                "nest `when",
            ),
            (
                "theme T {\n  dark {\n    bg: Color.rgb(0, 0, 0)\n  }\n}\n",
                "Media::Dark",
            ),
            (
                "theme T, when: Media::Dark {\n  color {}\n}\n",
                "nest `when",
            ),
            ("route \"/\" -> Home {}\n", "use `to` instead of `->`"),
            (
                "route \"/\" to Home {\n  loading { P(\"...\") }\n}\n",
                "Route::Loading",
            ),
            (
                "route \"/\" to Home {\n  not_found { P(\"...\") }\n}\n",
                "Route::NotFound",
            ),
            (
                "route \"/\" to Home {\n  authenticated: Routes::Home\n}\n",
                "Route::Authenticated",
            ),
            ("view V {\n  button(\"hi\")\n}\n", "use `Button`"),
            (
                "view V {\n  Textarea(value: \"a\", aria_label: \"b\")\n}\n",
                "use `TextArea`",
            ),
            ("view V {\n  P(\"hi\", when: true)\n}\n", "if cond"),
            (
                "view V {\n  Button(\"Go\", on_click: run Save())\n}\n",
                "wrap event handler",
            ),
            (
                "function f(ok: Bool) {\n  return if ok\n}\n",
                "expected `{`",
            ),
            (
                "function f(ok: Bool) {\n  x = 1 if ok\n}\n",
                "postfix `if`/`unless`",
            ),
            (
                "function f(xs: [Int]) {\n  each xs { x => x }\n}\n",
                "collection.each",
            ),
            (
                "view V {\n  every Block { b => P(b.text) }\n}\n",
                "define a `query`",
            ),
            ("seed S() {\n  apply DemoUsers()\n}\n", "run DemoUsers()"),
            (
                "client function f() {\n  navigate(Routes::Home)\n}\n",
                "goto Routes::...",
            ),
            (
                "seed S() {\n  ensure User(by: email, email: \"a\")\n}\n",
                "ensure User by [col]",
            ),
            (
                "function f(a: Int) {\n  x = (1, 2)\n}\n",
                "positional tuples",
            ),
            (
                "function f(x: Option<Int>) {\n  if Some(v) = x { v } else { 0 }\n}\n",
                "use `match`",
            ),
            (
                "function f(x: Int) {\n  if _ = x { 1 }\n}\n",
                "omit `if _ =`",
            ),
            (
                "function f(x: Int) {\n  if y = x { 1 }\n}\n",
                "or `==` to compare",
            ),
            ("local tag Selected on Block\n", "client tag"),
            (
                "local resource State {\n  x: Bool = true\n}\n",
                "client resource",
            ),
            ("local function reset() {}\n", "client function"),
        ] {
            let errs = parse(FileId(0), src).unwrap_err();
            let label = errs[0].label.as_deref().unwrap_or("");
            assert!(
                label.contains(needle) || errs[0].message.contains(needle),
                "for `{src}` got diag: {:?}",
                errs[0]
            );
        }
    }

    #[test]
    fn parser_edge_cases_and_disambiguations() {
        let src = r#"
function edge_cases(xs: [Int], opt: Option<Int>, ok: Bool, n: Int, m: MatchObj) -> Int {
  # Locals with former/foreign keywords work cleanly
  not = true
  case = 1
  def = 2
  fn = 3
  continue = 4
  goto = 5
  color = 6
  space = 7
  radius = 8
  font = 9
  x = not ? case + def + fn + continue + goto + color + space + radius + font : 0

  # `m.end` works inside nested blocks
  if ok {
    y = m.end
    _ = y
  }

  # `return if ...` parses as return of if-expression
  if !ok {
    return if n > 0 { 1 } else { 2 }
  }

  # `if!ok`, `return!ok`, `true? 1 : 2`, `TypeIdent < 10`
  if!ok { return 0 }
  _ = true? 1 : 2
  _ = Foo < 10

  # Trailing closure vs `if` body disambiguation
  if q.any?() {
    _ = 1
  }
  if xs.any? { a => a > 0 } {
    _ = 2
  }
  if Some(u) = User.all().where { u => u.email == "a" }.first() {
    _ = u
  }

  # Discard parameters `{ _, _ => ... }`
  _ = xs.map { _ => 1 }

  # Modulo vs `%` dimension
  _ = 10% 3
  _ = 10% -3
  _ = n%2 == 0

  # `goto` vs `goto(x)` function call
  _ = goto(1)

  # Compact single-line match
  z = match n { 1 { 10 } _ { 20 } }
  x + z
}

view NamespaceEdge(script: Screenplay, wide: Bool, n: Int) {
  Main(width: wide ? 100% : 50%, pad: (x: 10%, y: 5%)) {
    Button("Ok", disabled: n%2 == 0, on_click: { goto Routes::Home })
    Form(script: script)
      .each { f => P(f.title) }
    Article
      .all()
      .each { a => P(a.title) }
    Article {
      P("Inside HTML article")
    }
  }
}
"#;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 2);
    }

    #[test]
    fn parses_v09_migration_dsl() {
        let mig = r#"
migration 0001 "init" {
  create enum Role {
    Owner
    Writer
  }
  create scope Screenplay {
    title: String
  }
  create synced entity Block in Screenplay {
    order_key: OrderKey
    index [order_key, id]
  }
  create synced component BeatNote on Block {
    summary: String
  }
  create synced tag Archived on Screenplay
  add_column server Screenplay.secret: String fill ""
  add_column stamped Screenplay.updated_at: Instant fill { r => r.id }
  alter_column Block.order_key: OrderKey using { r => r.order_key }
  rename_enum_variant Role::Writer to Role::Author
  drop_enum_variant Role::Author map_to Role::Owner
  rename_table Block to Line
  change_tier Line to server
  rename_column Line.order_key to sort_key
  change_column_modifier Screenplay.secret to synced
  add_index Line [sort_key]
  add_unique_index Line [sort_key, id]
  drop_index Line [sort_key]
  backfill {
    x <- 0
    x <- x + 1
  }
}
"#;
        let decl = parse_migration(FileId(0), mig).expect("migration should parse");
        assert_eq!(decl.version_raw, "0001");
        assert_eq!(decl.name, "init");
        assert_eq!(decl.steps.len(), 18);
    }

    #[test]
    fn excessive_nesting_returns_diagnostic_instead_of_overflow() {
        let deep_expr = format!(
            "function f() -> Int {{\n  {}1{}\n}}\n",
            "(".repeat(MAX_PARSE_DEPTH + 16),
            ")".repeat(MAX_PARSE_DEPTH + 16)
        );
        let err = parse(FileId(0), &deep_expr).unwrap_err();
        assert!(
            err.iter().any(|d| d.message.contains("nesting depth")),
            "expected nesting depth diagnostic, got {err:?}"
        );

        let deep_type = format!(
            "function f(x: {}Int{}) -> Int {{\n  1\n}}\n",
            "Option<".repeat(MAX_PARSE_DEPTH + 16),
            ">".repeat(MAX_PARSE_DEPTH + 16)
        );
        let err2 = parse(FileId(0), &deep_type).unwrap_err();
        assert!(
            err2.iter().any(|d| d.message.contains("nesting depth")),
            "expected nesting depth diagnostic, got {err2:?}"
        );
    }
}
