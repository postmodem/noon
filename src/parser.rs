//! Hand-written recursive-descent parser for Noon (`.noon`).

use crate::ast::*;
use crate::diag::Diagnostic;
use crate::lexer::{self, Kw, MAX_SAFE_INT, StrPiece, Token, TokenKind};
use crate::source::{FileId, Span};

type Parse<T> = Result<T, Diagnostic>;

pub fn parse(file: FileId, text: &str) -> Result<Program, Vec<Diagnostic>> {
    let tokens = lexer::lex(file, text)?;
    let mut parser = Parser::new(file, &tokens);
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
    tokens: &'a [Token],
    pos: usize,
    in_view: bool,
    allow_method_block: bool,
    depth: usize,
    errors: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    fn new(file: FileId, tokens: &'a [Token]) -> Parser<'a> {
        Parser {
            file,
            tokens,
            pos: 0,
            in_view: false,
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

    fn peek(&self) -> &'a Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_at(&self, offset: usize) -> &'a Token {
        self.tokens
            .get(self.pos + offset)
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
            self.advance();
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
        match self.peek().kind {
            TokenKind::Newline => {
                self.skip_newlines();
                Ok(())
            }
            TokenKind::Eof
            | TokenKind::InterpEnd
            | TokenKind::Kw(Kw::End | Kw::Else | Kw::Elsif | Kw::When) => Ok(()),
            _ => Err(self.unexpected("expected a newline or `end`")),
        }
    }

    fn unexpected(&self, expected: &str) -> Diagnostic {
        let tok = self.peek();
        let found = describe_token(&tok.kind);
        Diagnostic::new(format!("unexpected {found}"), tok.span).label(expected)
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
                // Consume the misplaced `require` line cleanly for recovery.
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
                | Kw::Def
                | Kw::Derive
                | Kw::Enum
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
                        | "action"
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
            TokenKind::Kw(Kw::Def) => ItemKind::Def(self.parse_def(false)?),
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
                        .label("write `bootstrap seed Name ... end`"));
                    }
                    ItemKind::Seed(self.parse_seed(true)?)
                }
                "action" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(
                        "`action` must be declared with `server action`",
                        span,
                    )
                    .label("write `server action Name ... end`"));
                }
                "fn" | "function" => {
                    let span = self.peek().span;
                    return Err(Diagnostic::new(format!("unexpected `{s}`"), span)
                        .label("use `def` to declare a function"));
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
        } else if self.at_contextual("action") {
            if tier == StorageTier::Server {
                self.advance();
                Ok(ItemKind::ServerAction(self.parse_server_action()?))
            } else {
                let span = self.peek().span;
                Err(
                    Diagnostic::new("`action` must be declared with `server action`", span)
                        .label("write `server action Name ... end`"),
                )
            }
        } else {
            let expected = match tier {
                StorageTier::Synced => "expected `entity`, `component`, or `tag` after `synced`",
                StorageTier::Server => "expected `entity`, `component`, or `action` after `server`",
            };
            Err(self.unexpected(expected))
        }
    }

    fn parse_client_item(&mut self) -> Parse<ItemKind> {
        if self.eat_contextual("tag") {
            Ok(ItemKind::Tag(self.parse_tag(TagTier::Client)?))
        } else if self.eat_contextual("resource") {
            Ok(ItemKind::ClientResource(self.parse_client_resource()?))
        } else if self.at_kw(Kw::Def) {
            Ok(ItemKind::Def(self.parse_def(true)?))
        } else if self.at_contextual("action") {
            let span = self.peek().span;
            Err(
                Diagnostic::new("`action` must be declared with `server action`", span)
                    .label("write `server action Name ... end`"),
            )
        } else {
            Err(self.unexpected("expected `tag`, `resource`, or `def` after `client`"))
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
            TokenKind::Kw(Kw::Def) => Diagnostic::new(
                "`local def` is not supported",
                local_span.to(self.peek().span),
            )
            .label("use `client def` instead"),
            _ => Diagnostic::new("unexpected `local`", local_span)
                .label("use `client tag`, `client resource`, or `client def`"),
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
        let value = self.parse_expr()?;
        self.expect_stmt_end()?;
        Ok(ConstDecl { name, ty, value })
    }

    fn parse_enum(&mut self) -> Parse<EnumDecl> {
        self.expect_kw(Kw::Enum)?;
        let name = self.expect_type_ident("expected `PascalCase` enum name")?;
        self.skip_newlines();
        let mut variants = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            let v_start = self.peek().span;
            let v_name = self.expect_type_ident("expected `PascalCase` variant name")?;
            let (fields, empty_parens) = if self.at(&TokenKind::LParen) {
                let lparen = self.advance().span;
                let mut fs = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    let f_start = self.peek().span;
                    let f_name = self.expect_ident("expected `snake_case` field name")?;
                    self.expect(&TokenKind::Colon, "expected `:` after field name")?;
                    let ty = self.parse_type()?;
                    let default = if self.eat(&TokenKind::Eq) {
                        Some(self.parse_expr()?)
                    } else {
                        None
                    };
                    fs.push(FieldDecl {
                        name: f_name,
                        ty,
                        default,
                        span: self.span_from(f_start),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let rparen =
                    self.expect(&TokenKind::RParen, "expected `)` after variant fields")?;
                let ep = if fs.is_empty() {
                    Some(lparen.to(rparen))
                } else {
                    None
                };
                (fs, ep)
            } else {
                (Vec::new(), None)
            };
            self.expect_stmt_end()?;
            variants.push(EnumVariant {
                name: v_name,
                fields,
                empty_parens,
                span: self.span_from(v_start),
            });
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(EnumDecl { name, variants })
    }

    fn parse_struct(&mut self) -> Parse<StructDecl> {
        self.expect_kw(Kw::Struct)?;
        let name = self.expect_type_ident("expected `PascalCase` struct name")?;
        self.skip_newlines();
        let mut fields = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            fields.push(self.parse_field_decl()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(StructDecl { name, fields })
    }

    fn parse_field_decl(&mut self) -> Parse<FieldDecl> {
        let start = self.peek().span;
        let name = self.expect_ident("expected `snake_case` field name")?;
        self.expect(&TokenKind::Colon, "expected `:` after field name")?;
        let ty = self.parse_type()?;
        let default = if self.eat(&TokenKind::Eq) {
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
        let scope = if self.eat(&TokenKind::Comma) {
            self.expect_contextual("in")?;
            self.expect(&TokenKind::Colon, "expected `:` after `in`")?;
            Some(self.expect_type_ident("expected `PascalCase` scope name after `in:`")?)
        } else if self.at_contextual("in") {
            return Err(Diagnostic::new(
                "expected `, in: Scope` in scoped entity header",
                self.peek().span,
            )
            .label(format!("write `synced entity {}, in: Scope`", name.name)));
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
        let target = if self.eat(&TokenKind::Comma) {
            self.expect_contextual("on")?;
            self.expect(&TokenKind::Colon, "expected `:` after `on`")?;
            self.expect_type_ident("expected `PascalCase` target name after `on:`")?
        } else if self.at_contextual("on") {
            let tier_kw = match tier {
                StorageTier::Synced => "synced",
                StorageTier::Server => "server",
            };
            return Err(Diagnostic::new(
                "expected `, on: Target` in component header",
                self.peek().span,
            )
            .label(format!(
                "write `{tier_kw} component {}, on: Target`",
                name.name
            )));
        } else {
            return Err(self.unexpected("expected `, on: Target` after component name"));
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
        let target = if self.eat(&TokenKind::Comma) {
            self.expect_contextual("on")?;
            self.expect(&TokenKind::Colon, "expected `:` after `on`")?;
            self.expect_type_ident("expected `PascalCase` target name after `on:`")?
        } else if self.at_contextual("on") {
            let tier_kw = match tier {
                TagTier::Synced => "synced",
                TagTier::Client => "client",
            };
            return Err(
                Diagnostic::new("expected `, on: Target` in tag header", self.peek().span)
                    .label(format!("write `{tier_kw} tag {}, on: Target`", name.name)),
            );
        } else {
            return Err(self.unexpected("expected `, on: Target` after tag name"));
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
        self.skip_newlines();
        let mut fields = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            fields.push(self.parse_field_decl()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(ClientResourceDecl { name, fields })
    }

    fn parse_table_body(&mut self) -> Parse<(Vec<ColumnDecl>, Vec<IndexDecl>)> {
        self.skip_newlines();
        let mut columns = Vec::new();
        let mut indexes = Vec::new();

        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            if self.at_kw(Kw::Policy) {
                return Err(Diagnostic::new(
                    "nested `policy` blocks are not supported",
                    self.peek().span,
                )
                .label("write a top-level `policy Target ... end` declaration instead"));
            } else if self.at_contextual("unique") && self.peek_at(1).kind != TokenKind::Colon {
                let start = self.advance().span;
                indexes.push(self.parse_index_decl(true, Some(start))?);
            } else if self.at_contextual("index") && self.peek_at(1).kind != TokenKind::Colon {
                indexes.push(self.parse_index_decl(false, None)?);
            } else {
                columns.push(self.parse_column_decl()?);
            }
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok((columns, indexes))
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

    fn parse_index_decl(&mut self, unique: bool, unique_start: Option<Span>) -> Parse<IndexDecl> {
        let idx_span = self.expect_contextual("index")?;
        let start = unique_start.unwrap_or(idx_span);
        let name = self.expect_ident("expected `snake_case` index name")?;
        self.expect(&TokenKind::LParen, "expected `(` after index name")?;
        let mut columns = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            columns.push(self.expect_ident("expected column name in index")?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "expected `)` after index columns")?;
        if !unique && self.at_contextual("unique") {
            return Err(Diagnostic::new(
                "trailing `unique` on `index` is not supported",
                self.peek().span,
            )
            .label(format!("write `unique index {}(...)` instead", name.name)));
        }
        self.expect_stmt_end()?;
        Ok(IndexDecl {
            name,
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
                    .label("write a top-level `policy Target ... end` declaration"),
            );
        }
        let target = self.expect_type_ident("expected `PascalCase` policy target name")?;
        self.skip_newlines();
        let mut rules = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            rules.push(self.parse_policy_rule()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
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

        let mut actions = Vec::new();
        let mut action_spans = Vec::new();
        let mut action_empty_parens = Vec::new();
        let (first_action, first_span, first_ep) = self.parse_policy_action()?;
        actions.push(first_action);
        action_spans.push(first_span);
        action_empty_parens.push(first_ep);

        let mut has_for_clause = false;
        while self.eat(&TokenKind::Comma) {
            if self.at_contextual("for") && self.peek_at(1).kind == TokenKind::Colon {
                has_for_clause = true;
                break;
            }
            let (action, span, ep) = self.parse_policy_action()?;
            actions.push(action);
            action_spans.push(span);
            action_empty_parens.push(ep);
        }

        let audience = if has_for_clause {
            self.advance(); // 'for'
            self.advance(); // ':'
            match &self.peek().kind {
                TokenKind::TypeIdent(s) if s == "Viewer" => {
                    self.advance();
                    PolicyAudience::User
                }
                TokenKind::TypeIdent(s) if s == "Public" => {
                    self.advance();
                    PolicyAudience::Public
                }
                TokenKind::Ident(s) if s == "user" => {
                    return Err(Diagnostic::new(
                        "unexpected `user` in `policy` principal",
                        self.peek().span,
                    )
                    .label("use `for: Viewer` instead of `for: user`"));
                }
                TokenKind::Ident(s) if s == "public" => {
                    return Err(Diagnostic::new(
                        "unexpected `public` in `policy` principal",
                        self.peek().span,
                    )
                    .label("use `for: Public` instead of `for: public`"));
                }
                _ => {
                    return Err(self.unexpected("expected `Viewer` or `Public` after `for:`"));
                }
            }
        } else if self.at_contextual("for") {
            return Err(Diagnostic::new(
                "expected `, for: Viewer` or `, for: Public`",
                self.peek().span,
            )
            .label(
                "write `allow Action::Read, for: Viewer do |user, row| ... end` or `, for: Public`",
            ));
        } else {
            PolicyAudience::Any
        };

        if self.at_kw(Kw::When) {
            return Err(Diagnostic::new(
                "`when` clauses in `policy` are not supported",
                self.peek().span,
            )
            .label("use `do |user, row| ... end` or `do |row| ... end`"));
        }

        let (has_do, params, condition) = if self.eat_kw(Kw::Do) {
            let mut params = Vec::new();
            if self.eat(&TokenKind::Pipe) {
                while !self.at(&TokenKind::Pipe) && !self.at(&TokenKind::Eof) {
                    params.push(self.expect_ident("expected `snake_case` policy parameter name")?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::Pipe, "expected closing `|`")?;
            }
            self.skip_newlines();
            let expr = self.parse_expr()?;
            self.skip_newlines();
            self.expect_kw(Kw::End)?;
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
            has_do,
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
                "expected `State::*` or `Media::*` condition after `when:`",
            )?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(conds)
    }

    fn parse_params(&mut self) -> Parse<(Vec<Param>, Option<Span>)> {
        let lparen = self.expect(&TokenKind::LParen, "expected `(`")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let p_start = self.peek().span;
            let name = self.expect_ident("expected `snake_case` parameter name")?;
            self.expect(&TokenKind::Colon, "expected `:` after parameter name")?;
            let ty = self.parse_type()?;
            params.push(Param {
                name,
                ty,
                span: self.span_from(p_start),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let rparen = self.expect(&TokenKind::RParen, "expected `)` after parameters")?;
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
        let (params, empty_parens) = self.parse_optional_params()?;
        self.expect(&TokenKind::Arrow, "expected `-> Bool` on `predicate`")?;
        let ret = self.parse_type()?;
        self.reject_reveals_clause()?;
        let body = self.parse_block_until_end()?;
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
        let (params, empty_parens) = self.parse_optional_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_block_until_end()?;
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
        let (params, empty_parens) = self.parse_optional_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        self.skip_newlines();
        if self.at_kw(Kw::Policy) {
            return Err(Diagnostic::new(
                "nested `policy` blocks are not supported",
                self.peek().span,
            )
            .label(format!(
                "write a top-level `policy {} ... end` declaration instead",
                name.name
            )));
        }
        let body = self.parse_block_until_end()?;
        Ok(QueryDecl {
            name,
            params,
            empty_parens,
            ret,
            policy: None,
            body,
        })
    }

    fn parse_def(&mut self, client: bool) -> Parse<DefDecl> {
        self.expect_kw(Kw::Def)?;
        let name = self.expect_ident("expected `snake_case` function name")?;
        let (params, empty_parens) = self.parse_optional_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_block_until_end()?;
        Ok(DefDecl {
            client,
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
        let (params, empty_parens) = self.parse_optional_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        let body = self.parse_block_until_end()?;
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
        let (params, empty_parens) = self.parse_optional_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let reveals = if self.at_reveals_clause() {
            Some(self.parse_reveals_clause()?)
        } else {
            None
        };
        self.skip_newlines();
        if self.at_kw(Kw::Policy) {
            return Err(Diagnostic::new(
                "nested `policy` blocks are not supported",
                self.peek().span,
            )
            .label(format!(
                "write a top-level `policy {} ... end` declaration instead",
                name.name
            )));
        }
        let body = self.parse_block_until_end()?;
        Ok(ServerActionDecl {
            name,
            params,
            empty_parens,
            ret,
            reveals,
            body,
        })
    }

    /// Whether the next tokens start `, reveals:`.
    fn at_reveals_clause(&self) -> bool {
        self.at(&TokenKind::Comma)
            && matches!(&self.peek_at(1).kind, TokenKind::Ident(s) if s == "reveals")
            && self.peek_at(2).kind == TokenKind::Colon
    }

    /// `, reveals: [Table, Table.column, ...]` (the comma included).
    fn parse_reveals_clause(&mut self) -> Parse<RevealsClause> {
        self.expect(&TokenKind::Comma, "expected `,`")?;
        let start = self.expect_contextual("reveals")?;
        self.expect(&TokenKind::Colon, "expected `:` after `reveals`")?;
        if !self.at(&TokenKind::LBracket) {
            return Err(self.unexpected("write the entries as a list: `reveals: [Table.column]`"));
        }
        self.advance();
        let mut entries = Vec::new();
        while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
            let table =
                self.expect_type_ident("expected `Table` or `Table.column` in `reveals:`")?;
            let column = if self.eat(&TokenKind::Dot) {
                Some(self.expect_ident("expected a `snake_case` column name after `.`")?)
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
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let close = self.expect(
            &TokenKind::RBracket,
            "expected `]` after `reveals:` entries",
        )?;
        let span = start.to(close);
        if entries.is_empty() {
            return Err(Diagnostic::new("`reveals:` lists no entries", span)
                .label("name a `server` column or table, or remove the clause"));
        }
        Ok(RevealsClause { entries, span })
    }

    /// Reports and skips a `reveals:` clause on a declaration other than a
    /// `server action`.
    fn reject_reveals_clause(&mut self) -> Parse<()> {
        if self.at_reveals_clause() {
            let start = self.peek().span;
            let span = match self.parse_reveals_clause() {
                Ok(clause) => clause.span,
                Err(_) => {
                    let mut end = self.peek().span;
                    while !self.at(&TokenKind::Newline)
                        && !self.at(&TokenKind::Eof)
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
                Diagnostic::new("`reveals:` is only valid on a `server action`", span)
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
        let (params, empty_parens) = if self.at(&TokenKind::LParen) {
            let lparen = self.expect(&TokenKind::LParen, "expected `(`")?;
            let mut params = Vec::new();
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                let p_start = self.peek().span;
                let pname = self.expect_ident("expected `snake_case` parameter name")?;
                self.expect(&TokenKind::Colon, "expected `:` after parameter name")?;
                let ty = self.parse_type()?;
                let default = if self.eat(&TokenKind::Eq) {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                params.push(SeedParam {
                    name: pname,
                    ty,
                    default,
                    span: self.span_from(p_start),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let rparen = self.expect(&TokenKind::RParen, "expected `)` after parameters")?;
            let ep = if params.is_empty() {
                Some(lparen.to(rparen))
            } else {
                None
            };
            (params, ep)
        } else {
            (Vec::new(), None)
        };
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.reject_reveals_clause()?;
        self.skip_newlines();
        let body = self.parse_block_until_end()?;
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
        let when = if self.eat(&TokenKind::Comma) {
            self.expect_kw(Kw::When)?;
            self.expect(&TokenKind::Colon, "expected `:` after `when`")?;
            self.parse_overlay_conds()?
        } else {
            Vec::new()
        };
        self.skip_newlines();
        let mut sections = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            let s_start = self.peek().span;
            let kind = if self.eat_contextual("color") {
                ThemeSectionKind::Color
            } else if self.at_contextual("dark") {
                return Err(Diagnostic::new(
                    "nested `dark` section in `theme` is not supported",
                    self.peek().span,
                )
                .label(format!(
                    "use a top-level `theme {}, when: Media::Dark` declaration",
                    name.name
                )));
            } else if self.eat_contextual("space") {
                ThemeSectionKind::Space
            } else if self.eat_contextual("radius") {
                ThemeSectionKind::Radius
            } else if self.eat_contextual("font") {
                ThemeSectionKind::Font
            } else {
                return Err(self.unexpected(
                    "expected `color`, `space`, `radius`, or `font` section in `theme`",
                ));
            };
            self.skip_newlines();
            let mut entries = Vec::new();
            while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
                let e_start = self.peek().span;
                let e_name = self.expect_ident("expected `snake_case` token name")?;
                let colon_span = self.expect(&TokenKind::Colon, "expected `:` after token name")?;
                let value = match kind {
                    ThemeSectionKind::Color | ThemeSectionKind::Dark => {
                        if matches!(
                            self.peek().kind,
                            TokenKind::Newline | TokenKind::Kw(Kw::End) | TokenKind::Eof
                        ) {
                            return Err(Diagnostic::new(
                                "missing color value after `:`",
                                colon_span,
                            )
                            .label("`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color(r, g, b)`"));
                        }
                        ThemeValue::ColorExpr(self.parse_expr()?)
                    }
                    ThemeSectionKind::Space | ThemeSectionKind::Radius => {
                        let tok = self.peek();
                        if let TokenKind::Dim { value, raw, unit } = &tok.kind {
                            let span = tok.span;
                            let dim = DimLit {
                                value: *value,
                                raw: raw.clone(),
                                unit: *unit,
                            };
                            self.advance();
                            ThemeValue::Dim(dim, span)
                        } else {
                            return Err(self
                                .unexpected("expected dimension literal such as `8px` or `1rem`"));
                        }
                    }
                    ThemeSectionKind::Font => {
                        let mut stack = Vec::new();
                        loop {
                            let tok = self.peek();
                            match &tok.kind {
                                TokenKind::Str(pieces) => {
                                    let span = tok.span;
                                    let family = extract_static_string(pieces, span)?;
                                    self.advance();
                                    stack.push(FontItem::Family(family, span));
                                }
                                TokenKind::TypeIdent(_) => {
                                    let ev = self.parse_enum_variant_ref(
                                        "expected `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, or `Font::Monospace`",
                                    )?;
                                    stack.push(FontItem::EnumVariant(ev));
                                }
                                TokenKind::Ident(g) => {
                                    let span = tok.span;
                                    let g = g.clone();
                                    self.advance();
                                    stack.push(FontItem::Generic(Ident { name: g, span }));
                                }
                                _ => {
                                    return Err(self.unexpected(
                                        "expected quoted font family or `Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, `Font::Monospace`",
                                    ));
                                }
                            }
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        ThemeValue::FontStack(stack)
                    }
                };
                self.expect_stmt_end()?;
                entries.push(ThemeEntry {
                    name: e_name,
                    value,
                    span: self.span_from(e_start),
                });
                self.skip_newlines();
            }
            self.expect_kw(Kw::End)?;
            sections.push(ThemeSection {
                kind,
                entries,
                span: self.span_from(s_start),
            });
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(ThemeDecl {
            name,
            when,
            sections,
        })
    }

    fn parse_page(&mut self) -> Parse<PageDecl> {
        self.expect_contextual("page")?;
        let name = self.expect_type_ident("expected `PascalCase` page name")?;
        self.skip_newlines();
        let mut props = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            props.push(self.parse_style_prop()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(PageDecl { name, props })
    }

    fn parse_style(&mut self) -> Parse<StyleDecl> {
        self.expect_kw(Kw::Style)?;
        let name = self.expect_type_ident("expected `PascalCase` style name")?;
        let (params, empty_parens) = self.parse_optional_params()?;
        let when = if self.eat(&TokenKind::Comma) {
            self.expect_kw(Kw::When)?;
            self.expect(&TokenKind::Colon, "expected `:` after `when`")?;
            self.parse_overlay_conds()?
        } else {
            Vec::new()
        };
        self.skip_newlines();
        let entries = self.parse_style_entries(&name.name, false)?;
        self.expect_kw(Kw::End)?;
        Ok(StyleDecl {
            name,
            params,
            empty_parens,
            when,
            entries,
        })
    }

    fn parse_style_entries(
        &mut self,
        style_name: &str,
        stop_at_arm: bool,
    ) -> Parse<Vec<StyleEntry>> {
        let mut entries = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            if stop_at_arm && (self.at_kw(Kw::When) || self.at_kw(Kw::Else)) {
                break;
            }
            if self.at_kw(Kw::Case) {
                entries.push(self.parse_style_case(style_name)?);
            } else if let Some((kw_name, suggested)) = self.peek_nested_style_state() {
                return Err(Diagnostic::new(
                    format!("nested `{kw_name}` block in `style` is not supported"),
                    self.peek().span,
                )
                .label(format!(
                    "use a top-level `style {style_name}, when: {suggested}` declaration"
                )));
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

    fn parse_style_case(&mut self, style_name: &str) -> Parse<StyleEntry> {
        let start = self.expect_kw(Kw::Case)?;
        let subject = self.parse_expr()?;
        self.skip_newlines();
        let mut arms = Vec::new();
        while self.at_kw(Kw::When) {
            let a_start = self.advance().span;
            let patterns = self.parse_pattern_list()?;
            let entries = if self.eat_kw(Kw::Then) {
                vec![StyleEntry::Prop(self.parse_style_prop()?)]
            } else {
                self.expect(
                    &TokenKind::Newline,
                    "expected newline or `then` after `when` pattern",
                )?;
                self.skip_newlines();
                self.parse_style_entries(style_name, true)?
            };
            arms.push(StyleCaseArm {
                patterns,
                entries,
                span: self.span_from(a_start),
            });
            self.skip_newlines();
        }
        let else_entries = if self.eat_kw(Kw::Else) {
            self.skip_newlines();
            Some(self.parse_style_entries(style_name, true)?)
        } else {
            None
        };
        self.expect_kw(Kw::End)?;
        Ok(StyleEntry::Case {
            subject,
            arms,
            else_entries,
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
                TokenKind::Newline | TokenKind::Kw(Kw::End | Kw::When | Kw::Else) | TokenKind::Eof
            )
        {
            return Err(Diagnostic::new("missing color value after `:`", colon_span)
                .label("`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color(r, g, b)`"));
        }
        let value = self.parse_expr()?;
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
        self.expect(&TokenKind::Arrow, "expected `->` after route path")?;
        let view = self.expect_type_ident("expected `PascalCase` view name after `->`")?;
        let (params, empty_parens) = self.parse_optional_params()?;
        self.skip_newlines();

        let mut loading = None;
        let mut not_found = None;
        let mut auth_gates = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            if self.eat_contextual("loading") {
                if loading.is_some() {
                    return Err(Diagnostic::new(
                        "duplicate `loading` block",
                        self.prev_span(),
                    ));
                }
                let prev = self.in_view;
                self.in_view = true;
                let block = self.parse_block_until_end();
                self.in_view = prev;
                loading = Some(block?);
            } else if self.eat_contextual("not_found") {
                if not_found.is_some() {
                    return Err(Diagnostic::new(
                        "duplicate `not_found` block",
                        self.prev_span(),
                    ));
                }
                let prev = self.in_view;
                self.in_view = true;
                let block = self.parse_block_until_end();
                self.in_view = prev;
                not_found = Some(block?);
            } else if (self.at_contextual("unauthenticated") || self.at_contextual("authenticated"))
                && self.peek_at(1).kind == TokenKind::Colon
            {
                let g_start = self.peek().span;
                let kind = if self.eat_contextual("unauthenticated") {
                    RouteAuthGateKind::Unauthenticated
                } else {
                    self.advance();
                    RouteAuthGateKind::Authenticated
                };
                self.expect(&TokenKind::Colon, "expected `:` after route auth gate")?;
                let target = self.parse_expr()?;
                self.expect_stmt_end()?;
                auth_gates.push(RouteAuthGate {
                    kind,
                    target,
                    span: self.span_from(g_start),
                });
            } else {
                return Err(self.unexpected(
                    "expected `loading`, `not_found`, `unauthenticated:`, or `authenticated:` in `route`",
                ));
            }
            self.skip_newlines();
        }
        let end_span = self.expect_kw(Kw::End)?;
        let loading = loading.ok_or_else(|| {
            Diagnostic::new("missing `loading` block in `route`", end_span)
                .label("add `loading ... end` to handle client navigation")
        })?;
        let not_found = not_found.ok_or_else(|| {
            Diagnostic::new("missing `not_found` block in `route`", end_span)
                .label("add `not_found ... end` to handle missing or unauthorized loads")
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
        let prev = self.in_view;
        self.in_view = true;
        let body = self.parse_block_until_end();
        self.in_view = prev;
        Ok(ViewDecl {
            name,
            params,
            empty_parens,
            body: body?,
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
                    while !self.at(&TokenKind::Gt) && !self.at(&TokenKind::Eof) {
                        args.push(self.parse_type()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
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
                self.advance();
                let inner = self.parse_type()?;
                self.expect(&TokenKind::RBracket, "expected `]` to close list type")?;
                TypeKind::List(Box::new(inner))
            }
            TokenKind::LParen => {
                self.advance();
                let mut fields = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    let f_name = self.expect_ident("expected `snake_case` tuple field name")?;
                    self.expect(&TokenKind::Colon, "expected `:` in named tuple type")?;
                    let f_ty = self.parse_type()?;
                    fields.push((f_name, f_ty));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "expected `)` to close tuple type")?;
                TypeKind::NamedTuple(fields)
            }
            _ => return Err(self.unexpected("expected a type name")),
        };
        Ok(TypeExpr {
            kind,
            span: self.span_from(start),
        })
    }

    fn parse_block_until_end(&mut self) -> Parse<Block> {
        let block = self.parse_block_body()?;
        self.expect_kw(Kw::End)?;
        Ok(block)
    }

    fn parse_block_body(&mut self) -> Parse<Block> {
        self.with_depth(|p| p.parse_block_body_inner())
    }

    fn parse_block_body_inner(&mut self) -> Parse<Block> {
        self.skip_newlines();
        let start = self.peek().span;
        let mut stmts = Vec::new();
        while !matches!(
            self.peek().kind,
            TokenKind::Kw(Kw::End | Kw::Else | Kw::Elsif | Kw::When)
                | TokenKind::Eof
                | TokenKind::InterpEnd
        ) {
            stmts.push(self.parse_stmt()?);
            self.skip_newlines();
        }
        let span = if stmts.is_empty() {
            start
        } else {
            stmts.first().unwrap().span.to(stmts.last().unwrap().span)
        };
        Ok(Block { stmts, span })
    }

    fn parse_stmt(&mut self) -> Parse<Stmt> {
        let start = self.peek().span;

        // Foreign-idiom & 0.1 migration statement starters.
        if let TokenKind::Ident(s) = &self.peek().kind
            && matches!(s.as_str(), "let" | "var" | "const" | "mut")
            && matches!(self.peek_at(1).kind, TokenKind::Ident(_))
        {
            return Err(Diagnostic::new(format!("unexpected `{s}`"), start)
                .label("declare locals with bare assignment `name = value`"));
        }
        if self.at_contextual("match") && self.peek_at(1).kind != TokenKind::Eq {
            return Err(Diagnostic::new("unexpected `match`", start)
                .label("use `case / when / else / end` for pattern matching"));
        }
        if self.at_contextual("continue")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Eq | TokenKind::Colon | TokenKind::LParen | TokenKind::Dot
            )
        {
            return Err(Diagnostic::new("`continue` is not supported", start)
                .label("use `next` to skip to the next loop iteration"));
        }
        if self.at_contextual("each")
            && matches!(
                self.peek_at(1).kind,
                TokenKind::Ident(_) | TokenKind::TypeIdent(_) | TokenKind::LBracket
            )
        {
            return Err(
                Diagnostic::new("prefix `each` loop is not supported", start).label(
                    "use `collection.each do |item| ... end` or `every Entity, ... do |e| ... end`",
                ),
            );
        }

        // Control statements.
        if self.eat_kw(Kw::Return) {
            let val = if matches!(
                self.peek().kind,
                TokenKind::Newline
                    | TokenKind::Kw(
                        Kw::End | Kw::Else | Kw::Elsif | Kw::When | Kw::If | Kw::Unless
                    )
                    | TokenKind::Eof
            ) {
                None
            } else {
                Some(self.parse_expr()?)
            };
            let stmt = Stmt {
                kind: StmtKind::Return(val),
                span: self.span_from(start),
            };
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::Break) {
            let stmt = Stmt {
                kind: StmtKind::Break,
                span: self.span_from(start),
            };
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::Next) {
            let stmt = Stmt {
                kind: StmtKind::Next,
                span: self.span_from(start),
            };
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }
        if self.eat_kw(Kw::While) {
            let cond = self.parse_expr()?;
            let body = self.parse_block_until_end()?;
            self.reject_postfix_on_block()?;
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::While { cond, body },
                span: self.span_from(start),
            });
        }
        if self.at_kw(Kw::Every) {
            let stmt = self.parse_every_stmt()?;
            self.reject_postfix_on_block()?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // Local assignment: `x = expr`, `x: Type = expr`, `x += expr`.
        if let TokenKind::Ident(_) = &self.peek().kind {
            if self.peek_at(1).kind == TokenKind::Colon {
                let name = self.expect_ident("expected local name")?;
                self.advance(); // ':'
                let ty = self.parse_type()?;
                self.expect(&TokenKind::Eq, "expected `=` after local type annotation")?;
                let value = self.parse_expr()?;
                let stmt = Stmt {
                    kind: StmtKind::Assign {
                        target: AssignTarget::Local(name),
                        ty: Some(ty),
                        op: AssignOp::Assign,
                        value,
                    },
                    span: self.span_from(start),
                };
                let stmt = self.maybe_wrap_postfix_if(stmt)?;
                self.expect_stmt_end()?;
                return Ok(stmt);
            }
            if let Some(op) = assign_op_of(&self.peek_at(1).kind) {
                let name = self.expect_ident("expected local name")?;
                self.advance();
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
                let stmt = self.maybe_wrap_postfix_if(stmt)?;
                self.expect_stmt_end()?;
                return Ok(stmt);
            }
        }

        // Local resource field assignment: `Resource.field = expr` / `+=`.
        if let TokenKind::TypeIdent(_) = &self.peek().kind
            && self.peek_at(1).kind == TokenKind::Dot
            && matches!(self.peek_at(2).kind, TokenKind::Ident(_))
            && assign_op_of(&self.peek_at(3).kind).is_some()
        {
            let resource = self.expect_type_ident("expected resource name")?;
            self.advance(); // '.'
            let field = self.expect_ident("expected field name")?;
            let op = assign_op_of(&self.advance().kind).unwrap();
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
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // Contextual mutation / handler statements (and 0.1 prose hints).
        if let Some(stmt) = self.try_parse_action_stmt()? {
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // View elements inside `view`, `loading`, and `not_found`.
        if self.in_view {
            if let TokenKind::TypeIdent(s) = &self.peek().kind
                && s == "Textarea"
                && matches!(
                    self.peek_at(1).kind,
                    TokenKind::LParen | TokenKind::Kw(Kw::Do)
                )
            {
                return Err(Diagnostic::new("unknown view element `Textarea`", start)
                    .label("use `TextArea` instead of `Textarea`"));
            }
            if let TokenKind::Ident(s) = &self.peek().kind
                && let Some(pascal) = old_lowercase_element_to_pascal(s)
                && (matches!(
                    self.peek_at(1).kind,
                    TokenKind::LParen | TokenKind::Kw(Kw::Do)
                ) || (s == "spacer"
                    && matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline | TokenKind::Kw(Kw::End)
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
                let body = if self.eat_kw(Kw::Do) {
                    Some(self.parse_block_until_end()?)
                } else {
                    None
                };
                if self.at_kw(Kw::If) || self.at_kw(Kw::Unless) {
                    return Err(Diagnostic::new(
                        "postfix `if`/`unless` is not allowed in `view` bodies",
                        self.peek().span,
                    )
                    .label("use the `when: <Bool>` guard prop on elements and child views"));
                }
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
            self.reject_postfix_on_block()?;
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

        let is_block_expr = matches!(expr.kind, ExprKind::If { .. } | ExprKind::Case { .. });
        let stmt = Stmt {
            span: expr.span,
            kind: StmtKind::Expr(expr),
        };
        let stmt = if is_block_expr {
            self.reject_postfix_on_block()?;
            stmt
        } else {
            self.maybe_wrap_postfix_if(stmt)?
        };
        self.expect_stmt_end()?;
        Ok(stmt)
    }

    fn reject_postfix_on_block(&self) -> Parse<()> {
        if self.at_kw(Kw::If) || self.at_kw(Kw::Unless) {
            return Err(Diagnostic::new(
                "postfix `if`/`unless` cannot be applied to block statements",
                self.peek().span,
            )
            .label("wrap the block inside an enclosing `if`/`unless` instead"));
        }
        Ok(())
    }

    fn maybe_wrap_postfix_if(&mut self, stmt: Stmt) -> Parse<Stmt> {
        let negate = if self.at_kw(Kw::If) {
            false
        } else if self.at_kw(Kw::Unless) {
            true
        } else {
            return Ok(stmt);
        };
        if self.in_view {
            return Err(Diagnostic::new(
                "postfix `if`/`unless` is not allowed in `view` bodies",
                self.peek().span,
            )
            .label("use the `when: <Bool>` guard prop on elements and child views"));
        }
        self.advance(); // 'if' | 'unless'
        let cond = self.parse_expr()?;
        if self.at_kw(Kw::If) || self.at_kw(Kw::Unless) {
            return Err(Diagnostic::new(
                "chained postfix `if`/`unless` modifiers are not allowed",
                self.peek().span,
            )
            .label("combine conditions with `&&` instead"));
        }
        let span = stmt.span.to(cond.span);
        Ok(Stmt {
            kind: StmtKind::PostfixIf {
                stmt: Box::new(stmt),
                cond,
                negate,
            },
            span,
        })
    }

    fn parse_every_stmt(&mut self) -> Parse<Stmt> {
        let start = self.expect_kw(Kw::Every)?;
        let entity =
            self.expect_type_ident("expected `PascalCase` entity or scope name after `every`")?;
        let mut components = Vec::new();
        let mut seen_label = false;
        let mut scope = None;
        let mut with_filters = Vec::new();
        let mut seen_with = false;
        let mut without_filters = Vec::new();
        let mut seen_without = false;
        let mut order = None;

        while self.eat(&TokenKind::Comma) {
            if self.at_contextual("in") && self.peek_at(1).kind == TokenKind::Colon {
                seen_label = true;
                if scope.is_some() {
                    return Err(Diagnostic::new(
                        "duplicate `in:` clause in `every`",
                        self.peek().span,
                    ));
                }
                self.advance(); // 'in'
                self.advance(); // ':'
                let prev = self.allow_method_block;
                self.allow_method_block = false;
                let expr = self.parse_expr();
                self.allow_method_block = prev;
                scope = Some(expr?);
            } else if self.at_contextual("with") && self.peek_at(1).kind == TokenKind::Colon {
                seen_label = true;
                if seen_with {
                    return Err(Diagnostic::new(
                        "duplicate `with:` clause in `every`",
                        self.peek().span,
                    ));
                }
                seen_with = true;
                self.advance(); // 'with'
                self.advance(); // ':'
                with_filters = self.parse_type_or_list("with")?;
            } else if self.at_contextual("without") && self.peek_at(1).kind == TokenKind::Colon {
                seen_label = true;
                if seen_without {
                    return Err(Diagnostic::new(
                        "duplicate `without:` clause in `every`",
                        self.peek().span,
                    ));
                }
                seen_without = true;
                self.advance(); // 'without'
                self.advance(); // ':'
                without_filters = self.parse_type_or_list("without")?;
            } else if self.at_contextual("order") && self.peek_at(1).kind == TokenKind::Colon {
                seen_label = true;
                if order.is_some() {
                    return Err(Diagnostic::new(
                        "duplicate `order:` clause in `every`",
                        self.peek().span,
                    ));
                }
                let o_start = self.advance().span;
                self.advance(); // ':'
                self.expect(
                    &TokenKind::Pipe,
                    "expected `|e|` key extractor after `order:`",
                )?;
                let param = self.expect_ident("expected `snake_case` order parameter name")?;
                self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                let prev = self.allow_method_block;
                self.allow_method_block = false;
                let expr = self.parse_expr();
                self.allow_method_block = prev;
                let expr = expr?;
                order = Some(EachKey {
                    param,
                    expr,
                    span: self.span_from(o_start),
                });
            } else if !seen_label && matches!(self.peek().kind, TokenKind::TypeIdent(_)) {
                components.push(self.expect_type_ident("expected `PascalCase` component name")?);
            } else {
                return Err(self.unexpected(
                    "expected component name or `in:`, `with:`, `without:`, `order:` clause in `every`",
                ));
            }
        }

        self.expect_kw(Kw::Do)?;
        self.expect(
            &TokenKind::Pipe,
            "expected `|e, ...|` after `do` in `every`",
        )?;
        let mut bindings = Vec::new();
        while !self.at(&TokenKind::Pipe) && !self.at(&TokenKind::Eof) {
            bindings.push(self.expect_ident("expected `snake_case` loop binding name")?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        if bindings.is_empty() {
            return Err(Diagnostic::new(
                "expected at least one binding in `every`",
                self.peek().span,
            ));
        }
        self.expect(&TokenKind::Pipe, "expected closing `|`")?;
        let body = self.parse_block_until_end()?;
        Ok(Stmt {
            kind: StmtKind::Every {
                entity,
                components,
                scope,
                with_filters,
                without_filters,
                order,
                bindings,
                body,
            },
            span: self.span_from(start),
        })
    }

    fn parse_type_or_list(&mut self, clause: &str) -> Parse<Vec<Ident>> {
        if self.eat(&TokenKind::LBracket) {
            let start = self.prev_span();
            let mut items = Vec::new();
            while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
                items.push(self.expect_type_ident("expected `PascalCase` tag or component name")?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBracket, "expected `]`")?;
            if items.is_empty() {
                return Err(Diagnostic::new(
                    format!("empty `{clause}:` filter list is not allowed"),
                    start.to(end),
                )
                .label("list at least one tag or component name"));
            }
            Ok(items)
        } else {
            Ok(vec![self.expect_type_ident(
                "expected `PascalCase` tag or component name",
            )?])
        }
    }

    /// Parses a single mutation / handler statement (without trailing newline check).
    fn try_parse_action_stmt(&mut self) -> Parse<Option<Stmt>> {
        let start = self.peek().span;
        if self.at_contextual("spawn") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let target = self.expect_type_ident("expected `PascalCase` entity or scope name")?;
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
            return Ok(Some(Stmt {
                kind: StmtKind::Spawn {
                    target,
                    args,
                    scope: None,
                },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("update") && self.next_starts_old_target() {
            return Err(
                Diagnostic::new("prose `update` statement is not supported", start)
                    .label("use `entity.update(...)` instead of `update entity(...)`"),
            );
        }
        if self.at_contextual("despawn") && self.next_starts_old_target() {
            return Err(
                Diagnostic::new("prose `despawn` statement is not supported", start)
                    .label("use `entity.despawn` instead of `despawn entity`"),
            );
        }
        if self.at_contextual("set") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            return Err(
                Diagnostic::new("prose `set ... on` statement is not supported", start).label(
                    "use `entity.add(Component(...))` instead of `set Component on entity(...)`",
                ),
            );
        }
        if self.at_contextual("add") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            return Err(
                Diagnostic::new("prose `add ... to` statement is not supported", start)
                    .label("use `entity.add(Tag)` instead of `add Tag to entity`"),
            );
        }
        if self.at_contextual("remove") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            return Err(Diagnostic::new(
                "prose `remove ... from` statement is not supported",
                start,
            )
            .label("use `entity.remove(Item)` instead of `remove Item from entity`"));
        }
        if self.at_contextual("clear") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            return Err(
                Diagnostic::new("prose `clear` statement is not supported", start)
                    .label("use `Tag.clear` instead of `clear Tag`"),
            );
        }

        if self.at_contextual("run") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let name = self.expect_type_ident("expected `PascalCase` mutation name")?;
            let (args, empty_parens) = if self.at(&TokenKind::LParen) {
                self.parse_call_args(false)?
            } else {
                (Vec::new(), None)
            };
            return Ok(Some(Stmt {
                kind: StmtKind::RunMutation {
                    name,
                    args,
                    empty_parens,
                },
                span: self.span_from(start),
            }));
        }
        if self.at_contextual("run")
            && matches!(self.peek_at(1).kind, TokenKind::Ident(_))
            && self.peek_at(2).kind == TokenKind::LParen
        {
            return Err(Diagnostic::new(
                "mutation name after `run` must be `PascalCase`",
                self.peek_at(1).span,
            )
            .label("use `PascalCase` for `mutation` declarations"));
        }

        if self.at_contextual("navigate") && self.peek_at(1).kind == TokenKind::LParen {
            self.advance();
            self.advance(); // '('
            let target = self.parse_expr()?;
            self.expect(&TokenKind::RParen, "expected `)` after `navigate` target")?;
            return Ok(Some(Stmt {
                kind: StmtKind::Navigate { target },
                span: self.span_from(start),
            }));
        }

        Ok(None)
    }

    fn next_starts_old_target(&self) -> bool {
        matches!(
            self.peek_at(1).kind,
            TokenKind::Ident(_) | TokenKind::TypeIdent(_) | TokenKind::GetBang
        )
    }

    fn looks_like_view_element(&self) -> bool {
        let TokenKind::TypeIdent(name) = &self.peek().kind else {
            return false;
        };
        if !is_view_element_name(name) {
            return false;
        }
        matches!(
            self.peek_at(1).kind,
            TokenKind::LParen
                | TokenKind::Kw(Kw::Do | Kw::End | Kw::Else | Kw::When | Kw::If | Kw::Unless)
                | TokenKind::Newline
                | TokenKind::Eof
        )
    }

    fn parse_expr(&mut self) -> Parse<Expr> {
        self.with_depth(|p| p.parse_expr_inner())
    }

    fn parse_expr_inner(&mut self) -> Parse<Expr> {
        if self.at_contextual("from") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            return Err(Diagnostic::new(
                "`from ... as` queries are not supported",
                self.peek().span,
            )
            .label("use relational combinators such as `Entity.in(scope)` or `Entity.all`"));
        }
        self.parse_ternary()
    }

    fn parse_ternary(&mut self) -> Parse<Expr> {
        let cond = self.parse_or()?;
        if self.eat(&TokenKind::Question) {
            let then_expr = self.parse_ternary()?;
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

    fn parse_or(&mut self) -> Parse<Expr> {
        let mut left = self.parse_and()?;
        loop {
            if self.eat(&TokenKind::OrOr) {
                let right = self.parse_and()?;
                let span = left.span.to(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Or,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.at_contextual("or") {
                return Err(Diagnostic::new("unexpected `or`", self.peek().span)
                    .label("use `||` for logical or"));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Parse<Expr> {
        let mut left = self.parse_equality()?;
        loop {
            if self.eat(&TokenKind::AndAnd) {
                let right = self.parse_equality()?;
                let span = left.span.to(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::And,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.at_contextual("and") {
                return Err(Diagnostic::new("unexpected `and`", self.peek().span)
                    .label("use `&&` for logical and"));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_equality(&mut self) -> Parse<Expr> {
        let mut left = self.parse_comparison()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => BinaryOp::Eq,
                TokenKind::BangEq => BinaryOp::Ne,
                _ => break,
            };
            self.advance();
            let right = self.parse_comparison()?;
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

    fn parse_comparison(&mut self) -> Parse<Expr> {
        let mut left = self.parse_additive()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Lt => BinaryOp::Lt,
                TokenKind::LtEq => BinaryOp::Le,
                TokenKind::Gt => BinaryOp::Gt,
                TokenKind::GtEq => BinaryOp::Ge,
                _ => break,
            };
            self.advance();
            let right = self.parse_additive()?;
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

    fn parse_additive(&mut self) -> Parse<Expr> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinaryOp::Add,
                TokenKind::Minus => BinaryOp::Sub,
                _ => break,
            };
            self.advance();
            let right = self.parse_multiplicative()?;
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

    fn parse_multiplicative(&mut self) -> Parse<Expr> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => BinaryOp::Mul,
                TokenKind::Slash => BinaryOp::Div,
                TokenKind::Percent => BinaryOp::Rem,
                _ => break,
            };
            self.advance();
            let right = self.parse_unary()?;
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
        if self.at_contextual("not") && self.peek_at(1).kind != TokenKind::LParen {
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
            if let TokenKind::Int(mag) = self.peek().kind {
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
            } else if self.eat(&TokenKind::Dot) {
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
                    TokenKind::Kw(Kw::End) => {
                        let span = self.advance().span;
                        Ident {
                            name: "end".into(),
                            span,
                        }
                    }
                    TokenKind::GetBang => {
                        let span = self.advance().span;
                        Ident {
                            name: "get!".into(),
                            span,
                        }
                    }
                    _ => {
                        return Err(self.unexpected("expected field or method name after `.`"));
                    }
                };

                // Ordered collection iteration: `collection.each[(key: |x| ...)] do |x| ... end`.
                let is_each_loop = member.name == "each"
                    && self.allow_method_block
                    && (self.at_kw(Kw::Do)
                        || (self.at(&TokenKind::LParen)
                            && ((matches!(&self.peek_at(1).kind, TokenKind::Ident(s) if s == "key")
                                && self.peek_at(2).kind == TokenKind::Colon)
                                || (self.peek_at(1).kind == TokenKind::RParen
                                    && self.peek_at(2).kind == TokenKind::Kw(Kw::Do)))));
                if is_each_loop {
                    let (key, empty_parens) = if self.at(&TokenKind::LParen) {
                        let lparen = self.advance().span;
                        let k = if !self.at(&TokenKind::RParen) {
                            let k_start = self.expect_contextual("key")?;
                            self.expect(&TokenKind::Colon, "expected `:` after `key`")?;
                            self.expect(&TokenKind::Pipe, "expected `|item|` key extractor")?;
                            let param =
                                self.expect_ident("expected `snake_case` key parameter name")?;
                            self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                            let key_expr = self.parse_expr()?;
                            self.eat(&TokenKind::Comma);
                            Some(Box::new(EachKey {
                                param,
                                expr: key_expr,
                                span: self.span_from(k_start),
                            }))
                        } else {
                            None
                        };
                        let rparen = self
                            .expect(&TokenKind::RParen, "expected `)` after `.each` arguments")?;
                        let ep = if k.is_none() {
                            Some(lparen.to(rparen))
                        } else {
                            None
                        };
                        (k, ep)
                    } else {
                        (None, None)
                    };
                    self.expect_kw(Kw::Do)?;
                    self.expect(&TokenKind::Pipe, "expected `|item|` after `do` in `.each`")?;
                    let binding = self.expect_ident("expected `snake_case` loop binding name")?;
                    self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                    let body = self.parse_block_until_end()?;
                    let span = expr.span.to(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::Each {
                            collection: Box::new(expr),
                            key,
                            empty_parens,
                            binding,
                            body,
                        },
                        span,
                    };
                    break;
                }

                let call_args = if self.at(&TokenKind::LParen) {
                    Some(self.parse_call_args(false)?)
                } else {
                    None
                };

                if self.allow_method_block
                    && self.at_kw(Kw::Do)
                    && is_combinator_block_method(&member.name)
                {
                    self.advance(); // 'do'
                    self.expect(
                        &TokenKind::Pipe,
                        "expected `|alias|` after `do` in combinator block",
                    )?;
                    let mut params = Vec::new();
                    while !self.at(&TokenKind::Pipe) && !self.at(&TokenKind::Eof) {
                        params
                            .push(self.expect_ident("expected `snake_case` block parameter name")?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    if params.is_empty() {
                        return Err(Diagnostic::new(
                            "expected at least one block parameter",
                            self.peek().span,
                        ));
                    }
                    self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                    self.skip_newlines();
                    let prev_allow = self.allow_method_block;
                    self.allow_method_block = true;
                    let body = self.parse_expr();
                    self.allow_method_block = prev_allow;
                    let body = body?;
                    self.skip_newlines();
                    let end_span = self.expect_kw(Kw::End)?;
                    let span = expr.span.to(end_span);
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
                } else if let Some((args, empty_parens)) = call_args {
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
                let (args, empty_parens) = self.parse_call_args(self.in_view)?;
                let span = expr.span.to(self.prev_span());
                expr = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(expr),
                        args,
                        empty_parens,
                    },
                    span,
                };
            } else if self.eat(&TokenKind::LBracket) {
                let index = self.parse_expr()?;
                let end = self.expect(&TokenKind::RBracket, "expected `]`")?;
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

    fn parse_primary(&mut self) -> Parse<Expr> {
        let tok = self.peek();
        let start = tok.span;
        match &tok.kind {
            TokenKind::Int(v) => {
                let v = *v;
                self.advance();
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
            TokenKind::GetBang => Err(Diagnostic::new("`get!(Table, id)` is not supported", start)
                .label("use `Table.get!(id)` instead")),
            TokenKind::Ident(s)
                if s == "get"
                    && self.peek_at(1).kind == TokenKind::LParen
                    && matches!(self.peek_at(2).kind, TokenKind::TypeIdent(_)) =>
            {
                Err(Diagnostic::new("`get(Table, id)` is not supported", start)
                    .label("use `Table.get(id)` instead"))
            }
            TokenKind::Ident(s) if s == "exists" && self.peek_at(1).kind == TokenKind::LParen => {
                Err(Diagnostic::new("`exists(...)` is not supported", start)
                    .label("use `Entity.any? do |x| ... end` instead"))
            }
            TokenKind::Ident(s)
                if s == "call" && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` server action name")?;
                let (args, empty_parens) = if self.at(&TokenKind::LParen) {
                    self.parse_call_args(false)?
                } else {
                    (Vec::new(), None)
                };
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
                if s == "apply" && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` seed name")?;
                let (args, empty_parens) = if self.at(&TokenKind::LParen) {
                    self.parse_call_args(false)?
                } else {
                    (Vec::new(), None)
                };
                Ok(Expr {
                    kind: ExprKind::Apply {
                        name,
                        args,
                        empty_parens,
                    },
                    span: self.span_from(start),
                })
            }
            TokenKind::Ident(s)
                if s == "ensure" && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) =>
            {
                self.advance();
                let target =
                    self.expect_type_ident("expected `PascalCase` entity or scope name")?;
                let (args, _) = self.parse_call_args(false)?;
                Ok(Expr {
                    kind: ExprKind::Ensure { target, args },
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
                self.advance();
                let mut items = Vec::new();
                while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
                    items.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RBracket, "expected `]`")?;
                Ok(Expr {
                    kind: ExprKind::List(items),
                    span: start.to(end),
                })
            }
            TokenKind::LParen => self.parse_paren_or_tuple(),
            TokenKind::Kw(Kw::If) => self.parse_if_expr(false),
            TokenKind::Kw(Kw::Unless) => self.parse_if_expr(true),
            TokenKind::Kw(Kw::Case) => self.parse_case_expr(),
            _ => Err(self.unexpected("expected an expression")),
        }
    }

    fn parse_str_parts(&self, pieces: &[StrPiece]) -> Parse<Vec<StrPart>> {
        let mut parts = Vec::new();
        for piece in pieces {
            match piece {
                StrPiece::Lit(text) => parts.push(StrPart::Lit(text.clone())),
                StrPiece::Interp(tokens, span) => {
                    let mut sub = Parser::new(self.file, tokens);
                    let expr = sub.parse_expr()?;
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
        let start = self.expect(&TokenKind::LParen, "expected `(`")?;
        if self.eat(&TokenKind::RParen) {
            return Err(Diagnostic::new(
                "empty tuple `()` is not valid",
                start.to(self.prev_span()),
            )
            .label("use at least two named fields for a tuple value"));
        }

        // Named tuple: `(field: expr, ...)`
        if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Colon
        {
            let mut fields = Vec::new();
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                let name = self.expect_ident("expected `snake_case` tuple field name")?;
                self.expect(&TokenKind::Colon, "expected `:` after tuple field name")?;
                let value = self.parse_expr()?;
                fields.push((name, value));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RParen, "expected `)`")?;
            return Ok(Expr {
                kind: ExprKind::NamedTuple(fields),
                span: start.to(end),
            });
        }

        let first = self.parse_expr()?;
        if self.eat(&TokenKind::Comma) {
            let mut items = vec![first];
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                items.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RParen, "expected `)`")?;
            Ok(Expr {
                kind: ExprKind::Tuple(items),
                span: start.to(end),
            })
        } else {
            let end = self.expect(&TokenKind::RParen, "expected `)`")?;
            Ok(Expr {
                kind: first.kind,
                span: start.to(end),
            })
        }
    }

    fn parse_call_args(&mut self, allow_view_props: bool) -> Parse<(Vec<CallArg>, Option<Span>)> {
        let lparen = self.expect(&TokenKind::LParen, "expected `(`")?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let a_start = self.peek().span;
            let (named_key, colon_span) = match &self.peek().kind {
                TokenKind::Ident(s) if self.peek_at(1).kind == TokenKind::Colon => {
                    let span = self.peek().span;
                    let name = s.clone();
                    self.advance();
                    let cs = self.advance().span; // ':'
                    (Some(Ident { name, span }), Some(cs))
                }
                TokenKind::Kw(Kw::Scope) if self.peek_at(1).kind == TokenKind::Colon => {
                    let span = self.advance().span;
                    let cs = self.advance().span; // ':'
                    (
                        Some(Ident {
                            name: "scope".into(),
                            span,
                        }),
                        Some(cs),
                    )
                }
                TokenKind::Kw(Kw::When)
                    if allow_view_props && self.peek_at(1).kind == TokenKind::Colon =>
                {
                    let span = self.advance().span;
                    let cs = self.advance().span; // ':'
                    (
                        Some(Ident {
                            name: "when".into(),
                            span,
                        }),
                        Some(cs),
                    )
                }
                TokenKind::Kw(Kw::Style)
                    if allow_view_props && self.peek_at(1).kind == TokenKind::Colon =>
                {
                    let span = self.advance().span;
                    let cs = self.advance().span; // ':'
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
                    self.parse_handler_arg()?
                } else if allow_view_props
                    && key.name == "ink"
                    && (matches!(
                        self.peek().kind,
                        TokenKind::RParen
                            | TokenKind::Comma
                            | TokenKind::Kw(Kw::End | Kw::Else | Kw::When)
                            | TokenKind::Eof
                    ) || (matches!(
                        self.peek().kind,
                        TokenKind::Ident(_) | TokenKind::Kw(Kw::When | Kw::Style)
                    ) && self.peek_at(1).kind == TokenKind::Colon))
                {
                    return Err(Diagnostic::new(
                        "missing color value after `:`",
                        colon_span.unwrap_or(key.span),
                    )
                    .label(
                        "`#` starts a comment; use `Color.hex(\"#rrggbb\")` or `Color(r, g, b)`",
                    ));
                } else if allow_view_props
                    && matches!(key.name.as_str(), "align" | "justify" | "align_self")
                    && self.at_kw(Kw::End)
                {
                    let hint = if key.name == "justify" {
                        "use `Justify::End` instead of bare `end`"
                    } else {
                        "use `Align::End` instead of bare `end`"
                    };
                    return Err(Diagnostic::new(
                        "bare `end` alignment value is not supported",
                        self.peek().span,
                    )
                    .label(hint));
                } else {
                    self.parse_expr()?
                }
            } else {
                self.parse_expr()?
            };

            args.push(CallArg {
                name: named_key,
                value,
                span: self.span_from(a_start),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let rparen = self.expect(&TokenKind::RParen, "expected `)` after arguments")?;
        let empty_parens = if args.is_empty() {
            Some(lparen.to(rparen))
        } else {
            None
        };
        Ok((args, empty_parens))
    }

    fn parse_handler_arg(&mut self) -> Parse<Expr> {
        let start = self.peek().span;
        if self.eat_kw(Kw::Do) {
            let param = if self.eat(&TokenKind::Pipe) {
                let p = self.expect_ident("expected `snake_case` event parameter name")?;
                self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                Some(p)
            } else {
                None
            };
            let prev = self.in_view;
            self.in_view = false;
            let body = self.parse_block_until_end();
            self.in_view = prev;
            return Ok(Expr {
                kind: ExprKind::HandlerBlock { param, body: body? },
                span: self.span_from(start),
            });
        }

        // Single-statement handler: `run ...`, `navigate(...)`, `Resource.field = ...`, or expression,
        // each optionally followed by postfix `if`/`unless`.
        let prev = self.in_view;
        self.in_view = false;
        let result = self.parse_single_handler_arg(start);
        self.in_view = prev;
        result
    }

    fn parse_single_handler_arg(&mut self, start: Span) -> Parse<Expr> {
        if let Some(stmt) = self.try_parse_action_stmt()? {
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            return Ok(Expr {
                span: stmt.span,
                kind: ExprKind::HandlerStmt(Box::new(stmt)),
            });
        }

        if let TokenKind::TypeIdent(_) = &self.peek().kind
            && self.peek_at(1).kind == TokenKind::Dot
            && matches!(self.peek_at(2).kind, TokenKind::Ident(_))
            && assign_op_of(&self.peek_at(3).kind).is_some()
        {
            let resource = self.expect_type_ident("expected resource name")?;
            self.advance();
            let field = self.expect_ident("expected field name")?;
            let op = assign_op_of(&self.advance().kind).unwrap();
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
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            return Ok(Expr {
                span: stmt.span,
                kind: ExprKind::HandlerStmt(Box::new(stmt)),
            });
        }

        let expr = self.parse_expr()?;
        if self.at_kw(Kw::If) || self.at_kw(Kw::Unless) {
            let stmt = Stmt {
                span: expr.span,
                kind: StmtKind::Expr(expr),
            };
            let stmt = self.maybe_wrap_postfix_if(stmt)?;
            return Ok(Expr {
                span: stmt.span,
                kind: ExprKind::HandlerStmt(Box::new(stmt)),
            });
        }
        Ok(expr)
    }

    fn parse_if_expr(&mut self, negate: bool) -> Parse<Expr> {
        let start = self.advance().span;
        self.parse_if_rest(start, negate)
    }

    fn parse_if_rest(&mut self, start: Span, negate: bool) -> Parse<Expr> {
        let cond = Box::new(self.parse_expr()?);
        let inline = self.eat_kw(Kw::Then);
        let then_block = if inline {
            let expr = self.parse_expr()?;
            let span = expr.span;
            Block {
                stmts: vec![Stmt {
                    kind: StmtKind::Expr(expr),
                    span,
                }],
                span,
            }
        } else {
            self.parse_block_body()?
        };

        let else_block = match self.peek().kind {
            TokenKind::Kw(Kw::Elsif) if negate => {
                return Err(
                    Diagnostic::new("`unless` cannot have an `elsif`", self.peek().span)
                        .label("use `if / elsif / else` instead"),
                );
            }
            TokenKind::Kw(Kw::Elsif) => {
                let kw_span = self.advance().span;
                let nested = self.parse_if_rest(kw_span, false)?;
                let span = nested.span;
                Some(Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Expr(nested),
                        span,
                    }],
                    span,
                })
            }
            TokenKind::Kw(Kw::Else) => {
                let else_span = self.advance().span;
                if !inline && self.at_kw(Kw::If) {
                    return Err(Diagnostic::new(
                        "unexpected `else if`",
                        else_span.to(self.peek().span),
                    )
                    .label("use `elsif` instead of `else if`"));
                }
                let block = if inline {
                    let expr = self.parse_expr()?;
                    let span = expr.span;
                    Block {
                        stmts: vec![Stmt {
                            kind: StmtKind::Expr(expr),
                            span,
                        }],
                        span,
                    }
                } else {
                    self.parse_block_body()?
                };
                self.expect_kw(Kw::End)?;
                Some(block)
            }
            _ => {
                self.expect_kw(Kw::End)?;
                None
            }
        };

        Ok(Expr {
            kind: ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            },
            span: self.span_from(start),
        })
    }

    fn parse_case_expr(&mut self) -> Parse<Expr> {
        let start = self.expect_kw(Kw::Case)?;
        let subject = Box::new(self.parse_expr()?);
        self.skip_newlines();
        let mut arms = Vec::new();
        while self.at_kw(Kw::When) {
            let a_start = self.advance().span;
            let patterns = self.parse_pattern_list()?;
            let body = if self.eat_kw(Kw::Then) {
                let stmt = self.parse_stmt()?;
                let span = stmt.span;
                Block {
                    stmts: vec![stmt],
                    span,
                }
            } else {
                self.expect(
                    &TokenKind::Newline,
                    "expected newline or `then` after `when` pattern",
                )?;
                self.parse_block_body()?
            };
            arms.push(CaseArm {
                patterns,
                body,
                span: self.span_from(a_start),
            });
            self.skip_newlines();
        }
        let else_block = if self.eat_kw(Kw::Else) {
            Some(self.parse_block_body()?)
        } else {
            None
        };
        self.expect_kw(Kw::End)?;
        Ok(Expr {
            kind: ExprKind::Case {
                subject,
                arms,
                else_block,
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
                        let lparen = self.advance().span;
                        if self.at(&TokenKind::RParen) {
                            let rparen = self.advance().span;
                            (Vec::new(), None, Some(lparen.to(rparen)))
                        } else if matches!(self.peek().kind, TokenKind::Ident(_))
                            && self.peek_at(1).kind == TokenKind::Colon
                        {
                            let mut fs = Vec::new();
                            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                                let f_name = self.expect_ident("expected payload field name")?;
                                self.expect(&TokenKind::Colon, "expected `:` in payload pattern")?;
                                let binding = self.parse_pattern_binding()?;
                                fs.push((f_name, binding));
                                if !self.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            self.expect(&TokenKind::RParen, "expected `)` after payload fields")?;
                            (fs, None, None)
                        } else {
                            let binding = self.parse_pattern_binding()?;
                            self.eat(&TokenKind::Comma);
                            self.expect(&TokenKind::RParen, "expected `)` after payload binding")?;
                            (Vec::new(), Some(binding), None)
                        }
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
                    let lparen = self.advance().span;
                    if self.at(&TokenKind::RParen) {
                        let rparen = self.advance().span;
                        PatternKind::PreludeUnit {
                            name,
                            empty_parens: Some(lparen.to(rparen)),
                        }
                    } else {
                        let binding = self.parse_pattern_binding()?;
                        self.eat(&TokenKind::Comma);
                        self.expect(&TokenKind::RParen, "expected `)` after payload binding")?;
                        PatternKind::PreludePayload {
                            variant: name,
                            binding,
                        }
                    }
                } else {
                    PatternKind::PreludeUnit {
                        name,
                        empty_parens: None,
                    }
                }
            }
            _ => return Err(self.unexpected("expected a pattern after `when`")),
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
        TokenKind::PlusEq => AssignOp::AddAssign,
        TokenKind::MinusEq => AssignOp::SubAssign,
        TokenKind::StarEq => AssignOp::MulAssign,
        TokenKind::SlashEq => AssignOp::DivAssign,
        TokenKind::PercentEq => AssignOp::RemAssign,
        _ => return None,
    })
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
        TokenKind::GetBang => "`get!`".into(),
        TokenKind::Int(_) => "integer literal".into(),
        TokenKind::Float(_) => "float literal".into(),
        TokenKind::Dim { raw, .. } => format!("dimension `{raw}`"),
        TokenKind::Str(_) => "string literal".into(),
        TokenKind::LParen => "`(`".into(),
        TokenKind::RParen => "`)`".into(),
        TokenKind::LBracket => "`[`".into(),
        TokenKind::RBracket => "`]`".into(),
        TokenKind::Comma => "`,`".into(),
        TokenKind::Colon => "`:`".into(),
        TokenKind::ColonColon => "`::`".into(),
        TokenKind::Question => "`?`".into(),
        TokenKind::Dot => "`.`".into(),
        TokenKind::Pipe => "`|`".into(),
        TokenKind::Arrow => "`->`".into(),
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
        TokenKind::PlusEq => "`+=`".into(),
        TokenKind::MinusEq => "`-=`".into(),
        TokenKind::StarEq => "`*=`".into(),
        TokenKind::SlashEq => "`/=`".into(),
        TokenKind::PercentEq => "`%=`".into(),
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
    let mut parser = Parser::new(file, &tokens);
    match parser.parse_migration_file(text) {
        Ok(decl) if parser.errors.is_empty() => Ok(decl),
        Ok(_) => Err(parser.errors),
        Err(diag) => {
            parser.errors.push(diag);
            Err(parser.errors)
        }
    }
}

impl<'a> Parser<'a> {
    fn parse_migration_file(&mut self, text: &str) -> Parse<crate::migrate::MigrationDecl> {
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
            return Err(self.unexpected("expected `migration NNNN, name: \"...\"` declaration"));
        }

        // Strict 4-digit ASCII source-slice validation (`0001..=9999`, rejecting `0000`, `2`, `00_02`, `0x02`).
        let ver_tok = self.peek();
        let version_span = ver_tok.span;
        let raw_slice = text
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
                .label("write a 4-digit version like `migration 0001, name: \"initial\"`"));
            }
        };

        self.expect(&TokenKind::Comma, "expected `,` after migration version")?;
        self.expect_contextual("name")?;
        self.expect(&TokenKind::Colon, "expected `:` after `name`")?;
        let name_tok = self.peek();
        let (name, name_span) = match &name_tok.kind {
            TokenKind::Str(pieces) => {
                let sp = name_tok.span;
                let s = extract_static_string(pieces, sp)?;
                self.advance();
                (s, sp)
            }
            _ => {
                return Err(self.unexpected("expected static string literal for migration `name:`"));
            }
        };
        if !crate::migrate::is_valid_migration_slug(&name) {
            return Err(
                Diagnostic::new(format!("invalid migration name `{name}`"), name_span)
                    .label("migration names must match `^[a-z][a-z0-9_]*$`"),
            );
        }
        self.expect_stmt_end()?;
        self.skip_newlines();

        let mut steps: Vec<MigrationStep> = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            steps.push(self.parse_migration_step()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        let decl_span = self.span_from(start);
        self.skip_newlines();
        if !self.at(&TokenKind::Eof) {
            return Err(self
                .unexpected("migration file must contain exactly one `migration ... end` block"));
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
                return Err(self.unexpected("expected a migration step inside `migration ... end`"));
            }
        };
        let kind = match kw.as_str() {
            "create_enum" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` enum name")?;
                self.skip_newlines();
                let mut variants = Vec::new();
                while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
                    let v_start = self.peek().span;
                    let v_name = self.expect_type_ident("expected `PascalCase` variant name")?;
                    if self.at(&TokenKind::LParen) {
                        return Err(Diagnostic::new(
                            "migration `create_enum` supports unit enums only",
                            self.peek().span,
                        )
                        .label(
                            "payload enums are not column-backed and do not appear in migrations",
                        ));
                    }
                    self.expect_stmt_end()?;
                    variants.push(EnumVariant {
                        name: v_name,
                        fields: Vec::new(),
                        empty_parens: None,
                        span: self.span_from(v_start),
                    });
                    self.skip_newlines();
                }
                self.expect_kw(Kw::End)?;
                MigrationStepKind::CreateEnum(EnumDecl { name, variants })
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
                self.expect(&TokenKind::Comma, "expected `, to: NewVariant`")?;
                self.expect_contextual("to")?;
                self.expect(&TokenKind::Colon, "expected `:` after `to`")?;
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
                let map_to = if self.eat(&TokenKind::Comma) {
                    self.expect_contextual("map_to")?;
                    self.expect(&TokenKind::Colon, "expected `:` after `map_to`")?;
                    let target_enum =
                        self.expect_type_ident("expected `Enum::Variant` after `map_to:`")?;
                    self.expect(
                        &TokenKind::ColonColon,
                        "expected `::` in `map_to: Enum::New`",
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
            "create_scope" => {
                self.advance();
                let name = self.expect_type_ident("expected `PascalCase` scope name")?;
                let (columns, indexes) = self.parse_table_body()?;
                MigrationStepKind::CreateScope(ScopeDecl {
                    name,
                    columns,
                    indexes,
                    policy: None,
                })
            }
            "create_entity" => {
                self.advance();
                let tier = self.parse_migration_storage_tier()?;
                let decl = self.parse_entity(tier)?;
                MigrationStepKind::CreateEntity(decl)
            }
            "create_component" => {
                self.advance();
                let tier = self.parse_migration_storage_tier()?;
                let decl = self.parse_component(tier)?;
                MigrationStepKind::CreateComponent(decl)
            }
            "create_tag" => {
                self.advance();
                if !self.eat_contextual("synced") {
                    return Err(Diagnostic::new(
                        "`create_tag` requires `synced`",
                        self.peek().span,
                    )
                    .label("write `create_tag synced Name, on: Target` (`client tag` has no SQL table)"));
                }
                let decl = self.parse_tag(TagTier::Synced)?;
                MigrationStepKind::CreateTag(decl)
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
                self.expect(&TokenKind::Comma, "expected `, to: NewName`")?;
                self.expect_contextual("to")?;
                self.expect(&TokenKind::Colon, "expected `:` after `to`")?;
                let new = self.expect_type_ident("expected `PascalCase` new table name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::RenameTable { old, new }
            }
            "change_tier" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Comma, "expected `, to: synced | server`")?;
                self.expect_contextual("to")?;
                self.expect(&TokenKind::Colon, "expected `:` after `to`")?;
                let to = self.parse_migration_storage_tier()?;
                self.expect_stmt_end()?;
                MigrationStepKind::ChangeTier { table, to }
            }
            "add_column" => {
                self.advance();
                let table = self.expect_type_ident("expected `PascalCase` table name")?;
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let col_start = self.peek().span;
                let modifier = if self.at_contextual("server")
                    && self.peek_at(1).kind != TokenKind::Colon
                {
                    self.advance();
                    ColumnModifier::Server
                } else if self.at_contextual("stamped") && self.peek_at(1).kind != TokenKind::Colon
                {
                    self.advance();
                    ColumnModifier::Stamped
                } else {
                    ColumnModifier::None
                };
                let col_name = self.expect_ident("expected `snake_case` column name")?;
                self.expect(&TokenKind::Colon, "expected `:` after column name")?;
                let ty = self.parse_type()?;
                let default = if self.eat(&TokenKind::Eq) {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let col_span = self.span_from(col_start);
                let fill = if self.eat(&TokenKind::Comma) {
                    self.expect_contextual("fill")?;
                    self.expect(&TokenKind::Colon, "expected `:` after `fill`")?;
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
                self.expect(&TokenKind::Comma, "expected `, to: new_col`")?;
                self.expect_contextual("to")?;
                self.expect(&TokenKind::Colon, "expected `:` after `to`")?;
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
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let using = if self.eat(&TokenKind::Comma) {
                    self.expect_contextual("using")?;
                    self.expect(&TokenKind::Colon, "expected `:` after `using`")?;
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
                self.expect(
                    &TokenKind::Comma,
                    "expected `, to: synced | server | stamped`",
                )?;
                self.expect_contextual("to")?;
                self.expect(&TokenKind::Colon, "expected `:` after `to`")?;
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
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let name = self.expect_ident("expected `snake_case` index name")?;
                self.expect(&TokenKind::LParen, "expected `(` after index name")?;
                let mut columns = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    columns.push(self.expect_ident("expected `snake_case` column name")?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "expected `)` after index columns")?;
                self.expect_stmt_end()?;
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
                self.expect(&TokenKind::Dot, "expected `.` after table name")?;
                let name = self.expect_ident("expected `snake_case` index name")?;
                self.expect_stmt_end()?;
                MigrationStepKind::DropIndex { table, name }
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
                self.expect_stmt_end()?;
                let body = self.parse_block_until_end()?;
                MigrationStepKind::Backfill { body }
            }
            _ => {
                return Err(
                    Diagnostic::new(format!("unknown migration operator `{kw}`"), start)
                        .label("use a valid Noon schema operator or `backfill ... end`"),
                );
            }
        };
        Ok(MigrationStep {
            kind,
            span: self.span_from(start),
        })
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
        if self.eat(&TokenKind::Pipe) {
            let param = self.expect_ident("expected row parameter name after `|`")?;
            self.expect(&TokenKind::Pipe, "expected `|` after row parameter")?;
            let body = self.parse_expr()?;
            Ok(crate::migrate::FillExpr::RowLambda {
                param,
                body,
                span: self.span_from(start),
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
    fn parses_full_v02_screenplay_program() {
        let src = r##"
# Multi-tenant screenplay workspace
MAX_BLOCKS = 10_000

enum Role
  Owner
  Writer
  Reader
end

enum BlockKind
  SceneHeading
  Action
  Character
  Parenthetical
  Dialogue
  Transition
end

enum BadgeTone
  Warning
  Pending
  Saved
end

synced entity User
  email: String
  display_name: String
  server password_hash: String
end

policy User
  allow Action::Read, for: Viewer do |user, u| u.id == user.id end
end

auth User

scope Screenplay
  title: String
  stamped updated_at: Instant
end

policy Screenplay
  allow Action::Read,   for: Viewer do |user, s| is_member(user, s) end
  allow Action::Insert, for: Viewer
  allow Action::Update, for: Viewer do |user, s| can_edit(user, s) end
  allow Action::Delete, for: Viewer do |user, s| is_owner(user, s) end
  forbid Action::Update, Action::Delete do |s| s.has?(Archived) end
end

synced entity Membership
  screenplay: Screenplay
  user: User
  role: Role

  unique index by_script_user(screenplay, user)
end

policy Membership
  allow Action::Read, for: Viewer do |user, m|
    m.user == user.id || is_member(user, m.screenplay)
  end
  allow Action::Insert, Action::Update, Action::Delete, for: Viewer do |user, m|
    is_owner(user, m.screenplay)
  end
end

synced entity Block, in: Screenplay
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index by_script_order(order_key, id)
end

synced tag Archived, on: Screenplay

synced component BeatNote, on: Block
  summary: String
end

server component Moderation, on: Block
  flag: Bool = false
  reason: String = ""
end

client tag Selected, on: Block

client resource EditorState
  show_outline: Bool = true
end

server entity AuditLog
  actor: User
  event: String
  created_at: Instant
end

predicate is_member(user: Viewer, script: Screenplay) -> Bool
  Membership.any? do |m| m.screenplay == script && m.user == user.id end
end

predicate can_edit(user: Viewer, script: Screenplay) -> Bool
  Membership.any? do |m|
    m.screenplay == script && m.user == user.id &&
      (m.role == Role::Owner || m.role == Role::Writer)
  end
end

predicate is_owner(user: Viewer, script: Screenplay) -> Bool
  Membership.any? do |m|
    m.screenplay == script && m.user == user.id && m.role == Role::Owner
  end
end

derive OrderedBlocks(script: Screenplay)
  Block.in(script).order do |b| b.order_key end
end

derive Scenes(script: Screenplay)
  OrderedBlocks(script).where do |b| b.kind == BlockKind::SceneHeading end
end

derive AnnotatedBlocks(script: Screenplay)
  Block.in(script, with: BeatNote).order do |b| b.order_key end
end

derive ScriptMetrics(script: Screenplay)
  blocks = OrderedBlocks(script)
  scenes = Scenes(script)
  (scenes: scenes.length, blocks: blocks.length)
end

def next_block_kind(kind: BlockKind) -> BlockKind
  case kind
  when BlockKind::SceneHeading then BlockKind::Action
  when BlockKind::Character, BlockKind::Parenthetical then BlockKind::Dialogue
  when BlockKind::Transition then BlockKind::SceneHeading
  else
    kind
  end
end

def greet -> String
  "hi"
end

def next_order_key(blocks: [Block], current: Block) -> OrderKey
  found = false
  blocks.each do |b|
    return OrderKey.between(current.order_key, b.order_key) if found
    found = true if b == current
  end
  OrderKey.after(current.order_key)
end

mutation UpdateBlockText(block: Block, text: String)
  block.update(text: text)
end

mutation SplitBlock(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
)
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.length)
  block.update(text: head)
  spawn Block(
    id: new_id,
    scope: block.scope,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  )
end

mutation ArchiveScreenplay(script: Screenplay)
  script.add(Archived)
end

client def select_only(target: Block)
  Selected.clear
  target.add(Selected)
end

client def reset
  Selected.clear
end

theme Paper
  color
    bg: Color.hex("#f6f4ef")
    surface: Color(255, 255, 255)
    ink: Color.hex("#1c1917")
    muted: Color.hex("#6b6560")
    border: Color.hex("#e2ddd5")
    accent: Color.hex("#b45309")
  end
  space
    xs: 4px
    sm: 8px
    md: 16px
    lg: 24px
  end
  radius
    sm: 4px
    md: 8px
  end
  font
    ui: "Inter", Font::SystemSans
    script: "Courier Prime", "Courier New", Font::Monospace
  end
end

theme Paper, when: Media::Dark
  color
    bg: Color.hex("#141312")
    surface: Color.hex("#1e1c1a")
    ink: Color.hex("#f5f2eb")
  end
end

page ScriptPrint
  size: Paper::Letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
end

style Badge(tone: BadgeTone)
  font_size: 12px
  weight: Weight::Medium
  radius: radius.sm
  pad: (y: 2px, x: space.sm)
  case tone
  when BadgeTone::Warning
    bg: color.accent
    ink: color.surface
  when BadgeTone::Pending
    bg: color.border
    ink: color.muted
  when BadgeTone::Saved
    bg: color.surface
    ink: color.ink
  end
end

style OutlineItem(selected: Bool)
  bg: selected ? color.border : Color::Transparent
  ink: selected ? color.ink : color.muted
end

style OutlineItem, when: State::Hover, State::Focus
  bg: color.border
  ink: color.ink
end

style OutlineItem, when: Media::Print
  hide: true
end

route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)
  loading
    P("Loading script...", pad: space.lg)
  end
  not_found
    P("Screenplay not found or access denied.", pad: space.lg)
  end
end

view ScriptWorkspace(script: Screenplay)
  Main(Layout::Column, width: Size::Fill, min_height: 100vh) do
    Header(Layout::Row, width: Size::Fill, align: Align::Center, justify: Justify::Between, pad: (y: space.md, x: space.lg)) do
      H1(script.title, font_size: 18px, weight: Weight::Semibold)
      Span("Archived", style: Badge(BadgeTone::Warning), when: script.has?(Archived))
      Button("Archive", align_self: Align::End, on_click: run ArchiveScreenplay(script))
      Button("Reset", on_click: reset)
      Spacer
    end
    Row(width: Size::Fill, grow: 1) do
      Aside(Layout::Column, width: 240px, gap: space.xs, when: EditorState.show_outline) do
        H2("SCENES", font_size: 12px, weight: Weight::Semibold)
        Scenes(script).each do |scene|
          Button(
            scene.text,
            width: Size::Fill,
            align: Align::Start,
            style: OutlineItem(selected: scene.has?(Selected)),
            on_click: select_only(scene),
          )
        end
      end
      Section(Layout::Column, grow: 1) do
        every Block, BeatNote, in: script, order: |b| b.order_key do |block, note|
          Article do
            TextArea(
              value: block.text,
              label: "Block text",
              on_input: do |val|
                run UpdateBlockText(block: block, text: val) if val.length > 0
              end,
            )
            Span(note.summary, ink: color.muted)
          end
        end
      end
    end
  end
end
"##;
        let program = parse_ok(src);
        assert!(program.items.len() >= 30);
    }

    #[test]
    fn migration_and_foreign_idiom_hints() {
        for (src, needle) in [
            ("def f() -> Int\n  let x = 1\n  x\nend\n", "bare assignment"),
            ("fn foo() -> Int\n  1\nend\n", "use `def`"),
            (
                "def f(x: Bool) -> Int\n  if x\n    1\n  else if x\n    2\n  end\nend\n",
                "elsif",
            ),
            (
                "def f(x: Int) -> Int\n  match x\n  when 1\n    2\n  end\nend\n",
                "case / when",
            ),
            ("def f(a: Bool, b: Bool) -> Bool\n  a and b\nend\n", "`&&`"),
            ("def f(a: Bool, b: Bool) -> Bool\n  a or b\nend\n", "`||`"),
            ("def f(a: Bool) -> Bool\n  not a\nend\n", "`!`"),
            ("H1 = 1\n", "cannot redeclare built-in name"),
            (
                "synced entity Block in Screenplay\n  x: Int\nend\n",
                ", in: Scope",
            ),
            ("synced tag Archived on Screenplay\n", ", on: Target"),
            (
                "synced entity U\n  index by_x(x) unique\nend\n",
                "unique index",
            ),
            ("mutation update_text(x: Int)\n  x\nend\n", "PascalCase"),
            ("query find_items(x: Int)\n  x\nend\n", "PascalCase"),
            ("policy U\n  allow read, for: Viewer\nend\n", "Action::Read"),
            (
                "theme T\n  color\n    bg: #f6f4ef\n  end\nend\n",
                "Color.hex",
            ),
            ("style S\n  bg: #f6f4ef\nend\n", "Color.hex"),
            ("view V\n  P(\"hi\", ink: #f6f4ef)\nend\n", "Color.hex"),
            (
                "style S\n  hover\n    bg: color.bg\n  end\nend\n",
                "State::Hover",
            ),
            (
                "theme T\n  dark\n    bg: Color(0, 0, 0)\n  end\nend\n",
                "Media::Dark",
            ),
            ("def f(x: Int) -> Int\n  continue\nend\n", "use `next`"),
            (
                "def f(id: Id<User>)\n  get(User, id)\nend\n",
                "Table.get(id)",
            ),
            (
                "def f(id: Id<User>)\n  get!(User, id)\nend\n",
                "Table.get!(id)",
            ),
            ("view V\n  button(\"hi\")\nend\n", "use `Button`"),
            (
                "view V\n  Textarea(value: \"a\", label: \"b\")\nend\n",
                "use `TextArea`",
            ),
            ("view V\n  P(\"hi\") if true\nend\n", "when:"),
            (
                "mutation M(b: Block)\n  update b(text: \"x\")\nend\n",
                "entity.update",
            ),
            ("mutation M(b: Block)\n  add Tag to b\nend\n", "entity.add"),
            (
                "def f(xs: [Int])\n  each xs do |x|\n    x\n  end\nend\n",
                "collection.each",
            ),
            ("local tag Selected, on: Block\n", "client tag"),
            (
                "local resource State\n  x: Bool = true\nend\n",
                "client resource",
            ),
            ("local def reset\n  1\nend\n", "client def"),
            ("local entity Foo\n  x: Int\nend\n", "client tag"),
            (
                "client entity Foo\n  x: Int\nend\n",
                "expected `tag`, `resource`, or `def` after `client`",
            ),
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
    fn parses_tagged_enum_payload_and_case_patterns() {
        let src = r#"
enum MailError
  InvalidAddress
  DeliveryFailed(code: Int, message: String)
end

def describe(e: MailError) -> String
  case e
  when MailError::InvalidAddress then "bad"
  when MailError::DeliveryFailed(code: c, message: _)
    "failed #{c}"
  end
end
"#;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 2);
    }

    #[test]
    fn parses_combinators_ternary_postfix_and_single_line_cases() {
        let src = r##"
def get(x: Int) -> Int
  x + 1
end

def f(a: Bool, b: Bool, x: Int) -> Int
  y = a ? 1 : b ? 2 : 3
  z = a
    ? 10
    : 20
  return if !a
  while x > 0
    x -= 1
    next if x == 2
    break unless x > 0
  end
  get(y + z)
end

derive Complex(script: Screenplay)
  Block.in(script, with: [BeatNote, Selected], without: Archived)
    .join(BeatNote) do |b, n| n.entity == b.id end
    .order(desc: true, nulls: Nulls::First) do |b, _n| b.order_key end
    .then_order do |b, _n| b.id end
    .limit(10)
    .select do |b, n| (id: b.id, s: n.summary) end
    .first
end

policy SearchBlocks
  allow Action::Read, for: Public do true end
  forbid Action::Read, for: Viewer do |user| user.id == "" end
end

style Pill(tone: Tone)
  case tone
  when Tone::Good then bg: color.bg
  when Tone::Bad then bg: color.accent
  end
end

view V(tone: Tone, ok: Bool)
  Section do
    case tone
    when Tone::Good then P("ok")
    when Tone::Bad then P("no")
    end
    Button("Go", on_click: run Save(tone) if ok)
    Button("Clear", on_click: Selected.clear)
  end
end
"##;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 6);
    }

    #[test]
    fn parses_each_key_and_top_level_tag_policy() {
        let src = r#"
synced tag Locked, on: Screenplay

policy Locked
  allow Action::Insert, Action::Delete, for: Viewer
end

view List(items: [String])
  Column do
    items.each(key: |s| s) do |item|
      P(item)
    end
  end
end
"#;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 3);
    }

    #[test]
    fn parses_bare_zero_arg_declarations_and_records_empty_parens() {
        let bare = r#"
predicate has_users -> Bool
  true
end

derive AllUsers
  User.all
end

query PublicPosts
  Post.all
end

mutation ClearDrafts
  x = 1
end

def greet -> String
  "hi"
end

client def reset
  Selected.clear
end

style GhostButton
  bg: Color::Transparent
end

view SiteFooter
  Spacer
  Column do
    Button("Clear", on_click: run ClearDrafts)
  end
end

route "/" -> Home
  loading
    P("...")
  end
  not_found
    P("404")
  end
end

def check_stamped(ts: Stamped<Instant>) -> String
  case ts
  when Stamped::Pending then "saving"
  when Stamped::Confirmed(v) then "saved"
  end
end
"#;
        let prog = parse_ok(bare);
        assert_eq!(prog.items.len(), 10);

        let with_empty = r#"
enum Role
  Owner()
end

policy Role
  allow Action::Read(), for: Viewer
end

predicate has_users() -> Bool
  true
end

derive AllUsers()
  User.all()
end

query PublicPosts()
  Post.all()
end

mutation ClearDrafts()
  x = reset()
end

def greet() -> String
  case x
  when None() then "a"
  when Stamped::Pending() then "b"
  when Stamped::Confirmed() then "c"
  end
end

style GhostButton(), when: State::Hover()
  bg: Color::Transparent()
end

view SiteFooter()
  Spacer()
  xs.each() do |x|
    P(x)
  end
  Button("Clear", on_click: run ClearDrafts())
end

route "/" -> Home()
  loading
    P("...")
  end
  not_found
    P("404")
  end
end
"#;
        let prog2 = parse_ok(with_empty);
        assert_eq!(prog2.items.len(), 10);
        // Verify empty_parens spans are recorded on every zero-param decl.
        match &prog2.items[0].kind {
            ItemKind::Enum(e) => assert!(e.variants[0].empty_parens.is_some()),
            _ => panic!("expected enum"),
        }
        match &prog2.items[1].kind {
            ItemKind::Policy(p) => assert!(p.rules[0].action_empty_parens[0].is_some()),
            _ => panic!("expected policy"),
        }
        match &prog2.items[2].kind {
            ItemKind::Predicate(p) => assert!(p.empty_parens.is_some()),
            _ => panic!("expected predicate"),
        }
        match &prog2.items[3].kind {
            ItemKind::Derive(d) => assert!(d.empty_parens.is_some()),
            _ => panic!("expected derive"),
        }
        match &prog2.items[4].kind {
            ItemKind::Query(q) => assert!(q.empty_parens.is_some()),
            _ => panic!("expected query"),
        }
        match &prog2.items[5].kind {
            ItemKind::Mutation(m) => assert!(m.empty_parens.is_some()),
            _ => panic!("expected mutation"),
        }
        match &prog2.items[6].kind {
            ItemKind::Def(d) => assert!(d.empty_parens.is_some()),
            _ => panic!("expected def"),
        }
        match &prog2.items[7].kind {
            ItemKind::Style(s) => {
                assert!(s.empty_parens.is_some());
                assert!(s.when[0].empty_parens.is_some());
            }
            _ => panic!("expected style"),
        }
        match &prog2.items[8].kind {
            ItemKind::View(v) => assert!(v.empty_parens.is_some()),
            _ => panic!("expected view"),
        }
        match &prog2.items[9].kind {
            ItemKind::Route(r) => assert!(r.empty_parens.is_some()),
            _ => panic!("expected route"),
        }
    }

    #[test]
    fn excessive_nesting_returns_diagnostic_instead_of_overflow() {
        let deep_expr = format!(
            "def f -> Int\n  {}1{}\nend\n",
            "(".repeat(MAX_PARSE_DEPTH + 16),
            ")".repeat(MAX_PARSE_DEPTH + 16)
        );
        let err = parse(FileId(0), &deep_expr).unwrap_err();
        assert!(
            err.iter().any(|d| d.message.contains("nesting depth")),
            "expected nesting depth diagnostic, got {err:?}"
        );

        let deep_type = format!(
            "def f(x: {}Int{}) -> Int\n  1\nend\n",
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
