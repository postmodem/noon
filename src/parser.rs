//! Hand-written recursive-descent parser for Noon (`.12pm`).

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

struct Parser<'a> {
    file: FileId,
    tokens: &'a [Token],
    pos: usize,
    in_view: bool,
    errors: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    fn new(file: FileId, tokens: &'a [Token]) -> Parser<'a> {
        Parser {
            file,
            tokens,
            pos: 0,
            in_view: false,
            errors: Vec::new(),
        }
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

    fn at_contextual_offset(&self, offset: usize, name: &str) -> bool {
        matches!(&self.peek_at(offset).kind, TokenKind::Ident(s) if s == name)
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
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.at(&TokenKind::Eof) {
            match self.parse_item() {
                Ok(item) => items.push(item),
                Err(diag) => {
                    self.errors.push(diag);
                    self.recover_top_level();
                }
            }
            self.skip_newlines();
        }
        Program { items }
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
                | Kw::Predicate
                | Kw::Route
                | Kw::Scope
                | Kw::Struct
                | Kw::Style
                | Kw::Theme
                | Kw::View,
            ) => true,
            TokenKind::Ident(s) => {
                matches!(s.as_str(), "synced" | "server" | "local" | "query" | "page")
            }
            _ => false,
        }
    }

    fn parse_item(&mut self) -> Parse<Item> {
        let start = self.peek().span;
        let kind = match &self.peek().kind {
            TokenKind::ConstIdent(_) => ItemKind::Const(self.parse_const()?),
            TokenKind::Kw(Kw::Enum) => ItemKind::Enum(self.parse_enum()?),
            TokenKind::Kw(Kw::Struct) => ItemKind::Struct(self.parse_struct()?),
            TokenKind::Kw(Kw::Auth) => ItemKind::Auth(self.parse_auth()?),
            TokenKind::Kw(Kw::Scope) => ItemKind::Scope(self.parse_scope()?),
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
                "local" => {
                    self.advance();
                    self.parse_local_item()?
                }
                "query" => ItemKind::Query(self.parse_query()?),
                "page" => ItemKind::Page(self.parse_page()?),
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
        } else {
            let expected = match tier {
                StorageTier::Synced => "expected `entity`, `component`, or `tag` after `synced`",
                StorageTier::Server => "expected `entity` or `component` after `server`",
            };
            Err(self.unexpected(expected))
        }
    }

    fn parse_local_item(&mut self) -> Parse<ItemKind> {
        if self.eat_contextual("tag") {
            Ok(ItemKind::Tag(self.parse_tag(TagTier::Local)?))
        } else if self.eat_contextual("resource") {
            Ok(ItemKind::LocalResource(self.parse_local_resource()?))
        } else if self.at_kw(Kw::Def) {
            Ok(ItemKind::Def(self.parse_def(true)?))
        } else {
            Err(self.unexpected("expected `tag`, `resource`, or `def` after `local`"))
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
            let fields = if self.eat(&TokenKind::LParen) {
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
                self.expect(&TokenKind::RParen, "expected `)` after variant fields")?;
                fs
            } else {
                Vec::new()
            };
            self.expect_stmt_end()?;
            variants.push(EnumVariant {
                name: v_name,
                fields,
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
        let (columns, indexes, policy) = self.parse_table_body()?;
        Ok(ScopeDecl {
            name,
            columns,
            indexes,
            policy,
        })
    }

    fn parse_entity(&mut self, tier: StorageTier) -> Parse<EntityDecl> {
        let name = self.expect_type_ident("expected `PascalCase` entity name")?;
        let scope = if self.eat_kw(Kw::In) {
            Some(self.expect_type_ident("expected `PascalCase` scope name after `in`")?)
        } else {
            None
        };
        let (columns, indexes, policy) = self.parse_table_body()?;
        Ok(EntityDecl {
            tier,
            name,
            scope,
            columns,
            indexes,
            policy,
        })
    }

    fn parse_component(&mut self, tier: StorageTier) -> Parse<ComponentDecl> {
        let name = self.expect_type_ident("expected `PascalCase` component name")?;
        self.expect_contextual("on")?;
        let target = self.expect_type_ident("expected `PascalCase` target name after `on`")?;
        let (columns, indexes, policy) = self.parse_table_body()?;
        Ok(ComponentDecl {
            tier,
            name,
            target,
            columns,
            indexes,
            policy,
        })
    }

    fn parse_tag(&mut self, tier: TagTier) -> Parse<TagDecl> {
        let name = self.expect_type_ident("expected `PascalCase` tag name")?;
        self.expect_contextual("on")?;
        let target = self.expect_type_ident("expected `PascalCase` target name after `on`")?;
        self.expect_stmt_end()?;
        self.skip_newlines();
        let policy = if tier == TagTier::Synced && self.at_contextual("policy") {
            let p = self.parse_policy_block()?;
            self.skip_newlines();
            self.expect_kw(Kw::End)?;
            Some(p)
        } else {
            None
        };
        Ok(TagDecl {
            tier,
            name,
            target,
            policy,
        })
    }

    fn parse_local_resource(&mut self) -> Parse<LocalResourceDecl> {
        let name = self.expect_type_ident("expected `PascalCase` local resource name")?;
        self.skip_newlines();
        let mut fields = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            fields.push(self.parse_field_decl()?);
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(LocalResourceDecl { name, fields })
    }

    fn parse_table_body(
        &mut self,
    ) -> Parse<(Vec<ColumnDecl>, Vec<IndexDecl>, Option<PolicyBlock>)> {
        self.skip_newlines();
        let mut columns = Vec::new();
        let mut indexes = Vec::new();
        let mut policy = None;

        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            if self.at_contextual("policy") && self.peek_at(1).kind != TokenKind::Colon {
                if policy.is_some() {
                    return Err(
                        Diagnostic::new("duplicate `policy` block", self.peek().span)
                            .label("combine all rules into a single `policy ... end` block"),
                    );
                }
                policy = Some(self.parse_policy_block()?);
            } else if self.at_contextual("index") && self.peek_at(1).kind != TokenKind::Colon {
                indexes.push(self.parse_index_decl()?);
            } else {
                columns.push(self.parse_column_decl()?);
            }
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok((columns, indexes, policy))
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

    fn parse_index_decl(&mut self) -> Parse<IndexDecl> {
        let start = self.expect_contextual("index")?;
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
        let unique = self.eat_contextual("unique");
        self.expect_stmt_end()?;
        Ok(IndexDecl {
            name,
            columns,
            unique,
            span: self.span_from(start),
        })
    }

    fn parse_policy_block(&mut self) -> Parse<PolicyBlock> {
        let start = self.expect_contextual("policy")?;
        self.skip_newlines();
        let mut rules = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            let r_start = self.peek().span;
            let effect = if self.eat_contextual("allow") {
                PolicyEffect::Allow
            } else if self.eat_contextual("forbid") {
                PolicyEffect::Forbid
            } else {
                return Err(self.unexpected("expected `allow` or `forbid` in `policy` block"));
            };

            let mut actions = Vec::new();
            loop {
                let action = if self.eat_contextual("read") {
                    PolicyAction::Read
                } else if self.eat_contextual("insert") {
                    PolicyAction::Insert
                } else if self.eat_contextual("update") {
                    PolicyAction::Update
                } else if self.eat_contextual("delete") {
                    PolicyAction::Delete
                } else {
                    return Err(self.unexpected("expected `read`, `insert`, `update`, or `delete`"));
                };
                actions.push(action);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }

            let audience = if self.eat_contextual("for") {
                if self.eat_contextual("user") {
                    PolicyAudience::User
                } else if self.eat_contextual("public") {
                    PolicyAudience::Public
                } else {
                    return Err(self.unexpected("expected `user` or `public` after `for`"));
                }
            } else {
                PolicyAudience::Any
            };

            let condition = if self.eat_kw(Kw::When) {
                Some(self.parse_expr()?)
            } else {
                None
            };

            self.expect_stmt_end()?;
            rules.push(PolicyRule {
                effect,
                actions,
                audience,
                condition,
                span: self.span_from(r_start),
            });
            self.skip_newlines();
        }
        self.expect_kw(Kw::End)?;
        Ok(PolicyBlock {
            rules,
            span: self.span_from(start),
        })
    }

    fn parse_params(&mut self) -> Parse<Vec<Param>> {
        self.expect(&TokenKind::LParen, "expected `(`")?;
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
        self.expect(&TokenKind::RParen, "expected `)` after parameters")?;
        Ok(params)
    }

    fn parse_predicate(&mut self) -> Parse<PredicateDecl> {
        self.expect_kw(Kw::Predicate)?;
        let name = self.expect_ident("expected `snake_case` predicate name")?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::Arrow, "expected `-> Bool` on `predicate`")?;
        let ret = self.parse_type()?;
        let body = self.parse_block_until_end()?;
        Ok(PredicateDecl {
            name,
            params,
            ret,
            body,
        })
    }

    fn parse_derive(&mut self) -> Parse<DeriveDecl> {
        self.expect_kw(Kw::Derive)?;
        let name = self.expect_type_ident("expected `PascalCase` derive name")?;
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let body = self.parse_block_until_end()?;
        Ok(DeriveDecl {
            name,
            params,
            ret,
            body,
        })
    }

    fn parse_query(&mut self) -> Parse<QueryDecl> {
        self.expect_contextual("query")?;
        let name = self.expect_ident("expected `snake_case` query name")?;
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.skip_newlines();
        let policy = if self.at_contextual("policy") && self.peek_at(1).kind != TokenKind::Colon {
            Some(self.parse_policy_block()?)
        } else {
            None
        };
        let body = self.parse_block_until_end()?;
        Ok(QueryDecl {
            name,
            params,
            ret,
            policy,
            body,
        })
    }

    fn parse_def(&mut self, local: bool) -> Parse<DefDecl> {
        self.expect_kw(Kw::Def)?;
        let name = self.expect_ident("expected `snake_case` function name")?;
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let body = self.parse_block_until_end()?;
        Ok(DefDecl {
            local,
            name,
            params,
            ret,
            body,
        })
    }

    fn parse_mutation(&mut self) -> Parse<MutationDecl> {
        self.expect_kw(Kw::Mutation)?;
        let name = self.expect_ident("expected `snake_case` mutation name")?;
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let body = self.parse_block_until_end()?;
        Ok(MutationDecl {
            name,
            params,
            ret,
            body,
        })
    }

    fn parse_theme(&mut self) -> Parse<ThemeDecl> {
        self.expect_kw(Kw::Theme)?;
        let name = self.expect_type_ident("expected `PascalCase` theme name")?;
        self.skip_newlines();
        let mut sections = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            let s_start = self.peek().span;
            let kind = if self.eat_contextual("color") {
                ThemeSectionKind::Color
            } else if self.eat_contextual("dark") {
                ThemeSectionKind::Dark
            } else if self.eat_contextual("space") {
                ThemeSectionKind::Space
            } else if self.eat_contextual("radius") {
                ThemeSectionKind::Radius
            } else if self.eat_contextual("font") {
                ThemeSectionKind::Font
            } else {
                return Err(self.unexpected(
                    "expected `color`, `dark`, `space`, `radius`, or `font` section in `theme`",
                ));
            };
            self.skip_newlines();
            let mut entries = Vec::new();
            while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
                let e_start = self.peek().span;
                let e_name = self.expect_ident("expected `snake_case` token name")?;
                self.expect(&TokenKind::Colon, "expected `:` after token name")?;
                let value = match kind {
                    ThemeSectionKind::Color | ThemeSectionKind::Dark => {
                        let tok = self.peek();
                        if let TokenKind::Color(hex) = &tok.kind {
                            let span = tok.span;
                            self.advance();
                            ThemeValue::Color(hex.clone(), span)
                        } else {
                            return Err(
                                self.unexpected("expected `#rgb` or `#rrggbb` color literal")
                            );
                        }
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
                                TokenKind::Ident(g) => {
                                    let span = tok.span;
                                    let g = g.clone();
                                    self.advance();
                                    stack.push(FontItem::Generic(Ident { name: g, span }));
                                }
                                _ => {
                                    return Err(self.unexpected(
                                        "expected quoted font family or generic token (`system_sans`, `sans_serif`, `serif`, `monospace`)",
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
        Ok(ThemeDecl { name, sections })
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
        let params = if self.at(&TokenKind::LParen) {
            self.parse_params()?
        } else {
            Vec::new()
        };
        self.skip_newlines();
        let entries = self.parse_style_entries(false)?;
        self.expect_kw(Kw::End)?;
        Ok(StyleDecl {
            name,
            params,
            entries,
        })
    }

    fn parse_style_entries(&mut self, stop_at_arm: bool) -> Parse<Vec<StyleEntry>> {
        let mut entries = Vec::new();
        while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
            if stop_at_arm && (self.at_kw(Kw::When) || self.at_kw(Kw::Else)) {
                break;
            }
            if self.at_kw(Kw::Case) {
                entries.push(self.parse_style_case()?);
            } else if let Some(state_kind) = self.peek_style_state() {
                let s_start = self.advance().span;
                self.skip_newlines();
                let mut props = Vec::new();
                while !self.at_kw(Kw::End) && !self.at(&TokenKind::Eof) {
                    props.push(self.parse_style_prop()?);
                    self.skip_newlines();
                }
                self.expect_kw(Kw::End)?;
                entries.push(StyleEntry::State {
                    kind: state_kind,
                    props,
                    span: self.span_from(s_start),
                });
            } else {
                entries.push(StyleEntry::Prop(self.parse_style_prop()?));
            }
            self.skip_newlines();
        }
        Ok(entries)
    }

    fn peek_style_state(&self) -> Option<StyleStateKind> {
        if self.peek_at(1).kind == TokenKind::Colon {
            return None;
        }
        match &self.peek().kind {
            TokenKind::Ident(s) => match s.as_str() {
                "hover" => Some(StyleStateKind::Hover),
                "focus" => Some(StyleStateKind::Focus),
                "active" => Some(StyleStateKind::Active),
                "disabled" => Some(StyleStateKind::Disabled),
                "print" => Some(StyleStateKind::Print),
                _ => None,
            },
            _ => None,
        }
    }

    fn parse_style_case(&mut self) -> Parse<StyleEntry> {
        let start = self.expect_kw(Kw::Case)?;
        let subject = self.parse_expr()?;
        self.skip_newlines();
        let mut arms = Vec::new();
        while self.at_kw(Kw::When) {
            let a_start = self.advance().span;
            let patterns = self.parse_pattern_list()?;
            self.skip_newlines();
            let entries = self.parse_style_entries(true)?;
            arms.push(StyleCaseArm {
                patterns,
                entries,
                span: self.span_from(a_start),
            });
            self.skip_newlines();
        }
        let else_entries = if self.eat_kw(Kw::Else) {
            self.skip_newlines();
            Some(self.parse_style_entries(true)?)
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
        self.expect(&TokenKind::Colon, "expected `:` after style property name")?;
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
        let params = if self.at(&TokenKind::LParen) {
            self.parse_params()?
        } else {
            Vec::new()
        };
        self.skip_newlines();

        let mut loading = None;
        let mut not_found = None;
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
            } else {
                return Err(self.unexpected("expected `loading` or `not_found` block in `route`"));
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
            loading,
            not_found,
        })
    }

    fn parse_view(&mut self) -> Parse<ViewDecl> {
        self.expect_kw(Kw::View)?;
        let name = self.expect_type_ident("expected `PascalCase` view name")?;
        let params = if self.at(&TokenKind::LParen) {
            self.parse_params()?
        } else {
            Vec::new()
        };
        let prev = self.in_view;
        self.in_view = true;
        let body = self.parse_block_until_end();
        self.in_view = prev;
        Ok(ViewDecl {
            name,
            params,
            body: body?,
        })
    }

    fn parse_type(&mut self) -> Parse<TypeExpr> {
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

        // Foreign-idiom statement starters.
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

        // Control statements.
        if self.eat_kw(Kw::Return) {
            let val = if matches!(
                self.peek().kind,
                TokenKind::Newline
                    | TokenKind::Kw(Kw::End | Kw::Else | Kw::Elsif | Kw::When)
                    | TokenKind::Eof
            ) {
                None
            } else {
                Some(self.parse_expr()?)
            };
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Return(val),
                span: self.span_from(start),
            });
        }
        if self.eat_kw(Kw::Break) {
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Break,
                span: self.span_from(start),
            });
        }
        if self.eat_kw(Kw::Continue) {
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Continue,
                span: self.span_from(start),
            });
        }
        if self.eat_kw(Kw::While) {
            let cond = self.parse_expr()?;
            let body = self.parse_block_until_end()?;
            return Ok(Stmt {
                kind: StmtKind::While { cond, body },
                span: self.span_from(start),
            });
        }
        if self.eat_kw(Kw::Each) {
            let collection = self.parse_expr()?;
            let key = if self.eat(&TokenKind::Comma) {
                let k_start = self.expect_contextual("key")?;
                self.expect(&TokenKind::Colon, "expected `:` after `key`")?;
                self.expect(&TokenKind::Pipe, "expected `|item|` key extractor")?;
                let param = self.expect_ident("expected `snake_case` key parameter name")?;
                self.expect(&TokenKind::Pipe, "expected closing `|`")?;
                let expr = self.parse_expr()?;
                Some(EachKey {
                    param,
                    expr,
                    span: self.span_from(k_start),
                })
            } else {
                None
            };
            self.expect_kw(Kw::Do)?;
            self.expect(&TokenKind::Pipe, "expected `|item|` after `do` in `each`")?;
            let binding = self.expect_ident("expected `snake_case` loop binding name")?;
            self.expect(&TokenKind::Pipe, "expected closing `|`")?;
            let body = self.parse_block_until_end()?;
            return Ok(Stmt {
                kind: StmtKind::Each {
                    collection,
                    key,
                    binding,
                    body,
                },
                span: self.span_from(start),
            });
        }

        // Local assignment: `x = expr`, `x: Type = expr`, `x += expr`.
        if let TokenKind::Ident(_) = &self.peek().kind {
            if self.peek_at(1).kind == TokenKind::Colon {
                let name = self.expect_ident("expected local name")?;
                self.advance(); // ':'
                let ty = self.parse_type()?;
                self.expect(&TokenKind::Eq, "expected `=` after local type annotation")?;
                let value = self.parse_expr()?;
                self.expect_stmt_end()?;
                return Ok(Stmt {
                    kind: StmtKind::Assign {
                        target: AssignTarget::Local(name),
                        ty: Some(ty),
                        op: AssignOp::Assign,
                        value,
                    },
                    span: self.span_from(start),
                });
            }
            if let Some(op) = assign_op_of(&self.peek_at(1).kind) {
                let name = self.expect_ident("expected local name")?;
                self.advance();
                let value = self.parse_expr()?;
                self.expect_stmt_end()?;
                return Ok(Stmt {
                    kind: StmtKind::Assign {
                        target: AssignTarget::Local(name),
                        ty: None,
                        op,
                        value,
                    },
                    span: self.span_from(start),
                });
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
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Assign {
                    target: AssignTarget::ResourceField { resource, field },
                    ty: None,
                    op,
                    value,
                },
                span: self.span_from(start),
            });
        }

        // Contextual mutation / ECS / handler statements.
        if let Some(stmt) = self.try_parse_action_stmt()? {
            self.expect_stmt_end()?;
            return Ok(stmt);
        }

        // View elements inside `view`, `loading`, and `not_found`.
        if self.in_view && self.looks_like_view_element() {
            let name = self.expect_ident("expected element name")?;
            let args = if self.at(&TokenKind::LParen) {
                self.parse_call_args(true)?
            } else {
                Vec::new()
            };
            let body = if self.eat_kw(Kw::Do) {
                Some(self.parse_block_until_end()?)
            } else {
                None
            };
            self.expect_stmt_end()?;
            return Ok(Stmt {
                kind: StmtKind::Element { name, args, body },
                span: self.span_from(start),
            });
        }

        // Expression statement.
        let expr = self.parse_expr()?;
        self.expect_stmt_end()?;
        Ok(Stmt {
            kind: StmtKind::Expr(expr),
            span: self.span_from(start),
        })
    }

    /// Parses a single mutation / ECS / handler statement (without trailing newline check).
    fn try_parse_action_stmt(&mut self) -> Parse<Option<Stmt>> {
        let start = self.peek().span;
        if self.at_contextual("spawn") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let target = self.expect_type_ident("expected `PascalCase` entity or scope name")?;
            let args = self.parse_call_args(false)?;
            let scope = if self.eat_kw(Kw::In) {
                Some(self.parse_expr()?)
            } else {
                None
            };
            return Ok(Some(Stmt {
                kind: StmtKind::Spawn {
                    target,
                    args,
                    scope,
                },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("update") && self.next_starts_target_expr() {
            self.advance();
            let target = self.parse_target_expr_before_call()?;
            let args = self.parse_call_args(false)?;
            return Ok(Some(Stmt {
                kind: StmtKind::Update { target, args },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("despawn") && self.next_starts_target_expr() {
            self.advance();
            let target = self.parse_expr()?;
            return Ok(Some(Stmt {
                kind: StmtKind::Despawn { target },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("set") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let component = self.expect_type_ident("expected `PascalCase` component name")?;
            self.expect_contextual("on")?;
            let target = self.parse_target_expr_before_call()?;
            let args = self.parse_call_args(false)?;
            return Ok(Some(Stmt {
                kind: StmtKind::SetComponent {
                    component,
                    target,
                    args,
                },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("remove") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let item = self.expect_type_ident("expected `PascalCase` component or tag name")?;
            self.expect_contextual("from")?;
            let target = self.parse_expr()?;
            return Ok(Some(Stmt {
                kind: StmtKind::Remove { item, target },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("add") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let tag = self.expect_type_ident("expected `PascalCase` tag name")?;
            self.expect_contextual("to")?;
            let target = self.parse_expr()?;
            return Ok(Some(Stmt {
                kind: StmtKind::AddTag { tag, target },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("clear") && matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_)) {
            self.advance();
            let tag = self.expect_type_ident("expected `PascalCase` tag name")?;
            return Ok(Some(Stmt {
                kind: StmtKind::ClearTag { tag },
                span: self.span_from(start),
            }));
        }

        if self.at_contextual("run") && matches!(self.peek_at(1).kind, TokenKind::Ident(_)) {
            self.advance();
            let name = self.expect_ident("expected `snake_case` mutation name")?;
            let args = self.parse_call_args(false)?;
            return Ok(Some(Stmt {
                kind: StmtKind::RunMutation { name, args },
                span: self.span_from(start),
            }));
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

    fn next_starts_target_expr(&self) -> bool {
        matches!(
            self.peek_at(1).kind,
            TokenKind::Ident(_) | TokenKind::TypeIdent(_) | TokenKind::GetBang
        )
    }

    /// Parses the target expression of `update target(...)` or `set Comp on target(...)`
    /// without consuming the trailing `(...)` field argument list as a call.
    fn parse_target_expr_before_call(&mut self) -> Parse<Expr> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::Dot) {
                let field = if self.at_kw(Kw::Scope) {
                    let span = self.advance().span;
                    Ident {
                        name: "scope".into(),
                        span,
                    }
                } else {
                    self.expect_ident("expected field name after `.`")?
                };
                let span = expr.span.to(field.span);
                expr = Expr {
                    kind: ExprKind::Field {
                        target: Box::new(expr),
                        field,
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

    fn looks_like_view_element(&self) -> bool {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return false;
        };
        if matches!(name.as_str(), "from" | "exists" | "get") {
            return false;
        }
        if self.peek_at(1).kind == TokenKind::Kw(Kw::Do) {
            return true;
        }
        if is_view_element_name(name)
            && matches!(
                self.peek_at(1).kind,
                TokenKind::LParen | TokenKind::Newline | TokenKind::Kw(Kw::End)
            )
        {
            return true;
        }
        false
    }

    fn parse_expr(&mut self) -> Parse<Expr> {
        if self.at_contextual("from") && self.next_starts_from_source() {
            let query = self.parse_query_expr()?;
            let span = query.span;
            return Ok(Expr {
                kind: ExprKind::Query(Box::new(query)),
                span,
            });
        }
        self.parse_or()
    }

    fn next_starts_from_source(&self) -> bool {
        matches!(self.peek_at(1).kind, TokenKind::TypeIdent(_))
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
            let expr = self.parse_unary()?;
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
            // Fold `-<int_literal>` cleanly while preserving 53-bit range checks.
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
            let expr = self.parse_unary()?;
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
            if self.eat(&TokenKind::Dot) {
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
                    _ => {
                        return Err(
                            self.unexpected("expected field, method, or variant name after `.`")
                        );
                    }
                };
                if self.at(&TokenKind::LParen) {
                    let args = self.parse_call_args(false)?;
                    let span = expr.span.to(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            target: Box::new(expr),
                            method: member,
                            args,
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
                let args = self.parse_call_args(self.in_view)?;
                let span = expr.span.to(self.prev_span());
                expr = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(expr),
                        args,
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
            TokenKind::Color(hex) => {
                let hex = hex.clone();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Color(hex),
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
            TokenKind::GetBang => {
                self.advance();
                self.parse_get_expr(start, true)
            }
            TokenKind::Ident(s) if s == "get" && self.peek_at(1).kind == TokenKind::LParen => {
                self.advance();
                self.parse_get_expr(start, false)
            }
            TokenKind::Ident(s) if s == "exists" && self.peek_at(1).kind == TokenKind::LParen => {
                self.advance();
                self.advance(); // '('
                let query = self.parse_query_expr()?;
                let end = self.expect(&TokenKind::RParen, "expected `)` after `exists` query")?;
                Ok(Expr {
                    kind: ExprKind::Exists(Box::new(query)),
                    span: start.to(end),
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
            TokenKind::Kw(Kw::Scope) => {
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Var("scope".into()),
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
                StrPiece::Interp(tokens) => {
                    let mut sub = Parser::new(self.file, tokens);
                    let expr = sub.parse_expr()?;
                    if !sub.at(&TokenKind::InterpEnd) {
                        return Err(sub.unexpected("expected `}` after interpolated expression"));
                    }
                    parts.push(StrPart::Expr(expr));
                }
            }
        }
        Ok(parts)
    }

    fn parse_get_expr(&mut self, start: Span, bang: bool) -> Parse<Expr> {
        self.expect(&TokenKind::LParen, "expected `(` after `get`")?;
        let entity = self.expect_type_ident("expected `PascalCase` entity or scope name")?;
        self.expect(&TokenKind::Comma, "expected `,` after entity name")?;
        let id = self.parse_expr()?;
        let end = self.expect(&TokenKind::RParen, "expected `)` after id expression")?;
        Ok(Expr {
            kind: ExprKind::Get {
                bang,
                entity,
                id: Box::new(id),
            },
            span: start.to(end),
        })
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

    fn parse_call_args(&mut self, allow_view_props: bool) -> Parse<Vec<CallArg>> {
        self.expect(&TokenKind::LParen, "expected `(`")?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let a_start = self.peek().span;
            let named_key = match &self.peek().kind {
                TokenKind::Ident(s) if self.peek_at(1).kind == TokenKind::Colon => {
                    let span = self.peek().span;
                    let name = s.clone();
                    self.advance();
                    self.advance(); // ':'
                    Some(Ident { name, span })
                }
                TokenKind::Kw(Kw::When)
                    if allow_view_props && self.peek_at(1).kind == TokenKind::Colon =>
                {
                    let span = self.advance().span;
                    self.advance(); // ':'
                    Some(Ident {
                        name: "when".into(),
                        span,
                    })
                }
                TokenKind::Kw(Kw::Style)
                    if allow_view_props && self.peek_at(1).kind == TokenKind::Colon =>
                {
                    let span = self.advance().span;
                    self.advance(); // ':'
                    Some(Ident {
                        name: "style".into(),
                        span,
                    })
                }
                _ => None,
            };

            let value = if let Some(ref key) = named_key {
                if allow_view_props && key.name.starts_with("on_") {
                    self.parse_handler_arg()?
                } else if allow_view_props
                    && matches!(key.name.as_str(), "align" | "justify" | "align_self")
                    && self.at_kw(Kw::End)
                {
                    let end_span = self.advance().span;
                    Expr {
                        kind: ExprKind::Var("end".into()),
                        span: end_span,
                    }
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
        self.expect(&TokenKind::RParen, "expected `)` after arguments")?;
        Ok(args)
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

        // Single-statement handler: `run ...`, `navigate(...)`, `add ...`, `remove ...`, `clear ...`, `Resource.field = ...`.
        let prev = self.in_view;
        self.in_view = false;
        let maybe_action = self.try_parse_action_stmt();
        self.in_view = prev;
        if let Some(stmt) = maybe_action? {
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
            return Ok(Expr {
                span: stmt.span,
                kind: ExprKind::HandlerStmt(Box::new(stmt)),
            });
        }

        self.parse_expr()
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
            let body = self.parse_block_body()?;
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
                if self.eat(&TokenKind::Dot) {
                    let variant = self.expect_type_ident("expected variant name after `.`")?;
                    let fields = if self.eat(&TokenKind::LParen) {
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
                        fs
                    } else {
                        Vec::new()
                    };
                    PatternKind::EnumVariant {
                        enum_name: Ident { name, span: start },
                        variant,
                        fields,
                    }
                } else if self.eat(&TokenKind::LParen) {
                    let binding = self.parse_pattern_binding()?;
                    self.expect(&TokenKind::RParen, "expected `)` after payload binding")?;
                    PatternKind::PreludePayload {
                        variant: name,
                        binding,
                    }
                } else {
                    PatternKind::PreludeUnit(name)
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

    fn parse_query_expr(&mut self) -> Parse<QueryExpr> {
        let start = self.expect_contextual("from")?;
        let target = self.expect_type_ident("expected `PascalCase` table or derive name")?;
        let target_args = if self.at(&TokenKind::LParen) {
            Some(self.parse_call_args(false)?)
        } else {
            None
        };
        self.expect_contextual("as")?;
        let alias = self.expect_ident("expected `snake_case` query alias")?;
        let scope = if self.eat_kw(Kw::In) {
            Some(self.parse_expr()?)
        } else {
            None
        };

        let mut with_filters = Vec::new();
        let mut without_filters = Vec::new();
        while self.eat(&TokenKind::Comma) {
            if self.eat_contextual("with") {
                self.expect(&TokenKind::Colon, "expected `:` after `with`")?;
                loop {
                    with_filters.push(self.expect_type_ident("expected tag or component name")?);
                    if self.at(&TokenKind::Comma)
                        && !self.at_contextual_offset(1, "with")
                        && !self.at_contextual_offset(1, "without")
                    {
                        self.advance();
                    } else {
                        break;
                    }
                }
            } else if self.eat_contextual("without") {
                self.expect(&TokenKind::Colon, "expected `:` after `without`")?;
                loop {
                    without_filters.push(self.expect_type_ident("expected tag or component name")?);
                    if self.at(&TokenKind::Comma)
                        && !self.at_contextual_offset(1, "with")
                        && !self.at_contextual_offset(1, "without")
                    {
                        self.advance();
                    } else {
                        break;
                    }
                }
            } else {
                return Err(self.unexpected("expected `with:` or `without:` filter clause"));
            }
        }

        let source = QuerySource {
            target,
            target_args,
            alias,
            scope,
            with_filters,
            without_filters,
            span: self.span_from(start),
        };

        let mut stages = Vec::new();
        while self.eat(&TokenKind::PipeGt) {
            stages.push(self.parse_query_stage()?);
        }

        Ok(QueryExpr {
            source,
            stages,
            span: self.span_from(start),
        })
    }

    fn parse_query_stage(&mut self) -> Parse<QueryStage> {
        let start = self.peek().span;
        if self.eat_contextual("where") {
            let cond = self.parse_expr()?;
            Ok(QueryStage::Where {
                cond,
                span: self.span_from(start),
            })
        } else if self.eat_contextual("join") {
            let target = self.expect_type_ident("expected `PascalCase` table name after `join`")?;
            self.expect_contextual("as")?;
            let alias = self.expect_ident("expected `snake_case` join alias")?;
            self.expect_contextual("on")?;
            let on = self.parse_expr()?;
            Ok(QueryStage::Join {
                target,
                alias,
                on,
                span: self.span_from(start),
            })
        } else if self.eat_contextual("order") {
            self.expect_contextual("by")?;
            let mut keys = Vec::new();
            loop {
                let k_start = self.peek().span;
                let expr = self.parse_expr()?;
                let dir = if self.eat_contextual("asc") {
                    SortDir::Asc
                } else if self.eat_contextual("desc") {
                    SortDir::Desc
                } else {
                    SortDir::Asc
                };
                let nulls = if self.eat_contextual("nulls") {
                    if self.eat_contextual("first") {
                        Some(NullsOrder::First)
                    } else if self.eat_contextual("last") {
                        Some(NullsOrder::Last)
                    } else {
                        return Err(self.unexpected("expected `first` or `last` after `nulls`"));
                    }
                } else {
                    None
                };
                keys.push(OrderKeyExpr {
                    expr,
                    dir,
                    nulls,
                    span: self.span_from(k_start),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            Ok(QueryStage::OrderBy {
                keys,
                span: self.span_from(start),
            })
        } else if self.eat_contextual("limit") {
            let count = self.parse_expr()?;
            Ok(QueryStage::Limit {
                count,
                span: self.span_from(start),
            })
        } else if self.eat_contextual("select") {
            self.expect(&TokenKind::LParen, "expected `(` after `select`")?;
            let mut fields = Vec::new();
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                let name = self.expect_ident("expected `snake_case` projected field name")?;
                self.expect(&TokenKind::Colon, "expected `:` in `select` projection")?;
                let expr = self.parse_expr()?;
                fields.push((name, expr));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "expected `)` after `select` fields")?;
            Ok(QueryStage::Select {
                fields,
                span: self.span_from(start),
            })
        } else if self.eat_contextual("first") {
            Ok(QueryStage::First {
                span: self.span_from(start),
            })
        } else {
            Err(self.unexpected(
                "expected query stage `where`, `join`, `order by`, `limit`, `select`, or `first`",
            ))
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

fn is_view_element_name(name: &str) -> bool {
    matches!(
        name,
        "main"
            | "header"
            | "nav"
            | "section"
            | "article"
            | "aside"
            | "footer"
            | "form"
            | "label"
            | "button"
            | "link"
            | "column"
            | "row"
            | "wrap"
            | "grid"
            | "box"
            | "h1"
            | "h2"
            | "h3"
            | "h4"
            | "h5"
            | "h6"
            | "p"
            | "span"
            | "input"
            | "textarea"
            | "spacer"
    )
}

fn extract_static_string(pieces: &[StrPiece], span: Span) -> Parse<String> {
    let mut out = String::new();
    for piece in pieces {
        match piece {
            StrPiece::Lit(s) => out.push_str(s),
            StrPiece::Interp(_) => {
                return Err(Diagnostic::new(
                    "interpolation is not allowed in this string literal",
                    span,
                )
                .label("use a static string literal without `{...}`"));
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
        TokenKind::Color(c) => format!("color `{c}`"),
        TokenKind::Str(_) => "string literal".into(),
        TokenKind::LParen => "`(`".into(),
        TokenKind::RParen => "`)`".into(),
        TokenKind::LBracket => "`[`".into(),
        TokenKind::RBracket => "`]`".into(),
        TokenKind::Comma => "`,`".into(),
        TokenKind::Colon => "`:`".into(),
        TokenKind::Dot => "`.`".into(),
        TokenKind::Pipe => "`|`".into(),
        TokenKind::PipeGt => "`|>`".into(),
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

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_ok(src: &str) -> Program {
        parse(FileId(0), src).unwrap_or_else(|errs| {
            panic!("expected parse success, got errors: {errs:#?}");
        })
    }

    #[test]
    fn parses_full_screenplay_program() {
        let src = r#"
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

  policy
    allow read for user when row.id == user.id
  end
end

auth User

scope Screenplay
  title: String
  stamped updated_at: Instant

  policy
    allow read for user when is_member(user, scope)
    allow insert for user when true
    allow update for user when can_edit(user, scope)
    allow delete for user when is_owner(user, scope)
    forbid update, delete when scope.has?(Archived)
  end
end

synced entity Membership
  screenplay: Screenplay
  user: User
  role: Role

  index by_script_user(screenplay, user) unique

  policy
    allow read for user when row.user == user.id || is_member(user, row.screenplay)
    allow insert, update, delete for user when is_owner(user, row.screenplay)
  end
end

synced entity Block in Screenplay
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index by_script_order(order_key, id)
end

synced tag Archived on Screenplay

synced component BeatNote on Block
  summary: String
end

server component Moderation on Block
  flag: Bool = false
  reason: String = ""
end

local tag Selected on Block

local resource EditorState
  show_outline: Bool = true
end

server entity AuditLog
  actor: User
  event: String
  created_at: Instant
end

predicate is_member(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
  )
end

predicate can_edit(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
      |> where m.role == Role.Owner || m.role == Role.Writer
  )
end

predicate is_owner(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
      |> where m.role == Role.Owner
  )
end

derive OrderedBlocks(script: Screenplay)
  from Block as b in script
    |> order by b.order_key asc, b.id asc
end

derive Scenes(script: Screenplay)
  from OrderedBlocks(script) as b
    |> where b.kind == BlockKind.SceneHeading
end

derive AnnotatedBlocks(script: Screenplay)
  from Block as b in script, with: BeatNote
    |> order by b.order_key asc, b.id asc
end

derive ScriptMetrics(script: Screenplay)
  blocks = OrderedBlocks(script)
  scenes = Scenes(script)
  (scenes: scenes.len, blocks: blocks.len)
end

def next_block_kind(kind: BlockKind) -> BlockKind
  case kind
  when BlockKind.SceneHeading
    BlockKind.Action
  when BlockKind.Character, BlockKind.Parenthetical
    BlockKind.Dialogue
  when BlockKind.Transition
    BlockKind.SceneHeading
  else
    kind
  end
end

def guard_example(x: Int) -> Int
  unless x > 0
    return 0
  else
    if x == 1
      10
    elsif x == 2
      20
    else
      x
    end
  end
end

mutation update_block_text(block: Block, text: String)
  update block(text: text)
end

mutation split_block(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
)
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.len)
  update block(text: head)
  spawn Block(
    id: new_id,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  ) in block.scope
end

mutation archive_screenplay(script: Screenplay)
  add Archived to script
end

local def select_only(target: Block)
  clear Selected
  add Selected to target
end

theme Paper
  color
    bg: #f6f4ef
    surface: #ffffff
    ink: #1c1917
    muted: #6b6560
    border: #e2ddd5
    accent: #b45309
  end
  dark
    bg: #141312
    surface: #1e1c1a
    ink: #f5f2eb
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
    ui: "Inter", system_sans
    script: "Courier Prime", "Courier New", monospace
  end
end

page ScriptPrint
  size: letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
end

style Badge(tone: BadgeTone)
  size: 12px
  weight: medium
  radius: radius.sm
  pad: (y: 2px, x: space.sm)
  case tone
  when BadgeTone.Warning
    bg: color.accent
    ink: color.surface
  when BadgeTone.Pending
    bg: color.border
    ink: color.muted
  when BadgeTone.Saved
    bg: color.surface
    ink: color.ink
  end
end

style OutlineItem(selected: Bool)
  bg: if selected then color.border else transparent end
  hover
    bg: color.border
    ink: color.ink
  end
  print
    hide: true
  end
end

route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)
  loading
    p("Loading script...", pad: space.lg)
  end
  not_found
    p("Screenplay not found or access denied.", pad: space.lg)
  end
end

view ScriptWorkspace(script: Screenplay)
  main(column, width: fill, min_height: 100vh) do
    header(row, width: fill, align: center, justify: between, pad: (y: space.md, x: space.lg)) do
      h1(script.title, size: 18px, weight: semibold)
      span("Archived", style: Badge(BadgeTone.Warning), when: script.has?(Archived))
      button("Archive", align_self: end, on_click: run archive_screenplay(script))
    end
    row(width: fill, grow: 1) do
      aside(column, width: 240px, gap: space.xs, when: EditorState.show_outline) do
        h2("SCENES", size: 12px, weight: semibold)
        each Scenes(script) do |scene|
          button(
            scene.text,
            width: fill,
            align: start,
            style: OutlineItem(selected: scene.has?(Selected)),
            on_click: select_only(scene),
          )
        end
      end
      section(column, grow: 1) do
        each OrderedBlocks(script) do |block|
          textarea(
            value: block.text,
            label: "Block text",
            on_input: do |val|
              run update_block_text(block: block, text: val)
            end,
          )
        end
      end
    end
  end
end
"#;
        let program = parse_ok(src);
        assert!(program.items.len() >= 25);
    }

    #[test]
    fn rejects_unless_with_elsif() {
        let src = "def f(x: Bool) -> Int\n  unless x\n    1\n  elsif x\n    2\n  end\nend\n";
        let errs = parse(FileId(0), src).unwrap_err();
        assert!(errs[0].message.contains("unless"));
        assert!(errs[0].message.contains("elsif"));
    }

    #[test]
    fn foreign_idiom_hints() {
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
  when MailError.InvalidAddress
    "bad"
  when MailError.DeliveryFailed(code: c, message: _)
    "failed {c}"
  end
end
"#;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 2);
    }

    #[test]
    fn parses_each_key_and_synced_tag_policy() {
        let src = r#"
synced tag Locked on Screenplay
  policy
    allow insert, delete for user when true
  end
end

view List(items: [String])
  column do
    each items, key: |s| s do |item|
      p(item)
    end
  end
end
"#;
        let prog = parse_ok(src);
        assert_eq!(prog.items.len(), 2);
    }
}
