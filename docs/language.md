# Noon Language Reference (`0.4`)

Noon (`.12pm`) is a compiled full-stack web language spanning SQLite schemas,
declarative authorization policies, relational derivations, pure deterministic
mutations, server actions with first-party authentication, compiler-owned
styling, and compiled reactive views.

## 1. Lexical structure

- Source files are UTF-8 with extension `.12pm`.
- Line comments begin with `#`. `//` and `/* ... */` are rejected with a hint.
- Newlines terminate statements unless:
  - inside `(...)` or `[...]` (nested `do ... end`, `if ... end`, `unless ...
    end`, `case ... end`, and `while ... end` inside `(...)` still terminate
    statements; postfix `if`/`unless` does not open a block);
  - immediately after a binary operator, `,`, `=`, compound assignment, `->`,
    or `?` (generic closing `>` in `Option<T>` does not continue a line);
  - immediately before `.`, `?`, or `:`.
  Semicolons are not part of the grammar.
- Identifier casing is a total disjoint partition enforced by the lexer:
  - `UPPER_CASE` (`MAX_PAGES`, `V2`): top-level compile-time constants.
  - `PascalCase` (`Screenplay`, `BlockKind`, `H1`..`H6`, `X`): types, scopes,
    entities, components, tags, enums, variants, structs, client resources,
    derives, queries, mutations, server actions, themes, pages, styles, built-in
    view elements, and views.
  - `snake_case` (`order_key`, `next_block_kind`, `has?`, `any?`, `pending?`):
    locals, parameters, columns, functions (`def`/`client def`), predicates,
    style properties, and methods. Trailing `?` is allowed only on boolean
    methods/predicates (`has?`, `any?`, `pending?`, user predicates).
  - `get!` is a built-in contextual method name (`Table.get!(id)`); `!` is not
    allowed on user names.
- Hard reserved keywords (29):
  `auth`, `break`, `case`, `def`, `derive`, `do`, `else`, `elsif`, `end`,
  `enum`, `every`, `false`, `if`, `mutation`, `next`, `policy`, `predicate`,
  `return`, `route`, `scope`, `struct`, `style`, `then`, `theme`, `true`,
  `unless`, `view`, `when`, `while`.
  Tier words (`synced`, `server`, `client`), `action` (after `server`), and
  `call` (before a `PascalCase` action name) are contextual and remain valid as
  lowercase local, parameter, and column names.
- Literals:
  - `Int`: decimal (`42`, `1_000`), hex (`0xff`), binary (`0b1010`), checked
    within `[-9_007_199_254_740_991, 9_007_199_254_740_991]`.
  - `Float`: IEEE 754 binary64 (`3.14`, `1e-3`).
  - `Bool`: `true`, `false` (no truthiness anywhere).
  - `String`: double-quoted with `\n`, `\t`, `\r`, `\\`, `\"`, `\#`, and
    `"#{expr}"` interpolation (calls `.to_s` and auto-escapes in views).
  - Dimensions (valid in `theme`, `page`, `style`, view props): `<number>` +
    `px`, `pt`, `in`, `rem`, `vh`, or `%`.
- Operators (highest to lowest precedence): postfix `.`/`()`/`[]`, unary `!`/`-`,
  `*`/`/`/`%`, `+`/`-`, `<`/`<=`/`>`/`>=`, `==`/`!=`, `&&`, `||`, right-associative
  ternary `cond ? a : b`.

## 2. Types & values

All values have value semantics. There is no implicit `Int -> Float` coercion.

Every zero-parameter declaration (`def`, `client def`, `predicate`, `derive`,
`query`, `mutation`, `server action`, `style`, `view`, `route`, and unit `enum`
variants) and every zero-argument call, member, element, `run`, `call`,
`Routes.<View>`, unit enum variant, or `do`-block method has one canonical bare
spelling without `()`. Empty `()` is a compile error everywhere except
zero-argument value constructors (`StructName()`, `ComponentName()`, or payload
`Enum::Variant()`) whose fields all have defaults.

| Type | Semantics |
|---|---|
| `Unit` | Singleton value `Unit` (e.g. `Ok(Unit)`) |
| `Int` | Checked 53-bit signed integer; overflow traps (`IntOverflow`), `/` truncates toward zero, `%` keeps dividend sign, div/mod by 0 traps (`DivByZero`); explicit `.to_f` |
| `Float` | IEEE 754 binary64; `-0.0` canonicalized to `0.0`; non-finite traps (`NonFiniteFloat`); explicit `.to_i`, `.floor`, `.ceil`, `.round` (half away from zero) |
| `Bool` | `true` or `false` |
| `String` | Valid UTF-8; `.length` and `.slice(start, end)` operate on Unicode scalar values (trapping `OutOfBounds`); `.trim` and `.to_lower` (Unicode whitespace / lowercase); `<`/`>` compare by code point (`COLLATE BINARY`) |
| `Instant` | Nominal epoch milliseconds (53-bit exact); supports ordering and `.to_ms` |
| `Id<T>` | Nominal opaque typed ID (`Id.new` generates deterministic UUIDv7 in event handlers and `server action`s) |
| `OrderKey` | Pure lexicographic base-62 ASCII key: `OrderKey.first`, `OrderKey.after(k)`, `OrderKey.before(k)`, `OrderKey.between(a, b)` (traps `InvalidOrderKeyRange` if `a >= b`) |
| `Option<T>` | `Some(T) \| None` |
| `Result<T, E>` | `Ok(T) \| Err(E)` |
| `Stamped<T>` | `Stamped::Pending \| Stamped::Confirmed(T)` for `stamped` columns in views and compute derives |
| `[T]` | Ordered list with `.length`, `[i]`, `.slice(a, b)`, `.push(x)` (mutable local only) |
| `(a: T, b: U)` | Named tuple (at least 2 fields) |
| `enum Name` | Unit variants (`Role::Owner`) or named-field payload variants (`Status::Failed(code: Int)`); user variants are always qualified with `::` |
| `struct Name` | Named record constructed via `Name(field: val, ...)` (or `Name()` when every field has a default) |

- `+` is numeric-only (`Int + Int` or `Float + Float`); use `"#{a}#{b}"` for
  string composition.
- Entity and scope handles compare by identity (`a.id == b.id`, symmetrically
  with `Id<T>`); all value types compare structurally.
- Local variables are declared by bare assignment `x = expr` (or `x: [Int] = []`
  when uninferrable). No shadowing within a declaration; unused locals not
  starting with `_` are compile errors. Parameters and loop bindings are
  read-only. If a local variable, parameter, or loop variable shares a name with
  a zero-parameter `def`, `client def`, or `predicate`, the binding takes
  precedence and calling `name()` is a shadowing error until the binding is
  renamed.
- Compile-time built-in names (17: `Color`, `Action`, `State`, `Media`,
  `Nulls`, `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`, `Size`,
  `FontSize`, `Line`, `Paper`, `Font`, `Public`, `InputKind`) are reserved
  across all `PascalCase` declarations and cannot be used as runtime types.
  `Password` and `Session` are reserved built-in namespaces. `Pending`,
  `Confirmed`, and `ServerField` are not reserved and may be declared freely.

## 3. Scoped Web-ECS & policies

- `scope Name ... end`: Multi-tenant root table requiring a top-level
  `policy Name`.
- `synced entity Name[, in: Scope] ... end`: Client-visible table. Global synced
  entities require a top-level `policy Name`; scoped entities inherit
  `Scope.read` and `Scope.update` and may add a narrowing `policy Name`.
- `server entity Name ... end`: Server-only table (no `policy`; inaccessible
  from views, client derives, and synced mutations).
- `synced component Name, on: Target ... end` / `server component Name, on:
  Target ... end`: Optional 0-or-1 attached table
  (`entity.get(Component) -> Option<Component>`).
- `synced tag Name, on: Target` / `client tag Name, on: Target`: Zero-column
  presence markers (`entity.has?(Tag) -> Bool`). `client tag`s exist only on the
  client.
- `client resource Name ... end`: Client-only UI state with typed defaulted fields.
- `auth <UserEntity>`: Declares the global `synced entity` backing `Viewer`
  sessions (`noon_sessions`). Policies and predicates may read `user.id` and
  any non-`server` column on `Viewer`. Views, derives, queries, client handlers
  / `client def`s, and `server action`s read the signed-in user via
  `Viewer.current -> Option<UserEntity>` (with non-`server` columns projected on
  the client, and all columns including `server` columns accessible inside
  `server action`). Reading `Viewer.current` in client code requires `UserEntity`
  to allow `Action::Read, for: Viewer`.
- Column modifiers on synced tables:
  - `server col: Type`: Server-only column; reading it in views, client derives,
    or synced mutations is a compile error.
  - `stamped col: Type`: Assigned by the server on insert/update; forbidden in
    mutations; exposed as `Stamped<T>` (`Stamped::Pending |
    Stamped::Confirmed(T)`) in views and compute derives.
- Indexes: `[unique] index name(col1, col2)`. Scoped entities automatically
  prepend `_scope` to declared indexes.
- Top-level `policy Target ... end`: Default-deny rules (`allow` / `forbid`,
  with `forbid` always dominating `allow`):
  - `allow <actions>, for: Viewer [do |user, row| <Bool> end]`
  - `allow <actions>, for: Public [do |row| <Bool> end]`
  - `forbid <actions>[, for: Viewer] do |...| <Bool> end`
  - Actions use `Action::Read`, `Action::Insert`, `Action::Update`,
    `Action::Delete` on tables/components/tags, and `Action::Call` exclusively
    on `server action`s (duplicates in one rule are rejected). Block parameters
    are explicit and unused non-`_` names are compile errors.
- `predicate name[(params...)] -> Bool ... end`: Non-recursive boolean helpers
  using relational `.any?` chains for reuse in `policy` blocks.

## 4. Derives, queries, functions & mutations

- `derive Name[(params...)] [-> Type] ... end`:
  - **Relational derive:** Rooted in `Table.in(scope[, with: ..., without: ...])`,
    `Table.all[(with: ..., without: ...)]`, `Table.where do |x| ... end`, or an
    upstream relational `DeriveName` / `DeriveName(args...)`, chained with
    `.where`, `.join`, `.order[(desc: Bool, nulls: Nulls::First | Nulls::Last)]`,
    `.then_order[...]`, `.limit(n)`, `.select do |...| (k: v, ...) end`, and
    `.first` (plus `.any?` in `policy`, `predicate`, and relational `.where`).
    Unordered table-backed queries sort deterministically by `id COLLATE BINARY
    ASC`.
  - **Compute derive:** Pure expressions over other derives, `client tag`s, and
    `client resource`s.
  - The derive graph must be a DAG (cycles are compile errors).
- `query Name[(params...)] ... end`: Named `PascalCase` relational query
  (optional top-level `policy Name` with `Action::Read` only). Callable from
  `view` and `derive`, not `mutation`.
- `def name[(params...)] [-> Type] ... end`: Shared pure helper. Supports
  `if / elsif / else / end`, `unless / else / end` (`unless` rejects `elsif`),
  inline `if cond then a else b end`, ternary `cond ? a : b`, exhaustive
  `case / when / else / end` (including single-line `when Pat then expr`),
  `collection.each do |item| ... end`, `while`, `break`, `next`, `return`, and
  postfix `if` / `unless` on single non-block statements (cannot declare new
  locals).
- `client def name[(params...)] ... end`: Client-only helper for event handlers
  that may mutate `client tag`s, `client resource`s, and dispatch `run` / `call`
  / `navigate`.
- `mutation Name[(params...)] [-> Type] ... end`: `PascalCase` pure
  deterministic synced write operation (dispatched with `run Name` or
  `run Name(args...)`).
  - Operations: `Table.get(id)`, `Table.get!(id)`,
    `spawn T(id: ..., ..., scope: sc)`, `target.update(...)`,
    `target.add(Tag)`, `target.add(Comp(...))`, `target.remove(CompOrTag)`,
    `target.despawn` (plus `ClientTag.clear` in client handlers / `client def`).
    Entity mutation methods are statement-only and accept either handles or
    `Id<T>`.
  - Entity/scope parameters resolve with `Action::Read` policy (`NotFound` on
    missing or denied); write failures abort with `Denied`.
  - Cannot touch `server` tables/columns, `client` tags/resources, `stamped`
    columns, `while`, `Id.new`, or `Instant.now`.
- `server action Name[(params...)] -> RetType ... end`: `PascalCase`
  server-only RPC invoked from event handlers and `client def`s via
  `call Name` / `call Name(args...)` (result is must-use when `Result<T, E>`).
  `Name.pending? -> Bool` tracks in-flight calls in views, compute derives, and
  handlers.
  - Requires a top-level `policy Name` using `Action::Call` only. Synced
    entity/scope parameters resolve with `Action::Read` (`NotFound` on missing
    or denied) before evaluating `Action::Call` (`Denied` on policy failure).
  - Parameters and return values must be wire-safe (no `server` tables,
    `Viewer`, `ClientResource`, `RouteTarget`, or `Stamped<T>`); returned
    synced rows strip all `server` columns.
  - Runs with server authority: may read/write `server` entities, `server`
    components, and `server` columns, call `Id.new`, `Instant.now`, `query`
    declarations, pure-synced relational `derive`s, `Password.hash(String) ->
    String`, `Password.verify(String, Option<String>) -> Bool`,
    `Session.create(User)`, `Session.revoke`, and `Session.revoke_all(User)`.
  - `Password.hash` and `Password.verify` must execute before any database write
    or `Session.*` call on every control-flow path (statically verified).
  - Returning `Err(...)` commits database writes made in the action (e.g. audit
    logs); traps and policy denials roll back.

## 5. Styling, routes & views

- `Color`: Typed compile-time color constructors and keywords (`Color(r, g, b)`,
  `Color(r, g, b, a)`, `Color.hex("#rgb" | "#rrggbb" | "#rrggbbaa")`,
  `Color::Transparent`, `Color::Inherit`). `a == 255` emits `#rrggbb`; `a < 255`
  emits `rgb(r g b / a)`. `Color::Transparent` and `Color::Inherit` are valid in
  `style` and view properties (not in `theme` `color` tokens).
- `theme Name ... end` + optional `theme Name, when: Media::Dark ... end`: At
  most one base theme per program. Sections: `color`, `space`, `radius`, `font`
  (`Font::SystemSans`, `Font::SansSerif`, `Font::Serif`, `Font::Monospace`).
  Dark overlays accept only `color` entries for keys defined on the base theme.
  Tokens are accessed as `color.<tok>`, `space.<tok>`, `radius.<tok>`,
  `font.<tok>`.
- `page Name ... end`: Global `@page` rule (`size: Paper::Letter | Paper::A4`,
  `pad: ...`).
- `style Name[(params...)] ... end` + flat overlays
  `style Name, when: State::Hover | State::Focus | State::Active |
  State::Disabled | Media::Print ... end`: Parameterized over `Bool` and unit
  `enum`s. Supports closed typed visual properties using built-in enums
  (`Weight::*`, `TextAlign::*` on `text_align:`, `FontSize::Inherit` or
  dimension on `font_size:`, `Size::Fill | Size::Hug` or dimension on
  `width:`/`height:`, `Line::*`, `Font::Inherit`), ternary `cond ? a : b`,
  inline `if`/`unless`, and exhaustive `case`. `margin` and `z_index` are
  banned. Overlay order is declaration-order independent.
- `route "/path" -> ViewName ... end` /
  `route "/path/:param" -> ViewName(param: Type, ...) ... end`: Declares
  required static `loading ... end` and `not_found ... end` blocks, plus an
  optional route auth gate (`unauthenticated: Routes.Target` or
  `authenticated: Routes.Target`, pointing to a zero-parameter route with no
  static redirect cycle). Typed URLs are constructed via `Routes.ViewName`
  (zero parameters) or `Routes.ViewName(...)` (parameterized).
- `view Name[(params...)] ... end`: Transitively read-only UI component.
  - All 27 built-in elements are `PascalCase`: containers (`Main`, `Header`,
    `Nav`, `Section`, `Article`, `Aside`, `Footer`, `Form`, `Label`, `Button`,
    `Link`, `Ul`, `Ol`, `Li`, `Column`, `Row`, `Wrap`, `Grid`, `Box`), text
    (`H1`..`H6`, `P`, `Span`), void (`Input`, `TextArea`, `Spacer`). Lowercase
    names like `row`, `column`, `label`, `link`, `section`, `submit`, and `p`
    are free for local variables. Elements with no arguments are written bare
    (`Spacer`, `Column do ... end`).
  - Layout props (`Layout::Row | Column | Wrap | Grid`, `columns:`, `gap:`,
    `align: Align::*`, `justify: Justify::*`) are valid on containers only;
    `align_self: Align::*`, `grow:`, sizing (`width:`/`height:` with
    `Size::Fill | Size::Hug` or dim), `font_size:` (`FontSize::Inherit` or dim),
    `text_align: TextAlign::*`, `pad:`, `style:`, and `when: <Bool>` work on all
    elements. `Button` takes optional static `submit: true | false` (`submit:
    true` requires an enclosing `Form`).
  - `H1`..`H6`, `P`, `Span`, `Button`, and `Link` accept either a direct
    `String` text argument or a `do ... end` body, never both.
  - `Input` and `TextArea` require `label: String` or an enclosing `Label`.
    `Input` accepts optional `kind: InputKind::Text | InputKind::Email |
    InputKind::Password` (default `InputKind::Text`; `InputKind::Password`
    never serializes `value` into SSR HTML).
  - Iteration in views:
    - `collection.each[(key: |item| expr)] do |item| ... end` (auto-keyed on
      entity/scope rows; `key:` required on non-entity lists).
    - `every Entity[, Comp1, ...][, in: scope][, with: ...][, without: ...][, order: |e| expr] do |e, c1, ...| ... end`
      for direct ECS entity + component iteration, coalesced into the route's
      flat SQL slices and sorted deterministically (default `id COLLATE BINARY
      ASC`, or ascending by `order:` with `id` tie-breaker).
    - Zero-N+1: `Table.get`, `Table.get!`, `query`, relational `derive` calls,
      and nested `every` cannot appear inside `.each` or `every` in a `view`.
  - Event handlers (`on_click`, `on_focus`, `on_submit` on `Form`, `on_input:
    do |val| ... end` on `Input`/`TextArea`) and `server action`s are the only
    places where `Id.new` and `Instant.now` may be called.

## 6. CLI commands

- `noon check FILE` — parse, type-check, policy-check, and validate `FILE`.
- `noon plan FILE` — print `schema_version`, auth summary, server actions,
  route auth gates, hoisted guards, policy dependencies, shredded SQL slices,
  derive DAG, index warnings, and CSS budget.
- `noon emit-sql FILE` — print generated SQLite DDL and route slice SQL.
- `noon emit-css FILE` — print generated `@layer` atomic CSS.
- `noon build FILE [-o DIR]` — emit self-contained Node 22+ ESM bundle.
- `noon run FILE [--port N] [--db PATH] [--secure-cookies]` — compile and
  serve locally (`--secure-cookies` adds `Secure` to `noon_session` cookies and
  `Clear-Site-Data: "cookies", "storage"` on logout/revoke).
- `noon drive FILE [SCRIPT | -]` — run deterministic multi-client simulation.
