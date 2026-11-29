# Noon Language Reference (`0.1`)

Noon (`.12pm`) is a compiled full-stack web language spanning SQLite schemas,
declarative authorization policies, relational derivations, pure deterministic
mutations, compiler-owned styling, and compiled reactive views.

## 1. Lexical structure

- Source files are UTF-8 with extension `.12pm`.
- Line comments begin with `//`. Block comments and `#` comments are not
  supported.
- Newlines terminate statements unless inside `(...)` or `[...]` (nested
  `do ... end`, `if ... end`, `unless ... end`, and `case ... end` inside
  `(...)` still terminate statements), immediately after a binary operator,
  `,`, `=`, compound assignment, `->`, or `|>`, or immediately before `.` or
  `|>`. Semicolons are not part of the grammar.
- Identifier casing is a total disjoint partition enforced by the lexer:
  - `UPPER_CASE` (`MAX_PAGES`, `V2`): top-level compile-time constants.
  - `PascalCase` (`Screenplay`, `BlockKind`, `X`): types, scopes, entities,
    components, tags, enums, variants, structs, local resources, derives,
    themes, pages, styles, and views.
  - `snake_case` (`order_key`, `split_block`, `has?`): locals, parameters,
    columns, functions, predicates, queries, mutations, style properties, and
    view elements. Trailing `?` is allowed only on boolean methods/predicates.
  - `get!` is a built-in contextual token; `!` is not allowed on user names.
- Hard reserved keywords (29):
  `auth`, `break`, `case`, `continue`, `def`, `derive`, `do`, `each`, `else`,
  `elsif`, `end`, `enum`, `false`, `if`, `in`, `mutation`, `predicate`,
  `return`, `route`, `scope`, `struct`, `style`, `then`, `theme`, `true`,
  `unless`, `view`, `when`, `while`.
- Literals:
  - `Int`: decimal (`42`, `1_000`), hex (`0xff`), binary (`0b1010`), checked
    within `[-9_007_199_254_740_991, 9_007_199_254_740_991]`.
  - `Float`: IEEE 754 binary64 (`3.14`, `1e-3`).
  - `Bool`: `true`, `false` (no truthiness anywhere).
  - `String`: double-quoted with `\n`, `\t`, `\r`, `\\`, `\"`, `{{`, `}}`, and
    `{expr}` interpolation (calls `.to_s()` and auto-escapes in views).
  - Dimensions (valid in `theme`, `page`, `style`, view props): `<number>` +
    `px`, `pt`, `in`, `rem`, `vh`, or `%`.
  - Colors (valid in `theme` and `style`): `#rgb` or `#rrggbb`.
- Operators (highest to lowest precedence): postfix `.`/`()`/`[]`, unary `!`/`-`,
  `*`/`/`/`%`, `+`/`-`, `<`/`<=`/`>`/`>=`, `==`/`!=`, `&&`, `||`, `|>`.

## 2. Types & values

All values have value semantics. There is no implicit `Int -> Float` coercion.

| Type | Semantics |
|---|---|
| `Int` | Checked 53-bit signed integer; overflow traps (`IntOverflow`), `/` truncates toward zero, `%` keeps dividend sign, div/mod by 0 traps (`DivByZero`) |
| `Float` | IEEE 754 binary64; `-0.0` canonicalized to `0.0`; non-finite traps (`NonFiniteFloat`); explicit `.to_int()`, `.floor()`, `.ceil()`, `.round()` (half away from zero) |
| `Bool` | `true` or `false` |
| `String` | Valid UTF-8; `.len` and `.slice(start, end)` operate on Unicode scalar values (trapping `OutOfBounds`); `<`/`>` compare by code point (`COLLATE BINARY`) |
| `Instant` | Nominal epoch milliseconds (53-bit exact); supports ordering and `.to_ms()` |
| `Id<T>` | Nominal opaque typed ID (`Id.new()` generates deterministic UUIDv7 in event handlers) |
| `OrderKey` | Pure lexicographic base-62 ASCII key: `OrderKey.first()`, `OrderKey.after(k)`, `OrderKey.before(k)`, `OrderKey.between(a, b)` (traps `InvalidOrderKeyRange` if `a >= b`) |
| `Option<T>` | `Some(T) \| None` |
| `Result<T, E>` | `Ok(T) \| Err(E)` |
| `ServerField<T>` | `Pending \| Confirmed(T)` for `stamped` columns in views and compute derives |
| `[T]` | Ordered list with `.len`, `[i]`, `.slice(a, b)`, `.push(x)` (mutable local only) |
| `(a: T, b: U)` | Named tuple (at least 2 fields) |
| `enum Name` | Unit variants (`Role.Owner`) or named-field payload variants (`DeliveryFailed(code: Int)`); user variants are always qualified with `.` |
| `struct Name` | Named record constructed via `Name(field: val, ...)` |

- `+` is numeric-only (`Int + Int` or `Float + Float`); use `"{a}{b}"` for
  string composition.
- Entity and scope handles compare by identity (`a.id == b.id`, symmetrically
  with `Id<T>`); all value types compare structurally.
- Local variables are declared by bare assignment `x = expr` (or `x: [Int] = []`
  when uninferrable). No shadowing within a declaration; unused locals not
  starting with `_` are compile errors. Parameters and `each` loop bindings are
  read-only.

## 3. Scoped Web-ECS & policies

- `scope Name ... end`: Multi-tenant root table with required default-deny
  `policy ... end`.
- `synced entity Name [in Scope] ... end`: Client-visible table. Global synced
  entities require `policy ... end`; scoped entities inherit `Scope.read` and
  `Scope.update` and may add a narrowing `policy`.
- `server entity Name ... end`: Server-only table (no `policy`; inaccessible
  from views, client derives, and synced mutations).
- `synced component Name on Target ... end` / `server component Name on Target ... end`:
  Optional 0-or-1 attached table (`entity.get(Component) -> Option<Component>`).
- `synced tag Name on Target` / `local tag Name on Target`: Zero-column presence
  markers (`entity.has?(Tag) -> Bool`). `local tag`s exist only on the client.
- `local resource Name ... end`: Client-only UI state with typed defaulted fields.
- `auth <UserEntity>`: Declares the global `synced entity` backing `Viewer`
  sessions (`noon_sessions`).
- Column modifiers on synced tables:
  - `server col: Type`: Server-only column; reading it in views, client derives,
    or synced mutations is a compile error.
  - `stamped col: Type`: Assigned by the server on insert/update; forbidden in
    mutations; exposed as `ServerField<T>` in views and compute derives.
- Indexes: `index name(col1, col2) [unique]`. Scoped entities automatically
  prepend `_scope` to declared indexes.
- `policy ... end`: Default-deny Cedar-style rules (`allow` / `forbid`, with
  `forbid` always dominating `allow`):
  - `allow <actions> for user when <Bool>`
  - `allow <actions> for public [when <Bool>]`
  - `forbid <actions> [for user] when <Bool>`
  - Actions: `read`, `insert`, `update`, `delete`. Columns must be qualified as
    `row.<col>` or `scope.<col>`.
- `predicate name(params...) -> Bool ... end`: Non-recursive boolean helpers
  using `exists(from ... |> where ...)` for reuse in `policy` blocks.

## 4. Derives, queries, functions & mutations

- `derive Name(params...) [-> Type] ... end`:
  - **Relational derive:** `from Target[(args)] as alias [in scope] [, with: ...] [, without: ...] |> ...`
    supporting `|> where`, `|> join`, `|> order by ... [asc|desc] [nulls first|last]`,
    `|> limit`, `|> select (...)`, and `|> first`. Compiles to flat SQL on the
    server and incremental row-delta operators on the client.
  - **Compute derive:** Pure expressions over other derives, `local tag`s, and
    `local resource`s.
  - The derive graph must be a DAG (cycles are compile errors).
- `query name(params...) ... end`: Named relational pipe query (optional leading
  `read`-only narrowing `policy`). Callable from `view` and `derive`, not
  `mutation`.
- `def name(params...) [-> Type] ... end`: Shared pure helper. Supports
  `if / elsif / else / end`, `unless / else / end` (`unless` rejects `elsif`),
  inline `if cond then a else b end`, exhaustive `case / when / else / end`,
  `each collection do |item| ... end`, `while`, `break`, `continue`, `return`.
- `local def name(params...) ... end`: Client-only helper for event handlers
  that may mutate `local tag`s, `local resource`s, and dispatch `run` /
  `navigate`.
- `mutation name(params...) [-> Type] ... end`: Pure deterministic synced write
  operation.
  - Operations: `get(T, id)`, `get!(T, id)`, `spawn T(id: ..., ...) [in scope]`,
    `update target(...)`, `despawn target`, `set Comp on target(...)`,
    `remove CompOrTag from target`, `add Tag to target`.
  - Entity/scope parameters resolve with `read` policy (`NotFound` on missing or
    denied); write failures abort with `Denied`.
  - Cannot touch `server` tables/columns, `local` tags/resources, `stamped`
    columns, `while`, `Id.new()`, or `Instant.now()`.

## 5. Styling, routes & views

- `theme Name ... end`: At most one per program. Sections: `color`, `dark`
  (keys must exist in `color`), `space`, `radius`, `font` (`system_sans`,
  `sans_serif`, `serif`, `monospace`). Tokens accessed as `color.<tok>`,
  `space.<tok>`, `radius.<tok>`, `font.<tok>`.
- `page Name ... end`: Global `@page` rule (`size: letter | a4`, `pad: ...`).
- `style Name[(params...)] ... end`: Parameterized over `Bool` and unit `enum`s.
  Supports closed typed visual properties, inline `if`/`unless`, exhaustive
  `case`, and state sub-blocks (`hover`, `focus`, `active`, `disabled`, `print`).
  `margin` and `z_index` are banned.
- `route "/path/:param" -> ViewName(param: Type, ...) ... end`: Declares
  required static `loading ... end` and `not_found ... end` blocks. Typed URLs
  are constructed via `Routes.ViewName(...)`.
- `view Name(params...) ... end`: Transitively read-only UI component.
  - Semantic HTML5 and layout elements: containers (`main`, `header`, `nav`,
    `section`, `article`, `aside`, `footer`, `form`, `label`, `button`, `link`,
    `column`, `row`, `wrap`, `grid`, `box`), text (`h1`..`h6`, `p`, `span`),
    void (`input`, `textarea`, `spacer`).
  - Layout props (`row`, `column`, `wrap`, `grid`, `columns`, `gap`, `align`,
    `justify`) are valid on containers only; `align_self`, `grow`, sizing,
    `pad`, `style:`, and `when: <Bool>` work on all elements.
  - `h1`..`h6`, `p`, `span`, `button`, and `link` accept either a direct
    `String` text argument or a `do ... end` body, never both.
  - `input` and `textarea` require `label: String` or an enclosing `label`.
  - `each` in a `view` is auto-keyed on entity/scope rows and requires
    `, key: |item| expr` on non-entity lists.
  - `get`, `get!`, `query`, and relational `derive` calls cannot appear inside
    `each` in a `view` (preventing N+1 queries).
  - Event handlers (`on_click`, `on_focus`, `on_submit` on `form`, `on_input:
    do |val| ... end` on `input`/`textarea`) are the only place where `Id.new()`
    and `Instant.now()` may be called.

## 6. CLI commands

- `noon check FILE` — parse, type-check, policy-check, and validate `FILE`.
- `noon plan FILE` — print `schema_version`, hoisted guards, policy
  dependencies, shredded SQL slices, derive DAG, index warnings, and CSS budget.
- `noon emit-sql FILE` — print generated SQLite DDL and route slice SQL.
- `noon emit-css FILE` — print generated `@layer` atomic CSS.
- `noon build FILE [-o DIR]` — emit self-contained Node 22+ ESM bundle.
- `noon run FILE [--port N] [--db PATH]` — compile and serve locally.
- `noon drive FILE [SCRIPT | -]` — run deterministic multi-client simulation.
