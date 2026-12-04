# Noon Language Reference (`0.8`)

Noon (`.noon`) is a compiled full-stack web language spanning multi-file
modules, SQLite schemas, declarative authorization policies, relational
derivations, pure deterministic mutations, server actions with first-party
authentication, compiler-owned styling, and compiled reactive views.

## 1. Lexical structure

- Source files are UTF-8 with extension `.noon`.
- Multi-file applications compose files using top-of-file `require "rel/path"`
  directives into one flat whole-program namespace (relative POSIX paths
  without `.noon`, `.`, `..`, backslashes, symlink escapes, or case mismatches;
  diamond DAGs deduplicate; cycles are compile errors). Splitting declarations
  across files or reordering `require` lines produces byte-for-byte identical
  build outputs.
- A `#` starts a comment that runs to the end of the line.
- Newlines terminate statements unless:
  - inside `(...)` or `[...]` (nested `do ... end`, `if ... end`, `unless ...
    end`, `case ... end`, and `while ... end` inside `(...)` still terminate
    statements; postfix `if`/`unless` does not open a block);
  - immediately after a binary operator, `,`, `=`, compound assignment, `->`,
    or `?` (generic closing `>` in `Option<T>` does not continue a line);
  - immediately before `.`, `?`, or `:`.
  Semicolons are not part of the grammar.
- Identifier casing is a total disjoint partition enforced by the lexer:
  - `UPPER_CASE` (`MAX_PAGES`, `V2`): top-level compile-time constants. The
    compiler evaluates each constant; one whose initializer always traps is a
    compile error (``constant `MAX_PAGES` traps with `DivByZero` ``).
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
- Hard reserved keywords (30):
  `auth`, `break`, `case`, `def`, `derive`, `do`, `else`, `elsif`, `end`,
  `enum`, `every`, `false`, `if`, `mutation`, `next`, `policy`, `predicate`,
  `require`, `return`, `route`, `scope`, `struct`, `style`, `then`, `theme`,
  `true`, `unless`, `view`, `when`, `while`.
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
    `Int.to_s`, `Float.to_s`, and interpolated numbers are ECMAScript
    `Number::toString` text: the shortest round-tripping digits, in decimal for
    1e-6 ≤ |x| < 1e21 and as `d.ddde±n` otherwise (`"#{1e21}"` is `"1e+21"`,
    `"#{1e-7}"` is `"1e-7"`, `"#{1e-6}"` is `"0.000001"`).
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
| `Int` | Checked 53-bit signed integer; overflow traps (`IntOverflow`), `/` truncates toward zero, `%` keeps dividend sign, div/mod by 0 traps (`DivByZero`); `.abs`, `.min(other)`, `.max(other)`, explicit `.to_f` |
| `Float` | IEEE 754 binary64; `-0.0` canonicalized to `0.0`; non-finite traps (`NonFiniteFloat`); `.abs`, `.min(other)`, `.max(other)`, explicit `.to_i`, `.floor`, `.ceil`, `.round` (half away from zero); `.to_s` is ECMAScript number text (Section 1) |
| `Bool` | `true` or `false` |
| `String` | Valid UTF-8 with no U+0000 (a NUL in source text is a compile error, and client input containing one is `bad_request`); `.length`, `.slice(start, end)`, `.index_of(sub) -> Option<Int>`, `.split(sep) -> [String]`, and `.replace(from, to)` operate on Unicode scalar values; `.trim`, `.to_lower`, `.to_upper`, `.contains(sub)`, `.starts_with(prefix)`, `.ends_with(suffix)`, `.parse_int -> Option<Int>` (strict 53-bit), `.parse_float -> Option<Float>` (strict finite); `<`/`>` compare by code point (`COLLATE BINARY`); `.to_lower`, `.to_upper`, and `.trim` as defined below |
| `Instant` | Nominal epoch milliseconds (53-bit exact); supports ordering and `.to_ms` |
| `Id<T>` | Nominal opaque typed ID (`Id.new` generates deterministic UUIDv7 in event handlers and `server action`s) |
| `OrderKey` | Non-empty base-62 ASCII key (`0-9A-Za-z`) compared by code point (`COLLATE BINARY`): `OrderKey.first`, `OrderKey.after(k)`, `OrderKey.before(k)`, `OrderKey.between(a, b)` as defined below |
| `Option<T>` | `Some(T) \| None`; nested `Option<Option<T>>` and `Option<Unit>` are compile errors; lazy `.unwrap_or(default)` |
| `Result<T, E>` | `Ok(T) \| Err(E)` |
| `Stamped<T>` | `Stamped::Pending \| Stamped::Confirmed(T)` for `stamped` columns in views and compute derives |
| `[T]` | Ordered list with `.length`, `[i]`, `.slice(a, b)`, `.push(x)` (mutable local only), `.first -> Option<T>`, `.last -> Option<T>`, `.contains(x)`, `.join(sep)` (on `[String]`), `.any? do \|x\| ... end`, `.all? do \|x\| ... end`, `.filter do \|x\| ... end`, `.map do \|x\| ... end`, `.group_by do \|x\| ... end -> Map<K, [T]>`, and pure stable `.sort_by[(desc:, nulls:)] do \|x\| ... end` |
| `Map<K, V>` | Canonical key-sorted in-memory map with value semantics (`K` in `Int`, `Bool`, `String`, `Instant`, `Id<T>`, `OrderKey`, unit `enum`; `V` cannot be `Option<_>` or `Unit`); `Map.empty`, `.get(k) -> Option<V>`, `.has?(k)`, `.length`, `.keys`, `.values`, `.entries -> [(key: K, value: V)]`, and statement-only `.set(k, v)` / `.remove(k)` on mutable locals; an update copies the map only when another binding, container, or caller may still hold it, so passing a map to a `def` that only reads it copies nothing |
| `Regex` / `RegexMatch` | Compile-time linear-time PikeVM regular expressions via `Regex.compile(lit[, ignore_case: Bool])` (static literal, 4,096-instruction budget, no backreferences/lookarounds/inline flags); `.match?(text)`, `.find(text) -> Option<RegexMatch>`, `.find_all(text) -> [RegexMatch]`, literal `.replace(text, with)`; `RegexMatch` exposes Unicode-scalar `.text`, `.start`, `.end`, `.group(i) -> Option<String>` and structural `==`; `Regex` forbids `==`, SQL columns, `client resource` fields, `Map` keys, and wire boundaries |
| `(a: T, b: U)` | Named tuple (at least 2 fields) |
| `enum Name` | Unit variants (`Role::Owner`) or named-field payload variants (`Status::Failed(code: Int)`); user variants are always qualified with `::` |
| `struct Name` | Named record constructed via `Name(field: val, ...)` (or `Name()` when every field has a default) |

- `+` is numeric-only (`Int + Int` or `Float + Float`); use `"#{a}#{b}"` for
  string composition.
- `.to_lower` and `.to_upper` are Unicode 17.0 default full case conversion:
  the simple mappings of `UnicodeData.txt`, the unconditional mappings of
  `SpecialCasing.txt` (`"ß".to_upper == "SS"`), and the `Final_Sigma` rule
  (`"ΑΣ".to_lower == "ας"`, `"Σ".to_lower == "σ"`), with no locale tailoring.
  `.trim` removes leading and trailing characters from the fixed set U+0009–
  U+000D, U+0020, U+00A0, U+1680, U+2000–U+200A, U+2028, U+2029, U+202F,
  U+205F, U+3000, and U+FEFF (it keeps U+0085).
- An `OrderKey` reads as an integer part followed by a fraction. The integer
  part is a head character and the digits it announces: `a`..`z` announce
  1..26 digits (`a5`, `b07`), `Z`..`A` announce 1..26 digits below every
  positive head, and `0`..`9` stand alone below every letter head. The
  fraction is any remaining digits. A key shorter than its head announces
  reads as its integer part padded with `0` and an empty fraction, so every
  non-empty base-62 string is a valid key.
  - `OrderKey.first` is `a0`. `OrderKey.after(k)` is the next integer part
    with no fraction (`a0`, `a1`, … `az`, `b00`, …; `Zz` → `a0`, `Yzz` → `Z0`,
    `9` → `A` followed by 26 `0`); after `z` followed by 26 `z` it appends
    `V`. `n` appends from `first` stay within `2 + ⌈log₆₂(n / 62 + 1)⌉`
    characters.
  - `OrderKey.before(k)` is `k`'s integer part when `k` has a fraction and is
    not short, and the previous integer part otherwise (`a0` → `Zz`); it
    traps `InvalidOrderKeyRange` for `0`.
  - `OrderKey.between(a, b)` traps `InvalidOrderKeyRange` when `a >= b` or
    when `b` is `a` followed by one or more `0`. Otherwise it returns the next
    integer part after `a`'s when that is below `b`, else `a`'s integer part
    followed by the shortest fraction above `a`'s (`between("a0", "a1")` is
    `a0V`), or, when both share an integer part, the shortest fraction
    strictly between theirs. Fractions are formed digit by digit at the
    midpoint and never end in `0`.
- Entity and scope handles compare by identity (`a.id == b.id`, symmetrically
  with `Id<T>`); all value types compare structurally.
- A reference column (`author: User`, `Option<User>`) and `row.scope` hold a
  handle whose only readable member is `id`: reading another column, `scope`,
  `has?`, or `get` through it (directly, through a local, or through a `Some`
  binding) is a compile error; fetch the row with `User.get!(row.author.id)`.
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
  `Map`, `Regex`, `RegexMatch`, `Password`, and `Session` are reserved built-in
  types/namespaces. `Pending`, `Confirmed`, and `ServerField` are not reserved
  and may be declared freely.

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
  - Policies run as SQL: column comparisons, `Option` and `Bool` tests,
    `has?(Tag)`, `get(Component)` presence, viewer columns, constants, and
    predicate calls become part of the statement that reads or checks the
    row (`noon plan` prints it). A rule that uses anything else is decided by
    evaluating the policy row by row.
  - Policy rules may read `server` columns and `server` tables. Each one a
    policy question reads is a built-in reveal point: whether a row passes
    the policy reveals it to the clients that ask. `noon plan` lists each
    such question under `reveal points`.
- `predicate name[(params...)] -> Bool ... end`: Non-recursive boolean helpers
  using relational `.any?` chains for reuse in `policy` blocks. A predicate
  whose body is one `.any?` chain inlines into policy SQL as a correlated
  `EXISTS`.

## 4. Derives, queries, functions & mutations

- `derive Name[(params...)] [-> Type] ... end`:
  - **Relational derive:** Rooted in `Table.in(scope[, with: ..., without: ...])`,
    `Table.all[(with: ..., without: ...)]`, `Table.where do |x| ... end`, or an
    upstream relational `DeriveName` / `DeriveName(args...)`, chained with
    `.where`, `.join`, `.order[(desc: Bool, nulls: Nulls::First | Nulls::Last)]`,
    `.then_order[...]`, `.offset(n)` (before `.limit`; traps `InvalidOffset` on
    negative `Int`), `.limit(m)`, `.select do |...| (k: v, ...) end`, and
    terminal `.first`, `.count -> Int` (scalar `SELECT COUNT(*)` route slices
    and $O(\Delta)$ client counters), or `.any?` (in `policy`, `predicate`, and
    relational `.where`).
  - **Row order:** A relational chain's order is static and the same in route
    slice SQL, server evaluation, SSR, and the client. A chain rooted in a
    table with no `.order` is ordered by `id COLLATE BINARY ASC`; a chain
    rooted in another relational derive keeps that derive's order. `.where`,
    `.offset`, `.limit`, `.select`, and `.first` keep their input's order;
    `.join` orders by its left input's order, then by the right row's `id`.
    `.order` replaces the order and `.then_order` extends it. Every order ends
    with `id` tie-breakers that make it total: the row's `id`, or, for a
    joined tuple, each joined row's `id` in join order. List combinators
    (`.filter`, `.map`, `.sort_by`, and the rest) keep their list semantics.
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
  `run Name(args...)`). `run` queues the mutation and returns at once; it has
  no result in handlers, and no handler code observes the reply.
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
- `server action Name[(params...)] [-> RetType][, reveals: [...]] ... end`: `PascalCase`
  server-only RPC invoked from event handlers and `client def`s via
  `call Name` / `call Name(args...)` (result is must-use when `Result<T, E>`).
  `call` resolves after the action's confirmed writes are applied to the
  client, so code after it sees them. `Name.pending? -> Bool` is true from the
  call until then, in views, compute derives, and handlers. `navigate` runs
  after every request issued before it has its reply.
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
  - **Confinement.** Secret data is every value of a `server` column, every
    row of a `server` entity or component (whether rows exist, how many, their
    order, and every column), and anything computed from them. A server action
    sends secret data to client-visible output only through the entries of its
    `reveals:` clause and the built-in reveal points; any other flow is a
    compile error that names the source, the output it reaches, and the entry
    that would declare it.
  - `reveals: [Entry, ...]` is the last clause of the head, after the return
    type or, without one, after the name or parameter list
    (`server action Ping, reveals: [Heartbeat]`). The value is always a list
    literal. An entry is `Table.column` for a `server` column of a synced
    table or any column of a `server` entity or component (it covers that
    column's values), or `Table` for a `server` entity or component (it also
    covers whether rows exist, how many, their order, and every column).
    Entries keep their written order, must be unique, may not name a table
    together with one of its columns, and must each be used by a flow in the
    action. `reveals:` anywhere else is a compile error.
  - **Labels.** A value is secret or public. A row carries a label per field:
    its id and synced columns carry the label of how the row was obtained,
    and its `server` columns (every column, for a `server` table) are secret.
    A returned synced row strips its `server` columns, and `Session.create`
    and `Session.revoke_all` observe only a row's id.
  - **Sources:** reading a `server` column (including through
    `Viewer.current`); any read of the rows of a `server` entity or component
    (`.get`, `.get!`, `.first`, `.count`, `.length`, `.each`,
    `.get(Component)`, a relational chain rooted in or joining it); a
    relational chain whose `where`, `order`, `join`, `offset`, or `limit`
    reads secret data (its rows, their order, and its count).
  - **Flows:** a value computed from a secret value is secret. When a
    condition is secret, so is everything the branch decides: both arms of
    `if`/`unless`/`case`/ternary and every assignment in them, and loop
    bodies whose bound or condition is secret. Everything after a `return`
    under a secret condition, to the end of the server action or `def` (and
    the `def`'s result), runs under a secret condition; so does everything
    after a `break` or `next` under a secret condition, to the end of the loop
    and in every later iteration. A `def` is analyzed per call with the labels
    of its arguments.
  - **Sinks:** the action's result (its value and which `Ok`/`Err` variant it
    is); `spawn`, `update`, `despawn`, `add`, and `remove` on a synced table,
    tag, or component (the values written to synced columns, the row written,
    and whether the operation runs); an `update` of only `server` columns of a row whose table
    has a `stamped` column (whether it runs; such an update elsewhere, and
    every write to a `server` table, is not a sink); `Session.create`,
    `Session.revoke`, and `Session.revoke_all` (the row and whether they run);
    the plaintext argument of `Password.verify`.
  - **Built-in reveal points:** the hash argument of `Password.verify` (its
    result carries the label of the control context of the call, not of the
    hash), and policy reads of `server` data (§3).
  - For each server action, each secret source produces at most one error, at
    the first sink it reaches in source order. Timing, statement counts, and
    traps are not tracked.
- **One instant per run:** Each server request reads the clock once, on entry,
  and every `Instant.now`, `Id.new` timestamp, and `stamped` column value in
  its transaction is that instant, as are session expiry, renewal, and
  creation. A server action that suspends for `Password.hash` or
  `Password.verify` before its first write reads the clock a second time, at
  its first use of the instant after the suspension and at the latest when
  its transaction opens, and uses that instant from then on, so `stamped`
  values follow commit order. Each event-handler run reads the clock once for
  every `Instant.now` and `Id.new` in the handler and in the `client def`s it
  calls. Seeds, backfills, and migrations read it once per run.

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
  static redirect cycle). Routes match in canonical specificity order (static
  literal segments before `:param` segments) regardless of file or declaration
  order; structurally ambiguous routes are compile errors. Typed URLs are
  constructed via `Routes.ViewName` (zero parameters) or `Routes.ViewName(...)`
  (parameterized), assembling segments individually and trapping `InvalidRoute`
  if any parameter encodes to an empty segment.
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
    never serializes `value` into SSR HTML while keeping client-side controlled
    `value` updates). A `TextArea` value survives
    server rendering exactly, including a leading line feed and CRs.
  - Iteration in views:
    - `collection.each[(key: |item| expr)] do |item| ... end` (auto-keyed on
      entity/scope rows; `key:` required on non-entity lists).
    - `every Entity[, Comp1, ...][, in: scope][, with: ...][, without: ...][, order: |e| expr] do |e, c1, ...| ... end`
      for direct ECS entity + component iteration, coalesced into the route's
      flat SQL slices and sorted deterministically (default `id COLLATE BINARY
      ASC`, or ascending by `order:` with `id` tie-breaker).
    - Zero-N+1: `Table.get`, `Table.get!`, `query`, relational `derive` calls,
      and nested `every` cannot appear inside `.each`, `every`, or `[T]` block
      combinators (`.any?`, `.all?`, `.filter`, `.map`, `.group_by`, `.sort_by`)
      in a `view`.
  - Event handlers (`on_click`, `on_focus`, `on_submit` on `Form`, `on_input:
    do |val| ... end` on `Input`/`TextArea`), `server action`s, `seed`s, and
    migration `backfill` blocks are the only places where `Id.new` and
    `Instant.now` may be called.
  - `_ = <expr>` is a true discard statement across Noon (evaluating `<expr>`
    without binding a local variable `_`).
  - Table names starting with `Noon` (`noon`, `noon_*`) or `Sqlite` (`sqlite`,
    `sqlite_*`) are reserved by the runtime and rejected at compile time.

## 6. First-class seeding (`seed` and `bootstrap seed`)

- **Profiles:**
  - `seed Name[(params...)] [-> RetType] ... end` — dev/test-only by default.
    Refused at runtime against `--env prod` or any database tagged
    `noon_meta.env == 'prod'`.
  - `bootstrap seed Name[(params...)] [-> RetType] ... end` — production-eligible.
    Statically forbids `Password.hash`, `.despawn`, and `apply` of any dev/test
    `seed`.
  - Zero-parameter seeds omit `()` (`seed DemoUsers`, `apply DemoUsers`).
  - Seeds run with server authority (bypassing table policies), forbid
    `Viewer.current`, `Session.*`, `Password.verify`, `Viewer`-reading
    queries/derives, and all `client` constructs, and are never reachable over
    HTTP.
- **Idempotent `ensure` and `Id.named`:**
  - `ensure Table(by: id | unique_index, ...)` inserts a row when absent and
    returns the existing row handle untouched when present (without overwriting
    columns or bumping `stamped` timestamps). Valid only on `scope` and
    `entity` tables; `by: <index>` requires a `unique index` over non-`Option`
    columns.
  - `Id.named(label)` computes a deterministic RFC 4122 UUIDv5 scoped by the
    target table's SQL name (valid in `seed`, `bootstrap seed`, and migration
    `backfill` blocks; traps with `InvalidNamedId` on `""`).
- **Composition & crypto-before-write:**
  - `apply SubSeed[(args...)]` invokes another seed in the same transaction.
    Seed call graphs must be acyclic, and any `Password.hash` call or hashing
    `apply` must precede all database writes across the entire DAG.

## 7. Dialect-free migrations (`migrations/`)

- Versioned `.noon` migration files live in a sibling `migrations/` directory
  (or `--migrations DIR`) named `NNNN_<snake_name>.noon` (`0001`..`9999`), each
  starting with `migration NNNN, name: "<snake_name>" ... end`.
- `noon check` symbolically folds $S_0 \to S_k$ and verifies $S_k \equiv
  S_{\text{program}}$ statically without a shadow database. Apps without a
  `migrations/` directory continue to run in direct mode.
- Closed schema operator algebra: `create_enum`, `drop_enum`,
  `add_enum_variant`, `rename_enum_variant`, `drop_enum_variant ... map_to:`,
  `create_scope`, `create_entity`, `create_component`, `create_tag`,
  `drop_table`, `rename_table`, `change_tier`, `add_column` (with optional
  `fill:`), `drop_column`, `rename_column`, `alter_column ... using:`,
  `change_column_modifier`, `add_index`, `add_unique_index`, `drop_index`,
  `set_auth`, `drop_auth`, and `backfill ... end`.
- Inline `fill:` / `using:` expressions lower directly to SQL and trap like
  Noon. Before each statement that evaluates one over existing rows, the
  migrator runs a guard query that returns the first row (by `id`) whose
  evaluation would trap, checking in Noon evaluation order (operands left to
  right, inner before outer, only in the branches that row takes): a zero
  divisor for `Int` `/` (`DivByZero`), an `Int` `+`, `-`, `*`, unary `-`, or
  `.to_i` result outside ±9007199254740991 (`IntOverflow`), and a `Float`
  `+`, `-`, `*`, or `/` result that is `NULL` or outside
  ±1.7976931348623157e308 (`NonFiniteFloat`). A returned row aborts the
  migration, rolls it back, and leaves it pending: `noon migrate up` exits 1
  with ``error: migration `0002_add_ratio` aborted: `DivByZero` in `fill:` for
  `Item.ratio` (row `<id>`)``, and `noon drive` prints `migrate_to <v> ->
  aborted (DivByZero in fill: for Item.ratio)` (or `migrate_up -> aborted
  (…)`) and continues. `noon migrate plan` prints each guard query before the
  statement it protects. `Float` results are stored as `(<expr> + 0.0)`, so
  `-0.0` becomes `0.0`. Interpolating a `Float` into a string is a compile
  error, because SQL's text for reals differs from Noon's; compute such text
  in a `backfill ... end` block.
- `.to_lower`, `.to_upper`, and `.trim` in `fill:` / `using:` lower exactly,
  as defined in Section 2: they become calls to `noon_lower(x)`,
  `noon_upper(x)`, and `noon_trim(x)`, deterministic SQL functions the
  migrator registers on its connection and backs with Noon's case table and
  `.trim` set (`NULL` in, `NULL` out). `noon migrate plan` shows these calls
  as they appear in the SQL.
- Server-authority `backfill ... end` blocks are typechecked and emitted
  against the intermediate schema $S_i$ at that step (forbidding
  schema-dependent `def`s, forbidding `.despawn` inside rebuild migrations, and
  requiring `Password.hash` backfills to be the sole step in their migration).
- Every migration is classified as `safe`, `risky`, or `destructive`.

## 8. CLI commands

- `noon check FILE [--migrations DIR]` — parse, type-check, policy-check, fold
  migrations (when present), and validate `FILE`.
- `noon plan FILE [--migrations DIR]` — print `schema_version`, auth summary,
  `viewer wire:`, `statement table: <n> statements` (distinct statement
  texts), server actions, reveal points, mutations, route auth gates,
  hoisted guards with their point-check SQL, policy dependencies, shredded SQL
  slices (with the policy join or `EXISTS` filter and the index each uses),
  derive DAG, index warnings, `migrations:`, `seeds:`, and CSS budget.
  - Every route load, mutation, and server action prints `statements:` with
    its breakdown, e.g. `4 (viewer 1, transaction 2, slices 1)` or
    `9 (viewer 1, envelope 6, body 2)`. A count is exact when every path runs
    the same statements, `at most N` when paths differ, `at most N + k*len(p)`
    when a `.each` over list parameter `p` issues statements, and
    `unbounded (loop at file:line:col)` when a `while` loop or a loop over a
    query result does. A route whose slice decides its read policy row by row
    (the general definition, which runs policy statements for each row the
    slice considers) prints `unbounded (row-by-row policy on slice <n>)`, and
    the slice lists those statements under `policy statements (row by row):`.
    A mutation, server action, route guard, or viewer load that decides a
    question with the general definition adds that policy's statements as
    `at most N` and lists them under `policy statements (row by row): <Table>`.
    Counts assume a signed-in request with no session renewal: renewal adds
    one statement, a public request drops the viewer statement, and a route
    with an `authenticated:` gate prints its signed-in redirect,
    `1 (viewer 1)`.
  - Each slice's `wire:` line lists its snapshot columns in order: the
    selected columns (`id` first), `has_<Tag>` per joined tag, and per joined
    component `has_<Component>` followed by `<Component>.<column>` for each
    column read; a count slice prints `[count]`.
  - Each slice's `maintenance:` line prints how it is kept current after a
    write: `keyed (<key>)` (`_scope` or `id`) or `keyed`; `keyed[ (<key>)],
    policy point check` for a slice filtered by a read policy, followed by
    `; requery on write to <Table>, …` for the other tables that policy
    reads; `requery` for a count.
  - Mutations (sorted by name) and server actions list their numbered body
    statements (including the `SELECT` of each table a `.despawn` cascades
    to), `args wire:` (each parameter with its wire type, rows as
    `Id<Table>`), and `writes:` (each table with its operations and assigned
    columns, `stamped` columns included, and `cascade delete` for tables a
    delete cascades to), then `routes:` (`none`, or each route slice its
    writes route to as `<path> slice <n> <name>: <maintenance class>`, with
    ` (+1 statement on write)` when the write re-runs the slice, and on the
    next line `frame wire:` with the columns its frames carry). A server
    action's `transaction` part counts `BEGIN IMMEDIATE`, `COMMIT`, the
    session check after a suspension, and its `Session.*` statements.
  - A server action with a `reveals:` clause prints `reveals [<entries>]` on
    the line after its signature.
  - `reveal points (<n>):`, after the server actions, lists every reveal
    point: server actions by name, each with its `reveals [<entries>]` line
    and then its `Password.verify` call sites in source order
    (`server action Login: Password.verify hash (User.password_hash)`, naming
    the secret sources of the hash argument); then the policy questions that
    read `server` data, by table and action
    (`policy Post.read: reads Post.hidden, Flag`: `server` columns as
    `Table.column`, then `server` tables by name, each sorted). It prints
    `reveal points: none` when there are none.
- `noon emit-sql FILE` — print generated SQLite DDL and route slice SQL.
- `noon emit-css FILE` — print generated `@layer` atomic CSS.
- `noon emit-lean FILE [--migrations DIR]` — print the program's Lean
  certificate: a module importing the prelude in `proofs/` that holds the
  name table, schema, DDL text, rules, every statement of the statement table
  with its text and the labels of its policy booleans, the JavaScript policy
  decisions, each route load with its reveal points, and the questions decided
  row by row, then `theorem certified : certify cert = true := by decide
  +kernel` and `theorem guarantees : Guarantees cert := certify_sound
  certified`. Its header names the entry file by base name, `schema_version`,
  the statement count, and `stmt_table_sha256`. The output is a
  byte-deterministic function of the source, the migrations, and the compiler
  version; it holds no other path, clock value, environment variable, seed, or
  database content.
- `noon prove FILE [--migrations DIR] [--json]` — emit the certificate, build
  it with the embedded prelude in a temporary Lake project (`lake build`),
  re-check it with `leanchecker`, check that `guarantees` depends only on
  `propext`, `Classical.choice`, and `Quot.sound`, remove the project, and
  print the guarantees report: a header (entry file, `noon`, Lean, and SQLite
  versions, `schema_version`, statement count, `stmt_table_sha256`), then
  `proved`, `tested`, `assumed`, and `not claimed` lines and the reveal points
  (`--json`: one object with keys `certificate`, `proved`, `tested`,
  `assumed`, `not_claimed`, `reveal_points`). The toolchain comes from
  `NOON_LEAN` (a directory with `lean`, `lake`, and `leanchecker`) or `PATH`;
  `NOON_LEAN_PRELUDE` names a prebuilt prelude, used only when its recorded
  source hash equals the embedded prelude's. Exit 0 when every check passes,
  1 when the program has errors or a check fails (printing the first failing
  item, statement, and question, and Lean's first error), 2 on a usage error
  or when `lean`, `lake`, or `leanchecker` is missing or not version 4.35.0.
  [`guarantees.md`](guarantees.md) explains each line of the report.
- `noon build FILE [-o DIR] [--migrations DIR]` — emit self-contained Node 22.16+
  ESM bundle (including `migrator.mjs`, `migrate_entry.mjs`, and
  `seed_entry.mjs`) and `manifest.json` (`noon`, `schema_version`,
  `stmt_table_sha256`).
- `noon run FILE [--port N] [--db PATH] [--migrations DIR] [--env dev|prod] [--secure-cookies] [--seed Name]` —
  compile and serve locally (initializes empty DBs, fails closed on populated
  DBs with pending migrations/drift/checksum mismatches, runs optional
  `--seed`); its first line is `schema_version <v>, stmt_table_sha256 <h>`.
- `noon seed FILE <SeedName> --db PATH [--migrations DIR] [--env dev|prod] [--arg JSON] [--json]` —
  execute a compiled seed deterministically against SQLite.
- `noon migrate create FILE --name <slug> [--migrations DIR] [--rename T.a=b] [--rename-table A=B] [--rename-variant E::A=B] [--map-variant E::A=B] [--fill T.c=expr] [--accept-drops] [--json]` —
  scaffold an unambiguous migration from $S_k$ to $S_{\text{program}}$.
- `noon migrate plan FILE [--db PATH] [--migrations DIR] [--json]` — dry-run
  full or pending migration SQL and risk summary (zero DB writes).
- `noon migrate up FILE --db PATH [--migrations DIR] [--env dev|prod] [--allow-destructive] [--no-backup] [--json]` —
  apply pending migrations with automatic `VACUUM INTO` backups and destructive
  gating.
- `noon migrate status FILE --db PATH [--migrations DIR] [--json]` — inspect
  `env`, `mode`, `schema_version`, applied, and pending migrations.
- `noon migrate verify FILE --db PATH [--migrations DIR] [--json]` — verify
  mode, ledger checksums, and live `PRAGMA` structural drift.
- `noon migrate baseline FILE --db PATH [--migrations DIR] [--env dev|prod] [--json]` —
  adopt an existing `direct`-mode or pre-0.5 database matching `0001` into
  `migrated` mode.
- `noon drive FILE [SCRIPT | -] [--migrations DIR]` — run deterministic
  multi-client simulation.
