# Noon Language Reference (`0.11`)

Noon (`.noon`) is a compiled full-stack web language spanning multi-file
modules, SQLite schemas, declarative authorization policies, SQL queries,
reactive derivations, pure deterministic mutations, server actions with
first-party authentication, compiler-owned styling, and compiled reactive views.

## 1. Lexical structure & modules

- Source files are UTF-8 with extension `.noon` and cannot contain U+0000.
- Multi-file applications compose files using top-of-file `require "rel/path"`
  directives into one flat whole-program namespace (relative POSIX paths
  without `.noon`, `.`, `..`, backslashes, symlink escapes, or case mismatches;
  diamond DAGs deduplicate; cycles are compile errors). Splitting declarations
  across files or reordering `require` lines produces byte-for-byte identical
  build outputs.
- A `#` starts a line comment (`//`, `/* */`, and `;` are rejected with hints).
- Every block-bodied construct uses `{ ... }`, and every parameterized block or
  closure uses `{ a, b => ... }` (read-only inputs flowing left to right; `_`
  discards a parameter without binding). A single statement may appear on one
  line inside `{ ... }`; multiple statements are separated by newlines. Empty
  `{}` is always an empty block (use `Map.empty()` for an empty map).
- Newlines are handled by the parser according to syntactic position:
  - Skipped freely inside `(...)` and `[...]` (except inside nested `{ ... }`
    blocks, where newlines still separate statements).
  - Continued after binary operators (`+`, `-`, `*`, `/`, `%`, `<`, `<=`, `>`,
    `>=`, `==`, `!=`, `&&`, `||`), `,`, `=`, `<-`, `->`, `=>`, `?`, and `:` (in
    ternary).
  - Continued before `.`, `?`, or `:` (in ternary).
  - On `server action` headers, newlines are allowed before `reveals [...]` and
    before `{`.
  - Everywhere else, a newline terminates a statement. `return` followed by a
    newline returns `Unit`.
- **Identifier casing** is a disjoint partition enforced by the lexer:
  - `UPPER_CASE` (`MAX_PAGES`, `V2`): top-level compile-time constants. The
    compiler folds each constant; an initializer that always traps is a compile
    error.
  - `PascalCase` (`Screenplay`, `BlockKind`, `H1`..`H6`): types, scopes,
    entities, components, tags, enums, variants, structs, client resources,
    queries, derives, mutations, server actions, seeds, themes, pages, styles,
    built-in view elements, and views.
  - `snake_case` (`order_key`, `member?`, `update!`, `push!`): locals,
    parameters, columns, functions (`function`, `client function`,
    `server function`), predicates, style properties, and methods.
- **Compiler-enforced effect suffixes (`?` / bare / `!`) on `snake_case`
  callables and methods:**
  - **Trailing `!` (mutates state):** Required on every state-mutating built-in
    method (`List.push!`, `Map.set!`, `Map.remove!`, `entity.update!`,
    `entity.add!`, `entity.remove!`, `entity.despawn!`, `ClientTag.clear!`,
    `Session.create!`, `Session.revoke!`, `Session.revoke_all!`) and on every
    `client function` or `server function` that directly or transitively
    mutates non-local state (`spawn`, `entity.update!`/`add!`/`remove!`/
    `despawn!`, `ClientTag.clear!`, `Session.*!`, `ClientResource.field <- ...`,
    `run`, `call`, `goto`, or calling another `!` helper). Local `<-` bindings
    and in-place mutations on local collections do not escape and do not force
    `!`. Mutation dominates `?`: a mutating `Bool`-returning helper ends in `!`,
    never `?!`.
  - **Trailing `?` (read-only `Bool`):** Required on every `predicate`, every
    read-only `Bool`-returning `function`, `client function`, or
    `server function`, and every read-only `Bool`-returning built-in method
    (`entity.has?`, `map.has?`, `list.any?`, `list.all?`, `q.any?`,
    `Action.pending?`, `regex.match?`, `string.contains?`,
    `string.starts_with?`, `string.ends_with?`, `list.contains?`,
    `Password.verify?`). Ternary `?` requires whitespace after a `snake_case`
    identifier (`ok ? a : b`).
  - **Bare (neither `?` nor `!`):** Read-only non-`Bool` callables and methods.
  - **Forbidden everywhere else:** Trailing `?` and `!` are rejected on locals,
    parameters, closure/pattern bindings, columns, struct/variant/resource/tuple
    fields, theme tokens, and all `PascalCase` names (including `Bool`-returning
    `query`, `derive`, and `server action`). Adjacent double suffixes (`?!`,
    `!?`, `!!`, `??`) are lexer errors. Hard keywords never absorb `?` or `!`
    (`if!ok`, `return!ok`, `true? 1 : 2`).

### Keywords

| Category | Words |
|---|---|
| **Hard reserved keywords (24)** | `auth`, `break`, `derive`, `else`, `enum`, `false`, `function`, `if`, `match`, `mutation`, `next`, `policy`, `predicate`, `require`, `return`, `route`, `scope`, `struct`, `style`, `theme`, `true`, `view`, `when`, `while` |
| **Hard-keyword member/arg carve-outs (2)** | `scope` (`row.scope`, `scope:` in `spawn`/`ensure`, `index [scope, ...]`), `style` (`style:` on view elements) |
| **Contextual tier words** | `synced`, `server`, `client` |
| **Contextual declaration & statement words** | `entity`, `component`, `tag`, `resource`, `query`, `page`, `seed`, `bootstrap`, `action`, `stamped`, `unique`, `index`, `allow`, `forbid`, `run`, `call`, `goto`, `spawn`, `ensure`, `commit`, `migration`, `backfill`, `on_key` |
| **Contextual prepositions & theme sections** | `in`, `on`, `for`, `by`, `reveals`, `to`, `map_to`, `fill`, `using`, `color`, `space`, `radius`, `font`, plus migration operator names (§8) |
| **Contextual named-flag & view-prop labels** | `with`, `without`, `key`, `layout`, `desc`, `nulls`, `ignore_case`, `aria_label`, `disabled`, `submit`, `kind`, `value`, `placeholder`, `src`, `alt`, `loading`, `href`, `new_tab`, `on_change`, `on_close` |

Contextual keywords remain valid as `snake_case` local, parameter, and column
names.

### Literals, dimensions & operators

- **`Int`**: decimal (`42`, `1_000`), hex (`0xff`), binary (`0b1010`), checked
  within `[-9_007_199_254_740_991, 9_007_199_254_740_991]`.
- **`Float`**: IEEE 754 binary64 (`3.14`, `1e-3`).
- **`Bool`**: `true`, `false` (no truthiness anywhere).
- **`String`**: double-quoted with `\n`, `\t`, `\r`, `\\`, `\"`, `\#`, and
  `"#{expr}"` interpolation (calls `.to_s()` and auto-escapes in views).
  `Int.to_s()`, `Float.to_s()`, and interpolated numbers use ECMAScript
  `Number::toString` text: the shortest round-tripping digits, in decimal for
  `1e-6 <= |x| < 1e21` and as `d.ddde±n` otherwise (`"#{1e21}"` is `"1e+21"`,
  `"#{1e-7}"` is `"1e-7"`, `"#{1e-6}"` is `"0.000001"`).
- **Dimensions (9 units)**: `<number>` + `px`, `pt`, `in`, `rem`, `em`, `ch`,
  `vh`, `vw`, or `%`. Numeric underscores (`1_000px`) are stripped when emitted
  to CSS (`1000px`). `%` fuses into a dimension only in `theme` `space`/`radius`,
  `page` `pad:`, `style` property values, and view layout props (`width:`,
  `height:`, `min_height:`, `max_width:`, `pad:`, `gap:`); everywhere else `%`
  is integer/float modulo.
- **Operators (highest to lowest precedence)**: postfix `.`/`()`/`[]`, unary
  `!`/`-`, `*`/`/`/`%`, `+`/`-`, `<`/`<=`/`>`/`>=`, `==`/`!=`, `&&`, `||`,
  right-associative ternary `cond ? a : b`.
- **Directional arrows**: `<-` mutates (`x <- expr`, `ClientResource.f <- v`),
  `=>` passes read-only inputs into a block (`{ x => ... }`), and `->` marks
  return types (`-> Type`). Immutable locals use `=`. Compound assignments
  (`+=`, `-=`, `*=`, `/=`, `%=`) are not part of Noon.

---

## 2. Types, values & calling conventions

All values have value semantics. There is no implicit `Int -> Float` coercion.

### Bare vs. `()` rules

| Category | Spelling | Examples |
|---|---|---|
| **Callable declarations** (`function`, `client function`, `server function`, `predicate`, `query`, `derive`, `mutation`, `server action`, `seed`, `bootstrap seed`) | **`()` required** even with 0 params | `function default_role() -> Role { ... }`, `query AllScreenplays() { ... }`, `server action Logout() { ... }`, `seed DemoUsers() { ... }` |
| **Callable invocations** (`function`, `client function`, `server function`, `predicate`, `query`, `derive`, `run Mutation`, `call Action`, `run Seed`) | **`()` required** | `default_role()`, `AllScreenplays()`, `run ClearAll()`, `call Logout()`, `run DemoUsers()` |
| **Zero-arg methods & built-in namespace calls** | **`()` required** | `s.trim()`, `s.to_lower()`, `s.to_upper()`, `s.parse_int()`, `s.parse_float()`, `s.length()`, `xs.length()`, `xs.first()`, `xs.last()`, `m.length()`, `m.keys()`, `m.values()`, `m.entries()`, `Map.empty()`, `n.abs()`, `n.to_f()`, `f.abs()`, `f.to_i()`, `f.floor()`, `f.ceil()`, `f.round()`, `t.to_ms()`, `v.to_s()`, `q.count()`, `q.any?()`, `q.first()`, `Id.new()`, `Instant.now()`, `OrderKey.first()`, `Session.revoke!()`, `Viewer.current()`, `Viewer.required()`, `Logout.pending?()`, `target.despawn!()`, `Selected.clear!()`, `Table.all()` |
| **Defaulted value constructors** (`Struct`, `Component`, payload `Enum::Variant`) | **`()` required** | `Config()`, `entity.add!(BeatNote())`, `Status::Timeout()` |
| **Trailing-block-only methods** (no non-block args) | **Omit `()` before `{ ... }`** | `xs.each { x => ... }`, `xs.map { x => ... }`, `q.where { u => ... }`, `q.order { b => ... }`, `opt.map { u => ... }` |
| **Trailing-block methods with args** | **`(...)` before `{ ... }`** | `xs.each(key: { x => x.id }) { x => ... }`, `q.order(desc: true) { b => ... }`, `q.join(User) { m, u => ... }` |
| **Stored fields & design tokens** | **Bare (no `()`)** | `block.text`, `row.id`, `row.scope`, `comp.entity`, `stats.scenes`, `LoginForm.email`, `Theme.color.bg`, `m.start`, `m.end`, `m.text` |
| **Compile-time constants & prelude unit values** | **Bare (no `()`)** | `MAX_PAGES`, `Unit`, `None` |
| **Types, unit enum variants, tags, styles, routes, zero-param `view` decls/calls, zero-arg view elements** | **Bare (no `()`)** | `Role::Owner`, `Archived`, `style Workspace { ... }`, `style: Workspace`, `Routes::LoginPage`, `view LoginPage { ... }`, `LoginPage`, `Spacer`, `Column { ... }` |

### Casing-aligned calling conventions

1. **`snake_case` functions and methods take positional arguments** (plus
   declared optional named flags):
   - User `function`, `client function`, `server function`, `predicate`, and
     built-in methods/factories take positional arguments in parameter order.
   - Methods with optional named flags take required positional arguments first,
     then optional named flags: `Regex.compile(pattern, ignore_case: Bool)`,
     `Table.all(with: [...], without: [...])`,
     `Table.in(scope, with: [...], without: [...])`,
     `.order(desc: Bool, nulls: Nulls::*)`,
     `.then_order(desc: Bool, nulls: Nulls::*)`,
     `.sort_by(desc: Bool, nulls: Nulls::*)`, and `.each(key: { x => ... })`.
   - Record writes (`entity.update!(col: val, ...)`) take column names by name.
2. **`PascalCase` declarations and constructors take named arguments:**
   - `Struct`, `Component`, payload `Enum::Variant`, `spawn`, `ensure`, `query`,
     `derive`, `run Mutation`, `call ServerAction`, `run Seed`, child `view`,
     `style`, and `Routes::ViewName` require named arguments
     (`OrderedBlocks(script: script)`, `Badge(tone: BadgeTone::Warning)`).
3. **Positional `PascalCase` exceptions (built-in only):**
   - Single-payload built-in wrappers/variants: `Some(v)`, `Ok(v)`, `Error(e)`,
     `Stamped::Confirmed(v)`, `Key::Char("<c>")`.
   - Text-bearing built-in HTML elements (`H1`..`H6`, `P`, `Span`, `Button`,
     `Link`, `Th`, `Td`, `Li`, `Pre`, `Kbd`, `Strong`, `Code`, `SelectOption`),
     which take a single positional `String` before named props (optional and
     mutually exclusive with `{ ... }`; required on `SelectOption`, which
     forbids `{ ... }`).

### Built-in types

| Type | Semantics |
|---|---|
| `Unit` | Singleton value `Unit` (e.g. `Ok(Unit)`) |
| `Int` | Checked 53-bit signed integer; overflow traps (`IntOverflow`), `/` truncates toward zero, `%` keeps dividend sign, div/mod by 0 traps (`DivByZero`); `.abs()`, `.min(other)`, `.max(other)`, explicit `.to_f()`, `.to_s()` |
| `Float` | IEEE 754 binary64; `-0.0` canonicalized to `0.0`; non-finite traps (`NonFiniteFloat`); `.abs()`, `.min(other)`, `.max(other)`, explicit `.to_i()`, `.floor()`, `.ceil()`, `.round()` (half away from zero), `.to_s()` |
| `Bool` | `true` or `false` |
| `String` | Valid UTF-8 with no U+0000; `.length()`, `.slice(start, end)`, `.index_of(sub) -> Option<Int>`, `.split(sep) -> [String]`, and `.replace(from, to)` operate on Unicode scalar values; `.trim()`, `.to_lower()`, `.to_upper()`, `.contains?(sub)`, `.starts_with?(prefix)`, `.ends_with?(suffix)`, `.parse_int() -> Option<Int>` (strict 53-bit), `.parse_float() -> Option<Float>` (strict finite); `<`/`>` compare by code point (`COLLATE BINARY`) |
| `Instant` | Nominal epoch milliseconds (53-bit exact); supports ordering and `.to_ms()` |
| `Id<T>` | Nominal opaque typed ID (`Id.new()` generates deterministic UUIDv7 in event handlers, `server action`s, `server function`s, `seed`s, and `backfill`s) |
| `OrderKey` | Non-empty base-62 ASCII key (`0-9A-Za-z`) compared by code point (`COLLATE BINARY`): `OrderKey.first()`, `OrderKey.after(k)`, `OrderKey.before(k)`, `OrderKey.between(a, b)` |
| `Option<T>` | `Some(T) \| None`; nested `Option<Option<T>>` and `Option<Unit>` are compile errors; lazy `.unwrap_or(default)` and pure `.map { x => expr } -> Option<U>` (forbidding `U = Option<_>` or `U = Unit`) |
| `Result<T, E>` | `Ok(T) \| Error(E)` |
| `Stamped<T>` | `Stamped::Pending \| Stamped::Confirmed(T)` for `stamped` columns in views, derives, and handlers |
| `[T]` | Ordered list with `.length()`, `[i]`, `.slice(a, b)`, statement-only `.push!(x)` (mutable local only), `.first() -> Option<T>`, `.last() -> Option<T>`, `.contains?(x)`, `.join(sep)` (on `[String]`), `.any? { x => ... }`, `.all? { x => ... }`, `.filter { x => ... }`, `.map { x => ... }`, `.group_by { x => ... } -> Map<K, [T]>`, and pure stable `.sort_by[(desc:, nulls:)] { x => ... }` |
| `Map<K, V>` | Canonical key-sorted in-memory map with value semantics (`K` in `Int`, `Bool`, `String`, `Instant`, `Id<T>`, `OrderKey`, unit `enum`; `V` cannot be `Option<_>` or `Unit`); `Map.empty()`, `.get(k) -> Option<V>`, `.has?(k)`, `.length()`, `.keys()`, `.values()`, `.entries() -> [(key: K, value: V)]`, and statement-only `.set!(k, v)` / `.remove!(k)` on mutable locals |
| `Regex` / `RegexMatch` | Compile-time linear-time PikeVM regular expressions via `Regex.compile(lit[, ignore_case: Bool])` (static literal, 4,096-instruction budget, no backreferences/lookarounds/inline flags); `.match?(text)`, `.find(text) -> Option<RegexMatch>`, `.find_all(text) -> [RegexMatch]`, literal `.replace(text, with)`; `RegexMatch` exposes Unicode-scalar `.text`, `.start`, `.end`, `.group(i) -> Option<String>` and structural `==`; `Regex` forbids `==`, SQL columns, `client resource` fields, `Map` keys, and wire boundaries |
| `(a: T, b: U)` | Named tuple (at least 1 field: `(tag: String)`; positional tuples do not exist) |
| `enum Name` | Unit variants (`Role::Owner`) or named-field payload variants (`Status::Failed(code: Int)`); user variants are always qualified with `::` |
| `struct Name` | Named record constructed via `Name(field: val, ...)` (or `Name()` when every field has a default) |

- `+` is numeric-only (`Int + Int` or `Float + Float`); use `"#{a}#{b}"` for
  string composition.
- **Unicode 17.0 case conversion and trimming:** `.to_lower()` and `.to_upper()`
  follow Unicode 17.0 default full case conversion (`UnicodeData.txt` simple
  mappings, unconditional `SpecialCasing.txt` mappings such as
  `"ß".to_upper() == "SS"`, and `Final_Sigma` such as `"ΑΣ".to_lower() == "ας"`,
  `"Σ".to_lower() == "σ"`), with no locale tailoring. `.trim()` removes leading
  and trailing characters from U+0009–U+000D, U+0020, U+00A0, U+1680,
  U+2000–U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, and U+FEFF (keeping
  U+0085).
- **`OrderKey` arithmetic:** An `OrderKey` reads as an integer part followed by
  a fraction. The integer part is a head character and the digits it announces:
  `a`..`z` announce 1..26 digits (`a5`, `b07`), `Z`..`A` announce 1..26 digits
  below every positive head, and `0`..`9` stand alone below every letter head.
  The fraction is any remaining digits; a short key pads its integer part with
  `0`, so every non-empty base-62 string is valid.
  - `OrderKey.first()` is `a0`. `OrderKey.after(k)` is the next integer part
    with no fraction (`a0`, `a1`, … `az`, `b00`, …; `Zz` → `a0`, `Yzz` → `Z0`,
    `9` → `A` followed by 26 `0`); after `z` followed by 26 `z` it appends `V`.
    `n` appends from `first()` stay within `2 + ⌈log₆₂(n / 62 + 1)⌉` characters.
  - `OrderKey.before(k)` is `k`'s integer part when `k` has a fraction and is
    not short, and the previous integer part otherwise (`a0` → `Zz`); traps
    `InvalidOrderKeyRange` for `0`.
  - `OrderKey.between(a, b)` traps `InvalidOrderKeyRange` when `a >= b` or when
    `b` is `a` followed by one or more `0`. Otherwise it returns the next
    integer part after `a`'s when below `b`, else `a`'s integer part followed by
    the shortest midpoint fraction strictly between them (never ending in `0`).

### Directional mutability (`<-`) & locals

- `x = expr` (or `x: [Int] = []` when uninferrable) declares an **immutable**
  local binding. Reassigning an immutable local is a compile error.
- `x <- expr` (or `x: Type <- expr`) declares a **mutable** local binding (when
  not yet bound) or reassigns an existing mutable local. Mutating a
  `client resource` field also uses `<-` (`LoginForm.email <- v`). Declaring a
  local with `<-` and never mutating it (via `<-`, `.push!`, `.set!`, or
  `.remove!`) is a compile error.
- `xs.push!(v)`, `m.set!(k, v)`, and `m.remove!(k)` are strictly statement-only,
  require a `<-`-declared mutable local variable target, and are forbidden in
  `view`, `policy`, `predicate`, `query`, and constant initializers.
- No shadowing within a declaration; unused locals not starting with `_` are
  compile errors. Parameters, loop bindings, closure bindings, and pattern
  bindings are read-only. `_ = expr` discards a value without binding.

### Foreign keys (`Id<T>`) & identity

- Foreign-key columns on `scope`, `entity`, and `component` tables have type
  `Id<Target>` or `Option<Id<Target>>`. Reading `row.scope` on a scoped entity
  has type `Id<Scope>`, and reading `comp.entity` on a component has type
  `Id<Target>`.
- Entity and scope handles compare by identity (`a == b`, symmetrically with
  `Id<T>`); all value types compare structurally.
- Exact `Id<T>` ↔ `T` coercion boundary (closed list):
  1. `==` / `!=` identity equality between `T` and `Id<T>`.
  2. FK writes: `spawn`, `ensure`, and `.update!` accept `Id<T>` or `T` for
     `Id<T>` columns and `scope:`.
  3. Entity write and session calls: `.update!`, `.despawn!()`, `.add!`,
     `.remove!`, `Session.create!`, and `Session.revoke_all!` accept `T` or
     `Id<T>`.
  4. Relational `.in(scope)` accepts `Scope` or `Id<Scope>`.
  5. Wire boundaries: `run Mutation(...)`, `call ServerAction(...)`, and
     `Routes::View(...)` accept `T` or `Id<T>` for `T`-typed parameters.
  - Everywhere else, `Id<T>` and `T` are strictly distinct: `Table.get(id)` and
    `Table.must_get(id)` require `Id<T>`, and `function`, `client function`,
    `server function`, `predicate`, `query`, `derive`, `view`, and `seed`
    parameters typed `u: User` require a loaded `User` row.

### Reserved `PascalCase` names

- **Compile-time built-in names (25):** `Color`, `Public`, `Any`, `Route`,
  `Action`, `State`, `Media`, `Nulls`, `Layout`, `Align`, `Justify`,
  `TextAlign`, `Weight`, `Size`, `FontSize`, `Line`, `Paper`, `Font`,
  `InputKind`, `ImgLoading`, `ObjectFit`, `Overflow`, `WhiteSpace`, `Key`,
  `KeyMod`.
- **Built-in types, constructors & namespaces (23):** `Int`, `Float`, `Bool`,
  `String`, `Instant`, `OrderKey`, `Unit`, `Viewer`, `Id`, `Map`, `Regex`,
  `RegexMatch`, `Option`, `Result`, `Stamped`, `Routes`, `Theme`, `Password`,
  `Session`, `Some`, `None`, `Ok`, `Error`.
- Built-in HTML view elements live in a dedicated view-element namespace (§6)
  and collide only with `view` declarations. Table names starting with `Noon`
  or `Sqlite` are reserved by the runtime.

---

## 3. Control flow & patterns

- **Boolean conditionals:**
  - Block `if cond { ... } [else if cond2 { ... }]* [else { ... }]` (in logic,
    views, and `style` blocks; in expression position, `else` is required and
    all arms must have the same type).
  - Inline ternary `cond ? a : b` (right-associative value expression).
- **Single-pattern guard (`if Pat = expr { ... }`):**
  - Statement-only in logic blocks and views (`Unit` type; strictly no `else` or
    `else if`). Accepts refutable patterns (`Some(x)`, `Ok(v)`, `Error(e)`,
    `Stamped::Pending`, `Stamped::Confirmed(v)`, `Enum::Variant(...)`, literals;
    `_` allowed inside payloads such as `Some(_)`, not at top level).
- **Exhaustive `match`:**
  ```
  match err {
    AuthError::InvalidCredentials { "Invalid email or password." }
    AuthError::PasswordTooShort, AuthError::PasswordTooLong { "Invalid length." }
    _ { "Other error." }
  }
  ```
  Each arm uses `Pat1, Pat2 { ... }` and catch-all arms use `_ { ... }` (there
  is no `else` arm). Valid in logic, views, `style` blocks (unit enums), and
  migration `fill`/`using` expressions.
- **`Option.map { x => expr }`:** Pure transform from `Option<T>` to `Option<U>`
  (valid in logic, views, derives, seeds, backfills; not lowered to SQL).
- **Loops & jumps:** `collection.each { item => ... }`, `while cond { ... }`
  (not in `mutation`, `view`, `query`, `policy`, or `predicate`), `break`,
  `next`, `return`.

---

## 4. Scoped Web-ECS & policies

- `scope Name { ... }`: Multi-tenant root table requiring a top-level
  `policy Name`.
- `synced entity Name [in Scope] { ... }`: Client-visible table. Global synced
  entities require a top-level `policy Name`; scoped entities inherit
  `Scope.read` and `Scope.update` and may add a narrowing `policy Name`.
- `server entity Name { ... }`: Server-only table (no `policy`; inaccessible
  from views, derives, queries in client code, and synced mutations).
- `synced component Name on Target { ... }` /
  `server component Name on Target { ... }`: Optional 0-or-1 attached table
  (`entity.get(Component) -> Option<Component>`).
- `synced tag Name on Target` / `client tag Name on Target`: Zero-column
  presence markers (`entity.has?(Tag) -> Bool`). `client tag`s exist only on the
  client.
- `client resource Name { ... }`: Client-only UI state with typed defaulted
  fields, mutated with `Name.field <- expr`.
- `auth UserEntity`: Declares the global `synced entity` backing `Viewer`
  sessions (`noon_sessions`).
  - `Viewer.current() -> Option<UserEntity>` is valid in views, derives,
    queries, handlers, `client function`, `server function`, and `server action`
    (requiring `UserEntity` to allow `Action::Read` `for Viewer` when used on
    the client; client views receive non-`server` columns while server code
    reads all columns).
  - `Viewer.required() -> UserEntity` is valid **only** directly inside a
    `server action` whose `policy` allows `[Action::Call] for Viewer` and has
    **no** `for Public` rule. It returns the already-loaded `UserEntity` row
    with zero extra SQL statements.
- **Column modifiers on synced tables:**
  - `server col: Type`: Server-only column; reading it in views, derives,
    queries, or synced mutations is a compile error.
  - `stamped col: Type`: Server-assigned on insert/update. Its static type
    depends on context:
    - `view`, `derive`, event handlers: `Stamped<T>` (`Stamped::Pending |
      Stamped::Confirmed(T)`).
    - `query`, `policy`, `predicate`, `server action`, `server function`,
      `seed`, `bootstrap seed`, migration `backfill`: confirmed `T`.
    - `mutation`, `function`, `client function`: compile error (pass a
      `Stamped<T>` or confirmed `T` parameter instead).
- **Indexes:** `index [col1, col2]` and `unique index [col1, col2]` (unnamed
  column lists; SQLite identifier derived deterministically as
  `idx_<table>_<col1>__<col2>`). Scoped entities automatically prepend `_scope`.
- **Top-level `policy Target { ... }`:** Default-deny rules (`allow` / `forbid`,
  with `forbid` always dominating `allow`):
  - `allow [Action::...] for Viewer [{ user, row => <Bool> }]`
  - `allow [Action::...] for Public [{ row => <Bool> }]`
  - `forbid [Action::...] for Viewer { user, row => <Bool> }`
  - `forbid [Action::...] for Any { row => <Bool> }`
  - Actions use `Action::Read`, `Action::Insert`, `Action::Update`,
    `Action::Delete` on tables/components/tags, and `Action::Call` exclusively
    on `server action`s. Unused non-`_` block parameters are compile errors.
  - Queries inherit the policies of the tables they read; standalone `policy`
    blocks on `query` declarations do not exist.
  - Policies compile to SQL (column comparisons, `Option` and `Bool` tests,
    `has?(Tag)`, `get(Component)` presence, viewer columns, constants, and
    predicate calls). Policy reads of `server` data are built-in reveal points
    listed by `noon plan`.
- **`predicate name?(params...) { ... }`:** Non-recursive boolean helper (must
  end in `?`, omits `-> Bool`) for reuse in `policy` blocks. A predicate whose
  body is one relational `.any?()` chain inlines into policy SQL as a correlated
  `EXISTS`.

---

## 5. Queries, derives, functions, mutations & server actions

### `query` (SQL-lowered relational chains only)

```
query OrderedBlocks(script: Screenplay) {
  Block.in(script).order { b => b.order_key }.then_order { b => b.id }
}
```

- A `query` body is a single SQL-lowered relational chain rooted in
  `Table.all([with: [...], without: [...]])`,
  `Table.in(scope[, with: [...], without: [...]])`, or an upstream `query` call
  (`QueryName(...)`). Global `Table.all()` on a scoped table is allowed only in
  `policy`, `predicate`, `seed`, and migration `backfill`.
- Chain stages: `.where { x => ... }`, `.join(T) { a, b => ... }`,
  `.order[(desc: Bool, nulls: Nulls::First | Nulls::Last)] { x => ... }`,
  `.then_order[...] { x => ... }`, `.offset(n)` (before `.limit`; traps
  `InvalidOffset` on negative `Int`), `.limit(m)`,
  `.select { ... => (k: v, ...) }`, and terminals `.first()`, `.count() -> Int`
  (scalar `SELECT COUNT(*)` slices), or bare `.any?()` (in `policy`,
  `predicate`, and relational `.where`).
- `.select { r => (k: r.col, ...) }.distinct()` keeps one row per distinct
  projected tuple (`SELECT DISTINCT`): it follows `.select` directly on a
  single-table `Table.all()`/`Table.in(scope)` chain whose fields are columns,
  and `.order { row => row.k }`, `.offset`, `.limit`, and `.first()` follow it;
  rows are ordered by the `.order` keys, then by the other projected fields
  ascending.
- A nested `Inner.all().where { i => ... }.any?()` (or
  `Inner.in(scope).where { ... }.any?()`, or its negation `!...any?()`)
  inside a relational `.where` is a correlated SQL `EXISTS` (`NOT EXISTS`):
  its predicate compares inner columns with values or with columns of the
  enclosing rows (`f.followed == a.author`), and it may nest. On a route,
  the subquery also checks the inner table's read policy, so a row the
  viewer cannot read never satisfies it; server actions and server
  functions run it with server authority.
  ```
  query FollowingArticles(me: Id<User>, offset: Int, limit: Int) -> [Article] {
    Article.all()
      .where { a => Follow.all().where { f => f.follower == me && f.followed == a.author }.any?() }
      .order(desc: true) { a => a.created_at }
      .offset(offset)
      .limit(limit)
  }
  ```
- Rejects local bindings, `client resource` reads, and `client tag` reads
  (including inside `with:`/`without:`). Optional `-> Type` is inferred when
  omitted.
- Callable from `view`, `derive`, `server action`, `server function`, and `seed`
  (except `seed` rejects queries that read `Viewer.current()`).
- **Row order:** Static and identical in route slice SQL, server evaluation,
  SSR, and the client. An unordered table root orders by `id COLLATE BINARY
  ASC`; a chain rooted in another `query` keeps its order; `.where`, `.offset`,
  `.limit`, `.select`, and `.first()` preserve order; `.join` orders by left
  order then right `id`; `.order` replaces and `.then_order` extends; every
  order ends with `id` tie-breakers making it total.

### `derive` (pure reactive compute only)

```
derive ScriptMetrics(script: Screenplay) {
  blocks = OrderedBlocks(script: script)
  scenes = Scenes(script: script)
  (scenes: scenes.length(), blocks: blocks.length())
}
```

- Pure client/SSR reactive computation over `query`s, other `derive`s,
  `client tag`s, `client resource`s, `Action.pending?()`, and `Viewer.current()`.
- Cannot start raw `Table.all()`/`Table.in()` chains directly, cannot be chained
  with relational combinators, and cannot be called from `server action`,
  `server function`, or `seed`.
- The combined `query` + `derive` graph must be a DAG.

### `function`, `client function`, and `server function`

- `function name(params...) [-> Type] { ... }`: Shared pure helper (omitted `->`
  means `Unit`; non-`Unit` bodies must declare `-> Type`; `Bool`-returning
  functions must end in `?`). Cannot read `stamped` columns directly.
- `client function name(params...) [-> Type] { ... }`: Client-only helper for
  event handlers. May mutate `client tag`s, `client resource` fields (`<-`), and
  dispatch `run` / `call` / `goto`. Must end in `!` if it mutates non-local
  state (otherwise `?` if returning `Bool`).
- `server function name(params...) [-> Type] { ... }`: Server-authority helper
  callable exclusively from `server action`, `server function`, `seed`, and
  `bootstrap seed`.
  - May read/write `server` and `synced` tables/columns (bypassing policies),
    call `query`s, `Id.new()`, `Instant.now()`, `while`, `Viewer.current()`,
    `Password.*`, and `Session.*!`. Forbids `ensure`, `Id.named`,
    `Viewer.required()`, and `return commit`.
  - Must end in `!` if it mutates the DB or calls `Session.*!` or another `!`
    helper. Direct or mutual recursion among `server function`s that perform DB
    reads/writes, `Password.*`, or `Session.*!` is a compile error.
  - Crypto-before-write rules, seed restrictions (`Session.*!`,
    `Password.verify?`, `Viewer.current()`, and `bootstrap seed` bans on
    `.despawn!()`/`Password.hash`), confinement labels/reveal points, and
    `noon plan` statements/`writes:`/`routes:` all propagate transitively across
    `server function` calls.

### `mutation`

- `mutation Name(params...) { ... }`: Pure deterministic synced write operation
  (always returns `Unit`; `-> Type` is forbidden). Dispatched from event
  handlers and `client function`s via statement-only `run Name(...)`, which
  queues the mutation and returns immediately.
- Operations: `Table.get(id) -> Option<Table>`, `Table.must_get(id) -> Table`
  (traps `NotFound` on missing or denied),
  `spawn T(id: ..., ..., scope: sc) -> T` (returns the created row handle with
  no extra SQL `SELECT`; usable as a standalone statement or bound to a local),
  `target.update!(col: val, ...)`, `target.add!(Tag)`, `target.add!(Comp(...))`,
  `target.remove!(CompOrTag)`, `target.despawn!()`.
- Entity/scope parameters resolve with `Action::Read` (`NotFound` on missing or
  denied); write failures abort with `Denied`.
- Cannot touch `server` tables/columns, `client` tags/resources, `stamped`
  columns, `while`, `Id.new()`, or `Instant.now()`.

### `server action`

- `server action Name(params...) [-> RetType] [reveals [Entry, ...]] { ... }`:
  Server-only RPC invoked from event handlers and `client function`s via
  `call Name(...)` (must-use when `Result<T, E>`). `call` resolves after the
  action's confirmed frames apply to the client; `Name.pending?() -> Bool` is
  true until then.
- Requires a top-level `policy Name` using `Action::Call` only. Synced
  entity/scope parameters resolve with `Action::Read` (`NotFound`) before
  evaluating `Action::Call` (`Denied`).
- Parameters and return values must be wire-safe (no `server` tables, `Viewer`,
  `ClientResource`, `RouteTarget`, or `Stamped<T>`); returned synced rows strip
  all `server` columns.
- Runs with server authority: may read/write `server` and `synced` tables, call
  `Id.new()`, `Instant.now()`, `query`s, `server function`s,
  `Viewer.current()`, `Viewer.required()` (when `policy` allows `for Viewer`
  only; in a relational `.where`, `Viewer.required().id` and its
  non-`server` columns bind in SQL), `Password.hash(String) -> String`,
  `Password.verify?(String, Option<String>) -> Bool`, `Session.create!(User)`,
  `Session.revoke!()`, and `Session.revoke_all!(User)`.
- `Password.hash` and `Password.verify?` must execute before any database write
  or `Session.*!` call on every control-flow path (statically verified,
  including across `server function` calls).
- **Transaction rollback and `return commit Error(...)`:**
  - The write transaction (`BEGIN IMMEDIATE`) opens lazily on the first write or
    `Session.*!` call.
  - Returning `Ok(...)` (or completing a `Unit` action normally) executes
    `COMMIT`, streams synced row deltas, and emits `Session.*!` cookie headers.
  - Returning `Error(...)` without `commit` executes **`ROLLBACK`** and discards
    all pending synced row deltas and `Session.*!` cookie headers.
  - Inside a `Result<T, E>`-returning `server action`,
    `return commit Error(<expr>)` explicitly executes `COMMIT`, streams deltas,
    and emits `Session.*!` headers before returning `Error(...)` (e.g. for
    persisting failed-login audit logs).
  - Traps, policy denials, and unhandled SQLite constraint errors always roll
    back.
- **Confinement (`reveals [...]`):**
  - Secret data is every `server` column value, every row of a `server` entity
    or component (existence, count, order, columns), and anything computed from
    them. A `server action` sends secret data to client-visible output only
    through its `reveals [...]` entries and built-in reveal points.
  - `reveals [Entry, ...]` is the last clause of the header (no colon). Each
    entry is `Table.column` (a `server` column of a synced table or any column
    of a `server` table) or `Table` (a `server` entity or component). Entries
    must be unique, cannot name both a table and one of its columns, and must
    each be used by a flow in the action.
  - **Sources:** reading a `server` column (including via `Viewer.current()` or
    `Viewer.required()`), reading rows of a `server` entity/component, or a
    relational chain whose `where`/`order`/`join`/`offset`/`limit` reads secret
    data.
  - **Flows:** computed values, both branches of `if`/`if Pat =`/`match`/ternary
    under a secret condition, `Option.map` on a secret `Option`, loop bodies
    under a secret bound/condition, everything after a `return`/`break`/`next`
    under a secret condition, and per-call analysis of `function` and
    `server function`.
  - **Sinks:** the action's result (including `return commit Error(...)`),
    writes to synced tables/tags/components, updating `server` columns on a
    table with a `stamped` column, `Session.*!`, and the plaintext argument of
    `Password.verify?`.
  - **Built-in reveal points:** the hash argument of `Password.verify?` and
    policy reads of `server` data (§4). Timing, statement counts, and traps are
    not tracked.

### Three effect verbs & one instant per run

- **`run MutationName(...)`** (statement-only in handlers/`client function`):
  queues a synced mutation and returns immediately.
- **`run SeedName(...)`** (expression-valued in `seed`/`bootstrap seed`):
  executes a sub-seed in the same transaction.
- **`call ServerActionName(...)`** (expression-valued in handlers/
  `client function`): suspending server RPC.
- **`goto <RouteTarget>`** (statement-only in handlers/`client function`;
  `goto Routes::Target` in `route` auth overlays): navigates after every prior
  request has its reply.
- **One instant per run:** Each server request reads `Host.clock` once on entry
  (a `server action` that suspends for `Password.hash` or `Password.verify?`
  reads it a second time after suspension, at the latest when opening the
  transaction). Each client event-handler run, seed, backfill, or migration
  reads `Host.clock` once.

---

## 6. Styling, themes, routes & views

### `Color` & `theme`

- **`Color` constructors & sentinels:** `Color.rgb(r, g, b)` (`0..=255`),
  `Color.rgba(r, g, b, a)` (`0..=255`),
  `Color.hex("#rgb" | "#rrggbb" | "#rrggbbaa")`, `Color::Transparent`,
  `Color::Inherit`. `a == 255` emits `#rrggbb`; `a < 255` emits
  `rgb(r g b / a)`. `Color::Transparent` and `Color::Inherit` are valid in
  `style` only (not in `theme`).
- **`theme Name { ... }`:** At most one per program. Sections: `color { ... }`,
  `space { ... }`, `radius { ... }`, `font { ... }` (each font stack is a list
  such as `ui: ["Inter", Font::SystemSans]`), plus an optional nested
  `when Media::Dark { color { ... } }` overriding declared base color tokens.
- **Token access:** `Theme.color.<tok>`, `Theme.space.<tok>`,
  `Theme.radius.<tok>`, `Theme.font.<tok>`. Valid in `style` properties and view
  layout props (forbidden in `page` and in programs with no `theme`).

### `page`

- `page Name { size: Paper::Letter | Paper::A4, pad: <dim> | (top:, right:, bottom:, left:) }`:
  global `@page` rule (dimension literals only, no `Theme.*`).

### `style` & CSS layers

```
style OutlineItem(selected: Bool) {
  font_size: 13px
  radius: Theme.radius.sm
  pad: (y: Theme.space.xs, x: Theme.space.sm)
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
}
```

- Parameterized over `Bool` and unit `enum` types only. Supports block
  `if / else if / else` (`else` optional), exhaustive `match` over unit enums,
  ternary `cond ? a : b` (including inside `border*`/`outline` and `pad:`
  named-tuple fields), and conditions using `&&`, `||`, `!`, `==`, `!=`.
- Setting the same CSS property (including `pad` shorthand/side overlaps) more
  than once along any execution path within a `style` base body or a `when`
  overlay is a compile error.
- Nested `when` overlays appear only at the top level of a `style` block:
  `when State::Hover`, `when State::Focus` (compiles to `:focus-visible`),
  `when State::Active`, `when State::Disabled`, and `when Media::Print` (may be
  comma-combined; each condition may appear at most once per `style`). All base
  parameters are in scope inside `when`.
- **`margin` and `z_index` are banned.**
- **Canonical CSS layer order:** `@layer reset, layout, base, inline, state,
  print;`. Intrinsic container display (`Row`/`Column`/`Wrap`/`Grid`, `layout:`)
  and `Spacer` default `flex-grow:1` emit into `@layer layout`; `style` base
  rules emit into `@layer base`; inline view layout props emit into
  `@layer inline`; `State::*` overlays emit into `@layer state`; `Media::Print`
  emits into `@layer print`.

#### Style properties (27)

| Property | Accepted values |
|---|---|
| `bg`, `ink` | `Color.rgb(...)`, `Color.rgba(...)`, `Color.hex(...)`, `Theme.color.<tok>`, `Color::Transparent`, `Color::Inherit` |
| `font` | `Theme.font.<tok>`, `Font::Inherit` |
| `font_size` | `<dim>`, `FontSize::Inherit` |
| `weight` | `Weight::Normal`, `Weight::Medium`, `Weight::Semibold`, `Weight::Bold`, `Weight::Inherit` |
| `line_height` | positive `Int` or `Float` |
| `text_align` | `TextAlign::Left`, `TextAlign::Center`, `TextAlign::Right` |
| `uppercase`, `hide`, `keep_with_next` | any style `Bool` expression (`uppercase` emits `uppercase`/`none`; `hide` emits `display:none` when `true`; `keep_with_next` emits `break-after:avoid` when `true`) |
| `border`, `border_top`, `border_right`, `border_bottom`, `border_left`, `outline` | `Line::None` or `(width: <dim>, line: Line::Solid \| Line::Dashed \| Line::Dotted, color: <color>)` (each tuple field also accepts ternary `cond ? a : b`) |
| `radius` | `<dim>`, `Theme.radius.<tok>` |
| `width`, `height` | `Size::Fill`, `Size::Hug`, `<dim>`, `Theme.space.<tok>` |
| `min_height`, `max_width` | `<dim>`, `Theme.space.<tok>` |
| `pad` | `<dim>`, `Theme.space.<tok>`, `(all:)`, `(x:, y:)`, `(top:, right:, bottom:, left:)` (each tuple field also accepts ternary `cond ? a : b`) |
| `opacity` | `0`, `1`, or `Float` in `0.0..=1.0` |
| `object_fit` | `ObjectFit::Cover`, `ObjectFit::Contain`, `ObjectFit::Fill`, `ObjectFit::ScaleDown`, `ObjectFit::None` |
| `aspect_ratio` | `(width: <pos Int lit>, height: <pos Int lit>)` |
| `overflow` | `Overflow::Visible`, `Overflow::Hidden`, `Overflow::Auto`, `Overflow::Scroll` |
| `white_space` | `WhiteSpace::Normal`, `WhiteSpace::NoWrap`, `WhiteSpace::Pre`, `WhiteSpace::PreWrap` |

#### Built-in styling, layout & clause enums

| Enum | Variants |
|---|---|
| `Layout` | `Row`, `Column`, `Wrap`, `Grid` |
| `Align` | `Start`, `Center`, `End`, `Stretch` |
| `Justify` | `Start`, `Center`, `End`, `Between` |
| `TextAlign` | `Left`, `Center`, `Right` |
| `Weight` | `Normal`, `Medium`, `Semibold`, `Bold`, `Inherit` |
| `Size` | `Fill`, `Hug` |
| `FontSize` | `Inherit` |
| `Line` | `None`, `Solid`, `Dashed`, `Dotted` |
| `Paper` | `Letter`, `A4` |
| `Font` | `SystemSans`, `SansSerif`, `Serif`, `Monospace`, `Inherit` (`Inherit` in `style` only) |
| `ObjectFit` | `Cover`, `Contain`, `Fill`, `ScaleDown`, `None` |
| `Overflow` | `Visible`, `Hidden`, `Auto`, `Scroll` |
| `WhiteSpace` | `Normal`, `NoWrap`, `Pre`, `PreWrap` |
| `State` | `Hover`, `Focus`, `Active`, `Disabled` |
| `Media` | `Dark` (`theme` only), `Print` (`style` only) |
| `Route` | `Authenticated`, `Unauthenticated`, `Loading`, `NotFound` |
| `InputKind` | `Text`, `Email`, `Password` |
| `ImgLoading` | `Lazy`, `Eager` |
| `Action` | `Read`, `Insert`, `Update`, `Delete`, `Call` |
| `Nulls` | `First`, `Last` |
| `Key` | `Enter`, `Escape`, `Tab`, `Backspace`, `Delete`, `Space`, `ArrowUp`, `ArrowDown`, `ArrowLeft`, `ArrowRight`, `Home`, `End`, `PageUp`, `PageDown`, `Char("<c>")` (`on_key` only) |
| `KeyMod` | `Ctrl`, `Alt`, `Shift`, `Meta` (`on_key` `with [...]` only) |

### `route` & `Routes::*`

```
route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Unauthenticated { goto Routes::LoginPage }
  when Route::Loading { P("Loading script...") }
  when Route::NotFound { P("Screenplay not found or access denied.") }
}
```

```
enum FeedTab {
  Global
  Following
}

route "/?feed&page" to HomePage(feed: FeedTab = FeedTab::Global, page: Int = 1) {
  when Route::Unauthenticated if feed == FeedTab::Following { goto Routes::Login }
}

route "/tag/:tag?page" to TagPage(tag: String, page: Int = 1) {}
```

- Every `route` declaration uses `to` and takes `{ ... }` (even when empty:
  `route "/about" to AboutPage {}`).
- **Template:** `"/<segment>/:<param>[?<q>&<q>...]"` with `snake_case` query
  names, at most one `?`, and no `#`. The route's parameter list names every
  path parameter, then every query parameter, in that order (the view takes
  the same list without defaults). A path parameter is a `scope`, an
  `entity`, `String`, `Id<T>`, `Int`, `Bool`, or a unit `enum`, and has no
  default. A query parameter is `String`, `Int`, `Bool`, a unit `enum`, or
  `Option` of one of these or of `Id<T>`, and declares a constant default
  (`page: Int = 1`; every `Option` defaults to `None`).
- **Query parsing is total:** a missing key, a value that does not parse, or
  an unknown key falls back to the default; the first occurrence of a
  repeated key wins; `+` reads as a space. `Int` is canonical decimal
  (`0`, `-12`, no leading zeros or `+`) within ±(2⁵³−1), `Bool` is
  `true`/`false`, and a unit `enum` is its kebab-case wire name
  (`FeedTab::Following` is `following`, `SortBy::MostRecent` is
  `most-recent`; two variants with one wire name are a compile error). A
  present `Option` key is `Some` (`?author=` is `Some("")`; an empty
  `Option<Id<T>>` is `None`).
- **Path matching fails closed:** a route is chosen by URL shape alone (the
  number of segments and the static segments), static segments before
  `:param`. When a typed `Int`, `Bool`, or `enum` segment does not parse, the
  request answers `404` and no other route is tried. Two routes with one
  shape (`"/"` and `"/?page"`) are a compile error, as are two whose shapes
  overlap with neither more specific (`/:s/b` and `/a/:n`) are a compile
  error that names a URL both match, and a route under the reserved `/_noon/`
  prefix is a compile error.
- **Canonical URLs:** `Routes::ViewName` (a route with no path parameters, all
  query parameters at their defaults) or `Routes::ViewName(param: val, ...)`
  (named arguments; every path parameter required, query parameters
  optional). A URL lists query parameters in declared order, omits every one
  equal to its default (`Routes::HomePage(feed: FeedTab::Global, page: 1)`
  is `"/"`), and percent-encodes with uppercase hex (`%20`, never `+`).
  `Routes::*` traps `InvalidRoute` when a path parameter encodes to an empty
  segment, `.`, or `..`, or when the first segment would be `_noon`.
- Closed `when Route::*` overlays:
  - `when Route::Unauthenticated [if <condition>] { goto <target> }` and
    `when Route::Authenticated [if <condition>] { goto <target> }`: at most
    one gate of each kind, not both unconditional. The condition is a `Bool`
    over route parameters (not `entity` or `scope` ones), constants,
    literals, unit variants, `None`, `Some(...)`, unary `-`/`!`,
    comparisons, `&&`, and `||`; it cannot call functions or read
    `Viewer.current()`. The target is a `Routes::<View>` with no path
    parameters whose query arguments are constants, and no chain of gates
    may redirect in a cycle. Gates run before any route statement: a request
    a gate redirects runs none.
  - `when Route::Loading { ... }` (optional; static markup only).
  - `when Route::NotFound { ... }` (**required** on routes with a `scope` or
    `entity` parameter, optional otherwise; static markup only).
- **Route query calls:** a `query` call reached from a route's view that uses
  `.offset`/`.limit`, `.distinct()`, or a nested `.any?()` in `.where` loads
  only its own rows in SQL (a `Query` slice; a `.count()` with a nested
  `.any?()` is a `Count` slice). Its arguments must be literals, constants,
  route parameters, the viewer's id or non-`server` columns (`me.id` inside
  `if Some(me) = Viewer.current()`), or route bind expressions: `Int`
  `+`/`-`/`*` and `if`/`else if`/`else` over guard conditions, through
  immutable view locals (`offset = (safe_page - 1) * PAGE_SIZE`). A slice
  under a static branch (an `if` or `match` on route parameters, or on
  `Viewer.current()` presence) runs only when the branch is taken. A call
  that cannot load this way is a compile error naming the reason
  (`` `GlobalArticles(...)` cannot load as a route slice: dynamic argument
  `offset` ``); write the query without `.offset`/`.limit` and page or filter
  the list in the view with `.slice(a, b)` or `.filter { ... }`.

### `view` & built-in HTML elements

- `view Name[(params...)] { ... }`: Transitively read-only UI component.
- **Dedicated view-element namespace:** The 44 built-in HTML elements collide
  only with `view` declarations; `entity`, `scope`, `struct`, `enum`, `query`,
  `derive`, `style`, etc. may freely use names such as `Article`, `Section`,
  `Form`, `Link`, `Box`, `Table`, or `Code`.

#### Built-in HTML view elements (44)

| Kind | Elements |
|---|---|
| **Containers (20)** | `Main`, `Header`, `Nav`, `Section`, `Article`, `Aside`, `Footer`, `Form`, `Label`, `Button`, `Link`, `Column`, `Row`, `Wrap`, `Grid`, `Box`, `Ul`, `Ol`, `Li`, `Dialog` |
| **Tables (6)** | `Table`, `Thead`, `Tbody`, `Tr`, `Th`, `Td` |
| **Text (12)** | `H1`, `H2`, `H3`, `H4`, `H5`, `H6`, `P`, `Span`, `Pre`, `Kbd`, `Strong`, `Code` |
| **Controls (2)** | `Select`, `SelectOption` |
| **Void (4)** | `Input`, `TextArea`, `Spacer`, `Img` |

- Zero-arg elements and zero-param child views are written bare (`Spacer`,
  `Column { ... }`, `LoginPage`).
- `H1`..`H6`, `P`, `Span`, `Button`, `Link`, `Th`, `Td`, `Li`, `Pre`, `Kbd`,
  `Strong`, and `Code` accept either one positional `String` argument or a
  `{ ... }` body, never both; `SelectOption` requires one positional `String`
  argument and rejects `{ ... }`. Bare expressions inside an element `{ ... }`
  body must have type `String` (structural parents `Table`, `Thead`, `Tbody`,
  `Tr`, `Ul`, `Ol`, and `Select` reject bare text and direct child-view calls).
- **HTML5 content-model nesting:** Forbids `P` inside `P`, block/layout elements
  inside phrasing positions (`P`, `Span`, `H1`..`H6`, `Pre`, `Kbd`, `Strong`,
  `Code`, `Button`, `Link`), `Form` inside `Form`, `Label` inside `Label`, and
  interactive elements (`Button`, `Link`, `Input`, `TextArea`, `Select`) inside
  `Button` or `Link` (checked transitively across child views). Structural table
  (`Table` → `Thead`/`Tbody` → `Tr` → `Th`/`Td`), list (`Ul`/`Ol` → `Li`), and
  selection (`Select` → `SelectOption`) elements must appear directly inside
  their required parent (including through `if`, `if Pat =`, `match`, and
  `.each`). `Dialog` is a block element that cannot appear inside phrasing,
  interactive, table, or list elements, another `Dialog`, `.each`, or
  `when Route::Loading`/`Route::NotFound` (checked transitively across child
  views).

#### View element properties

| Scope | Properties |
|---|---|
| **Container layout only** | `layout: Layout::Row \| Column \| Wrap \| Grid` (forbidden on `Column`, `Row`, `Wrap`, `Grid`), `columns:` (positive `Int`, `Grid` / `Layout::Grid` only), `gap:` (`<dim>` or `Theme.space.<tok>`), `align: Align::*`, `justify: Justify::*` (container elements only; rejected on table elements) |
| **All elements (layout & style)** | `align_self: Align::*`, `grow:` (non-negative `Int`), `width:`, `height:`, `min_height:`, `max_width:`, `pad:` (rejected on `Thead`, `Tbody`, `Tr`, and `SelectOption`), `style:` (`StyleName` or `StyleName(param: val, ...)`; rejected on `SelectOption`) |
| **Interactive & semantic props** | `Button`: `submit: true \| false` (`true` requires enclosing `Form`), `disabled: Bool`; `Input`: `kind: InputKind::Text \| Email \| Password` (`Password` never serializes `value` in SSR HTML), `value: String`, `placeholder: String`, `aria_label: String`, `disabled: Bool`, `on_input: { v => ... }`; `TextArea`: `value: String` (preserves leading LF and CRs in SSR), `placeholder: String`, `aria_label: String`, `disabled: Bool`, `on_input: { v => ... }`; `Select`: required `value: String`, required `on_change: { v => ... }`, `aria_label: String`, `disabled: Bool`; `SelectOption`: required positional `String` text, required `value: String`, `disabled: Bool`; `Dialog`: required `aria_label: String`, required `on_close: { ... }` (always modal, mounted conditionally via `if` / `if Pat =` / `match`; rejects `open:`); `Link`: required `to: Routes::...` or `href: String` (safe-URL `"link"` grammar; mutually exclusive), optional static `new_tab: Bool` (default `false`; forbidden on `mailto:`); `Img`: required `src: String` (safe-URL `"image"` grammar), required `alt: String` (`""` for decorative), optional `loading: ImgLoading::Lazy \| Eager`; `Form`: `on_submit: { ... }`; `on_click: { ... }`: `Button` and `Link` only (on `Link(href:)` requires `new_tab: true`); `on_focus: { ... }`: focusable elements only (`Button`, `Link`, `Input`, `TextArea`, `Select`) |

- **Strict inline layout boundary:** Visual and typography properties (`bg`,
  `ink`, `font`, `font_size`, `weight`, `line_height`, `text_align`,
  `uppercase`, `border*`, `outline`, `radius`, `opacity`, `hide`,
  `keep_with_next`, `object_fit`, `aspect_ratio`, `overflow`, `white_space`)
  are forbidden inline and must live in a `style` block.
- Inline `width`, `height`, `min_height`, `max_width`, or `pad` cannot collide
  with the same CSS property (including `padding` shorthand/side overlap) set
  unconditionally in the element's attached `style:`.
- `Input`, `TextArea`, and `Select` require `aria_label: String` or an enclosing
  `Label { ... }`. `disabled:` is valid only on `Button`, `Input`, `TextArea`,
  `Select`, and `SelectOption`.
- **Iteration & zero-N+1:**
  - `collection.each[(key: { item => expr })] { item => ... }` (auto-keyed on
    entity/scope rows; `key:` required on non-entity lists).
  - Iterate entities with components via `Table.in(scope, with: [Comp])` (or
    `Table.all(with: [Comp])`) in a `query` and `row.get(Comp)` inside `.each`.
  - Calling `Table.get`, `Table.must_get`, a `query`, or a child view that runs
    a `query` inside `.each` or `[T]` block combinators in a `view` is a compile
    error.

#### Keyboard shortcuts (`on_key`)

```
on_key Key::Char("j") { focus_next!() }
on_key Key::Char("f") with [KeyMod::Ctrl] { Ui.search_open <- true }
on_key Key::ArrowDown with [KeyMod::Shift] { extend_selection!() }
```

- **Syntax:** `on_key <KeyExpr> [with [<KeyMod>, ...]] { <handler_stmts> }`.
  `on_key` is a contextual view statement starter recognized in view-statement
  position only before a `PascalCase` name (so `snake_case` locals, parameters,
  and functions named `on_key` remain legal). It emits no DOM nodes and takes a
  zero-parameter handler block checked under the same rules as `on_click:`.
  Conditional bindings are wrapped in `if`, `if Pat =`, or `match`.
- **`Key` and `KeyMod`:**
  - `Key` unit variants (`Enter`, `Escape`, `Tab`, `Backspace`, `Delete`,
    `Space`, `ArrowUp`, `ArrowDown`, `ArrowLeft`, `ArrowRight`, `Home`, `End`,
    `PageUp`, `PageDown`) match W3C UI Events `KeyboardEvent.key`
    (`Key::Space` matches `" "`). `Key::Char("<c>")` takes one positional string
    literal of a single printable Unicode scalar value (excluding space `" "`
    and ASCII controls `U+0000`–`U+001F` and `U+007F`). `Key` values are valid
    only in `on_key`.
  - `with [...]` takes a non-empty list of distinct `KeyMod::Ctrl`,
    `KeyMod::Alt`, `KeyMod::Shift`, or `KeyMod::Meta` values (`KeyMod` is valid
    only inside `on_key`'s `with [...]`). `KeyMod::Alt` and `KeyMod::Shift`
    cannot be combined with `Key::Char`; `Key::Tab` requires `KeyMod::Ctrl`,
    `KeyMod::Alt`, or `KeyMod::Meta`; `Key::Escape` (with or without modifiers)
    is forbidden inside `Dialog`, where `on_close:` handles Escape.
- **Placement & scopes:** `on_key` is valid in block positions (view bodies,
  block containers, `Dialog`, `Li`, `Td`, `Th`) and rejected in phrasing
  positions, interactive elements, `Select`, table/list structure elements,
  `.each`, and `when Route::Loading` / `when Route::NotFound` (checked
  transitively across child views). An `on_key` inside a `Dialog` belongs to
  that dialog's scope; every other `on_key` belongs to the page scope.
- **Duplicates & dispatch:** Within a scope (page or one `Dialog`), two
  bindings with the same key and modifier set that are unconditionally active
  together (or unconditionally in the same `if` / `if Pat =` / `match` branch)
  are a compile error. Bindings in distinct branches of one `if`/`match` or
  under separate conditions are allowed, and the first active binding in
  document order wins at run time. On a match, the runtime calls
  `ev.preventDefault()` synchronously before running the handler. Dispatch is
  suppressed when `ev.defaultPrevented` is true, during IME composition
  (`ev.isComposing` or `ev.keyCode == 229`), on `Escape` while a modal dialog is
  open, for bindings outside the topmost open dialog (or any dialog binding
  when none is open), for unmodified bindings in text fields (`input`,
  `textarea`, `select`, `contenteditable`), and for bare `Enter`/`Space` on a
  focused `button` or `a[href]`.

---

## 7. First-class seeding (`seed` and `bootstrap seed`)

- **`seed Name(params...) [-> RetType] { ... }`:** Dev/test-only by default
  (refused against `--env prod` or databases tagged `noon_meta.env == 'prod'`).
- **`bootstrap seed Name(params...) [-> RetType] { ... }`:** Production-eligible;
  statically forbids `Password.hash`, `.despawn!()`, `run` of any dev `seed`,
  and `server function`s that use them.
- Zero-parameter seeds require `()` (`seed DemoUsers() { ... }`,
  `run DemoUsers()`). Parameter defaults are not allowed.
- Seeds run with server authority (bypassing table policies), forbid
  `Viewer.current()`, `Viewer.required()`, `Session.*!`, `Password.verify?`,
  `Viewer`-reading queries, and all `client` constructs, and are never reachable
  over HTTP.
- **`ensure Table by [id | col1, col2, ...] (...)`:** Inserts a row when absent
  and returns the existing row handle untouched when present (valid on `scope`
  and `entity` tables; lookup columns must match `[id]` or a declared
  `unique index [...]` over non-`Option` columns).
- **`Id.named(label)`:** Deterministic RFC 4122 UUIDv5 scoped by the target
  table's SQL name (valid in `seed`, `bootstrap seed`, and migration `backfill`;
  traps `InvalidNamedId` on `""`).
- **`run SubSeed(...)`:** Invokes another seed in the same transaction. The seed
  call graph must be acyclic, and all `Password.hash` calls must precede all
  database writes across the entire DAG.

---

## 8. Dialect-free migrations (`migrations/`)

- Versioned `.noon` migration files live in a sibling `migrations/` directory
  (or `--migrations DIR`) named `NNNN_<slug>.noon` (`0001`..`9999`), each
  starting with `migration NNNN "<slug>" { ... }`.
- `noon check` symbolically folds $S_0 \to S_k$ and verifies
  $S_k \equiv S_{\text{program}}$ statically without a shadow database.

### Closed migration operator set

| Operator | Syntax |
|---|---|
| Enums | `create enum Name { ... }`, `drop_enum Name`, `add_enum_variant Enum::Variant`, `rename_enum_variant Enum::Old to Enum::New`, `drop_enum_variant Enum::Old [map_to Enum::New]` |
| Tables & tags | `create scope Name { ... }`, `create synced entity Name [in Scope] { ... }`, `create server entity Name { ... }`, `create synced component Name on Target { ... }`, `create server component Name on Target { ... }`, `create synced tag Name on Target`, `drop_scope Name`, `drop_entity Name`, `drop_component Name`, `drop_tag Name`, `rename_table Old to New`, `change_tier Table to synced \| server` |
| Columns | `add_column [server \| stamped] Table.col: Type [= default] [fill <expr> \| fill { r => <expr> }]`, `drop_column Table.col`, `rename_column Table.old to new`, `alter_column Table.col: Type [= default] [using <expr> \| using { r => <expr> }]`, `change_column_modifier Table.col to synced \| server \| stamped` |
| Indexes | `add_index Table [col1, col2]`, `add_unique_index Table [col1, col2]`, `drop_index Table [col1, col2]` |
| Auth & data | `set_auth User`, `drop_auth`, `backfill { ... }` |

Foreign-key columns in migrations use `Id<Target>` / `Option<Id<Target>>`, and
`r.scope` in `fill`/`using` has type `Id<Scope>`.

### SQL-lowerable `fill` and `using` expressions

`fill` and `using` accept either a pure expression (`fill 0`) or a row block
(`fill { r => expr }`). The exact SQL-lowerable subset is:

- Literals (`Int`, `Float`, `Bool`, `String`), string interpolation (except
  `Float` — compute `Float` text in `backfill { ... }`), `Some`/`None`, unit
  enums, schema-independent constants.
- Row fields: `r.col`, `r.id`, `r.scope`.
- Methods: `.to_f()`, `.to_i()`, `.trim()`, `.to_lower()`, `.to_upper()`
  (lowered to deterministic `noon_trim`, `noon_lower`, and `noon_upper` SQL
  functions registered by the migrator).
- Operators: unary `!`/`-`, binary `+`/`-`/`*`/`/`/`==`/`!=`/`<`/`<=`/`>`/`>=`/
  `&&`/`||` (modulo `%` is not lowered).
- Conditionals: ternary `cond ? a : b`, single-expression `if`/`else`, and
  single-expression `match`.

Before evaluating `fill` or `using` over existing rows, the migrator runs a
guard query checking `DivByZero`, `IntOverflow`, and `NonFiniteFloat` in Noon
evaluation order; a failing row aborts and rolls back the migration
(`noon migrate up` exits 1; `noon drive` prints `migrate_to <v> -> aborted
(...)`). `Float` results normalize `-0.0` to `0.0`.

- Server-authority `backfill { ... }` blocks are checked against the
  intermediate schema $S_i$ (forbidding schema-dependent `function`s and
  `server function`s, forbidding `.despawn!()` inside rebuild migrations, and
  requiring `Password.hash` backfills to be the sole step in their migration).
- Every migration is classified as `safe`, `risky`, or `destructive`.

---

## 9. CLI commands

- `noon check FILE [--migrations DIR]` — parse, type-check, policy-check, fold
  migrations (when present), and validate `FILE`.
- `noon plan FILE [--migrations DIR]` — print `schema_version`, auth summary,
  `viewer wire:`, `statement table: <n> statements`, server actions, reveal
  points, mutations, route auth gates, hoisted guards with point-check SQL,
  policy dependencies, shredded SQL slices (with policy join or `EXISTS` and
  index usage), query/derive DAG, index warnings, `migrations:`, `seeds:`, and
  CSS budget.
  - Route loads, mutations, and server actions print `statements:` (exact,
    `at most N`, `at most N + k*len(p)`, or `unbounded (...)`). Statements,
    `writes:`, and `routes:` from called `server function`s propagate into their
    calling `server action`.
  - A route prints its full template, a `query params:` line with types and
    defaults, and one `auth gate:` line per gate
    (`auth gate: unauthenticated if feed == FeedTab::Following -> /login`). A
    `Query` or `Count` slice under a static branch prints `when: <condition>`
    and counts toward `statements: at most N`; `Query` and `EXISTS` `Count`
    slices print `maintenance: requery on [<tables>]`, and a mutation or
    server action writing one of those tables lists the slice under
    `routes:` with `(+1 statement on write)`.
  - A server action with `reveals [...]` prints `reveals [<entries>]` under its
    signature; `reveal points (<n>):` lists every action's `reveals [...]` and
    `Password.verify?` call sites (`server action Login: Password.verify? hash
    (User.password_hash)`) followed by policy questions reading `server` data.
  - For routes with at least one reachable `on_key`, `noon plan` prints a
    `keys:` block after `index warnings:`, grouped by scope (`page:` and
    `dialog <file>:<line> ["<aria_label>"]`), with modifiers in canonical
    `Ctrl+Alt+Shift+Meta+` order, JSON-quoted character keys, and
    `(conditional)` on branch-guarded bindings (omitted for routes with no
    reachable `on_key`).
- `noon emit-sql FILE` — print generated SQLite DDL and route slice SQL.
- `noon emit-css FILE` — print generated `@layer` atomic CSS.
- `noon emit-lean FILE [--migrations DIR]` — print the byte-deterministic Lean
  certificate.
- `noon prove FILE [--migrations DIR] [--json]` — build the certificate against
  the embedded prelude, re-check with `leanchecker`, audit axioms (`propext`,
  `Classical.choice`, `Quot.sound`), and print the guarantees report (`NOON_LEAN`
  / `PATH`, optional `NOON_LEAN_PRELUDE`; exits 0/1/2).
- `noon build FILE [-o DIR] [--migrations DIR]` — emit self-contained Node
  22.16+ ESM bundle (`server.mjs`, `client.mjs`, `app.css`, `schema.sql`,
  `migrator.mjs`, `migrate_entry.mjs`, `seed_entry.mjs`, `manifest.json`).
- `noon run FILE [--port N] [--db PATH] [--migrations DIR] [--env dev|prod] [--secure-cookies] [--seed Name]` —
  compile and serve locally (fails closed on pending migrations/drift; prints
  `schema_version <v>, stmt_table_sha256 <h>` first).
- `noon seed FILE <SeedName> --db PATH [--migrations DIR] [--env dev|prod] [--arg JSON] [--json]` —
  execute a compiled seed deterministically against SQLite.
- `noon migrate create|plan|up|status|verify|baseline` — scaffold, inspect,
  apply (with `VACUUM INTO` backups and `--allow-destructive` gating), verify
  ledger/drift, and adopt existing databases.
- `noon drive FILE [SCRIPT | -] [--migrations DIR]` — run deterministic
  multi-client simulation.
