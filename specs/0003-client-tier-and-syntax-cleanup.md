# 0003 — `client` tier, `Stamped<T>`, style naming, and bare zero-arg calls

- **Status:** implemented
- **Depends on:** `0002-syntax-alignment.md`

## Goal

Tighten Noon's `0.2` surface grammar around explicit trust boundaries, exact
style naming, and single-spelling ergonomics so every construct has one
unambiguous form for agents to write and people to review:

1. **Rename the `local` placement tier to `client`:** `client tag`, `client
   resource`, and `client def` replace `local tag`, `local resource`, and
   `local def`, completing the explicit `server` / `synced` / `client` trust
   triad and eliminating collisions with function-local variables and
   "local-first" (`synced`) tables.
2. **Rename `ServerField<T>` to `Stamped<T>` with qualified variants:**
   `stamped` columns surface in views and compute derives as `Stamped<T>` with
   `Stamped::Pending` and `Stamped::Confirmed(value)`. `Pending` and `Confirmed`
   are removed from the global prelude so user declarations may use those names
   and `server` stays reserved for strictly server-only data.
3. **Qualify `Color` sentinels with `::`:** `Color::Transparent` and
   `Color::Inherit` replace `Color.transparent` and `Color.inherit`, matching
   every other built-in style constant (`Font::Inherit`, `FontSize::Inherit`,
   `Weight::Inherit`, `Line::None`). `Color(r, g, b[, a])` and
   `Color.hex("...")` remain unchanged.
4. **Align typography and layout style properties:**
   - Rename `align_text:` to `text_align:` (matching `TextAlign::*` and CSS
     `text-align`).
   - Rename typography `size:` on styles and view elements to `font_size:`,
     introduce the built-in compile-time enum `FontSize` (`FontSize::Inherit`),
     and restrict `Size` strictly to layout sizing (`Size::Fill`, `Size::Hug`)
     on `width:` and `height:`. `page` keeps `size: Paper::Letter | Paper::A4`.
5. **Single-spelling bare zero-argument declarations and calls:** Zero-parameter
   declarations (`def`, `client def`, `predicate`, `derive`, `query`,
   `mutation`, `style`, `view`, `route`, and unit `enum` variants) and
   zero-argument calls, members, and `do`-block methods (`Id.new`,
   `Instant.now`, `OrderKey.first`, `Tag.clear`, `entity.despawn`, `Table.all`,
   `.length`, `.to_f`, `.to_i`, `.to_s`, `.to_ms`, `.floor`, `.ceil`, `.round`,
   `.first`, `.any?`, `xs.each do`, `Routes.Home`, `Spacer`, `Column do`, user
   zero-arg calls) take no parentheses. Empty `()` on any of them is a compile
   error with a pinpoint hint; calls with one or more arguments and
   zero-argument `struct` / `component` / payload `enum` default constructors
   (`Name()`, `Enum::Variant()`) keep their parentheses.

After this spec, the workspace example reads in one consistent style (excerpt):

```ruby
client tag Selected, on: Block

client resource EditorState
  show_outline: Bool = true
end

client def select_only(target: Block)
  Selected.clear
  target.add(Selected)
end

style BlockInput
  font: Font::Inherit
  font_size: FontSize::Inherit
  bg: Color::Transparent
  ink: Color::Inherit
  border: Line::None
end

style ScriptBlock(kind: BlockKind, selected: Bool)
  radius: radius.sm
  bg: selected ? color.bg : Color::Transparent
  case kind
  # ...
  when BlockKind::Transition
    uppercase: true
    text_align: TextAlign::Right
    pad: (top: 12pt, bottom: 12pt)
    keep_with_next: true
  end
end

view ScriptWorkspace(script: Screenplay)
  case script.updated_at
  when Stamped::Pending
    Span("Saving...", style: Badge(BadgeTone::Pending))
  when Stamped::Confirmed(_)
    Span("Saved", style: Badge(BadgeTone::Saved))
  end
  Button(
    "Split",
    on_click: do
      new_id: Id<Block> = Id.new
      key = next_order_key(blocks, block)
      run SplitBlock(block: block, offset: block.text.length, new_id: new_id, new_order_key: key)
    end,
  )
end
```

### How this serves the principles

- **Built in broad daylight.** The three placement tiers (`server`, `synced`,
  `client`) name the exact trust boundary, and `Stamped<T>` stops using the word
  `Server` for a client-visible value. A reviewer auditing a `.12pm` file sees
  server-only vs. synced vs. client-only declarations at a glance.
- **Agents write, people review.** Eliminating `local def` ("file-private?"),
  `Color.inherit` next to `Font::Inherit`, reversed `align_text`, split-brain
  `size`/`Size`, and optional zero-argument `()` gives every construct one
  obvious spelling that agents get right on the first draft.
- **Errors teach.** Every removed `0.2` spelling (`local tag`/`resource`/`def`,
  `ServerField<T>`, bare `Pending`/`Confirmed` in `Stamped<T>` patterns,
  `Color.transparent`/`Color.inherit`, `align_text:`, `size:` on styles/views,
  `Size::Inherit`, and empty `()` on zero-arg declarations and calls) emits a
  targeted one-line diagnostic naming the `0.3` replacement, and empty-paren
  diagnostics are collected across the whole file in a single checker pass
  rather than stopping at the first parse error.
- **Observable and repeatable.** SQLite DDL, `schema_version`, query shredding,
  wire protocol, `@layer` atomic CSS output, and `SimDOM` semantics remain
  unchanged and deterministic.

One principle is worked against, and the design answers it: removing `0.2`
forms and rejecting empty `()` on zero-argument calls breaks pre-`0.3` programs
and rejects C-family habits (`Id.new()`, `reset()`, `def foo()`) that agents
sometimes write. Before `1.0`, eliminating duplicate spellings and trust-tier
ambiguity is worth a breaking minor version (`0.3.0`), and single-pass
pinpoint diagnostics keep recovery to one mechanical step.

## Foundational choices vs. deferrable details

### Foundational (locked in by this spec)

1. The three placement tier modifiers are `server`, `synced`, and `client`
   (contextual keywords at declaration heads; `server` also on table columns).
2. `Stamped<T>` with qualified variants `Stamped::Pending` and
   `Stamped::Confirmed(value)` is the built-in type of `stamped` columns in
   views and compute derives; `Pending` and `Confirmed` are ordinary unreserved
   user `PascalCase` names.
3. Built-in color sentinels are `Color::Transparent` and `Color::Inherit`;
   constructed colors remain `Color(r, g, b[, a])` and `Color.hex("...")`.
4. Typography and layout properties are cleanly separated: `text_align:` takes
   `TextAlign::*`, `font_size:` takes a dimension or `FontSize::Inherit`,
   `width:`/`height:` take a dimension or `Size::Fill | Size::Hug`, and `page`
   keeps `size: Paper::Letter | Paper::A4`.
5. Single-spelling bare zero-argument declarations and calls: zero-parameter
   declarations (including unit `enum` variants) and zero-argument calls,
   members, and `do`-block methods omit `()`; calls with one or more arguments
   and zero-argument `struct` / `component` / payload `enum` value constructors
   (`Name()`, `Enum::Variant()`) keep `()`.

### Deferrable (not locked in by this spec)

- `noon tidy` mechanical auto-fixer for empty-paren and style slips.
- Future `client entity` and `client component` declarations (Stage 3) and
  client-side persistence modifiers.
- Future `server action` declarations and `port` / `webhook` integrations.
- Runtime lowering of `query` declarations (which remain checked under
  `noon check`, as in `0.2`).
- Additional `FontSize` or `Color` enum/constructor forms.

## What this spec must not preclude

1. **`noon tidy` auto-fixing:** Storing exact `empty_parens: Option<Span>` spans
   on AST nodes and reporting them in the checker (rather than failing fast in
   the parser) lets a future `noon tidy` command collect exact byte-span
   deletions in one pass without rewriting the parser or checker architecture.
2. **Stage 3 `client entity` / `client component` and client persistence:**
   `client` names the trust tier (*never leaves the client*), leaving durability
   (in-memory vs. IndexedDB-persisted) orthogonal for Stage 3.
3. **Future `server action` / `server def`:** Having `server`, `synced`, and
   `client` as symmetric contextual prefixes lets `server action` join the
   grammar naturally without introducing new hard keywords.
4. **First-class closures:** Bare zero-argument calls apply to named
   declarations and built-in methods; explicit closure syntax (e.g., `|| ...`,
   `|x| ...`, or `do |x| ... end`) remains unaffected and can wrap a
   zero-parameter `def` whenever a first-class callable value is needed.

---

## Specification

### 1. `client` tier (replaces `local`)

- **Top-level declarations:**
  - `client tag Name, on: Target` — client-only reactive presence marker on a
    `scope` or `synced entity`.
  - `client resource Name ... end` — client-only reactive singleton state with
    typed defaulted fields.
  - `client def name[(params...)] [-> Type] ... end` — client-only helper
    callable from view event handlers and other `client def`s.
- **Contextual keyword status:** `client` is a contextual keyword recognized
  only at top-level declaration position (`starts_top_level` / `parse_item`),
  just like `synced` and `server`. It is not added to the 29 hard keywords.
  - `client` remains valid as a `snake_case` local variable, parameter, struct
    field, table column (`client: String`), or style/theme token name.
  - `Client` remains valid as a `PascalCase` entity, scope, struct, enum,
    component, tag, view, or style name.
  - Writing `client` at top level followed by anything other than `tag`,
    `resource`, or `def` reports
    `expected \`tag\`, \`resource\`, or \`def\` after \`client\``.
- **Semantics:** Identical to `0.2` `local tag`, `local resource`, and `local
  def` (never stored in SQLite, never crosses the wire; `client tag` is absent
  and `client resource` evaluates to its declared defaults during SSR; mutated
  only inside view event handlers and `client def`s; rejected in `policy`,
  `predicate`, `mutation`, and `server` contexts).
- **Migration diagnostics:** At top-level declaration position:
  - `local tag ...` → `` `local tag` is not supported `` (label: `` use `client tag` instead ``)
  - `local resource ...` → `` `local resource` is not supported `` (label: `` use `client resource` instead ``)
  - `local def ...` → `` `local def` is not supported `` (label: `` use `client def` instead ``)
  - `local <other>` → `` unexpected `local` `` (label: `` use `client tag`, `client resource`, or `client def` ``)
- **Diagnostics & docs wording:** Every compiler diagnostic and reference doc
  refers to `client tag`, `client resource`, and `client def` (including
  `` cannot attach synced or client member to `server entity ...` `` in
  `src/check/mod.rs`), reserving "local" strictly for function/block-scoped
  local variables (`x = expr`). `noon drive` syntax is unchanged
  (`tags <name> <ClientTag>`); update the usage error in `runtime/driver.mjs`
  and the command table in `docs/testing.md` from `<LocalTag>` to
  `<ClientTag>`.

### 2. `Stamped<T>` with qualified `Stamped::Pending` and `Stamped::Confirmed`

- **Type name:** `Stamped<T>` replaces `ServerField<T>` as the built-in generic
  type (taking 1 type argument `T`) for reading `stamped` columns in `view`s
  and compute `derive`s.
- **Reserved `PascalCase` names:**
  - `Stamped` is added to `is_reserved_pascal_name`; `ServerField`, `Pending`,
    and `Confirmed` are removed from `is_reserved_pascal_name`.
  - User programs may declare `Pending`, `Confirmed`, or `ServerField` as any
    `PascalCase` declaration (`enum`, `struct`, `synced entity`, `client tag`,
    `style`, `view`, etc.).
  - The bare global prelude contains only `Some`, `None`, `Ok`, and `Err`.
- **Expressions:**
  - `Stamped::Pending` constructs the pending variant (no `()`; writing
    `Stamped::Pending()` is a compile error under §5). Its inner type `T` is
    inferred from the expected `Stamped<T>` type; without one, it reports
    `` cannot infer type of `Stamped::Pending` `` (label:
    `` add a type annotation such as `x: Stamped<Instant> = Stamped::Pending` ``).
  - `Stamped::Confirmed(expr)` constructs the confirmed variant with 1
    positional argument (rejects named arguments and wrong arity with
    `` `Stamped::Confirmed(v)` takes 1 positional argument ``). Writing bare
    `Stamped::Confirmed` without `(expr)` reports
    `` `Stamped::Confirmed` requires a payload argument `` (label:
    `` write `Stamped::Confirmed(value)` ``). If the expected type is
    `Stamped<T>`, `T` propagates as the expected type of `expr`.
  - Any other variant `Stamped::Other` reports
    `` unknown `Stamped` variant `Stamped::Other` `` with label
    `` valid variants are `Stamped::Pending` and `Stamped::Confirmed(value)` ``.
  - Dot access `Stamped.Pending` or `Stamped.Confirmed(...)` reports the
    standard `use \`::\` for enum variant` diagnostic.
- **Patterns (`case` over `Stamped<T>`):**
  - `when Stamped::Pending` matches the pending state (rejects parentheses or
    payload bindings on `Stamped::Pending`).
  - `when Stamped::Confirmed(binding)` matches the confirmed state and binds
    `binding` (`snake_case` name or `_`) to type `T`.
    - Writing `Stamped::Confirmed` without `(binding)` (or empty
      `Stamped::Confirmed()`) reports
      `` `Stamped::Confirmed` requires a payload binding `` with label
      `` write `Stamped::Confirmed(value)` or `Stamped::Confirmed(_)` ``.
    - Writing named-field form `Stamped::Confirmed(value: x)` reports
      `` `Stamped::Confirmed` takes a positional payload binding `` with label
      `` write `Stamped::Confirmed(x)` instead ``.
  - Parser rule for `Enum::Variant(...)` patterns: after `TypeIdent :: Variant (`,
    if the next token is `)`, consume `)` and record
    `empty_parens: Some(lparen.to(rparen))` with empty fields/positional
    binding; else if the lookahead is `Ident :`, parse named fields
    (`field: binding, ...`) as before; otherwise parse a single positional
    `PatternBinding` (`_` or `snake_case`, optional trailing `,`) followed by
    `)`. In the checker (both `check/expr.rs` and `style.rs::check_style_case`):
    - `empty_parens: Some(span)` on unit variants (`Stamped::Pending()`,
      `Role::Owner()`) reports the §5 empty-paren diagnostic on `span`;
    - `empty_parens: Some(span)` on `Stamped::Confirmed()` reports
      `` `Stamped::Confirmed` requires a payload binding `` (label:
      `` write `Stamped::Confirmed(value)` or `Stamped::Confirmed(_)` ``), and
      on user payload variants keeps the missing-fields diagnostic;
    - positional payload bindings are accepted only for
      `Stamped::Confirmed(binding)` and rejected on `Stamped::Pending(x)` and
      user payload enums (with a hint to name each field `field: binding`).
  - Exhaustiveness checking tracks `Stamped::Pending` and `Stamped::Confirmed`
    and names the qualified variant in missing-arm diagnostics.
- **Migration diagnostics:**
  - Type annotation `ServerField<T>` (or bare `ServerField` when the program
    has not declared its own `ServerField` type) →
    `` `ServerField` is not supported `` (label: `` use `Stamped<T>` instead ``).
    When the program declares its own `ServerField` type, bare `ServerField`
    resolves to that user declaration.
  - Bare `Pending` / `Pending(...)` or `Confirmed` / `Confirmed(...)` pattern
    inside a `case` whose subject has type `Stamped<T>` →
    `` bare `Pending` pattern is not supported `` /
    `` bare `Confirmed` pattern is not supported `` (label:
    `` use `Stamped::Pending` instead `` / `` use `Stamped::Confirmed(...)` instead ``).
  - Bare `Pending` or `Confirmed(expr)` in expression position when `Pending`
    (respectively `Confirmed`) is not declared by the program → targeted hint
    pointing to `Stamped::Pending` / `Stamped::Confirmed(...)`. When the
    program declares its own `Pending` (respectively `Confirmed`)
    type/view/derive/etc., the user declaration resolves normally with no
    interference.
- **Runtime representation:** Unchanged (`{ __tag: "Pending" }` and
  `{ __tag: "Confirmed", value: ... }` in JS).

### 3. `Color::Transparent` and `Color::Inherit`

- **Built-in color sentinels:** In `style` color properties (`bg`, `ink`,
  `border`, `border_top`, `border_right`, `border_bottom`, `border_left`,
  `outline`) and view `ink:` props:
  - `Color::Transparent` compiles to CSS `transparent`.
  - `Color::Inherit` compiles to CSS `inherit`.
  - `Color::Transparent` and `Color::Inherit` remain disallowed inside `theme`
    `color` token definitions (unchanged from `0.2`, where `allow_keywords` is
    `false`; report the existing diagnostic naming `Color::Transparent` /
    `Color::Inherit`).
  - `Color::Transparent()` and `Color::Inherit()` are rejected under §5.
  - Unknown variants `Color::Foo` report `` unknown `Color` variant `Color::Foo` ``
    with label `` use `Color::Transparent` or `Color::Inherit` ``.
  - Outside `theme`, `style`, and view color props, `Color::Transparent` /
    `Color::Inherit` report `` `Color` values are only valid in `theme`, `style`, and view color props ``.
- **Constructed colors unchanged:** `Color(r, g, b)`, `Color(r, g, b, a)`, and
  `Color.hex("#...")` keep their exact syntax, validation, and canonical CSS
  output.
- **Migration diagnostics:**
  - `Color.transparent` / `Color.transparent()` and `Color.inherit` /
    `Color.inherit()`:
    - When `allow_keywords` is `true` (`style` and view color props):
      `` `Color.transparent` is not supported `` (label:
      `` use `Color::Transparent` instead ``) and
      `` `Color.inherit` is not supported `` (label:
      `` use `Color::Inherit` instead ``).
    - When `allow_keywords` is `false` (`theme` `color` section):
      `` `Color.transparent` is not supported `` (label:
      `` `Color::Transparent` is not valid in `theme`; use `Color(r, g, b)` or `Color.hex("#rrggbb")` ``),
      and analogously for `Color.inherit`.
  - Bare `transparent` and `inherit` in color properties update their existing
    hint labels to name `Color::Transparent` and `Color::Inherit`.

### 4. `text_align:`, `font_size:`, and `FontSize::Inherit`

- **`text_align:` (replaces `align_text:`):**
  - Valid in `style` bodies and on view elements wherever `align_text:` was
    valid.
  - Values: `TextAlign::Left`, `TextAlign::Center`, `TextAlign::Right`.
  - Emits the exact same CSS `text-align:left|center|right`.
  - Migration diagnostic: `align_text:` in a `style` or view element reports
    `` `align_text` is not supported `` (label: `` use `text_align` instead ``).
- **`font_size:` and `FontSize::Inherit` (replaces `size:` and `Size::Inherit`):**
  - Add `FontSize` to the compile-time-only built-in set (now 16 reserved
    compile-time names: `Color`, `Public`, `Action`, `State`, `Media`, `Nulls`,
    `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`, `Size`, `FontSize`,
    `Line`, `Paper`, `Font`). Using `FontSize` as a runtime type or redeclaring
    it is a compile error.
  - `font_size:` is valid in `style` bodies and on view elements wherever
    typography `size:` was valid.
  - Valid values for `font_size:`: a dimension literal (`12pt`, `14px`, `1rem`,
    etc.) or `FontSize::Inherit`. Emits the exact same CSS `font-size:...`.
  - `Size` contains strictly `Size::Fill` and `Size::Hug`, valid only on
    `width:` and `height:`.
  - `FontSize` contains strictly `FontSize::Inherit`, valid only on
    `font_size:`.
  - `page` keeps `size: Paper::Letter | Paper::A4` unchanged.
  - Keep `"size"` and `"align_text"` routed to `style::validate_prop_value` in
    `src/check/view.rs` so view elements using the removed prop names emit the
    targeted migration diagnostics rather than `"unknown argument"`.
  - Migration diagnostics:
    - `size:` in a `style` or view element → `` `size` is not supported ``
      (label: `` use `font_size` instead ``). When `size:` is paired with
      `Size::Inherit`, emit both the `size` and `Size::Inherit` migration
      diagnostics so the line can be fixed in one step.
    - `Size::Inherit` anywhere in a `style` or view element (checked before
      property-specific validation in `validate_prop_value`) →
      `` `Size::Inherit` is not supported `` (label:
      `` use `FontSize::Inherit` on `font_size:` instead ``).
    - Bare `inherit` on `font_size:` → `` bare `inherit` is not supported ``
      (label: `` use `FontSize::Inherit` instead ``).
    - `Size::Fill` / `Size::Hug` on `font_size:` → `` invalid `font_size` value ``
      (label: `` use a dimension literal such as `14px` or `FontSize::Inherit` ``).
    - `FontSize::Inherit` on `width:` / `height:` → `` invalid `width` value `` /
      `` invalid `height` value `` (label:
      `` use `Size::Fill`, `Size::Hug`, or a dimension literal ``).

### 5. Single-spelling bare zero-argument declarations and calls

Every zero-parameter declaration and every zero-argument call, member, or
`do`-block method has one canonical bare spelling (without `()`).

#### 5.1 Zero-parameter declarations

All ten parameterized declaration kinds omit `()` when they declare zero
parameters:

| Declaration | Valid (bare) | Rejected |
|---|---|---|
| `def` | `def reset [-> Type]` | `def reset()` |
| `client def` | `client def reset [-> Type]` | `client def reset()` |
| `predicate` | `predicate has_users -> Bool` | `predicate has_users() -> Bool` |
| `derive` | `derive AllUsers [-> Type]` | `derive AllUsers()` |
| `query` | `query PublicPosts [-> Type]` | `query PublicPosts()` |
| `mutation` | `mutation ClearDrafts [-> Type]` | `mutation ClearDrafts()` |
| `style` | `style GhostButton` | `style GhostButton()` |
| `view` | `view SiteFooter` | `view SiteFooter()` |
| `route` | `route "/" -> Home` | `route "/" -> Home()` |
| unit `enum` variant | `Owner` | `Owner()` |

- `predicate`, `derive`, `query`, and `mutation` previously required `(...)`
  even when declaring zero parameters; they now omit `()` when zero-parameter
  and keep `(...)` when declaring one or more parameters.
- `style` overlays (`style Name, when: ...`) never declare parameters; empty
  `()` on a `style` overlay (`style GhostButton(), when: State::Hover`) emits
  the empty-paren diagnostic on `()`.
- On `route`, empty `()` emits the empty-paren diagnostic only when the route
  path declares zero `:param` segments; when `:param` segments exist
  (`route "/a/:x" -> Page()`), the existing missing-parameter diagnostic
  applies instead.

#### 5.2 Zero-argument calls, members, and `do`-block methods

Every zero-argument invocation takes no parentheses:

| Category | Valid (bare) | Rejected |
|---|---|---|
| User 0-param `def` / `client def` | `reset`, `is_ready` | `reset()`, `is_ready()` |
| User 0-param `predicate` | `has_users` | `has_users()` |
| User 0-param `derive` | `AllUsers`, `AllUsers.where do \|u\| ... end` | `AllUsers()`, `AllUsers().where ...` |
| User 0-param `query` | `PublicPosts` | `PublicPosts()` |
| User 0-param `mutation` | `run ClearDrafts` | `run ClearDrafts()` |
| User 0-param `style` | `style: GhostButton` | `style: GhostButton()` |
| User 0-param `view` (no `when:`) | `SiteFooter` | `SiteFooter()` |
| Built-in view element (no required props) | `Spacer`, `Column do ... end`, `Article do ... end`, `Input` (inside `Label`) | `Spacer()`, `Column() do ... end`, `Article() do ... end`, `Input()` (inside `Label`) |
| 0-param route builder | `Routes.Home` | `Routes.Home()` |
| Built-in static zero-arg calls | `Id.new`, `Instant.now`, `OrderKey.first`, `Selected.clear`, `Block.all` | `Id.new()`, `Instant.now()`, `OrderKey.first()`, `Selected.clear()`, `Block.all()` |
| Built-in value properties & methods | `s.length`, `xs.length`, `n.to_f`, `f.to_i`, `f.floor`, `f.ceil`, `f.round`, `t.to_ms`, `x.to_s`, `e.despawn`, `q.first`, `q.any?` | `s.length()`, `n.to_f()`, `f.round()`, `x.to_s()`, `e.despawn()`, `q.first()`, `q.any?()` |
| Zero-arg `do`-block methods | `xs.each do \|x\|`, `q.where do \|b\|`, `q.order do \|b\|`, `q.then_order do \|b\|`, `q.select do \|b\|`, `T.any? do \|m\|` | `xs.each() do \|x\|`, `q.where() do \|b\|`, `q.order() do \|b\|`, `q.then_order() do \|b\|`, `q.select() do \|b\|`, `T.any?() do \|m\|` |
| Unit enum variants (user, prelude & built-in) | `Role::Owner`, `None`, `Stamped::Pending`, `Color::Transparent`, `Layout::Column`, `Action::Read`, `State::Hover` | `Role::Owner()`, `None()`, `Stamped::Pending()`, `Color::Transparent()`, `Layout::Column()`, `Action::Read()`, `State::Hover()` |

#### 5.3 What keeps parentheses

- Every declaration with one or more parameters (`def add(a: Int, b: Int)`,
  `view BlockRow(script: Screenplay)`, `route "/scripts/:script" ->
  ScriptWorkspace(script: Screenplay)`).
- Every call, view, element, or `do`-block method passing one or more arguments
  (`OrderKey.after(k)`, `Block.in(script)`, `xs.each(key: |x| x.id) do |x|`,
  `.order(desc: true) do |b|`, `SiteFooter(when: show)`, `run SplitBlock(...)`,
  `Routes.ScriptWorkspace(script)`, `Color(255, 255, 255)`, `Color.hex("#fff")`,
  `Stamped::Confirmed(ts)`, `spawn Block(id: ..., ...)`).
- Every zero-argument **value constructor** (`StructName()`, `ComponentName()`,
  or payload `Enum::Variant()`) whose fields all have defaults (e.g.,
  `Config()`, `entity.add(Flag())`, or `Status::Timeout()`). A bare
  `StructName` or `ComponentName` remains a type reference (valid in type
  annotations, `entity.get(Comp)`, `entity.remove(Comp)`, `every Entity, Comp`,
  `with: Comp`), never a constructed value.

#### 5.4 Arity errors vs. empty-paren errors

- Calling a declaration, built-in method, route builder, or constructor that
  requires one or more arguments with empty `()` (for example `next_block_kind()`,
  `OrderKey.after()`, `Color.hex()`, `Block.in()`, `block.text.slice()`,
  `.join()`, `Routes.ScriptWorkspace()`, `run SplitBlock()`, `OrderedBlocks()`,
  `BlockRow()`, `Some()`, `Ok()`, `Err()`, `Stamped::Confirmed()`) keeps its
  existing arity diagnostic (it is not reported as an empty-paren slip).
- Built-in view elements that require a prop in their current context
  (`Link()` which requires `to:`, and `Input()` / `TextArea()` outside an
  enclosing `Label` which require `label:`) keep their missing-required-prop
  diagnostic rather than reporting an empty-paren slip. Built-in elements with
  no required props in context (`Spacer()`, `Column() do`, `Article()`, and
  `Input()` / `TextArea()` inside a `Label`) emit the §5 empty-paren
  diagnostic.
- Calling an unknown identifier (`missing()`) keeps its existing unknown-name
  diagnostic.

#### 5.5 Local shadowing of zero-parameter functions

- A local variable, parameter, or loop binding may still share a name with a
  top-level `def`, `client def`, or `predicate`.
- Bare `name` resolves locals, parameters, and loop bindings before top-level
  `def` / `client def` / `predicate`.
- While shadowed by a local variable, parameter, or loop binding, a
  zero-parameter top-level function cannot be called until the shadowing
  binding is renamed.
- Writing `name()` when `name` is in scope as a local variable, parameter, or
  loop binding AND also names a zero-parameter top-level `def`, `client def`,
  or `predicate` emits a dedicated shadowing error using the exact binding kind
  (`local variable`, `parameter`, or `loop variable`):
  `` cannot call `name` because <kind> `name` shadows it `` with label
  `` rename the <kind> to call `name` `` (never telling the author to remove
  `()`). Track the binding kind explicitly on `LocalBinding` (`BindingKind`)
  rather than overloading `is_param`.
- Writing `name(...)` when `name` is a local variable, parameter, or loop
  binding that does not shadow a zero-parameter top-level function:
  - if `name` matches a parameterized top-level `def` / `predicate` (with `>= 1`
    parameters), it resolves to that top-level function as before (preserving
    arity errors on `name()`);
  - otherwise it reports `` cannot call <kind> `name` `` (label:
    `` `<name>` is a value, not a function ``).

#### 5.6 Single-pass checker reporting

- The parser accepts empty `()` on declarations (including unit `enum`
  variants), calls, elements, `run`, `Routes.<View>()`, `.each() do`,
  combinator `do` blocks, `Enum::Variant()` expressions and patterns, prelude
  `None()` patterns, and compile-time `EnumVariantRef` positions (`Action::*`,
  `State::*`, `Media::*`, `theme` `Font::*`), recording the exact `()` span as
  `empty_parens: Option<Span>` on each AST node.
- The checker validates and reports every empty-paren error across the entire
  file in one pass alongside type, policy, style, and view errors, with a
  pinpoint span on `()` and a label showing the exact bare spelling (e.g.,
  `` empty `()` is not allowed on zero-argument call `Id.new` `` — label:
  `` write `Id.new` without `()` ``).
- All built-in compile-time enum checks (`Color`, `FontSize`, `Size`, `Weight`,
  `TextAlign`, `Line`, `Paper`, `Font`, `Layout`, `Align`, `Justify`, `Nulls`,
  `Action`, `State`, `Media`) check `empty_parens` when the variant name is
  valid and emit the §5 pinpoint empty-paren diagnostic (while still validating
  the variant for its property so no secondary "invalid value" error cascades);
  non-empty arguments on a unit variant keep an argument-count error.
- Even when an empty-paren error is emitted on a call/declaration, the checker
  still checks the call's return type and downstream statements so secondary
  cascading errors are avoided.

#### 5.7 Bare `TypeRef` resolution, checking, and lowering

- Bare `TypeRef` in expression position resolves:
  - zero-parameter `derive` (`AllUsers`) — enforces the same context and
    zero-N+1 checks as `OrderedBlocks(script)`, records `called_derives` and
    `read_tables`, and works as the root of relational combinator chains
    (`AllUsers.where do |u| ... end`, `AllUsers.first`, `AllUsers.any?`).
    `is_relational_derive_expr`, `looks_like_relational_chain`, and
    `check_relational_chain` must all recognize bare `ExprKind::TypeRef` derive
    roots, and `check_relational_chain` checks `empty_parens` on root
    `Derive()`, `.all()`, `.first()`, `.any?()`, and zero-arg combinator `do`
    blocks (preserving `.join()` arity errors).
  - zero-parameter `query` (`PublicPosts`) — enforces the same context and
    zero-N+1 checks as `QueryName(args...)`, records `called_queries` and
    `read_tables`.
  - bare `mutation` (`ClearDrafts` without `run`) — reports
    `` mutation `ClearDrafts` must be dispatched with `run` `` (label:
    `` write `run ClearDrafts` inside an event handler ``).
- Bare `TypeRef` in statement position inside a `view` resolves:
  - built-in view elements (`Spacer`, or `Column do ... end`).
  - zero-parameter user `view` (`SiteFooter`) — enforces `StaticRouteView` ban
    and records `called_views`.
- `run ClearDrafts` (without `()`) parses as `StmtKind::RunMutation` with empty
  `args` and `empty_parens: None`; `run ClearDrafts()` parses with
  `empty_parens: Some(span)` so the checker reports the empty-paren error on
  zero-param mutations and the arity error on parameterized mutations.
- `Routes.Home` (without `()`) parses as `ExprKind::Field` on `TypeRef("Routes")`
  and resolves to `Ty::RouteTarget` when `Home` is a zero-parameter route (and
  emits a missing-arguments diagnostic when `Home` requires route parameters).
  `Routes.Home()` reports the empty-paren error for zero-param routes and the
  arity error for parameterized routes.
- `Id.new`, `Instant.now`, and `OrderKey.first` resolve via `ExprKind::Field`
  on `TypeRef` (`check_field` and `check_enum_variant` both accept
  `expected: Option<&Ty>` so `Id.new`, `Stamped::Pending`, and
  `Stamped::Confirmed` propagate expected types cleanly), enforcing the exact
  same event-handler context and expected-type checks as before and emitting
  the exact same JS in `emit/js.rs`.
- `tir.rs` records resolved bare zero-arg `derive`, `predicate`, `view`, and
  `Routes.<View>` spans (alongside `zero_arg_def_calls`) so:
  - `rir.rs` (`collect_policy_expr_refs`) resolves bare zero-arg `predicate`
    calls into `hoisted_guards`, `read_revocation_deps`, and
    `write_policy_deps`;
  - `emit/js.rs` (`emit_client_derives` `dep_keys`) always emits dependency key
    `["DepName"].join(":")` for zero-parameter upstream derives regardless of
    the downstream derive's parameter count;
  - `emit/js.rs` (`emit_expr` for `EnumVariant`) emits positional
    `Stamped::Confirmed(v)` as `({ __tag: "Confirmed", value: ... })` rather
    than filtering only named fields;
  - `emit/js.rs` (`infer_expr_ty`) handles bare `TypeRef` (0-param derives),
    `Field` (`OrderKey.first` → `Ty::OrderKey`, `Instant.now` → `Ty::Instant`,
    `Routes.<View>` → `Ty::RouteTarget`), `Var` (0-param predicates →
    `Ty::Bool`), and `EnumVariant` (`Stamped::*`);
  - `emit/view.rs` lowers bare zero-param child `view` calls (`SiteFooter`)
    identically to parameterized child `view` calls.
- Bare zero-arg `query` references are checked and recorded in `called_queries`
  and `read_tables` identically to parameterized `query` calls (runtime
  lowering of `query` remains out of scope for this spec).

---

## Implementation slices

1. **Slice 1 — AST, parser & TIR (`src/ast.rs`, `src/parser.rs`, `src/tir.rs`):**
   - Rename `TagTier::Local` → `TagTier::Client`, `ItemKind::LocalResource` →
     `ItemKind::ClientResource`, `DefDecl.local` → `DefDecl.client`,
     `Visibility::ClientLocal` → `Visibility::ClientOnly`, `Ty::ServerField` →
     `Ty::Stamped`.
   - Parse `client tag`, `client resource`, `client def`, and `0.2` migration
     hints for `local tag` / `local resource` / `local def` / `local <other>`.
   - Update `parse_pattern` to record `empty_parens: Option<Span>` on
     `Enum::Variant()` and prelude `None()`, and to support single positional
     payload binding on qualified enum patterns (`Stamped::Confirmed(x)` /
     `Stamped::Confirmed(_)`).
   - Allow omitting `()` on `predicate`, `derive`, `query`, `mutation`, and
     `run Name`; record exact `empty_parens: Option<Span>` on declaration
     headers (`DefDecl`, `PredicateDecl`, `DeriveDecl`, `QueryDecl`,
     `MutationDecl`, `StyleDecl`, `ViewDecl`, `RouteDecl`, `EnumVariant`),
     `Call`, `MethodCall`, `MethodBlock`, `StmtKind::Each` / `ExprKind::Each`,
     `Element`, `EnumVariant` (expr), `PatternKind::EnumVariant`,
     `PatternKind::PreludeUnit`, `EnumVariantRef`, and `RunMutation`.
   - Update `is_compile_time_builtin` (add `FontSize`) and
     `is_reserved_pascal_name` (replace `ServerField` with `Stamped`; remove
     `Pending` and `Confirmed`), and add `tir.rs` span maps for resolved bare
     zero-arg `derive`, `predicate`, `view`, and `Routes.<View>` references.
   - Update parser unit tests.

2. **Slice 2 — Type, style, query & view checker (`src/style.rs`, `src/check/`):**
   - Update all `local` diagnostics/references to `client` (including
     `src/check/mod.rs` `"synced or client"`).
   - Implement `Stamped<T>`, `Stamped::Pending`, `Stamped::Confirmed(v)` in
     types, expressions, `case` patterns, and exhaustiveness (plumbing
     `expected: Option<&Ty>` into `check_enum_variant` and `check_field`), with
     migration hints for undeclared `ServerField` / `Pending` / `Confirmed` and
     bare `Pending` / `Confirmed` patterns on `Stamped<T>`, while allowing
     user-declared `Pending`, `Confirmed`, and `ServerField`.
   - Implement `Color::Transparent` / `Color::Inherit` (with `Color.transparent`
     / `Color.inherit` hints in both `style`/view and `theme` contexts, plus
     updated bare `transparent`/`inherit` hints), `text_align:` (with
     `align_text:` hint), and `font_size:` + `FontSize::Inherit` (with `size:`
     and `Size::Inherit` hints, emitting both on `size: Size::Inherit`, and
     keeping `"size"` / `"align_text"` routed in `src/check/view.rs`).
   - Implement full single-spelling bare zero-arg checking across all 10
     declaration kinds (plus `style` overlays and parameterized `route`s) and
     all call/member/element/route/`do`-block/enum-variant categories,
     preserving arity and missing-required-prop errors, zero-arg
     `struct`/`component`/payload-`enum` value constructors, bare `TypeRef`
     relational derive roots, bare mutation-without-`run` hints, and explicit
     `BindingKind`-based shadowing and non-callable diagnostics in one checker
     pass.
   - Migrate existing `tests/fail/` goldens and add targeted `tests/fail/`
     fixtures for every new rule and `0.2` migration hint.

3. **Slice 3 — `rir.rs`, `vir.rs`, `emit/`, `runtime/`, examples, tests & docs:**
   - Update `vir.rs` and `emit/view.rs` for `text_align`, `font_size`,
     `FontSize::Inherit`, `Color::Transparent` / `Color::Inherit`, and bare
     zero-param child `view` calls (`SiteFooter`).
   - Update `rir.rs` (`collect_policy_expr_refs` for bare zero-arg predicates)
     and `emit/js.rs` for positional `Stamped::Confirmed(v)`, `Stamped::Pending`,
     `Id.new` / `Instant.now` / `OrderKey.first`, bare zero-arg `derive` (with
     0-param `dep_keys` in `emit_client_derives`) / `predicate` / `mutation`
     (`run Name`) / `Routes.Home`, `infer_expr_ty` updates, and `client`
     resource/tag naming.
   - Update `emit_call` (and `emit_expr` for payload `EnumVariant`) in
     `src/emit/js.rs` to materialize declared field default expressions for
     omitted `struct` (and payload `enum`) fields so zero-argument default
     constructors like `Config()` execute with their declared defaults.
   - Update `runtime/driver.mjs` usage error from `<LocalTag>` to `<ClientTag>`.
   - Migrate `examples/screenplay.12pm`, `tests/plan/`, `tests/drive/`,
     `tests/suite.rs` (including `0.3.0` version assertion and new tests for
     bare zero-arg `derive`/`predicate`/`mutation`/`view`/`route`, `Stamped<T>`
     construction/matching, user-declared `Pending`/`Confirmed`/`ServerField`,
     zero-arg `struct` default constructors, and single-pass multi-error
     empty-paren reporting).
   - Update `Cargo.toml` (`0.3.0`), `README.md`, `docs/language.md` (`0.3`,
     including all 16 compile-time built-ins with `Public` and `FontSize`),
     `docs/testing.md` (`<ClientTag>`), and `tests/COVERAGE.md` (including
     aligning any stale test filenames), and verify full `cargo test` +
     `nix flake check -L`.

---

## Acceptance criteria

1. **`client` tier:** `client tag`, `client resource`, and `client def` compile
   and run with identical client-only SSR/reactive semantics; `client` remains
   valid as a local variable, parameter, and column name, and `Client` remains
   valid as a `PascalCase` entity/struct name; `local tag`, `local resource`,
   `local def`, `local entity`, and `client entity` fail in `tests/fail/` with
   one-line hints naming `client`.
2. **`Stamped<T>` & freed prelude names:** Reading a `stamped` column in a view
   or compute derive yields `Stamped<T>`; `Stamped::Pending` and
   `Stamped::Confirmed(v)` work in both expressions and exhaustive `case`
   patterns (including `Stamped::Confirmed(_)` and named bindings); programs
   declaring their own `enum Pending`, `client tag Confirmed`, or `struct
   ServerField` compile and run cleanly; `ServerField<T>`, undeclared bare
   `ServerField`, bare `Pending` / `Pending(x)` / `Confirmed` / `Confirmed(x)`
   in `case` over `Stamped<T>`, `Stamped.Pending` / `Stamped.Confirmed(v)`,
   `Stamped::Other`, `Stamped::Pending` without an expected type,
   `Stamped::Pending()` in expression and pattern position, `Stamped::Confirmed`
   / `Stamped::Confirmed()` missing payload arg or binding, and
   `Stamped::Confirmed(value: x)` fail in `tests/fail/` with teaching hints.
3. **`Color::*`, `text_align:`, `font_size:`, and `FontSize::Inherit`:**
   `Color::Transparent`, `Color::Inherit`, `text_align: TextAlign::*`,
   `font_size: 12pt`, `font_size: FontSize::Inherit`, `width: Size::Fill`,
   `height: Size::Hug`, and `page` `size: Paper::Letter` compile and emit
   identical canonical `@layer` atomic CSS; `Color.transparent`, `Color.inherit`,
   `Color::Transparent` / `Color::Inherit` inside `theme` `color`, `Color::Foo`,
   `Color::Transparent` outside style/view, `Color::Transparent()`,
   `align_text:`, `size:` on styles/views, `size: Size::Inherit` (emitting both
   hints), `Size::Inherit`, bare `inherit` on `font_size:`, `Size::Fill` on
   `font_size:`, `FontSize::Inherit` on `width:`, and redeclaring `FontSize`
   fail in `tests/fail/` with teaching hints.
4. **Single-spelling bare zero-argument declarations and calls:**
   - Zero-parameter `def`, `client def`, `predicate`, `derive`, `mutation`,
     `style`, `view`, and `route` compile and execute without `()` at both
     declaration and call sites (`AllUsers`, `AllUsers.where do ...`,
     `run ClearDrafts`, `style: GhostButton`, `SiteFooter`, `Routes.Home`,
     `Id.new`, `Instant.now`, `OrderKey.first`, `Selected.clear`,
     `block.despawn`, `Block.all`, `.length`, `.to_f`, `.to_i`, `.to_s`,
     `.to_ms`, `.floor`, `.ceil`, `.round`, `.first`, `.any?`, `xs.each do`,
     `Spacer`, `Column do`); zero-parameter `query` (`query PublicPosts` and
     bare `PublicPosts`) checks cleanly under `noon check`.
   - Zero-argument `struct`, `component`, and payload `enum` default
     constructors (`Config()`, `entity.add(Flag())`, `Status::Timeout()`)
     compile and execute with their declared defaults using `()`.
   - Empty `()` on every zero-parameter declaration (including unit `enum`
     variant `Owner()` and `style S(), when: State::Hover`) and zero-argument
     call/pattern/variant category (including `Role::Owner()`, `None()`,
     `Layout::Column()`, `Action::Read()`, `State::Hover()`) fails with a
     pinpoint span on `()` and a hint showing the bare form, and a multi-slip
     file reports all empty-paren errors together in a single `noon check` run.
   - Calling a parameterized function/method/derive/query/mutation/view/route
     or a required-prop element (`Link()`, unlabelled `Input()`, `route "/a/:x"
     -> Page()`) with `()` keeps its arity or missing-prop error (not an
     empty-paren hint).
   - Calling `name()` when a local variable, parameter, or loop variable
     shadows a zero-parameter `def`/`client def`/`predicate` emits the
     dedicated shadowing diagnostic with the exact binding kind (not an
     empty-paren hint); calling a non-shadowing local variable reports a
     non-callable error.
5. **Full verification:** All unit tests, `tests/fail/`, `tests/plan/`,
   `tests/drive/`, `examples/screenplay.12pm` (`noon check`, `noon plan`,
   `noon drive`, `live_http_server_smoke`, `build_determinism`,
   `primitive_exactness`, `v02_color_and_overlay_determinism`), `Cargo.toml`
   (`0.3.0`), `README.md`, `docs/language.md` (`0.3`), `docs/testing.md`,
   `tests/COVERAGE.md`, and all `nix flake check -L` checks pass with zero
   warnings.

## Outcome

Implemented in `0.3.0`.

- Replaced the `local` tier keyword with contextual `client` (`client tag`,
  `client resource`, `client def`) across the parser, AST, TIR, checker,
  lowering, runtime driver, examples, tests, and docs, with migration hints for
  `0.2`'s `local` forms.
- Replaced `ServerField<T>` with `Stamped<T>` (`Stamped::Pending` and
  `Stamped::Confirmed(v)`), removed `ServerField`, `Pending`, and `Confirmed`
  from reserved `PascalCase` names, and added migration hints for undeclared
  `ServerField`/`Pending`/`Confirmed` forms.
- Replaced `Color.transparent`/`Color.inherit` with
  `Color::Transparent`/`Color::Inherit`, `align_text:` with `text_align:`, and
  `size:`/`Size::Inherit` with `font_size:`/`FontSize::Inherit` (`FontSize`
  added as the 16th reserved compile-time built-in; `Size` restricted to
  `Size::Fill` and `Size::Hug`).
- Enforced single-spelling bare zero-argument declarations and calls across all
  10 declaration kinds and all call/member/element/route/`do`-block/unit-variant
  categories in a single checker pass using recorded `empty_parens` spans,
  preserving arity/missing-prop errors, zero-argument `struct`/`component`/payload
  `enum` default constructors (`Name()`, `Enum::Variant()`), and
  `BindingKind`-based shadowing diagnostics.
- Fixed JS function name mangling in `src/emit/js.rs` for `?`-suffixed `def`
  and `predicate` names, and materialized declared field default expressions
  for omitted `struct` and payload `enum` fields during JS codegen.
- Verified with 16 unit tests, 37 `tests/fail/` diagnostics, 3 `tests/plan/`
  goldens, 6 `tests/drive/` deterministic simulations (including `v03_cleanup`
  and `examples/screenplay.12pm`), `v02_color_and_overlay_determinism`,
  `v03_query_and_css_checks`, `build_determinism`, `primitive_exactness`,
  `live_http_server_smoke`, and `nix flake check -L` (`package`, `clippy`,
  `rustfmt`, `nixfmt`, `sim`) with zero warnings.
