# 0002 — Syntax alignment & unified query/overlay grammar

- **Status:** implemented
- **Depends on:** `0001-core-language.md`

## Goal

Unify Noon's surface grammar around one consistent set of idioms — `#` comments,
`"#{expr}"` interpolation, `::` enum variants, typed `Color` constructors,
built-in compile-time enums for every closed layout/style/page/font option (zero
magic lowercase barewords), `PascalCase` view elements and architectural
declarations (`mutation`, `query` alongside `derive`, `view`), comma-labeled
declaration clauses (`, in:`, `, on:`, `, when:`, `, for:`), flat top-level
`policy Target`, `style Name, when:`, and `theme Name, when:` declarations,
Noon-native relational combinators (`Entity.any?`, `Entity.in`, `Entity.get`,
`.where`, `.order`, `.select`), receiver entity mutation methods (`entity.add`,
`entity.remove`, `entity.update`, `entity.despawn`, `Tag.clear`), `.each` for
ordered collection iteration, `every` for direct ECS entity-and-component
queries, `cond ? a : b`, single-line `when ... then`, and postfix `if`/`unless`.

After this spec, a `.12pm` workspace program reads cleanly in one unified style:

```noon
# Multi-tenant screenplay workspace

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

local tag Selected, on: Block

predicate can_edit(user: Viewer, script: Screenplay) -> Bool
  Membership.any? do |m|
    m.screenplay == script && m.user == user.id &&
      (m.role == Role::Owner || m.role == Role::Writer)
  end
end

derive OrderedBlocks(script: Screenplay)
  Block.in(script).order do |b| b.order_key end
end

derive Scenes(script: Screenplay)
  OrderedBlocks(script).where do |b| b.kind == BlockKind::SceneHeading end
end

def next_order_key(blocks: [Block], current: Block) -> OrderKey
  found = false
  blocks.each do |b|
    return OrderKey.between(current.order_key, b.order_key) if found
    found = true if b == current
  end
  OrderKey.after(current.order_key)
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

local def select_only(target: Block)
  Selected.clear
  target.add(Selected)
end

theme Paper
  color
    bg: Color.hex("#f6f4ef")
    surface: Color(255, 255, 255)
    ink: Color.hex("#1c1917")
    muted: Color.hex("#6b6560")
    border: Color.hex("#e2ddd5")
  end
  space
    xs: 4px
    sm: 8px
    md: 16px
    lg: 24px
  end
  radius
    sm: 4px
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
    muted: Color.hex("#a39e96")
    border: Color.hex("#33302c")
  end
end

page ScriptPrint
  size: Paper::Letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
end

style OutlineItem(selected: Bool)
  size: 13px
  radius: radius.sm
  pad: (y: space.xs, x: space.sm)
  bg: selected ? color.border : Color.transparent
  ink: selected ? color.ink : color.muted
end

style OutlineItem, when: State::Hover
  bg: color.border
  ink: color.ink
end

style GhostButton
  bg: Color.transparent
  ink: color.muted
  size: 12px
  radius: radius.sm
  pad: (y: space.xs, x: space.sm)
end

style GhostButton, when: State::Hover
  bg: color.border
  ink: color.ink
end

style GhostButton, when: State::Disabled
  opacity: 0.4
end

style GhostButton, when: Media::Print
  hide: true
end

view SceneOutline(script: Screenplay)
  Aside(Layout::Column, width: 240px, gap: space.xs, pad: space.md, style: Sidebar) do
    H2("SCENES", size: 12px, weight: Weight::Semibold, ink: color.muted)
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
end

view AnnotatedList(script: Screenplay)
  Section(Layout::Column, gap: space.sm) do
    every Block, BeatNote, in: script, order: |b| b.order_key do |block, note|
      Article do
        P(block.text)
        Span(note.summary, ink: color.muted)
      end
    end
  end
end
```

### How this serves the principles

- **Agents write, people review.** One block-binding form (`do |x| ... end`),
  one modifier position (prefix), one header/overlay clause pattern (`, key:
  Value`), one enum syntax (`Type::Variant`), zero magic lowercase barewords,
  and one architectural casing law (`PascalCase` for types, schemas, queries,
  derives, mutations, styles, themes, pages, views, and UI elements;
  `snake_case` for helpers, predicates, locals, fields, props, and methods)
  shrink the grammar and eliminate special cases.
- **The domain is in the language.** Built-in `Color`, `Action`, `State`,
  `Media`, `Nulls`, `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`,
  `Size`, `Line`, `Paper`, `Font`, relational combinators (`Table.in`,
  `Table.all`, `Table.get`, `.where`, `.any?`, `.order`, `.select`), receiver
  entity methods (`entity.add`, `entity.remove`, `entity.update`,
  `entity.despawn`), and ECS `every` queries express web data, authorization,
  styling, and views without bolting raw SQL, CSS, or English-prose
  mini-grammars onto the surface syntax.
- **Built in broad daylight.** Top-level `policy Target`, `every Entity,
  Component`, and relational combinators remain 100% statically checked and
  shredded into flat parameterized SQL slices by `rir.rs` with zero N+1 queries
  and full `noon plan` visibility.
- **Errors teach.** Every removed `0.1` form (`//` comments, bare `#hex` colors
  after `:`, `Enum.Variant`, `|>`, `from ... as`, `exists(...)`, lowercase view
  elements, lowercase layout/style barewords, nested `hover`/`print`/`dark` and
  nested `policy` blocks, `for user when ...` policy clauses, prose mutation
  verbs `add ... to`/`remove ... from`/`set ... on`/`update`/`despawn`/`clear`,
  `get(T, id)`, `continue`, `.len`, `.to_int()`, trailing `unique`, trailing
  `in` on `spawn`, bare `in`/`on` declaration headers) produces a targeted
  one-line diagnostic stating the `0.2` replacement.

## Foundational choices vs. deferrable details

### Foundational (user-facing forms locked in here)
1. `#` line comments, `"#{expr}"` string interpolation, and `::` for all enum
   variants (`Enum::Variant`).
2. Typed `Color(r, g, b[, a])`, `Color.hex("...")`, `Color.transparent`, and
   `Color.inherit` (no bare `#hex` token).
3. Built-in compile-time enums for every closed policy, layout, style, page,
   font, overlay, and sort option (`Action`, `State`, `Media`, `Nulls`,
   `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`, `Size`, `Line`,
   `Paper`, `Font`) plus `submit: true` on `Button` — zero magic lowercase
   barewords.
4. `PascalCase` built-in view elements (`Main`, `Header`, `Nav`, `Section`,
   `Article`, `Aside`, `Footer`, `Form`, `Label`, `Button`, `Link`, `Column`,
   `Row`, `Wrap`, `Grid`, `Box`, `H1`..`H6`, `P`, `Span`, `Input`, `TextArea`,
   `Spacer`) and `PascalCase` `mutation` and `query` declarations.
5. Comma-labeled declaration headers (`synced entity Block, in: Screenplay`,
   `synced component BeatNote, on: Block`, `synced tag Archived, on:
   Screenplay`), prefix `unique index name(...)`, named `scope:` on `spawn
   Entity(...)`, and flat top-level `policy Target ... end` with explicit
   `for: Viewer | Public` and `do |...| ... end`.
6. Flat top-level `style Name, when: State::* | Media::*` and `theme Name,
   when: Media::Dark` overlays cascading via `@layer reset, base, state, media,
   print;`.
7. Noon-native relational combinators (`Table.in(...)`, `Table.all`,
   `Table.get(id)`, `Table.get!(id)`, `.where do |x| ... end`, `.any? do |x|
   ... end`, `.join(...)`, `.order do |x| ... end`, `.then_order`, `.limit(n)`,
   `.select do |x| ... end`, `.first`) and receiver entity methods
   (`entity.update(...)`, `entity.add(...)`, `entity.remove(...)`,
   `entity.despawn`, `Tag.clear`).
8. Strict separation of `collection.each[(key: |x| ...)] do |x| ... end`
   (ordered list/derive iteration) and `every Entity[, Comp...][, in: ...][,
   with: ...][, without: ...][, order: |x| ...] do |e, comp...| ... end` (ECS
   entity-and-component matching).
9. Core vocabulary & expression polish: `next`, `.length`, `.to_i` / `.to_f` /
   `.to_s`, optional `()` on zero-argument methods/functions, `cond ? a : b`,
   single-line `case` arms (`when Pat then expr`), and postfix `if`/`unless`.

### Deferrable (not locked in by this spec)
- Additional `Color` constructors (`Color.oklch`, `Color.hsl`), responsive
  `Media` breakpoints (`Media::Compact`, `Media::ReducedMotion`), and
  multi-theme runtime switching.
- Arbitrary runtime closures (block parameters `do |x| ... end` remain
  compile-time-only on built-in iteration, query, policy, and event-handler
  forms).
- Live WebSocket subscriptions (Stage 2), offline IndexedDB rebase (Stage 3),
  and server actions/ports.

## What this spec must not preclude

1. **Future `Media`, `State`, and style enum variants:** Adding
   `Media::ReducedMotion`, `Media::Compact`, or `State::Checked` must only add
   variants to the built-in enums without changing the `style Name, when: ...`
   or `theme Name, when: ...` grammar.
2. **Stage 2/3 sync & `rir.rs` query shredding:** Every relational combinator
   chain, top-level `policy Target`, and `every Entity, Comp...` loop in a
   `view` must lower into the exact same static `rir.rs`
   table/column/slice/dependency representation so Stage 2 live subscriptions
   and `move-out` revocation work without syntax changes.
3. **PostgreSQL & alternate server backends:** `.order` (`desc: true`,
   `nulls: Nulls::First | Nulls::Last`), `.where`, `.any?`, and `every` remain
   within the strict SQLite ∩ PostgreSQL subset (`COLLATE BINARY`, explicit
   `NULLS FIRST` / `NULLS LAST`, `id` tie-breaker).
4. **Multi-file modules:** Top-level `policy Target`, `style Name, when: ...`,
   and `theme Name, when: ...` resolve against their target / base declaration
   anywhere in the compilation unit regardless of declaration order.

---

## Specification

### 1. Lexical changes

- **Comments:** `#` starts a line comment to end of line. `//` and `/*` are
  lexical errors with one-line hints to use `#`.
- **String interpolation:** Double-quoted strings support `\n`, `\t`, `\r`,
  `\\`, `\"`, `\#` (literal `#`, used to write `\#{...}` without
  interpolating), and `"#{expr}"` interpolation (balanced braces including
  nested string literals). Bare `#` not followed by `{` (e.g., `"#f6f4ef"`)
  and literal `{` and `}` need no escaping.
- **No bare `#hex` color token:** Removed from the lexer; `#` always starts
  a line comment outside string literals. When a color value is missing
  after `:` in a `theme` `color` section or a `style`/view color property
  (e.g., `bg: #f6f4ef`, where `#f6f4ef` is consumed as a comment), the parser
  emits a one-line teaching hint reminding the author that `#` starts a
  comment and to write `Color.hex("#rrggbb")` or `Color(r, g, b)`. (Inside
  parenthesized view props where newlines are suppressed, missing color
  detection checks for `)`, `,`, or an immediately following `prop:` key.)
- **New tokens `::` and `?`:**
  - `::` (`ColonColon`) is the enum variant separator (`Enum::Variant`).
  - Standalone `?` (`Question`) is the ternary conditional operator (`cond ?
    a : b`). A `?` directly attached to the end of a `snake_case` identifier
    (e.g., `has?`, `any?`) remains part of that identifier; write spaces around
    ternary `?` (`ok ? 1 : 2`).
- **No `|>` token:** Removed from the lexer (`|>` is a lexical error with a
  hint to use method chaining such as `.where do |x| ... end`).
- **Hard reserved keywords (29):**
  `auth`, `break`, `case`, `def`, `derive`, `do`, `else`, `elsif`, `end`,
  `enum`, `every`, `false`, `if`, `mutation`, `next`, `policy`, `predicate`,
  `return`, `route`, `scope`, `struct`, `style`, `then`, `theme`, `true`,
  `unless`, `view`, `when`, `while`.
  - Removed from hard keywords: `continue` (replaced by `next`), `each` (now a
    method `.each`), `in` (now normal identifier in `.in` and `in:` labels).
  - Added to hard keywords: `every`, `next`, `policy`.
- **Built-in heading element tokens (`H1`..`H6`):** Although `H1` through `H6`
  contain no lowercase letters, the lexer classifies them as built-in
  `TypeIdent` tokens rather than `UPPER_CASE` constants (and top-level
  `parse_item` recognizes `H1`..`H6` followed by `=` or `:` to reject
  `H1 = 1` as redeclaring a built-in name, while other two-character
  `UPPER_CASE` constants such as `V2` remain valid `ConstIdent`s).
- **Hard keywords permitted in member/label positions:**
  - After `.`: `.scope` (scoped entity parent reference) and `.get!`
    (`Table.get!(id)`).
  - As named keys followed by `:`: `scope:` (in `spawn`), `when:` (in
    `style`/`theme` headers and view elements/child views), and `style:` (in
    view elements).
  - Note: `end` is no longer permitted as a bare alignment value (replaced by
    `Align::End` / `Justify::End`), `in` / `for` / `on` are ordinary
    identifiers, and bare `scope` is no longer parsed as an expression variable
    (removing `0.1`'s implicit `scope` binding in `policy`).
- **Contextual keywords removed:** `as`, `asc`, `by`, `desc` (as bare `order
  by` modifier; remains named arg `desc:` on `.order`/`.then_order`),
  `exists`, `first` (as bare `nulls first` modifier; remains `.first` and
  `Nulls::First`), `from`, `to`, `dark`, `hover`, `focus`, `active`, `disabled`
  (as style sub-block; remains an element prop), `print`, `nulls` (as bare
  `order by` modifier; remains named arg `nulls:` on `.order`/`.then_order`),
  `last`, `set`, `add`, `remove`, `update`, `despawn`, `clear` (as statement
  keywords; replaced by receiver methods and `Tag.clear`).
- **Newline statement termination:** Delimiter stack tracks `(`, `[`, and
  block openers (`do`, `case`, `while`, and prefix `if`/`unless`). `if` and
  `unless` push a block frame only in prefix position — immediately at start
  of input or immediately after a raw `Newline` (tracked separately from the
  previous non-newline token), `(`, `[`, `,`, `:`, `?`, `|`, `=`, compound
  assignment, `->`, binary/unary operators, `do`, `then`, `else`, `elsif`,
  `when`, `if`, `unless`, `case`, or `while`. In all other positions
  (including after `return`, `break`, `next`, identifiers, literals, `)`, `]`,
  and `end`), `if`/`unless` is a postfix statement modifier and does not push
  a block frame. Newline continues after binary operators, `?`, `,`, `=`,
  compound assignment, and `->`, and before `.`, `?`, and `:` (in addition,
  the ternary parser skips newlines immediately after `:`, keeping `:` out of
  global `continues_after` so missing values like `bg: #f6f4ef` retain their
  trailing newline for diagnostics).
- **`.gitattributes`:** Add `*.12pm linguist-language=Ruby` and
  `*.12pm linguist-detectable=false`.

### 2. Enum separator (`::`), typed `Color`, and built-in compile-time enums

#### Enum separator `::`
- All user enum variants and payload constructors use `::`: `Role::Owner`,
  `BlockKind::SceneHeading`, `DeliveryError::Failed(code: 500)`, and in `case`
  patterns (`when BlockKind::SceneHeading`).
- All built-in compile-time enums use `::` (`State::Hover`, `Media::Dark`,
  `Nulls::First`, `Layout::Row`, `Align::End`, etc.).
- Prelude sum-type constructors (`Some`, `None`, `Ok`, `Err`, `Pending`,
  `Confirmed`) remain unqualified.
- Writing `EnumName.Variant` on an enum type produces a one-line teaching hint
  to write `EnumName::Variant`.

#### Typed `Color` constructors
Colors in `theme` (`color` section), `style` (`bg`, `ink`, `border*`,
`outline`), and `view` inline `ink:` props are constructed via the built-in
`Color` namespace (validated at compile time; never arbitrary strings):

- `Color(r, g, b)` — three positional integer literals in `0..=255`; emits
  lowercase `#rrggbb`.
- `Color(r, g, b, a)` — four positional integer literals in `0..=255`; emits
  lowercase `#rrggbb` when `a == 255`, and `rgb(r g b / <alpha>)` when
  `a < 255`, where `<alpha>` is `(a as f64 / 255.0)` formatted to 4 decimal
  places with trailing fractional zeros and any trailing decimal point
  stripped (e.g., `a = 0` -> `0`, `a = 51` -> `0.2`, `a = 128` -> `0.502`).
- `Color.hex("...")` — one positional static string literal (no interpolation)
  of 3, 6, or 8 hex digits with an optional leading `#` (`"#f6f4ef"`,
  `"f6f4ef"`, `"#fff"`, `"#1c191780"`):
  - 3 hex digits expand to 6 lowercase hex (`#rrggbb`).
  - 6 hex digits normalize to lowercase `#rrggbb`.
  - 8 hex digits (`#rrggbbaa`) decode to `(r, g, b, a)` and emit the exact
    same canonical CSS as `Color(r, g, b, a)` (`#rrggbb` when `a == 255`,
    otherwise `rgb(r g b / <alpha>)`), guaranteeing identical atomic CSS
    deduplication across both constructors.
  - Invalid hex lengths, non-hex characters, or out-of-range `0..=255` channel
    values are compile errors with one-line hints.
- `Color.transparent` and `Color.inherit` (alongside `color.<token>`) are valid
  in `style` color properties (`bg`, `ink`, `border*`, `outline`) and `view`
  inline `ink:` props, and are rejected inside `theme` `color` sections (which
  require `Color(...)` or `Color.hex(...)`). Bare `transparent` or `inherit`
  produces a one-line teaching hint to write `Color.transparent` /
  `Color.inherit`.

#### Built-in compile-time enums (zero magic lowercase barewords)

Every closed layout, style, page, font, overlay, and sort option is a built-in
compile-time enum using `::`:

| Built-in enum | Variants | Valid context |
|---|---|---|
| `Action` | `Read`, `Insert`, `Update`, `Delete` | `allow` / `forbid` rules inside `policy` |
| `State` | `Hover`, `Focus` (`:focus-visible`), `Active`, `Disabled` | `style Name, when:` |
| `Media` | `Print`, `Dark` | `style Name, when: Media::Print`; `theme Name, when: Media::Dark` |
| `Nulls` | `First`, `Last` | `.order(nulls:)` / `.then_order(nulls:)` |
| `Layout` | `Row`, `Column`, `Wrap`, `Grid` | Positional layout mode on container view elements |
| `Align` | `Start`, `Center`, `End`, `Stretch` | `align:` (containers) and `align_self:` (any element) |
| `Justify` | `Start`, `Center`, `End`, `Between` | `justify:` (containers) |
| `TextAlign` | `Left`, `Center`, `Right` | `align_text:` (`style` and view props) |
| `Weight` | `Normal`, `Medium`, `Semibold`, `Bold`, `Inherit` | `weight:` (`style` and view props) |
| `Size` | `Fill`, `Hug`, `Inherit` | `Size::Fill` / `Size::Hug` on `width:` / `height:`; `Size::Inherit` on `size:` |
| `Line` | `Solid`, `Dashed`, `Dotted`, `None` | Tuple `(<dim>, Line::Solid\|Dashed\|Dotted, <color>)` or standalone `Line::None` on `border`/`border_*`/`outline` |
| `Paper` | `Letter`, `A4` | `page` `size:` |
| `Font` | `SystemSans`, `SansSerif`, `Serif`, `Monospace`, `Inherit` | First 4 in `theme` `font` stacks; `Font::Inherit` on `style` `font:` |

- `Button` submit mode uses the named static `Bool` literal prop `submit:
  true` or `submit: false` (replacing bare positional `submit`). Non-literal
  `Bool` expressions and `submit:` on non-`Button` elements are compile
  errors; `submit: true` is valid only inside a `Form` (`submit: false` emits
  `type="button"`).
- Writing any removed `0.1` lowercase bareword (`read`, `insert`, `update`,
  `delete` in `policy`; `row`, `column`, `wrap`, `grid`, `submit`, `start`,
  `center`, `end`, `stretch`, `between`, `left`, `right`, `normal`, `medium`,
  `semibold`, `bold`, `fill`, `hug`, `solid`, `dashed`, `dotted`, `none`,
  `letter`, `a4`, `system_sans`, `sans_serif`, `serif`, `monospace`,
  `transparent`, `inherit`) in a policy/layout/style/page/font position
  produces a one-line teaching hint naming the `0.2` enum variant or `Color.*`
  member.
- `Color`, `Public`, and all 13 built-in enums (`Action`, `State`, `Media`,
  `Nulls`, `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`, `Size`, `Line`,
  `Paper`, `Font`) are compile-time-only built-in names: they cannot be
  redeclared and cannot be used as runtime value, parameter, variable, or table
  column types.

### 3. `PascalCase` view elements and architectural declarations

#### View elements
Every built-in HTML5 and layout element uses `PascalCase` (matching `view`
declarations):

- **Containers (16):** `Main`, `Header`, `Nav`, `Section`, `Article`, `Aside`,
  `Footer`, `Form`, `Label`, `Button`, `Link`, `Column`, `Row`, `Wrap`, `Grid`,
  `Box`.
- **Text (8):** `H1`, `H2`, `H3`, `H4`, `H5`, `H6`, `P`, `Span`.
- **Void (3):** `Input`, `TextArea`, `Spacer`.

Rules:
- All 27 built-in element names (including `H1`..`H6`), all existing built-in
  type/prelude names (`Int`, `Float`, `Bool`, `String`, `Instant`, `OrderKey`,
  `Unit`, `Viewer`, `Id`, `Option`, `Result`, `ServerField`, `Routes`, `Some`,
  `None`, `Ok`, `Err`, `Pending`, `Confirmed`), and all compile-time built-in
  names (`Color`, `Public`, `Action`, `State`, `Media`, `Nulls`, `Layout`,
  `Align`, `Justify`, `TextAlign`, `Weight`, `Size`, `Line`, `Paper`, `Font`)
  are reserved across every `PascalCase` declaration kind (`scope`, `entity`,
  `component`, `tag`, `local resource`, `struct`, `enum`, `derive`, `query`,
  `mutation`, `view`, `style`, `theme`, and `page`). `style`, `theme`, and
  `page` keep their own styling namespaces separate from schema/value types as
  in `0.1`.
- Local `snake_case` variables inside a `view` may freely use any `snake_case`
  name (`row`, `column`, `label`, `link`, `input`, `section`, `header`, `form`,
  `p`, `submit`, `end_time`, etc.) with zero collisions against element names
  or layout flags (`P(row)` and `Button(row)` unambiguously pass the local
  `row: String` as direct text, while `Header(Layout::Row, ...)` passes the
  `Layout` enum).
- `Spacer` may be written `Spacer` or `Spacer()` with no `do ... end` body.
- Writing a lowercase built-in element name (e.g., `button(...)`, `textarea(...)`,
  `main(...) do`) inside a `view` produces a teaching diagnostic suggesting the
  `PascalCase` name (e.g., ``use `Button` instead of `button` ``). Writing
  `Textarea` suggests `TextArea`.
- All HTML5 content-model nesting rules, display-mode checks, `label:`
  accessibility checks, `when:` guards, direct text argument rules, and
  `content-visibility: auto` container rules remain unchanged.

#### `PascalCase` `mutation` and `query` declarations
- `mutation Name(params...) [-> Type] ... end` and `query Name(params...) [->
  Type] ... end` require `PascalCase` names (`TypeIdent`), matching `derive`,
  `view`, `style`, `theme`, `page`, and schema declarations.
- Event handlers invoke mutations via `run MutationName(...)` (`run
  ArchiveScreenplay(script)`, `run SplitBlock(...)`), distinguishing replicated
  wire commands (`PascalCase`) from local `def` / `local def` helpers
  (`snake_case`).
- Queries share the `PascalCase` declaration namespace (no collision with
  types, derives, views, or mutations); `derive` and `view` call queries as
  `QueryName(...)` (not `mutation` or other `query` declarations).
- Writing a `snake_case` name after `mutation`, `query`, or `run` produces a
  one-line teaching hint to use `PascalCase`.
- `def`, `local def`, and `predicate` remain `snake_case`.

### 4. Comma-labeled headers, prefix `unique index`, `spawn`, and flat top-level `policy`

- **Schema headers:**
  - Scoped entity: `synced entity Block, in: Screenplay ... end` (replacing
    `synced entity Block in Screenplay`).
  - Component: `synced component BeatNote, on: Block ... end` / `server
    component Moderation, on: Block ... end` (replacing `... on Block` without
    comma/colon).
  - Tag: `synced tag Archived, on: Screenplay` / `local tag Selected, on:
    Block` (replacing `... on Target` without comma/colon).
  - Writing bare `in Target` or `on Target` without `, in:` / `, on:` produces
    a one-line teaching hint.
- **Indexes:** `unique index name(col1, col2)` replaces `index name(...)
  unique`. A trailing `unique` produces a compile error hinting to write
  `unique index ...`.
- **`spawn`:** Scoped entities take `scope: <expr>` as a named argument inside
  `spawn Entity(id: ..., scope: ..., ...)`.
  - Required iff `Entity` is scoped (`synced entity Block, in: Screenplay`);
    forbidden on global entities and scopes.
  - A trailing `in <expr>` after `spawn Entity(...)` is a syntax error with a
    hint to pass `scope: <expr>` inside the argument list.
- **Flat top-level `policy Target ... end`:**
  - Policies are top-level declarations targeting a `PascalCase` `scope`,
    `synced entity`, `synced component`, `synced tag`, or `query` anywhere in
    the compilation unit (order relative to the target declaration does not
    matter):
    ```noon
    policy Screenplay
      allow Action::Read,   for: Viewer do |user, s| is_member(user, s) end
      allow Action::Insert, for: Viewer
      allow Action::Update, for: Viewer do |user, s| can_edit(user, s) end
      allow Action::Delete, for: Viewer do |user, s| is_owner(user, s) end
      forbid Action::Update, Action::Delete do |s| s.has?(Archived) end
    end
    ```
  - Required on every `scope` and global `synced entity` (missing `policy`
    remains a compile error); optional narrowing policy on scoped `synced
    entity`, `synced component`, `synced tag`, and `query`; compile error on
    `server entity`, `server component`, `local tag`, or non-policy targets.
  - At most one `policy Target` per target in a program (duplicates are compile
    errors).
  - Writing a nested `policy ... end` inside a `scope`, `entity`, `component`,
    `tag`, or `query` is a compile error with a one-line hint to write top-level
    `policy Target ... end`.
  - Policy actions use `Action::Read`, `Action::Insert`, `Action::Update`,
    `Action::Delete` (comma-separated list of one or more distinct `Action::*`
    variants).
  - **Table policies (`scope`, `entity`, `component`, `tag`):**
    - `allow <Action::*>, ..., for: Viewer [do |user, row| <Bool> end]` —
      authenticated `Viewer` required; omitting `do ... end` allows any
      signed-in `Viewer`. When `do` is present, it binds exactly 2 read-only
      parameters (`Viewer`, target row/scope) and evaluates a single `<Bool>`
      expression (multi-line allowed).
    - `allow <Action::*>, ..., for: Public [do |row| <Bool> end]` —
      public/unauthenticated access; omitting `do ... end` allows
      unconditionally. When `do` is present, it binds exactly 1 read-only
      parameter (target row/scope).
    - `forbid <Action::*>, ... do |row| <Bool> end` — applies regardless of
      principal; requires `do` binding 1 read-only parameter (target row/scope).
    - `forbid <Action::*>, ..., for: Viewer do |user, row| <Bool> end` —
      applies to authenticated `Viewer`; requires `do` binding 2 read-only
      parameters (`Viewer`, target row/scope). `forbid ..., for: Public` is a
      compile error.
    - Row parameter type by target kind:
      - `policy ScopeName`: `ScopeName`
      - `policy EntityName`: `EntityName`
      - `policy CompName` (`synced component`): `CompName` (exposing component
        columns and `.entity`; on `entity.remove(CompName)`, the server loads
        the existing component row and passes it to `policy_<CompName>` for
        `Action::Delete`, treating removal of an absent component as a no-op
        after the target `Action::Update` check)
      - `policy TagName` (`synced tag`): the tag's attached target type
        (`Scope` or `Entity`)
    - Duplicate parameter names in a rule's `do |a, b|` list are compile
      errors.
  - **Query narrowing policies (`policy QueryName`):**
    - Only `Action::Read` is valid. Query parameters are in scope by name;
      there is no row parameter. The `Viewer` block parameter (`do |viewer|`)
      cannot shadow any query parameter name (compile error hinting to choose
      a distinct binding name).
    - `allow Action::Read, for: Viewer [do |user| <Bool> end]` (1 param:
      `Viewer`).
    - `allow Action::Read, for: Public [do <Bool> end]` (0 params).
    - `forbid Action::Read do <Bool> end` (0 params) or `forbid Action::Read,
      for: Viewer do |user| <Bool> end` (1 param: `Viewer`).
  - Unused block parameters follow Noon's normal `_`-prefix rule (e.g.,
    `do |user, _row| ... end`).
  - Writing lowercase `read`/`insert`/`update`/`delete`, `0.1`'s `for user` /
    `for public` without `, for:`, or trailing `when` in a `policy` rule
    produces a one-line teaching hint to write `Action::*` and `, for: Viewer
    do |user, row| ... end` / `, for: Public do |row| ... end`.

### 5. Flat top-level `, when:` overlays for `style` and `theme`

#### `style` overlays
- Base declaration: `style Name[(params...)] ... end` (emits into `@layer
  base`).
- Overlay declaration: `style Name, when: <cond>[, <cond>...] ... end`, where
  each `<cond>` is `State::Hover`, `State::Focus`, `State::Active`,
  `State::Disabled`, or `Media::Print`.
  - Multiple conditions on one header (`style GhostButton, when: State::Hover,
    State::Focus`) have OR semantics, applying the body's declarations
    independently to each listed condition (not combined selectors).
  - Overlay blocks inherit the base `style Name`'s parameter scope; declaring
    parameters on a `style Name, when: ...` header is a compile error hinting
    to declare parameters only on the base `style Name`.
  - Every `style Name, when: ...` requires an unguarded base `style Name`
    declaration in the program (order in the file does not matter); duplicate
    base `style Name` declarations and duplicate `(Name, condition)` pairs
    (either across overlays or within the same `when:` list) are compile
    errors.
  - `Media::Dark` is not valid on `style` (use `theme Name, when: Media::Dark`
    so dark mode overrides design tokens cleanly).
  - Overlay bodies contain flat property assignments (including inline
    `if`/`unless ... then ... else ... end` and `cond ? a : b`) and exhaustive
    `case` over base enum parameters; nested `hover`/`focus`/`active`/
    `disabled`/`print` blocks inside `style` are compile errors with hints to
    use top-level `style Name, when: State::*` / `Media::Print`.
  - Deterministic CSS cascade: `@layer reset, base, state, media, print;`
    guarantees `State::*` overlays always override base properties, and
    `Media::Print` always overrides both base and state in print. Compiled
    style helpers emit classes in canonical layer/condition order (base, then
    `State::Hover`, `State::Focus`, `State::Active`, `State::Disabled`,
    `Media::Print`) so HTML `class` attributes are independent of overlay
    declaration order.

#### `theme` overlays
- Base declaration: `theme Name ... end` with `color`, `space`, `radius`, and
  `font` sections.
- Dark overlay: `theme Name, when: Media::Dark ... end` requires a matching
  base `theme Name` in the program (order in the file does not matter) and
  accepts only a `color ... end` section (`space`, `radius`, and `font`
  sections are compile errors inside the dark overlay). Every key in the dark
  `color` section must be declared in `theme Name`'s base `color` section
  (emits `@media (prefers-color-scheme: dark) { :root { ... } }`). Duplicate
  `color` sections inside `theme Name, when: Media::Dark` are compile errors.
- Only `Media::Dark` (single condition) is valid on `theme ... when:`;
  `State::*`, `Media::Print`, or multiple conditions are compile errors.
- At most one base `theme Name` and at most one `theme Name, when: Media::Dark`
  per program in `0.2`.
- Nested `dark ... end` inside `theme` is a compile error with a hint to use
  `theme Name, when: Media::Dark`.

### 6. Noon-native relational combinators & entity methods

#### Point lookups (`Table.get` / `Table.get!`)
- `Table.get(id)` -> `Option<Table>` and `Table.get!(id)` -> `Table` (traps
  `NotFound` on missing or denied) replace `get(Table, id)` / `get!(Table, id)`.
- Valid in the exact same contexts as `0.1`'s `get`/`get!` (`mutation`,
  `derive`, `query`, `view` outside loops, `policy`, `predicate`, enforcing
  server-only / policy visibility rules identically).
- Entity instance component lookup `entity.get(Comp)` -> `Option<Comp>` is
  unchanged (uppercase `Table.get(id)` is a table lookup; lowercase
  `entity.get(Comp)` reads an attached component). Calling `.get!` on an entity
  instance (`entity.get!(Comp)`) is a compile error hinting `entity.get(Comp)`.
- Writing `get(Table, id)` or `get!(Table, id)` (matched when `get(` is
  followed by a `PascalCase` type name, so user `def get(...)` helpers remain
  callable) produces a one-line teaching hint to write `Table.get(id)` /
  `Table.get!(id)`.

#### Receiver entity mutation methods & `Tag.clear`
Replaces `0.1`'s prose mutation statements (`update`, `despawn`, `set ... on`,
`add ... to`, `remove ... from`, `clear`):

- `entity.update(col: expr, ...)` — updates columns on `entity` (replaces
  `update entity(col: expr, ...)`). Valid in `mutation`.
- `entity.add(Tag)` — attaches a `synced tag` (in `mutation`) or `local tag`
  (in `local def` / event handlers) targeting `entity`'s table (replaces
  `add Tag to entity`).
- `entity.add(Comp(field: expr, ...))` — upserts (`INSERT ... ON
  CONFLICT(entity_id) DO UPDATE`) a `synced component` targeting `entity`'s
  table (replaces `set Comp on entity(field: expr, ...)`). Valid in `mutation`.
  `Comp(...)` is valid only as the direct argument of `entity.add(...)`
  (constructing a detached component value outside `entity.add(...)`, passing
  a component variable, or omitting `()` as `entity.add(Comp)` even when all
  columns have defaults are compile errors).
- `entity.remove(CompOrTag)` — detaches a `synced component` or `synced tag`
  (in `mutation`) or `local tag` (in `local def` / event handlers) targeting
  `entity`'s table (replaces `remove CompOrTag from entity`).
- `entity.despawn` (callable as `entity.despawn` or `entity.despawn()`) —
  deletes `entity` (replaces `despawn entity`). Valid in `mutation`.
- `LocalTag.clear` (callable as `LocalTag.clear` or `LocalTag.clear()`) —
  clears all client-side instances of a `local tag` (replaces `clear
  LocalTag`). Valid in `local def` and event handlers; rejected on `synced
  tag`s.
- The receiver of `.update`, `.add`, `.remove`, and `.despawn` may be a synced
  `scope`, `entity`, or `Id<Scope | Entity>` (preserving `0.1` target
  compatibility for newly spawned IDs). All six operations yield `Unit` and are
  valid only in statement position — including single-statement event handlers
  (`on_click: Selected.clear`, `on_click: scene.add(Selected)`) — and are
  compile errors inside value expressions.
- Writing `0.1`'s `update target(...)`, `despawn target`, `set Comp on
  target(...)`, `add Tag to target`, `remove CompOrTag from target`, or `clear
  Tag` produces a one-line teaching hint naming the `0.2` method form.

#### Relational query sources & combinators
Replaces `from Target as alias |> where ... |> order by ...` and
`exists(from ...)` with statically compiled relational method chains using
`do |alias| ... end`:

##### Sources
- `Table.in(scope_expr[, with: TagOrList][, without: TagOrList])` — scoped
  `synced entity` source bound to `scope_expr` (`Scope` or `Id<Scope>`).
  Calling `.in(...)` on a `scope` or global entity is a compile error.
- `Table.all` / `Table.all([with: TagOrList][, without: TagOrList])` — global
  `scope` / `entity` source (parens optional when no arguments are passed). On
  a scoped entity, `.all` / `.where` / `.any?` is valid in server `policy` and
  `predicate` blocks, and is a compile error in client-visible `derive` and
  `query` declarations (hinting `Entity.in(scope)`).
- `Table.any?` / `Table.any?()` / `Table.any? do |alias| <Bool> end` —
  shorthand for `Table.all.any?` / `Table.all.any? do |alias| <Bool> end`
  (valid in `policy`, `predicate`, and relational `.where` clauses).
- `Table.where do |alias| <Bool> end` — shorthand for `Table.all.where do
  |alias| <Bool> end`.
- `DeriveName(args...)` — upstream relational `derive` source (filtered via
  `.where`, including `b.has?(Tag)`).

Notes on `with:` / `without:`:
- When listing a single tag or component: `with: BeatNote` / `without:
  Archived`.
- When listing multiple tags or components: `with: [BeatNote, Selected]` /
  `without: [Archived, Deleted]`.
- Duplicate `with:`/`without:` clauses, empty `[]` lists, and contradictory
  `with:`/`without:` on the same type are compile errors (matching `every`).

##### Combinators (chainable in `derive`, `query`, `policy`, and `predicate`)

Parser rule: trailing `do |...| ... end` blocks attach only to the built-in
block-taking methods (`.where`, `.any?`, `.join`, `.order`, `.then_order`,
`.select`, and `.each`), and each relational combinator's `do |...| ... end`
body contains a single expression (optionally multi-line), not a
multi-statement block.

- `.where do |x| <Bool> end` — filter predicate (multiple `.where` calls AND
  together).
- `.any?` or `.any? do |x| <Bool> end` — returns `Bool` (`EXISTS (...)` in
  SQL; valid in `policy`, `predicate`, and `.where` clauses).
- `.join(OtherTable) do |x0, ..., xk| <Bool> end` — inner join against a
  `scope`, `entity`, or `component` (rejecting `server` tables outside
  `policy`/`predicate`). A chain maintains an ordered list of active joined
  table types starting at `[T0]` (the source row type):
  - Each `.join(Next)` appends `Next` to the active table list, requiring
    `k + 1` block parameters (`|prev0, ..., prev_{k-1}, next|`).
  - Subsequent `.where`, `.any?`, `.order`, `.then_order`, and `.select`
    stages bind all `k` active tables in order (`do |x0, ..., x_{k-1}| ... end`).
  - If `.select` is omitted, the chain yields `[T0]` (the primary source row
    type).
  - Calling `.join` after `.select`, `.first`, or `.any?` is a compile error.
- `.order[(desc: Bool, nulls: Nulls::First | Nulls::Last)] do |x| <key_expr> end`
  and optional chained
  `.then_order[(desc: Bool, nulls: Nulls::First | Nulls::Last)] do |x| <key_expr> end`
  for secondary sort keys:
  - `desc:` must be a static `Bool` literal (default `false`, i.e., `ASC`).
  - `Nulls` is a built-in compile-time-only enum with variants `Nulls::First`
    and `Nulls::Last` (default for nullable keys is `Nulls::Last`). Both SQL
    (`NULLS FIRST` / `NULLS LAST`) and client JS comparators must honor
    `Nulls::First` and `Nulls::Last` identically.
  - Calling `.then_order` without a preceding `.order` or `.then_order`, or
    calling `.order` more than once in the same chain, is a compile error.
  - Table-backed queries automatically append deterministic tie-breaker
    `id COLLATE BINARY ASC` whenever `id` is not already the final sort key.
- `.limit(n)` — requires non-negative `Int` (traps `InvalidLimit` if `< 0`).
- `.select do |x| (field: expr, ...) end` — projects a typed row record (≥1
  named field).
- `.first` — returns `Option<Row>`.

##### Classification & stage rules
- A `derive` is classified as **relational** (`DeriveKind::Relational`) iff
  its body consists of a single relational chain rooted in a table source
  (`Table.in`, `Table.all`, `Table.where`) or an upstream relational
  `DeriveName(args...)` followed by at least one relational combinator
  (`.where`, `.join`, `.order`, `.then_order`, `.limit`, `.select`, `.first`).
  Any other `derive` body (including `OrderedBlocks(script).length`) is a
  **compute** derive. (`.any?` is valid only in `policy`, `predicate`, and
  relational `.where` clauses, matching `0.1`'s `exists(...)`.)
- Relational sources and combinators are valid only in `derive`, `query`,
  `policy`, and `predicate` (using them in `view`, `def`, `local def`, or
  `mutation` is a compile error hinting to extract a `derive` or use `every`
  in a `view`).
- `.first` (callable as `.first` or `.first()`) and `.any?` (callable as
  `.any?`, `.any?()`, or `.any? do |...| <Bool> end`) are terminal
  combinators; chaining further relational combinators after `.first` or
  `.any?` is a compile error. `.first` is a relational combinator only (not
  a `[T]` list method).
- `.select` requires a parenthesized named-field record literal
  `(field: expr, ...)` with at least 1 field (for 1-field projections, omit
  the optional `derive` return annotation or declare ≥2 fields if annotating
  a `NamedTuple` type). The checker validates `.select`'s record literal
  directly (`>= 1` named field) rather than via general `NamedTuple`
  expression checking (`>= 2` fields). After `.select`, subsequent `.where`,
  `.order`, `.then_order`, and `.any?` stages bind the projected record as a
  single parameter `|row|`.
- Stage ordering for flat SQL parity: calling `.where`, `.join`, `.order`,
  `.then_order`, or a second `.limit` after `.limit(n)` is a compile error
  (only `.select` and `.first` may follow `.limit(n)`). Calling `.select`
  more than once in a chain is a compile error. Unordered table-backed
  relational derives sort deterministically by `id COLLATE BINARY ASC` on
  both server and client (never falling back to `order_key`).

All `rir.rs` shredding, column projection, unused-component pruning, policy
hoisting, index analysis, and client incremental delta propagation rules remain
identical.

### 7. Ordered `.each` vs. ECS `every`

- **Ordered list & derive iteration (`.each`):**
  - `collection.each do |item| ... end` works in `def`, `local def`,
    `mutation`, compute `derive`, event handlers, and `view`.
  - In a `view`:
    - Auto-keyed by `item.id` when `collection` yields `scope` or `synced
      entity` rows.
    - Non-entity `[T]` lists require `collection.each(key: |item| <key_expr>)
      do |item| ... end`.
    - `key:` is a compile error outside `view`.
  - `.each` yields `Unit` and is valid only in statement position (not inside
    value expressions or relational query chains).
  - Forbidden in route `loading` and `not_found` blocks (keep route boundary
    blocks static).
  - Prefix `each collection do |item|` is a syntax error with a hint to write
    `collection.each do |item|` (or `every Entity, ...` for ECS queries).
- **Direct ECS entity + component iteration (`every`):**
  ```noon
  every Entity[, Comp1, Comp2...][, in: scope_expr][, with: TagOrList][, without: TagOrList][, order: |e| expr] do |e, c1, c2...|
    ...
  end
  ```
  - Parser rule: inside `every` header expressions (`in: <expr>` and
    `order: |e| <expr>`), `do` always starts the `every` body and never
    attaches as a trailing method block to the header expression.
  - Valid only inside `view` bodies (compile error outside `view`, and
    forbidden in route `loading` and `not_found` blocks).
  - Subject to the zero-N+1 fixed-shredding rules:
    - `every` cannot appear inside `.each` or another `every`.
    - `Table.get`, `Table.get!`, `query`, and relational `derive` calls cannot
      appear inside `every` (matching `.each`).
    - `in:` must be a `Scope` or `Id<Scope>` expression referencing view
      parameters (or fields of view parameters) or top-level constants.
  - First positional type must be a `scope` or `synced entity`. Every
    subsequent positional type must be a distinct `synced component` targeting
    that entity/scope (rejecting `server component` with `ServerOnly`,
    rejecting tags/non-components, and rejecting duplicate components).
  - The `do |e, c1, c2...|` parameter count must match the number of positional
    types (`1 + number of components`); each binding is read-only and cannot
    shadow outer bindings. Each component parameter is bound as non-optional
    `Comp`.
  - `in: scope_expr` is required iff `Entity` is a scoped `synced entity`, and
    is a compile error on `scope`s and global entities.
  - `with:` / `without:` filter by synced or local tags/components targeting
    the entity (single `Type` or non-empty `[Type, ...]`; duplicate clauses,
    empty lists, contradictory `with:`/`without:` on the same type, or
    repeating a positional component in `with:` or `without:` are compile
    errors). On SSR, `local tag`s evaluate as absent (`false`), matching
    `.has?(LocalTag)`.
  - Ordering: defaults to deterministic `id COLLATE BINARY ASC` on both server
    and client (never falling back to `order_key`). Optional
    `order: |e| <key_expr>` binds only the single entity parameter in its own
    scope (so `do |e, ...|` may reuse the same name, while neither may shadow
    outer bindings), requires a sortable key type (`Int`, `Float`, `Bool`,
    `String`, `Instant`, `OrderKey`, `Id<T>`, unit `enum`, or `Option<T>` of
    those), and sorts ascending (`NULLS LAST` for nullable keys) with `id
    COLLATE BINARY ASC` tie-breaker. (Use a `derive` with `.order(desc: true)`
    / `.then_order` and `.each` for descending or multi-key ordering.) Both SSR
    and client DOM emission explicitly sort `every`'s matched rows by its
    declared `order:` key + `id COLLATE BINARY ASC` (or `id COLLATE BINARY ASC`
    when `order:` is omitted), independent of any other derive's sort order on
    the same coalesced table slice.
  - Auto-keyed by `e.id`. Containers whose sole child is `every` (outside
    `Aside`/`Nav`/`Header`/`Footer`) receive `content-visibility: auto`.
  - `rir.rs` coalesces `every` into the route's flat parameterized SQL slices
    (recording the entity, joined components, synced tags, and sort order),
    preserving strict authorization and tenant isolation:
    - For scoped entities, `rir.rs` and `loadRouteSnapshot` must always bind
      `WHERE t._scope = ?` from the resolved `in:` scope expression (supporting
      direct route `Scope` parameters, fields of route parameters such as
      `param.scope`, and top-level constants) and verify
      `policy_<Scope>(__host, __viewer, "read", scope_row)` whenever that scope
      is not already covered by a hoisted route guard (never falling back to an
      unscoped full-table `SELECT`).
    - For any global entity/scope slice not bound by a hoisted route parameter,
      and for any scoped entity, joined `synced component`, or joined `synced
      tag` that declares a narrowing `policy`, `loadRouteSnapshot` filters rows
      (or strips denied component/tag attachments) with
      `policy_<Target>(__host, __viewer, "read", ...)` before populating
      `snap.slices`.
    - When a route reads `Entity` both with and without a component, the
      coalesced slice uses `LEFT JOIN` (selecting `comp.entity_id IS NOT NULL`
      as the exact presence flag so nullable first columns and zero-client-column
      components stay lossless, and converting SQLite `0`/`1` `Bool` columns on
      joined components) and `every` filters for non-null components identically
      in SSR and client DOM; when every read of `Entity` on the route requires
      the component, `rir.rs` may emit `INNER JOIN`.

### 8. Core vocabulary, expressions & statement polish

- **Loop skip:** `next` replaces `continue` (using `continue` produces a
  teaching hint to write `next`).
- **Length property:** `.length` replaces `.len` on `String` and `[T]`
  (property access only, no `()`; using `.len` produces a teaching hint to
  write `.length`).
- **Conversions & zero-arg methods/functions:**
  - `.to_i` replaces `.to_int()` (`Float -> Int`, truncating toward zero).
  - `.to_f` replaces `.to_float()` (`Int -> Float`).
  - `.to_s` replaces `.to_s()` (callable with or without `()`).
  - Zero-argument built-in methods (`.to_i`, `.to_f`, `.to_s`, `.floor`,
    `.ceil`, `.round`, `.to_ms`), entity `.despawn`, `LocalTag.clear`, and
    relational `.first` / `.all` / `.any?` may omit `()` on calls. Static
    boundary/key constructors (`Id.new()`, `Instant.now()`,
    `OrderKey.first()`) keep explicit `()`.
  - Zero-argument user `def` and `local def` declarations may omit `()` on
    both declarations (`def greet -> String ... end`, `local def reset ...
    end`) and calls (`greet`, `on_click: reset`). When resolving a bare
    identifier, local variables and parameters take precedence over top-level
    zero-argument functions; referencing a function that requires ≥1
    arguments without `()` is a compile error stating the expected argument
    count; calling a zero-argument `local def` without `()` enforces the
    same event-handler/`local def` context restriction as parenthesized calls.
  - Calling `.to_int()` or `.to_float()` produces a one-line hint to write
    `.to_i` or `.to_f`.
- **Conditional operator (`cond ? a : b`):**
  - Lowest expression precedence (looser than `||`), right-associative (`a ? b
    : c ? d : e` parses as `a ? b : (c ? d : e)`).
  - Condition must be `Bool`; both branches must have the same type (exact
    type match, no implicit conversions).
  - Also supported in `style` property values (where `cond` is a `Bool` style
    parameter or `!param`, equivalent to `if cond then a else b end`).
  - Inside a `view` render body, `cond ? a : b` works inside value expressions
    (such as prop values); conditional rendering of elements/child views
    continues to use `when: <Bool>`.
- **Single-line `case` arms (`when Pat then expr`):**
  - `when <pattern>[, <pattern>...] then <stmt_or_expr>` allows a single-line
    `case` branch in expression/statement `case`, `view` `case`, and `style`
    `case` (where `<stmt_or_expr>` is a single `prop: val` assignment). The
    body after `then` extends to the end of the line (or enclosing `end` /
    `when` / `else`); multi-line arms omit `then` and require a newline after
    the pattern list.
- **Postfix `if` / `unless`:**
  - Any single non-block statement — reassignment of an existing mutable local
    (`x = expr`, `x += expr`, etc.), `LocalResource.field` assignment,
    `return [expr]`, `break`, `next`, `spawn`, `run`, `navigate`, or a
    non-block expression/method statement (including `entity.update(...)`,
    `entity.add(...)`, `entity.remove(...)`, `entity.despawn`, `Tag.clear`, and
    calls) — may take at most one trailing `if <Bool>` or `unless <Bool>`
    modifier on the same line:
    ```noon
    return OrderKey.between(current.order_key, b.order_key) if found
    found = true if b == current
    ```
  - Postfix `if`/`unless` statements always have type `Unit` (they cannot
    serve as the value-producing tail expression of a non-`Unit` function).
  - Declaring a new local variable with postfix `if`/`unless` (`x = 1 if cond`
    when `x` is not already in scope, or `x: Type = expr if cond`) is a
    compile error with a hint to initialize the variable before reassigning.
  - Immediately after `return`, `if`/`unless` on the same line is always a
    postfix modifier on bare `return` (`return if !ready`). To return the value
    of an `if`/`unless` expression via `return`, parenthesize it
    (`return (if cond then a else b end)`) or omit `return` as the tail
    expression.
  - Block-structured statements (`while`, `.each`, `if ... end`,
    `unless ... end`, `case ... end`) cannot take a postfix `if`/`unless`, and
    postfix modifiers cannot be chained (`stmt if a unless b` is a syntax
    error).
  - Valid in `def`, `local def`, `mutation`, compute `derive`, and event
    handlers — including single-statement event handlers (`on_click: run
    Save(doc) if ready`). In `view` render bodies, elements and child views
    continue to use the explicit `when: <Bool>` guard prop so view trees stay
    uniform; using postfix `if`/`unless` in a `view` body is a compile error
    hinting `when:`.

---

## Implementation slices

1. **Slice 1 — Lexer, AST & parser (`src/lexer.rs`, `src/ast.rs`, `src/parser.rs`, `.gitattributes`):**
   `#` comments, `"#{expr}"` interpolation, `::` and `?` tokens, remove `#hex`
   & `|>` tokens and drop `#` from `%` dimension operand lookahead, update
   keywords (`every`, `next`, `policy`; drop `continue`, `each`, `in`) and
   `H1`..`H6` `TypeIdent` classification, prefix/postfix `if`/`unless` newline
   filtering (`while` in block stack, `|` prefix trigger, separate raw-newline
   tracking, ternary `?`/`:` continuation), parse `Enum::Variant`
   (expressions, patterns, styles), `cond ? a : b`, single-line `when ... then`
   (expr/view/style `case`), comma-labeled `, in:` / `, on:` schema headers,
   `unique index`, `PascalCase` `mutation`/`query`, flat top-level `policy
   Target` with `Action::*`, `for: Viewer | Public`, and `do |...| ... end`,
   `style Name, when: ...`, `theme Name, when: ...`, relational method chains
   with `do |...| ... end`, `every ... do |...| ... end`, `.each[(key: ...)] do
   |...| ... end`, postfix `if`/`unless`, zero-arg `def`/`local def`, and all
   `0.1` migration hints. Update lexer & parser unit tests.
2. **Slice 2 — Type, style, query & view checker (`src/tir.rs`, `src/style.rs`, `src/check/`):**
   Built-in compile-time-only `Color`, `Public`, and all 13 enums (`Action`,
   `State`, `Media`, `Nulls`, `Layout`, `Align`, `Justify`, `TextAlign`,
   `Weight`, `Size`, `Line`, `Paper`, `Font`), `Color(r,g,b[,a])` / `Color.hex`
   / `Color.transparent` / `Color.inherit`, `Enum::Variant` checking (with
   `Enum.Variant` hint), `PascalCase` view elements & static `submit:` (zero
   local shadowing), `PascalCase` `mutation`/`query`, top-level `policy Target`
   resolution, arity, duplicate-action, shadowing, and unused-parameter
   (`_`-prefix) checking (tables and queries), flat `style`/`theme` `, when:`
   overlays + base/duplicate validation, `spawn` `scope:` arg, `Table.get` /
   `Table.get!`, receiver entity mutation methods (`entity.update`,
   `entity.add`, `entity.remove`, `entity.despawn`, `Tag.clear`), relational
   combinator type/visibility/join-arity/stage-order checking, `every` ECS
   checking & zero-N+1 checks, `cond ? a : b` (expressions and styles),
   `.length`, `.to_i`/`.to_f`/`.to_s`, optional zero-arg parens, postfix
   `if`/`unless`. Migrate and expand `tests/fail/` goldens.
3. **Slice 3 — `rir.rs`, `vir.rs`, `emit/`, `runtime/`, examples & docs:**
   Update `rir.rs` / `vir.rs` / `emit/` / `runtime/client_store.mjs` for
   canonical `Color` CSS output, built-in layout/style/page/font enums, flat
   style/theme overlays (recursively lowering nested conditional style
   properties and overlay `case` arms in `vir.rs` and `emit/js.rs`, canonical
   overlay class order), top-level block-bound `policy` lowering (including
   component `delete` row loading, tenant-scoped `every` SQL binding, read
   filtering for global/narrowing slices, and complete `rir.rs` policy
   dependency extraction traversing inline `.any?`, `Table.get`/`get!`,
   ternary, `if`, and `case`), `PascalCase` `mutation` wire dispatch names
   (`/_noon/mutate` and `tests/suite.rs`) and symbol naming, `Table.get`/`get!`,
   receiver entity mutation methods (`ON CONFLICT(entity_id) DO UPDATE`),
   relational combinators (lowering `.join`, `.limit`, `.select`, `.first`,
   `with:`/`without:`, `Nulls::First` / `Nulls::Last`, and default `id` order
   across `rir.rs`, `emit/js.rs`, and `runtime/client_store.mjs` for both
   server queries and client derives), `every` SQL joins (`LEFT JOIN` +
   `IS NOT NULL` presence flag + component `Bool` conversion) + explicit
   `every` sorting in SSR/client DOM emission, `.each` emission, `cond ? a : b`
   (updating `infer_expr_ty` for ternary, zero-arg conversion fields, and bare
   zero-arg `def` calls), and postfix `if`/`unless`. Migrate `tests/suite.rs`
   (`0.2.0` version assertion and `PascalCase` mutation name), `tests/plan/`,
   `tests/drive/`, `examples/screenplay.*`, `README.md`, `docs/language.md`
   (`0.2`), `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and
   `Cargo.toml` (`0.2.0`), and verify full `nix flake check -L`.

---

## Acceptance criteria

1. **Comments, interpolation, `::`, `?`, & `.gitattributes`:** `#` comments,
   `"#{expr}"` interpolation, `Enum::Variant` (including payload variants and
   `case` patterns), and `cond ? a : b` (in expressions and `style` props,
   including nested and multiline ternaries) work across all `.12pm` files;
   `//`, `/*`, and `|>` fail in the lexer with one-line teaching hints;
   `bg: #f6f4ef` in a `theme`/`style` (and `ink: #f6f4ef` in a view) fails with
   a one-line hint pointing to `Color.hex` and noting `#` starts a comment;
   `Role.Owner` fails with a hint to write `Role::Owner`; `.gitattributes`
   configures Ruby highlighting for `.12pm`.
2. **Typed `Color` & built-in enums:** `Color(r, g, b)`, `Color(r, g, b, a)`,
   `Color.hex` (3/6/8 hex digits, optional `#`), `Color.transparent`, and
   `Color.inherit` validate at compile time in `theme`, `style`, and `view`
   `ink:` props; `Color(28, 25, 23, 128)` and `Color.hex("#1c191780")` emit
   identical canonical CSS (`rgb(28 25 23 / 0.502)`), and `a == 255` / `aa ==
   ff` emits `#rrggbb`; all 13 built-in enums (`Action`, `State`, `Media`,
   `Nulls`, `Layout`, `Align`, `Justify`, `TextAlign`, `Weight`, `Size`,
   `Line`, `Paper`, `Font`) and `Button(..., submit: true)` / `submit: false`
   compile cleanly; invalid hex strings, out-of-range channels, removed
   lowercase barewords (`read`, `insert`, `fill`, `semibold`, `end`,
   `transparent`, `row`, `submit`, `letter`, `system_sans`), wrong-property
   built-in enum variants (e.g., `width: Size::Inherit`, `size: Size::Fill`,
   `font: Font::Monospace`, `(1px, Line::None, color.border)`), non-literal
   `Button` `submit:`, `submit: true` outside `Form`, or using any built-in
   compile-time name as a runtime type fail in `tests/fail/`.
3. **`PascalCase` elements, `mutation` & `query`:** All 27 built-in elements
   (including `H1`..`H6` and bare `Spacer`), `mutation Name`, and `query Name`
   use `PascalCase`; `H1 = 1` and redeclaring any element or compile-time
   built-in name fail; lowercase `button(...)` / `textarea(...)` / `main(...)
   do`, `Textarea(...)`, and `snake_case` `mutation`/`query`/`run` fail with
   teaching hints; locals named `row`, `column`, `label`, `link`, `section`,
   `submit`, and `p` compile cleanly inside a `view` (including `P(row)` and
   `Button(row)`).
4. **Comma headers, flat `policy`, & flat `style`/`theme` overlays:**
   `synced entity Block, in: Screenplay`, `synced component BeatNote, on:
   Block`, `synced tag Archived, on: Screenplay`, `unique index`, `spawn
   Block(scope: ...)`, flat top-level `policy Target` rules (`allow
   Action::Read, for: Viewer do |user, row| ... end`, unconditional `allow
   Action::Insert, for: Viewer`, `allow Action::Read, for: Public [do |row|
   ... end]`, `forbid Action::Update, Action::Delete [for: Viewer] do |...|
   ... end`, plus `policy QueryName`), parameterized and unparameterized `style
   Name, when: State::* | Media::Print` (including multi-condition headers,
   nested `cond ? a : b`, and `case` inside overlays), and `theme Name, when:
   Media::Dark` compile in any declaration order and emit deterministic
   `@layer` CSS, canonical class strings, and identical hoisted SQL/policy
   checks; nested `policy`, lowercase policy actions, `0.1` `for user when ...`
   policies, missing required `policy`, duplicate `policy Target`, duplicate
   `Action::*` in one rule, `policy QueryName` shadowing a query param, unused
   non-`_` policy block params, wrong policy block arity, `forbid ..., for:
   Public`, missing/mismatched base `style`/`theme`, `Media::Dark` on `style`,
   non-`color` or duplicate `color` sections in dark `theme`, duplicate `(Name,
   condition)`, re-declared params on style overlays, nested `hover`/`dark`
   blocks, bare `in`/`on` headers, trailing `unique`, and trailing `in` on
   `spawn` fail in `tests/fail/`.
5. **Entity methods, `Table.get`, relational combinators & `every`:**
   `entity.update(...)`, `entity.add(Tag)`, `entity.add(Comp(...))`,
   `entity.remove(CompOrTag)`, `entity.despawn`, `LocalTag.clear` (including on
   `Id<T>` receivers and single-statement event handlers), `Table.get(id)`,
   `Table.get!(id)`, `Membership.any? do |m| ... end`, `Block.in(script, with:
   ...).order do |b| ... end`, `.then_order(desc: true, nulls: Nulls::First)`,
   `.join`, `.select`, `.limit`, `.first`, `OrderedBlocks(script).where do |b|
   ... end`, `collection.each[(key: ...)] do |x| ... end`, and `every Block,
   BeatNote, in: script, with: ..., without: ..., order: |b| b.order_key do |b,
   note| ... end` (including a route combining `OrderedBlocks(script)` and
   `every Block, BeatNote` with independent ordering, `every` with a `local
   tag`, tenant-scoped `in:` authorization, and `every` default `id` order) all
   type-check, shred into minimal flat SQL slices in `noon plan`, preserve
   `derive_stats` (`recomputations=0 deltas=0` on unaffected derives), and pass
   `assert ssr_parity` in `noon drive`. `from ... as`, `exists(...)`, prefix
   `each`, `0.1` prose mutation statements, `get(T, id)`, `Block.all`/`.where`/
   `.any?` on a scoped entity in `derive`/`query`, detached `Comp(...)` outside
   `entity.add(...)`, `entity.add(Comp)` without `()`, `entity.get!(Comp)`,
   entity mutation methods in value expressions, `every` with `server
   component`, `every` in `loading`/`not_found`, and N+1
   `every`/`Table.get`/`query`/relational `derive` nesting fail in
   `tests/fail/`.
6. **Vocabulary, `when ... then` & postfix modifiers:** `next`, `.length`,
   `.to_i`, `.to_f`, `.to_s`, optional zero-arg parens (including zero-arg
   `def`/`local def` declarations and calls), single-line `when Pat then expr`
   (expression, view, and style `case`), bare `return if cond`, and postfix
   `if`/`unless` (including inside `on_click: do ... end` within `(...)` and
   single-statement event handlers) work across server and client; `continue`,
   `.len`, `.to_int()`, `.to_float()`, declaring a new local with postfix
   `if`/`unless`, chained postfix modifiers, postfix `if` on block statements,
   postfix `if` as a non-`Unit` tail expression, and postfix `if`/`unless`
   inside a `view` body fail in `tests/fail/` with teaching hints.
7. **Full verification:** All unit tests, `tests/fail/`, `tests/plan/`,
   `tests/drive/`, `examples/screenplay.12pm` (including `live_http_server_smoke`
   and `build_determinism`), `README.md`, `docs/language.md` (`0.2`),
   `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and all 5 `nix
   flake check` checks pass with zero warnings.

## Outcome

Implemented in `0.2.0`.

- Lexer, parser, checker, style resolver, `vir.rs`, `rir.rs`, `emit/js.rs`,
  `emit/view.rs`, and `runtime/client_store.mjs` migrated to the `0.2` grammar
  (including `#` comments, `"#{expr}"`, `::`, `Color` constructors, 13 built-in
  compile-time enums, `PascalCase` view elements / `mutation` / `query`, flat
  `policy Target` / `theme Name, when:` / `style Name, when:`, receiver entity
  ops, relational combinators, ECS `every`, `.each`, ternary `cond ? a : b`,
  single-line `when ... then`, postfix `if`/`unless`, `next`, `.length`,
  `.to_i`/`.to_f`/`.to_s`, and optional zero-arg `def` parens).
- `theme Paper` in the screenplay example was renamed to `theme Parchment`
  because `Paper` is a built-in compile-time enum (`Paper::Letter`,
  `Paper::A4`).
- `did_you_mean` now breaks equal-distance ties lexicographically for
  deterministic diagnostic output, and `filter_newlines` distinguishes generic
  closing `>` (`Option<T>`) from comparison `>`.
- Verified with 15 unit tests, 30 `tests/fail/` diagnostics, 3 `tests/plan/`
  goldens, 5 `tests/drive/` deterministic simulations (including
  `every_and_combinators` and `examples/screenplay.12pm`),
  `v02_color_and_overlay_determinism`, `build_determinism`,
  `primitive_exactness`, `live_http_server_smoke`, and `nix flake check -L`
  (`package`, `clippy`, `rustfmt`, `nixfmt`, `sim`) with zero warnings.
