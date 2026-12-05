# 0010 — Syntax unification: brace blocks, directional closures, explicit calls, truthful types, and single-spelling grammar

- **Status:** implemented
- **Depends on:** `0008-proofs-and-confinement.md` (targets `0.9.0`, ahead of draft `0009-media-forms-dialogs-and-keyboard.md`, which adopts these forms)

## Goal

Align Noon's entire surface syntax with `docs/principles.md`—one obvious spelling for every construct, unmistakable client/server/database boundaries, truthful static types, and zero lexer-level fragility—before `1.0` and before expanding the HTML element vocabulary:

1. **One block delimiter (`{ ... }`) and one directional closure form (`{ a, b => ... }`):** Every block-bodied construct (declarations, `if`/`else if`/`else`, `match`, `while`, views, event handlers, closures, callbacks, `theme` sections, `route` blocks, nested `style`/`theme`/`route` overlays, and migration `backfill`) uses `{ ... }`, and every parameterized block uses `{ params => ... }` showing read-only inputs flowing left-to-right into the body. `do`, `end`, `elsif`, `then`, `unless`, `every`, `case`, and `def` are removed as keywords (`match` and `function` replace `case` and `def`), `when` is dedicated exclusively to `style`/`theme`/`route` overlays, and newline handling moves from the lexer into the parser.
2. **Preposition headers without comma stutter:** Declaration and clause headers use plain structural prepositions (`synced entity Block in Screenplay`, `synced component BeatNote on Block`, `synced tag Archived on Screenplay`, `allow [Action::Read] for Viewer`, `forbid [...] for Any`, `server action ... reveals [...]`, `ensure User by [email] (...)`, `route "/login" to LoginPage`, `migration 0001 "init"`). Commas separate list items only; colons mark types, named arguments, style/view properties, and ternaries only.
3. **One obvious way for conditionals and patterns:** Block `if / else if / else { ... }` and inline ternary `cond ? a : b` are the sole boolean conditionals; `if Pat = expr { ... }` (strictly without `else`) handles single-pattern presence guards; `match expr { Pat { ... } _ { ... } }` handles exhaustive multi-branch matching; `Option.map { x => ... }` transforms optional values. Postfix `if`/`unless`, inline `if ... then`, `unless`, and view `when:` are removed.
4. **Explicit `()` on all callables, casing-aligned arguments, and enforced `?` / `!` effect suffixes:** Zero-parameter callable declarations, calls, methods, and built-in namespace calls require `()` (`function foo()`, `email.trim()`, `Id.new()`, `Instant.now()`, `Session.revoke!()`, `Viewer.current()`, `Viewer.required()`, `Logout.pending?()`, `OrderKey.first()`, `Table.all()`, `Map.empty()`, `call Logout()`, `AllScreenplays()`, `StructName()`); stored fields, compile-time constants, types, unit variants, tags, styles, routes, and zero-arg view elements/views stay bare. `snake_case` functions and methods take positional arguments (plus declared optional named flags) and wear compiler-enforced effect suffixes: trailing `?` on read-only `Bool`-returning callables/methods, trailing `!` on state-mutating callables/methods (`push!`, `set!`, `remove!`, `update!`, `add!`, `despawn!`, `clear!`, `Session.create!`/`revoke!`/`revoke_all!`, and mutating `client function`/`server function`), and neither on pure non-`Bool` functions/methods. `PascalCase` declarations and constructors take named arguments (except built-in single-payload wrappers/variants and text-bearing HTML elements).
5. **Explicit SQL vs. compute split:** `query` holds SQL-lowered relational chains only (rooted in `Table.all()` or `Table.in(scope)`); `derive` holds pure JS reactive compute only. `every` and unenforced `policy Query` are removed.
6. **Three effect verbs, truthful types, directional mutability (`<-`), and safe transactions:** Cross-boundary effects use three uniform prefixes—`run` (synced mutations in handlers and sub-seeds in seeds), `call` (suspending server actions), and `goto` (route transitions in handlers and `route` overlays: `when Route::Authenticated { goto Routes::WorkspaceHome }`). Foreign-key columns, `row.scope`, and `comp.entity` have type `Id<T>` (retiring out-of-band handle tainting); `spawn T(...)` returns the created row handle; `ensure T by [...] (...)` identifies the lookup key directly by columns (`[id]` or a `unique index [...]`); `Table.must_get(id)` replaces the one-off `!` token `Table.get!(id)`; `Result<T, E>` uses `Ok(v)` and `Error(e)` (replacing `Err(e)`); `server action` rolls back on `Error(...)` by default unless marked `return commit Error(...)`; `Viewer.required()` provides a guaranteed `User` inside `for Viewer`-only server actions; `stamped` columns cannot silently unwrap in `function`/`client function`; `server function` factors shared server-only helpers; immutable locals use `x = expr` while mutable locals and `client resource` field mutations use `x <- expr` (removing compound assignments `+=`..`%=`).
7. **Clean view, style, route, and migration boundaries:** Built-in HTML elements live in a dedicated view-element namespace (colliding only with `view` names, leaving `entity Table`, `Article`, `Form`, `Link`, `Code`, etc. free); inline view props cover layout geometry only (with named `layout: Layout::*` forbidden on `Column`/`Row`/`Wrap`/`Grid`), while all visual/typography styling lives in `style` with collision-free CSS layering (`@layer reset, layout, base, inline, state, print;`); `Color` unifies on `Color.rgb`/`rgba`/`hex` + `Color::*`; theme tokens move to `Theme.color.*`/`Theme.space.*`/`Theme.radius.*`/`Theme.font.*`; `route` uses `route "/path" to ViewName`, unifies all lifecycle overlays under `when Route::*` (`Route::Authenticated`, `Route::Unauthenticated`, `Route::Loading`, `Route::NotFound`, with `Loading` optional and `NotFound` optional on routes without entity/scope params), and uses `Routes::ViewName`; `label:` becomes `aria_label:` and `disabled:` is restricted to interactive/form controls; migration operators align with main Noon; all concrete compiler and documentation bugs exposed by prior grammar overlaps are resolved.

After this spec, a Noon program reads in one unified style (excerpt from `examples/screenplay.noon`):

```rust
scope Screenplay {
  title: String
  stamped updated_at: Instant
}

synced entity Block in Screenplay {
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant
  index [order_key, id]
}

synced entity Membership {
  screenplay: Id<Screenplay>
  user: Id<User>
  role: Role
  unique index [screenplay, user]
}

synced tag Archived on Screenplay

policy Screenplay {
  allow [Action::Read] for Viewer { user, s => member?(user, s) }
  allow [Action::Insert] for Viewer
  allow [Action::Update] for Viewer { user, s => can_edit?(user, s) }
  forbid [Action::Update, Action::Delete] for Any { s => s.has?(Archived) }
}

query OrderedBlocks(script: Screenplay) {
  Block.in(script).order { b => b.order_key }
}

derive ScriptMetrics(script: Screenplay) {
  (scenes: Scenes(script: script).length(), blocks: OrderedBlocks(script: script).length())
}

function next_order_key(blocks: [Block], current: Block) -> OrderKey {
  found <- false
  blocks.each { b =>
    if found { return OrderKey.between(current.order_key, b.order_key) }
    if b == current { found <- true }
  }
  OrderKey.after(current.order_key)
}

server action CheckHandle(handle: String) -> Bool reveals [User.banned] {
  match User.all().where { u => u.handle == handle }.first() {
    Some(u) { !u.banned }
    None    { false }
  }
}

server action Login(email: String, password: String) -> Result<User, AuthError> {
  norm = email.trim().to_lower()
  found = User.all().where { u => u.email == norm }.first()
  stored = found.map { u => u.password_hash }
  if !Password.verify?(password, stored) {
    if Some(u) = found {
      spawn AuditLog(id: Id.new(), actor: u, event: "login_failed", created_at: Instant.now())
    }
    return commit Error(AuthError::InvalidCredentials)
  }
  match found {
    Some(u) {
      spawn AuditLog(id: Id.new(), actor: u, event: "login", created_at: Instant.now())
      Session.create!(u)
      Ok(u)
    }
    None { Error(AuthError::InvalidCredentials) }
  }
}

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
  when State::Hover {
    bg: Theme.color.border
    ink: Theme.color.ink
  }
}

route "/login" to LoginPage {
  when Route::Authenticated { goto Routes::WorkspaceHome }
}

route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Unauthenticated { goto Routes::LoginPage }
  when Route::NotFound {
    P("Screenplay not found or access denied.")
  }
}

view ScriptWorkspace(script: Screenplay) {
  Main(layout: Layout::Column, width: Size::Fill, min_height: 100vh, style: Workspace) {
    Row(gap: Theme.space.sm, align: Align::Center) {
      if Some(me) = Viewer.current() {
        Span(me.display_name, style: MutedMeta)
      }
      if script.has?(Archived) {
        Span("Archived", style: Badge(tone: BadgeTone::Warning))
      }
      Button("Sign out", style: GhostButton, disabled: Logout.pending?(), on_click: {
        call Logout()
        goto Routes::LoginPage
      })
    }
  }
}
```

---

## How this serves `docs/principles.md`

- **Proven where it can be, checked everywhere else.** Every Lean-proved guarantee of Spec `0008` holds unchanged across the unified syntax, while removing unenforced `policy Query` eliminates a syntax form that looked authorized without being checked or proved.
- **Agents write, people review.** One block delimiter (`{ ... }`), a complete directional arrow triad (`x <- expr` for mutation, `{ x => ... }` for read-only block inputs, `->` strictly for return types), one conditional family (`if`/`else if`/`else` + `? :`), one pattern-matching form (`match`), explicit `()` on all callables and built-in calls, casing-aligned arguments, compiler-enforced `?`/`!` suffixes, and uniform `when` overlays across `style`, `theme`, and `route` reduce the rules an agent must memorize and let a human reviewer read control flow, mutability, and side effects without guessing.
- **Built in broad daylight.** `query` vs. `derive` makes SQL pushdown vs. JS compute unmistakable; `Id<T>` foreign keys match their runtime representation; `return commit Error(...)` makes error-path database commits visible; `run`/`call`/`goto` mark local/DB, network RPC, and browser navigation boundaries; `when Route::Authenticated { goto ... }` states route gate polarity plainly; `aria_label:` states screen-reader-only labeling explicitly; and `Theme.*` tokens cannot collide silently with local variables.
- **Observable and repeatable.** Moving newline handling into the parser, fixing CSS layering (`@layer reset, layout, base, inline, state, print;`), enforcing positional ordering on built-in methods, and fixing dimension lexing preserve byte-deterministic builds, certificates, CSS, and `noon drive` replays.
- **Errors teach.** Every removed `0.8` construct emits a one-line lowercase diagnostic with a concrete replacement hint, while foreign-idiom guards no longer reject valid `snake_case` local names.

One principle is worked against, and the design answers it: unifying the grammar breaks all `0.8` `.noon` source and migration files (`do ... end` → `{ ... }`, `|x|` → `{ x => ... }`, `def`/`case` → `function`/`match`, bare calls → `()`, FK columns → `Id<T>`, `query`/`derive` split, etc.). Before `1.0`, converging on one coherent syntax with zero redundant forms is worth a breaking minor version (`0.9.0`), and targeted diagnostics plus updated examples, tests, and `docs/language.md` make migration mechanical.

---

## Guarantees

| Claim | Status |
|---|---|
| All Lean-proved guarantees of Spec `0008` (policy SQL equivalence, JS decision equivalence, policy position coverage, route-load confinement, printed statement/DDL match, `OrderKey` model) hold for `0.9` programs | proved (Lean 4.35.0 kernel + `leanchecker`) |
| Server actions send `server` data to client-visible output only through `reveals` entries and built-in reveal points, including flows through `server function` and `Viewer.required()` | tested (`tests/fail/v08_*`, `v09_server_function_confinement`, `v09_viewer_required`) |
| Returning `Error(...)` from a `server action` rolls back all SQLite writes and discards pending `Session.*!` cookie headers and client row deltas; returning `commit Error(...)` commits writes, streams deltas, and emits session headers; traps and policy denials always roll back | tested (`v09_action_tx_rollback_and_commit`) |
| `Viewer.required()` compiles only in `server action`s whose policy allows `for Viewer` and has no `for Public` rule, and evaluates to the authenticated `User` row | tested (`tests/fail/v09_viewer_required_*`, `v09_viewer_required`) |
| Every removed `0.8` syntax form (`do`/`end`, `\|x\|`, `def`, `case`/`when` in matching, `unless`, `elsif`, `then`, postfix `if`/`unless`, `every`, view `when:`, `policy Query`, bare zero-arg calls/methods, `Table.get!`, `apply`, `navigate(...)`, `Color(r,g,b)`, `Routes.View`, `authenticated:`/`unauthenticated:`, `label:`, `+=`, flat overlays, comma-clause headers, `Table.where`, missing/misplaced `?` or `!` suffixes) is rejected with a one-line teaching diagnostic | tested (`tests/fail/v09_*`) |
| Built-in HTML view elements do not collide with user `entity`, `scope`, `component`, `tag`, `enum`, `struct`, `query`, `derive`, `mutation`, `server action`, `seed`, `style`, or `theme` names | tested (`v09_view_namespace_isolation`) |
| Inline layout geometry props never suffer alphabetical CSS cascade collisions against attached `style:` blocks (`@layer reset, layout, base, inline, state, print;` and unconditional duplicate rejection), `hide: true` overrides container `display:flex`/`display:grid`, within-`style` duplicate CSS property paths are rejected, and `Column`/`Row`/`Wrap`/`Grid` reject `layout:` | tested (`v09_css_layer_and_layout`, `tests/fail/v09_style_and_layout_*`) |
| Casing-aligned calling conventions (`snake_case` positional, `PascalCase` named) prevent argument-order mismatches in NIR lowering for all multi-argument built-ins (`OrderKey.between`, `Map.set!`, `String.slice`, `List.slice`) | tested (`v09_call_conventions`) |
| Parser-level newline handling handles `m.end`, `return if ...`, `TypeIdent <`, `if q.any?() { ... }` vs. `if xs.any? { x => x > 0 } { ... }`, `10% 3`, and `1_000px` without delimiter desync or invalid CSS emission | tested (`v09_lexer_parser_edge_cases`) |
| `List.push!`, `Map.set!`, and `Map.remove!` require `<-`-declared mutable local targets and statement position, and never panic in NIR lowering | tested (`tests/fail/v09_mutability_*`, `v09_mutability`) |
| `stamped` columns cannot silently unwrap to `T` when passed through `function` or `client function` | tested (`tests/fail/v09_stamped_boundary`) |
| `docs/language.md` matches the compiler's accepted keywords, view elements, style properties, view props, and migration operators | tested (`v09_doc_surface_parity` + full test suite) |
| SQLite, Node, V8, the Lean 4.35.0 kernel, the operating system, and hardware | assumed (as listed in `docs/guarantees.md`) |
| Machine-checked Lean proof of server-action confinement or server-action transaction rollback/commit | not claimed (compile-time check and runtime behavior are tested, not proved) |
| Timing, statement counts, and traps as channels for `server` data | not claimed |

---

## Foundational choices vs. deferrable details

### Foundational (locked in by this spec)

1. `{ ... }` is the sole block delimiter across Noon, and `{ params => ... }` is the sole parameterized block/closure form (`do`, `end`, `elsif`, `then`, `unless`, `every`, `case`, `def`, and `|x|` are removed; `match` and `function` are canonical; `when` is exclusively for `style`/`theme`/`route` overlays).
2. Declaration and clause headers use plain prepositions (`in`, `on`, `for`, `by`, `reveals`, `to`, `map_to`, `fill`, `using`) without commas or colons.
3. Boolean conditionals are strictly `if / else if / else { ... }` and `cond ? a : b`; single-pattern guards are `if Pat = expr { ... }` (no `else`); exhaustive multi-branch matching is `match expr { Pat { ... } _ { ... } }`.
4. Zero-parameter callable declarations, calls, methods, and built-in namespace calls require `()` (`Viewer.current()`, `Logout.pending?()`, `OrderKey.first()`, `Table.all()`, `Id.new()`, etc.); trailing-block-only methods omit empty `()` before `{ ... }`; stored fields, compile-time constants, types, unit variants, tags, styles, routes, and zero-arg view elements/views stay bare. Trailing `?` is required on read-only `Bool`-returning `snake_case` functions, predicates, and built-in methods; trailing `!` is required on state-mutating `snake_case` functions and built-in methods (`push!`, `set!`, `remove!`, `update!`, `add!`, `despawn!`, `clear!`, `Session.create!`/`revoke!`/`revoke_all!`, and mutating `client function`/`server function`); both are forbidden everywhere else.
5. Calling conventions follow identifier casing: `snake_case` callables and methods are positional-only (plus declared optional named flags); `PascalCase` callables and constructors are named-only (except built-in single-payload wrappers/variants and text-bearing built-in HTML elements).
6. `query` is strictly SQL-lowered relational chains; `derive` is strictly JS reactive compute; global/scoped roots are `Table.all()` and `Table.in(scope)`; `every` and `policy Query` are removed.
7. Cross-boundary effect verbs are `run` (mutations and sub-seeds), `call` (server actions), and `goto` (navigation in handlers and `route` overlays `when Route::Authenticated` / `when Route::Unauthenticated { goto Routes::... }`).
8. Foreign-key columns, `row.scope`, and `comp.entity` have type `Id<T>` in schemas and expressions; indexes are unnamed column lists (`index [...]` / `unique index [...]`); `spawn` returns the created row handle; `ensure T by [...] (...)` identifies the lookup key directly by columns outside the column-value list; `Table.must_get(id)` replaces `Table.get!(id)`.
9. `Result<T, E>` uses `Ok(v)` / `Error(e)` (reserving `Error` in place of `Err`); `server action` rolls back on `Error(...)` by default and commits on `return commit Error(...)`; `Viewer.required()` returns `User` in `for Viewer`-only server actions; `server function` factors server-only helpers; immutable locals use `x = expr` while mutable locals and `client resource` field mutations use `x <- expr`.
10. Built-in HTML elements occupy a separate view-element namespace (colliding only with `view` names); inline view props cover layout geometry only (with named `layout:`); visual/typography styling lives exclusively in `style`; `Theme.*` namespaces design tokens; `Color.rgb`/`rgba`/`hex` + `Color::*` unify colors; `Routes::ViewName` and `aria_label:` are the canonical route and accessibility forms.
11. Policy `forbid` requires explicit `for Any` (or `for Viewer`); list clauses use `[...]` uniformly; nested `when` overlays (`when State::*`, `when Media::Print`, `when Media::Dark`, `when Route::*`) live inside `style`, `theme`, and `route` blocks.

### Deferrable (not locked in by this spec)

- New HTML elements, forms, dialogs, tables, and keyboard shortcuts (Spec `0009`, which adopts this spec's syntax and view-element namespace).
- Bidirectional form bindings (`<=>` on `client resource` fields), kept lexically free.
- Client-side optimistic mutation execution, offline queues, and `client entity` persistence.
- File-private visibility (`private function`/`view`/`style`) or qualified multi-file module namespaces beyond flat `require`.
- Result propagation operator (`?`) or `Option.and_then` / `Result.map` combinators beyond `Option.map`.
- Mechanical source-migration CLI tool (`noon fmt` / `noon migrate-syntax`).
- Lean proof coverage for server-action confinement or transaction rollback semantics.

---

## What this spec must not preclude

1. **Draft Spec `0009` (media, forms, dialogs, tables, keyboard shortcuts, DOM event parity):**
   - Separating built-in HTML elements into the view-element namespace must let `0009` add `Table`, `Thead`, `Tbody`, `Tr`, `Th`, `Td`, `Dialog`, `KeyBind`, `Img`, `Select`, `SelectOption`, `Ul`, `Ol`, `Li`, `Code`, `Strong`, `Pre`, `Kbd`, and future HTML elements without stealing schema/entity/struct names.
   - Dropping view `when:` must leave `Dialog(open: Bool)` clean and unambiguous, and `KeyBind` conditionally mounted via `if cond { KeyBind(...) }`.
   - Keeping `on_*` handlers strictly `{ ... }` / `{ v => ... }` must accommodate `0009`'s `on_change`, `on_close`, and `on_press` uniformly.
   - Limiting positional `PascalCase` arguments to built-in single-payload wrappers/variants and text-bearing HTML elements must accommodate `0009`'s `Key::Char("j")` and new text-bearing elements (`SelectOption`, `Th`, `Td`, `Li`, `Pre`, `Kbd`, `Strong`, `Code`); removing positional tuples means `0009`'s `aspect_ratio:` uses a named tuple `(w: 4, h: 3)`.
   - Keeping `@layer reset, layout, base, inline, state, print;` / collision prevention must accommodate `0009`'s new `style` properties (`object_fit`, `aspect_ratio`, `overflow`, `white_space`) inside `style` without cascade regressions.
2. **Future module visibility and qualified namespaces:** Separating the view-element namespace and moving `Theme.*` / `Routes::*` out of ad-hoc lowercase/dot exceptions must not block adding `module::Item` or `private` declarations later.
3. **Future client-side optimistic mutations and offline sync:** Keeping `mutation` pure, deterministic, `Unit`-returning, and distinct from `server action` preserves client-side replayability; keeping `stamped` columns typed as `Stamped<T>` on the client preserves pending-vs-confirmed UI states.
4. **Future Lean proof expansion:** Keeping `query` strictly SQL-lowered, keeping `policy` rules pure and default-deny, keeping `forbid` explicit (`for Any` / `for Viewer`), and keeping `server function` confined to server authority preserve the exact IR invariants `proofs/` relies on and leave room to extend Lean certificates to server actions later.
5. **General first-class closures, `Result` combinators, or bidirectional bindings:** Adopting `<-`, `=>`, and `->` leaves `<=>` completely free and leaves room for additional combinators (`Option.and_then`, `Result.map`) without introducing a second lambda syntax.

---

## Detailed Design

### 1. Lexical structure, brace blocks, and parser-level newline handling

#### 1.1 Keywords

Noon `0.9` has **24 hard reserved keywords**:

```text
auth     break    derive   else      enum     false    function if
match    mutation next     policy    predicate require return   route
scope    struct   style    theme     true     view     when     while
```

- **Removed from `0.8` (8):** `case`, `def`, `do`, `end`, `elsif`, `every`, `then`, `unless`.
- **Added (2):** `function`, `match`.
- **Contextual keywords** (valid as lowercase locals, parameters, and columns):
  - Tier words: `synced`, `server`, `client`.
  - Declaration & body starters: `entity`, `component`, `tag`, `resource`, `query`, `page`, `seed`, `bootstrap`, `action`, `stamped`, `unique`, `index`, `allow`, `forbid`, `run`, `call`, `goto`, `spawn`, `ensure`, `commit`, `migration`, `backfill`.
  - Preposition clauses and `theme` section names: `in`, `on`, `for`, `by`, `reveals`, `to`, `map_to`, `fill`, `using`, `color`, `space`, `radius`, `font`, plus migration operator names (§7.4).
  - Named-flag / view-prop labels: `with`, `without`, `key`, `layout`, `desc`, `nulls`, `ignore_case`, `aria_label`, `disabled`, `submit`, `kind`, `value`, `placeholder`.
- **Hard-keyword named-argument / member carve-outs:** Only `scope` (as `row.scope`, `scope:` in `spawn`/`ensure`, and `index [scope, ...]`) and `style` (as `style:` on view elements) remain carved out in member/named-arg position. The `0.8` `.end` and `when:` carve-outs are deleted because `end` is no longer a keyword (`m.end` is an ordinary field) and view `when:` is removed.
- **Tokens removed / added & compiler-enforced `?` / `!` suffixes:**
  - `TokenKind::GetBang` (`get!`) is removed as a special token (`Table.get!(id)` is rejected during checking with a hint pointing to `Table.must_get(id)` because `!` strictly means "mutates state", never "may trap").
  - `TokenKind::LBrace` (`{`), `TokenKind::RBrace` (`}`), `TokenKind::FatArrow` (`=>`), and `TokenKind::LeftArrow` (`<-`) are added (`{`/`}` for blocks, `=>` for parameterized block headers, `<-` for mutable local declarations/reassignments and `client resource` field mutations).
  - Single `TokenKind::Pipe` (`|`) is no longer valid syntax (`||` remains logical OR); bare `|` emits a teaching diagnostic pointing to `{ x => ... }`.
  - Compound assignment tokens (`+=`, `-=`, `*=`, `/=`, `%=`) are removed with teaching diagnostics.
  - **Enforced effect-suffix triad (`?` / bare / `!`) on `snake_case` callables and methods:**
    - **Trailing `!` (mutates state):** Lexed on `snake_case` identifiers whenever `!` is not followed by `=` (`!=` remains inequality; prefix `!` remains logical NOT). Required on every state-mutating built-in method (`List.push!`, `Map.set!`, `Map.remove!`, `entity.update!`, `entity.add!`, `entity.remove!`, `entity.despawn!`, `ClientTag.clear!`, `Session.create!`, `Session.revoke!`, `Session.revoke_all!`) and on every `client function` or `server function` whose body directly or transitively mutates non-local state (`spawn`, `entity.update!`, `entity.add!`, `entity.remove!`, `entity.despawn!`, `ClientTag.clear!`, `Session.*!`, `ClientResource.field <- ...`, `run`, `call`, `goto`, or calling another `!` helper). Local mutable bindings (`x <- ...`) and in-place mutations on local collections (`List.push!`, `Map.set!`, `Map.remove!`) do not escape and never make a `function`, `client function`, or `server function` state-mutating. Mutation takes precedence over `?` (a mutating `client function`/`server function` returning `Bool` ends in `!`, never `?!`).
    - **Trailing `?` (read-only `Bool` question):** Required on every `predicate`, every read-only `function`/`client function`/`server function` whose return type is `Bool`, and every read-only built-in `Bool`-returning method (`entity.has?`, `map.has?`, `list.any?`, `list.all?`, `q.any?`, `Action.pending?`, `regex.match?`, `string.contains?`, `string.starts_with?`, `string.ends_with?`, `list.contains?`, `Password.verify?`). Ternary `?` requires whitespace after a `snake_case` identifier (`ok ? a : b`).
    - **Neither `?` nor `!`:** Guaranteed read-only non-`Bool` computation (`function`, read-only `client function`/`server function`, read-only methods).
    - **Closed positive rule:** Trailing `?` and `!` are valid **only** on `predicate`, `function`/`client function`/`server function` declarations/calls and the listed built-in methods; every other `Ident` ending in `?` or `!` (locals, parameters, closure/pattern bindings, columns, struct/resource/tuple/payload fields, and theme token names) and any `PascalCase` name (`server action`/`query`/`derive` returning `Bool` do not take `?`) is a compile error.
    - **Keyword and double-suffix lexing rules:** Hard reserved keywords never absorb a trailing `!` or `?` (`lookup_keyword` runs on the base word first, so `if!ok`, `return!ok`, `while!done`, and `true? 1 : 2` lex as keyword followed by `!` or `?`). Immediately adjacent compound/repeated suffixes (`?!`, `!?`, `!!`, `??`) emit a dedicated lexer error (for `?!`/`!?`, with hint ``mutating functions end in `!` only, never `?!` ``).
    - JS codegen (`src/emit/js.rs`) mangles both `?` and `!` in user `function`/`client function`/`server function`/`predicate` identifiers cleanly.

#### 1.2 Brace blocks (`{ ... }`) and directional closures (`{ params => ... }`)

Every construct with a body uses `{ ... }`:

- Declarations: `enum Name { ... }`, `struct Name { ... }`, `scope Name { ... }`, `synced entity Name [in Scope] { ... }`, `server entity Name { ... }`, `synced component Name on Target { ... }`, `server component Name on Target { ... }`, `client resource Name { ... }`, `policy Target { ... }`, `predicate name(...) { ... }`, `query Name(...) [-> Type] { ... }`, `derive Name(...) [-> Type] { ... }`, `function name(...) [-> Type] { ... }`, `client function name(...) [-> Type] { ... }`, `server function name(...) [-> Type] { ... }`, `mutation Name(...) { ... }`, `server action Name(...) [-> Type] [reveals [...]] { ... }`, `seed Name(...) [-> Type] { ... }`, `bootstrap seed Name(...) [-> Type] { ... }`, `theme Name { ... }`, `page Name { ... }`, `style Name[(...)] { ... }`, `route "/path" to ViewName[(...)] { ... }`, `view Name[(...)] { ... }`, `migration NNNN "<slug>" { ... }`.
- Nested sections & blocks: `theme` sections (`color { ... }`, `space { ... }`, `radius { ... }`, `font { ... }`), `theme` dark overlay (`when Media::Dark { color { ... } }`), `style` state/media overlays (`when State::Hover { ... }`, `when State::Hover, State::Focus { ... }`, `when Media::Print { ... }`), `route` overlays (`when Route::Authenticated { goto ... }`, `when Route::Unauthenticated { goto ... }`, `when Route::Loading { ... }`, `when Route::NotFound { ... }`), migration `backfill { ... }`.
- Control flow: `if cond { ... }`, `else if cond { ... }`, `else { ... }`, `if Pat = expr { ... }`, `match expr { Pat { ... } ... }`, `while cond { ... }`.
- Closures, policy rules, event handlers, and view element bodies:
  - Block with parameters: `{ a, b => ... }` (each parameter is a `snake_case` identifier or `_`; read-only; flows one-way into the body; `_` discards without binding, so multiple `_` parameters in one header or nested `{ _ => ... }` blocks never trigger duplicate or shadowing errors and `_` cannot be referenced in the body).
  - Block without parameters: `{ ... }`.
  - Used uniformly for relational chains (`.where { x => ... }`, `.order { x => ... }`, `.then_order { x => ... }`, `.join(T) { a, b => ... }`, `.select { x => ... }`), list/option combinators (`.each { x => ... }`, `.map { x => ... }`, `.filter { x => ... }`, `.any? { x => ... }`, `.all? { x => ... }`, `.group_by { x => ... }`, `.sort_by { x => ... }`), `policy` rule conditions (`allow [Action::Read] for Viewer { user, row => ... }`), view `.each(key: { x => x.id }) { x => ... }`, event handlers (`on_click: { ... }`, `on_input: { v => ... }`), migration `fill { r => ... }` / `using { r => ... }`, and view element bodies (`Main(...) { ... }`, `Column { ... }`).
- **Disambiguating trailing closures from statement bodies (`{` lookahead):** Every block-taking method (`.where`, `.order`, `.then_order`, `.join`, `.select`, `.each`, `.map`, `.filter`, `.any?`, `.all?`, `.group_by`, `.sort_by`) requires explicit `params =>` inside its block, and `=>` never appears anywhere else in Noon (`if`/`else`/`while`/`match` bodies never start with `Ident (, Ident)* =>`). In expression position, a `{` following a combinator method (or its `(...)` arguments) attaches as a trailing closure **only** when the tokens after `{` match `Ident (, Ident)* =>` (skipping newlines after `{`, after `,`, and before `=>`, where each `Ident` is a `snake_case` identifier or `_`). If empty `()` was written before `{ params => ... }` on any combinator method (`.each()`, `.map()`, `.where()`, `.any?()`, etc.), it still attaches as the trailing closure so the checker emits the empty-parens diagnostic. Any `{` not starting with `params =>` terminates the enclosing `if`/`while`/`match` header expression and opens its body (so `if script.has?(Archived) { ... }`, `if q.any?() { ... }`, `if xs.any? { x => x > 0 } { ... }`, and `if Some(u) = User.all().where { u => u.email == norm }.first() { ... }` all parse unambiguously). Outside header expressions, a combinator method followed by `{` without `params =>` reports a missing `params =>` diagnostic.
- Declarations that never have bodies take no braces: `require "rel/path"`, `auth User`, `synced tag Name on Target`, `client tag Name on Target`, and `allow` rules without a condition block. Every block-capable declaration—including `route` (`route "/about" to AboutPage {}`), `scope`, `entity`, and `view`—always takes `{ ... }` even when empty.
- Inside `{ ... }`, a single statement may appear on the same line (`{ return Error(E::Bad) }`, `{ v => LoginForm.email <- v }`), and multiple statements are separated by newlines. Semicolons remain illegal with a teaching hint.
- Empty `{}` is always an empty block (never a map literal; empty maps use `Map.empty()`).

#### 1.3 Parser-level newline handling (removing lexer `filter_newlines`)

`src/lexer.rs` emits raw `TokenKind::Newline` tokens verbatim. The lexer's `filter_newlines` pass, synthetic `Delim` stack, `starts_prefix_if_after`, and `type_angle_depth` counter are deleted entirely.

The parser consumes `Newline` tokens strictly according to syntactic position:

- **Inside `(...)` and `[...]`:** newlines are skipped freely between tokens (except inside nested `{ ... }` blocks within arguments, where newlines separate statements normally).
- **After line-continuing tokens in expression position:** newlines are skipped after binary operators (`+`, `-`, `*`, `/`, `%`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `&&`, `||`), `,`, `=`, `<-`, `->`, `=>`, `?`, and `:` (in ternary). Because `>` in generic type arguments (`Option<T>`) is parsed by `parse_type`, comparison `>` in expressions (`a >\n  b`) and generic closing `>` (`x: Option<T>\n  y = 1`) never interfere.
- **Before continuation tokens in expression position:** a newline does **not** terminate an expression when the next non-newline token is `.`, `?`, or `:` (in ternary).
- **Declaration headers:** a newline is allowed before `reveals [...]` and before `{` on multi-line `server action` headers (e.g., `server action Foo(...) -> Bool\n  reveals [X]\n{ ... }`), and `{` otherwise sits on the same line as its header or closing `)`.
- **Statement boundaries:** a newline terminates a statement inside `{ ... }` and at top level. `return` followed immediately by a newline returns `Unit`; an unreachable statement following `return`/`break`/`next` or an unused non-`Unit` pure expression statement in non-final position (such as `x = a\n  - b`) is a compile error, preventing silent ASI-style misparses.

#### 1.4 Dimension literals and `%`

- **Supported units (9):** `px`, `pt`, `in`, `rem`, `em`, `ch`, `vh`, `vw`, `%`.
- **Underscore stripping:** Numeric underscores in dimensions (`1_000px`) are stripped when constructing the emitted CSS value (`1000px`), never copied verbatim into CSS.
- **Parser-level `%` fusion:** The lexer emits `%` as `TokenKind::Percent` everywhere (never `TokenKind::Dim("%")`). The parser enables an `allow_percent_dim` mode **only** while parsing `theme` `space`/`radius` entries, `page` `pad:` values, `style` property values (where arithmetic `%` cannot occur because style parameters are strictly `Bool` or unit `enum`), and the six dimension-accepting view layout props (`width:`, `height:`, `min_height:`, `max_width:`, `pad:`, `gap:`). In that mode, `parse_primary` fuses an `Int` or `Float` token immediately adjacent (`num.span.end == pct.span.start`) to `TokenKind::Percent` into `ExprKind::Dim` (handling bare `50%`, `wide ? 100% : 50%`, and `(x: 10%, y: 5%)`). Everywhere else—including `disabled:`, text arguments, and `"#{...}"` string interpolations inside view props—`allow_percent_dim` is `false`, so `10 % 3`, `10%3`, `10% 3`, `10% -3`, and `10%\n3` all parse unambiguously as modulo.

#### 1.5 Safe foreign-idiom teaching guards

Foreign-idiom hints (`//`, `/* */`, `;`, `fn`, `class`, `let`, `var`, `const`, `===`, `!==`, `and`, `or`, `not`, `case`, `def`, `continue`, `import`/`use`/`include`/`mod`, `do`/`end`, `unless`, `elsif`, `when:`, `get!`) must **never** reject valid `snake_case` local, parameter, or column names:

- `not` triggers the `!` hint only when followed on the same line by an operand-starting token (`Ident`, `TypeIdent`, `ConstIdent`, `Int`, `Float`, `String`, `LParen`, `True`, `False`, `Bang`) and not preceded by a value token (`not = true`, `return not`, and `if not { ... }` all parse as identifier `not`).
- `case` triggers the `match` hint only when followed on the same line by an expression starter (`Ident`, `TypeIdent`, `ConstIdent`, `Int`, `Float`, `String`, `True`, `False`, `LParen`, `Bang`, `Minus`)—never when followed by `=`, `:`, `.`, `(`, `[`, `]`, `?`, `,`, `)`, `}`, `Newline`, or binary operators—so `case = 1`, `case[0]`, `case ? a : b`, and `return case` all parse cleanly.
- `def` and `fn` trigger the `function` hint only at top-level declaration position (or after `client` / `server` at top level); inside bodies, `def` and `fn` are ordinary `snake_case` identifiers.
- Bare `continue` parses as `ExprKind::Var("continue")`; if unresolved during typechecking inside a loop body, emit the `use next instead of continue` hint (outside a loop body, emit the standard unknown-variable error).
- The same resolver-level rule applies to `exists(...)`, `update`, `despawn`, `add`, `remove`, `clear` when they could otherwise shadow a user `function` or local.

---

### 2. Conditionals, single-pattern guards, `match`, and `Option.map`

#### 2.1 Boolean conditionals

Noon `0.9` has exactly **two** boolean conditional forms:

1. **Block `if / else if / else`:**
   ```rust
   if cond1 {
     ...
   } else if cond2 {
     ...
   } else {
     ...
   }
   ```
   Valid in functions, mutations, server actions, seeds, backfills, derives, views, and `style` blocks (§8.2). `cond` must have type `Bool`. In expression position, `else` is required and all branches must unify to the same type.
2. **Inline ternary `cond ? a : b`:**
   Right-associative value expression, valid in logic, view props, `style` props, and migration `fill`/`using` expressions.

**Removed:** `unless`, inline `if cond then a else b end`, inline `unless ... then`, postfix `stmt if cond` / `stmt unless cond`, and view element/child-view `when: <Bool>`.

#### 2.2 Single-pattern guard (`if Pat = expr { ... }`)

```rust
if Some(me) = Viewer.current() {
  Span(me.display_name, style: MutedMeta)
}

if Some(_) = existing {
  return Error(AuthError::EmailTaken)
}

if Stamped::Confirmed(ts) = script.updated_at {
  Span(format_instant(ts), style: MutedMeta)
}
```

- Valid as a statement in logic blocks (functions, mutations, server actions, seeds, backfills, handlers, derives) and in `view` bodies.
- Accepts any refutable pattern valid in `match` (`Some(x)`, `Ok(v)`, `Error(e)`, `Stamped::Pending`, `Stamped::Confirmed(v)`, user `Enum::Variant(...)`, literals; `_` is allowed inside payload patterns such as `Some(_)`, not as the top-level pattern).
- **Parsing:** Because `=` is never an expression operator in Noon, `if` checks whether the prefix after `if` is a pattern immediately followed by single `=` (`TokenKind::Eq`, not `==`); if so, it parses `if Pat = expr { ... }`, otherwise it parses boolean `if cond { ... }`.
- **Statement-only:** `if Pat = expr { ... }` has type `Unit` and is rejected in value-returning expression position (use `match` or `Option.map` instead).
- **Strictly forbids `else` / `else if`:** attaching `else` to `if Pat = expr { ... }` is a compile error with hint ``use `match` for multi-branch pattern matching``.
- **Irrefutable pattern / accidental `=`:** `if x = expr { ... }` is rejected with hint ``use `x = expr` to bind a local, or `==` to compare``; top-level `if _ = expr { ... }` is rejected with hint `` `_` always matches; omit `if _ =` ``.
- Bindings introduced by `Pat` are read-only and scoped to the `{ ... }` body (standard no-shadowing and unused-binding rules apply).
- Inside `server action` confinement analysis (`src/check/confine.rs`), if `expr` is secret, the body runs under a secret control-flow context identically to `match expr`.

#### 2.3 Exhaustive `match`

```rust
match err {
  AuthError::InvalidCredentials { "Invalid email or password." }
  AuthError::EmailTaken { "An account with that email already exists." }
  AuthError::PasswordTooShort, AuthError::PasswordTooLong { "Invalid length." }
}

match kind {
  BlockKind::SceneHeading { BlockKind::Action }
  BlockKind::Character, BlockKind::Parenthetical { BlockKind::Dialogue }
  BlockKind::Transition { BlockKind::SceneHeading }
  _ { kind }
}
```

- Every arm uses bare `Pat1, Pat2 { ... }` (no `when`, no `then`, no `=>`). Because each arm ends in `}`, newlines between arms are optional (allowing both multi-line arms and compact single-line `match r.kind { Kind::A { 1 } _ { 0 } }`).
- Catch-all arms use the wildcard pattern `_ { ... }` (there is no `else` arm inside `match`; writing `else { ... }` inside `match`—in logic, views, `style`, or migrations—emits a teaching hint pointing to `_ { ... }`).
- Valid in logic, views, `style` blocks (over unit-`enum` style parameters), and migration `fill`/`using` expressions.
- Exhaustiveness rules are unchanged (and `Unit` remains valid as `Ok(Unit)` in expressions and matched as `Ok(_)` in patterns).

#### 2.4 `Option.map`

- `opt.map { x => expr } -> Option<U>` transforms `Some(v)` to `Some(expr)` and `None` to `None`.
- Pure and non-mutating; rejects `U = Option<_>` (nested `Option`) and `U = Unit` (`Option<Unit>`) per Section 2 of `docs/language.md`.
- Valid in all expression contexts where `Option` is valid (including views, derives, functions, mutations, server actions, seeds, backfills). Not lowered to SQL in `policy` or migration `fill`/`using`.
- Confinement: if `opt` is secret, `x` is secret and the block runs under a secret context, so the result is secret.

---

### 3. Calling conventions and explicit `()`

#### 3.1 Complete bare vs. `()` classification

| Category | Spelling | Examples |
|---|---|---|
| **Callable declarations** (`function`, `client function`, `server function`, `predicate`, `query`, `derive`, `mutation`, `server action`, `seed`, `bootstrap seed`) | **`()` required** even with 0 params | `function default_role() -> Role { ... }`, `query AllScreenplays() { ... }`, `server action Logout() { ... }`, `seed DemoUsers() { ... }` |
| **Callable invocations** (`function`, `client function`, `server function`, `predicate`, `query`, `derive`, `run Mutation`, `call Action`, `run Seed`) | **`()` required** | `default_role()`, `AllScreenplays()`, `run ClearAll()`, `call Logout()`, `run DemoUsers()` |
| **All zero-arg methods & built-in namespace calls** (including `.length()`, conversions, collection accessors, and ambient/reactive queries) | **`()` required** | `s.trim()`, `s.to_lower()`, `s.to_upper()`, `s.parse_int()`, `s.parse_float()`, `s.length()`, `xs.length()`, `xs.first()`, `xs.last()`, `m.length()`, `m.keys()`, `m.values()`, `m.entries()`, `Map.empty()`, `n.abs()`, `n.to_f()`, `f.abs()`, `f.to_i()`, `f.floor()`, `f.ceil()`, `f.round()`, `t.to_ms()`, `v.to_s()`, `q.count()`, `q.any?()`, `q.first()`, `Id.new()`, `Instant.now()`, `OrderKey.first()`, `Session.revoke!()`, `Viewer.current()`, `Viewer.required()`, `Logout.pending?()`, `target.despawn!()`, `Selected.clear!()`, `Table.all()` |
| **Defaulted value constructors** (`Struct`, `Component`, payload `Enum::Variant`) | **`()` required** | `Config()`, `entity.add!(BeatNote())`, `Status::Timeout()` |
| **Trailing-block-only methods** (no non-block args) | **Omit `()` before `{ ... }`** | `xs.each { x => ... }`, `xs.map { x => ... }`, `q.where { u => ... }`, `q.order { b => ... }`, `opt.map { u => ... }` |
| **Trailing-block methods with args** | **`(...)` before `{ ... }`** | `xs.each(key: { x => x.id }) { x => ... }`, `q.order(desc: true) { b => ... }`, `q.join(User) { m, u => ... }` |
| **Stored fields & design tokens** | **Bare (no `()`)** | `block.text`, `row.id`, `row.scope`, `comp.entity`, `stats.scenes`, `LoginForm.email`, `Theme.color.bg`, `m.start`, `m.end`, `m.text` |
| **Compile-time constants & prelude unit values** | **Bare (no `()`)** | `MAX_PAGES`, `Unit`, `None` |
| **Types, unit enum variants, tags, styles, routes, zero-param `view` decls/calls, zero-arg view elements** | **Bare (no `()`)** | `Role::Owner`, `Archived`, `style Workspace { ... }`, `style: Workspace`, `Routes::LoginPage`, `view LoginPage { ... }`, `LoginPage`, `Spacer`, `Column { ... }` |

- Writing bare `foo` for a zero-arg callable or built-in call (`function`, `query`, `derive`, `mutation`, `server action`, `seed`, method, `Viewer.current`, `Logout.pending?`, `OrderKey.first`, `Table.all`, `Id.new`, etc.) is a compile error with hint ``add `()` to call `...` ``.
- Writing `()` on a bare item (`view LoginPage()`, `style Workspace()`, `Role::Owner()`, `Spacer()`, `Column() { ... }`, `Routes::LoginPage()`, `xs.each() { x => ... }`) is a compile error with hint naming the bare form.
- Because zero-arg calls always carry `()`, a local variable `foo` never collides with calling `foo()`; local-vs-`function` shadowing diagnostics for bare `foo` are no longer needed.

#### 3.2 Positional vs. named arguments (casing-aligned)

1. **`snake_case` functions and methods → positional-only** (plus declared optional named flags):
   - User `function`, `client function`, `server function`, `predicate`: strictly positional arguments in parameter order. Named arguments on these calls are compile errors.
   - All built-in methods and static factories (except `entity.update!` below and declared optional flags)—including `String.slice`, `String.index_of`, `String.split`, `String.replace`, `String.contains?`, `String.starts_with?`, `String.ends_with?`, `List.slice`, `List.push!`, `List.contains?`, `List.join`, `Map.get`, `Map.set!`, `Map.remove!`, `Map.has?`, `Regex.match?`, `Regex.find`, `Regex.find_all`, `Regex.replace`, `RegexMatch.group`, `.offset`, `.limit`, `.join`, `OrderKey.after`, `OrderKey.before`, `OrderKey.between`, `Int.min`, `Int.max`, `Float.min`, `Float.max`, `Table.get`, `Table.must_get`, `entity.add!`, `entity.remove!`, `entity.has?`, `entity.get`, `Option.unwrap_or`, `Password.hash`, `Password.verify?`, `Session.create!`, `Session.revoke_all!`, `Color.rgb`, `Color.rgba`, `Color.hex`, `Id.named`: strictly positional arguments.
   - Methods with declared optional named flags take positional required args first, then optional named flags only: `Regex.compile(pattern, ignore_case: Bool)`, `Table.in(scope, with: [...], without: [...])`, `Table.all(with: [...], without: [...])`, `.order(desc: Bool, nulls: Nulls::*)`, `.then_order(desc: Bool, nulls: Nulls::*)`, `.sort_by(desc: Bool, nulls: Nulls::*)`, `.each(key: { x => ... })`.
2. **`PascalCase` declarations/constructors and table-record writes (`spawn`, `ensure`, `.update!`) → named-only:**
   - `Struct`, `Component`, payload `Enum::Variant`, `spawn`, `ensure`, `.update!`, `query`, `derive`, `run Mutation`, `call ServerAction`, `run Seed`, child `view`, `style`, `Routes::ViewName`: every parameter is passed by name (`OrderedBlocks(script: script)`, `run ArchiveScreenplay(script: script)`, `Badge(tone: BadgeTone::Warning)`, `Routes::ScriptWorkspace(script: created)`). Positional arguments on these calls are compile errors with a hint showing the parameter name.
3. **Exactly two categories of positional `PascalCase` exceptions (never extended to user-defined types):**
   - Built-in single-payload wrappers and built-in single-payload compile-time variants: `Some(v)`, `Ok(v)`, `Error(e)`, `Stamped::Confirmed(v)` (leaving room for future built-in single-payload variants such as `0009`'s `Key::Char("j")`). `Error` replaces `Err` as the `Result<T, E>` error constructor and pattern (reserving `Error` in `is_reserved_pascal_name` in place of `Err`; writing `Err(...)` emits a teaching hint pointing to `Error(...)`).
   - Text-bearing built-in HTML view elements: `H1`..`H6`, `P`, `Span`, `Button`, `Link` in `0.9` (and future text-bearing HTML elements such as `0009`'s `SelectOption`, `Th`, `Td`, `Li`, `Pre`, `Kbd`, `Strong`, `Code`), which accept a single positional `String` text argument (mutually exclusive with `{ ... }`) followed by named props.
4. **Canonical argument lowering (`src/nir_lower.rs`):** Every multi-argument built-in is positional-only (closing the `OrderKey.between`, `Map.set!`, and `.slice` argument-swapping bugs), and every named-argument callable resolves arguments through one shared `ordered_args` helper before NIR lowering.

---

### 4. Queries, derives, and removal of `every` and `policy Query`

#### 4.1 `query` — SQL-lowered relational chains only

```rust
query AllScreenplays() {
  Screenplay.all()
}

query OrderedBlocks(script: Screenplay) {
  Block.in(script).order { b => b.order_key }
}

query Scenes(script: Screenplay) {
  OrderedBlocks(script: script).where { b => b.kind == BlockKind::SceneHeading }
}
```

- A `query` body consists of a **single SQL-lowered relational chain expression** rooted in `Table.all(...)`, `Table.in(scope, ...)`, or an upstream `query` call (`QueryName(...)`). Non-relational bodies (local variable bindings, `.length()`, `client resource` reads, and all `client tag` reads—including inside `with:`/`without:`) are compile errors with hint ``use `derive` for pure reactive computations`` (or ``filter by `client tag` in a `derive` using `.filter { x => x.has?(Tag) }` `` for `client tag`s in `with:`/`without:`).
- Every `query` compiles to route-coalesced SQL slices (including scalar `SELECT COUNT(*)` for `.count()`), is chainable by downstream `query`s, is governed by the Lean-proved policies of the tables/components it reads, and is callable from `view`, `derive`, `server action`, `server function`, and `seed` (except `seed` rejects queries that read `Viewer.current()`).
- Zero-N+1 checks apply uniformly to all `query` calls inside `.each` and list combinators in views.
- `stamped` columns read inside a `query` chain have their confirmed SQL type `T`.

#### 4.2 `derive` — pure reactive compute only

```rust
derive ScriptMetrics(script: Screenplay) {
  blocks = OrderedBlocks(script: script)
  scenes = Scenes(script: script)
  (scenes: scenes.length(), blocks: blocks.length())
}
```

- A `derive` is strictly a client/SSR pure reactive computation over `query`s, other `derive`s, `client tag`s, `client resource`s, `Action.pending?()`, and `Viewer.current()`.
- A `derive` cannot start a raw `Table.all()`/`Table.in()` relational chain directly (extract a `query` instead), cannot be chained with `.where`/`.order`/`.join`, and cannot be called from `server action`, `server function`, or `seed`.
- `stamped` columns read on synced rows inside a `derive` always have type `Stamped<T>`.
- The `query` + `derive` dependency graph remains a DAG (cycles are compile errors).

#### 4.3 Uniform relational chain roots and terminals

- **Global table root:** `Table.all()` or `Table.all(with: [...], without: [...])`. Direct `Table.where`, `Table.any?`, and `Table.count` are compile errors with hint ``start the chain with `Table.all()` ``.
- **Scoped table root:** `Table.in(scope)` or `Table.in(scope, with: [...], without: [...])` (global `.all()` on a scoped table remains allowed only in `policy`, `predicate`, `seed`, and migration `backfill`).
- **Relational `.any?()`:** Always bare terminal `.any?()` (filter with `.where { x => ... }` first; block form `.any? { x => ... }` is reserved for lists `[T]`).
- **Component iteration:** Entities with components are queried via `Table.in(scope, with: [Comp])` (or `Table.all(with: [Comp])`) in a `query` and read via `row.get(Comp)` inside `.each { row => ... }` (which coalesces `Comp` into the route SQL slice via `LEFT JOIN` with zero N+1).

#### 4.4 Removed constructs

- **`every` statement and keyword:** Removed. `every Entity ...` produces a teaching diagnostic pointing to `query` + `.each { e => ... }`.
- **Standalone `policy QueryName`:** Removed (it was never lowered, emitted, planned, or proved). Attempting `policy Q` where `Q` is a `query` is a compile error with hint ``queries inherit the policies of the tables they read; declare policies on those tables instead``.

---

### 5. Foreign keys (`Id<T>`), `spawn`, `ensure`, effect verbs, and `must_get`

#### 5.1 Foreign-key columns typed as `Id<T>`

```rust
synced entity Membership {
  screenplay: Id<Screenplay>
  user: Id<User>
  role: Role
  unique index [screenplay, user]
}
```

- Reference columns on `scope`, `entity`, and `component` tables are declared with `Id<Target>` or `Option<Id<Target>>` (where `Target` is a `scope` or `entity` table). Writing a bare table name (`user: User`, `author: Option<User>`) as a column type is a compile error with hint ``use `Id<User>` for a foreign-key column``.
- SQLite DDL generation is unchanged (`"user" TEXT NOT NULL REFERENCES "user"("id")`).
- Reading `m.user` produces `Id<User>` directly (no `.id` needed for `User.must_get(m.user)` or `User.get(m.user)`).
- Reading `row.scope` on a scoped entity produces `Id<Scope>`, and reading `comp.entity` on a component produces `Id<Target>` (where `Target` is the component's `on` table), retiring all special row-handle rules (`Screenplay.must_get(block.scope)` and `Block.must_get(note.entity)` fetch the parent row; NIR lowers `comp.entity` directly to the component's `entity_id`).
- The `handle_spans` and `LocalBinding.handle` taint-tracking code (`src/check/expr.rs:249-386`) is deleted.
- **Exact `Id<T>` ↔ `T` coercion boundary (strictly closed list):**
  1. Identity equality `==` / `!=`: `Entity == Id<Entity>` and `Scope == Id<Scope>` remain symmetrically allowed.
  2. FK writes: `spawn`, `ensure`, and `.update!` accept either `Id<T>` or a loaded `T` row for `Id<T>` columns and `scope:`.
  3. Entity write and session receivers/arguments: `.update!`, `.despawn!()`, `.add!`, `.remove!`, `Session.create!`, and `Session.revoke_all!` accept either a loaded `T` row or `Id<T>`.
  4. Relational `.in(scope)`: accepts either a loaded `Scope` row or `Id<Scope>`.
  5. Wire boundaries: `run Mutation(...)`, `call ServerAction(...)`, and `Routes::View(...)` accept either `T` or `Id<T>` for `T`-typed parameters (marshaling the ID on the wire and resolving the row on the server with `Action::Read`).
  6. **Forbidden everywhere else:** `Table.get(id)` / `Table.must_get(id)` require `Id<T>` (not `T`), and `function`, `client function`, `server function`, `predicate`, `query`, `derive`, `view`, and `seed` parameters typed `u: User` require a loaded `User` row and reject `Id<User>` (closing the `check_fk_compatible` soundness leak in `check_call_args_against`).

#### 5.2 `spawn` returns the created row handle

- `spawn Table(id: ..., ...)` is an **expression** returning `Table` (valid both as a standalone statement and bound to a local: `created = spawn User(id: Id.new(), ...)`).
- Eliminates the redundant `uid = Id.new(); spawn User(id: uid, ...); created = User.must_get(uid)` pattern and its extra `SELECT` statement in `noon plan`.
- Runtime lowering constructs the row handle directly from the inserted column values (plus any server-assigned `stamped` instant for the request's transaction instant) with zero extra SQL `SELECT`.
- In `server action` confinement analysis, if `spawn` runs on a `server` table or under a secret condition, the returned handle carries the secret label for its origin/fields as defined in `0008`.
- Both `spawn` and `ensure` are effectful expressions: they may appear as standalone statements—including as the final statement of a `Unit`-returning `mutation`, `server action`, `server function`, `seed`, or `backfill`—without `_ =` and without causing a return-type mismatch against `Unit`.
- Inside a `mutation`, the row handle returned by `spawn` obeys `mutation`'s existing ban on reading `stamped` and `server` columns.

#### 5.3 `ensure` preposition clause (`by [...]`)

```rust
alice = ensure User by [email] (
  email: "alice@example.com",
  display_name: "Alice",
  password_hash: alice_hash,
)

script = ensure Screenplay by [id] (
  id: Id.named("high-noon"),
  title: "High Noon",
)
```

- `by [id]` or `by [col1, col2, ...]` sits between the table name and `(...)`, matching either `[id]` or the exact ordered column list of a declared `unique index [...]` on `Table`—separating the lookup key from column values, eliminating collisions with user columns named `by`, and making lookup keys self-documenting without throwaway index names.
- Writing `ensure T(by: ...)`, `ensure T, by: ...`, or `ensure T by bare_name (...)` emits a teaching diagnostic pointing to `ensure T by [...] (...)`.

#### 5.4 Three cross-boundary effect verbs (`run`, `call`, `goto`)

- **`run MutationName(...)`** (in event handlers and `client function`): statement-only fire-and-forget synced write.
- **`run SeedName(...)`** (in `seed` and `bootstrap seed`, replacing `apply`): expression-valued sub-seed invocation in the same SQLite transaction (`users = run DemoUsers()`).
- **Parsing `run`:** `run TypeIdent(...)` parses uniformly in expression position (`parse_primary`, alongside `call`, `spawn`, and `ensure`); the checker resolves the target and enforces statement-only `Unit` semantics for `mutation` (rejecting `run Mutation(...)` in value position) and expression-valued return semantics for `seed`/`bootstrap seed`.
- **`call ServerActionName(...)`** (in event handlers and `client function`): expression-valued suspending server RPC (must-use when `Result<T, E>`).
- **`goto <RouteTarget>`** (in event handlers and `client function`, replacing `navigate(...)`; restricted to `goto Routes::Target` in `route` auth guards): statement-only client route transition (runs after every prior request in the handler has its reply). In statement position, contextual `goto` starts a navigation statement whenever followed on the same line by an expression starter other than `(` immediately adjacent with no space (`goto(x)` remains a function call; `goto = 1`, `goto.foo()`, and bare `goto` at statement end remain ordinary identifiers), and accepts any `RouteTarget` expression (`goto Routes::LoginPage`, `goto Routes::ScriptWorkspace(script: created)`, `goto dest`).

#### 5.5 `Table.must_get(id)` replaces `Table.get!(id)`

- `Table.get(id) -> Option<Table>` (returns `None` on missing or denied).
- `Table.must_get(id) -> Table` (aborts transaction with `NotFound` on missing or denied).
- `Table.get!(id)` is rejected during checking with a teaching hint pointing to `Table.must_get(id)` (`!` denotes state mutation, never trapping reads).

---

### 6. Server action transactions, `Viewer.required()`, `stamped` soundness, `server function`, and `<-` mutability

#### 6.1 `server action` transaction rollback by default + `return commit Error(...)`

- Every `server action` opens `BEGIN IMMEDIATE` lazily on its first database write.
- **Default behavior:**
  - Returning `Ok(...)` (or completing a `Unit`-returning action normally) executes `COMMIT`, streams synced row deltas (`reply`) when the session did not change, and emits any `Session.*!` `Set-Cookie` / `Clear-Site-Data` headers and `session_changed` flag.
  - Returning `Error(...)` without `commit` executes **`ROLLBACK`** (if a transaction is open) and **discards** all pending synced row deltas (`reply`), `session_changed`, and `Session.*!` HTTP `Set-Cookie`/`Clear-Site-Data` effects, returning `{ status: "ok", value: Error(...) }` with no side effects.
  - Traps, policy denials, and SQLite constraint errors execute **`ROLLBACK`** and discard all pending deltas and session effects.
- **Explicit commit on error (`return commit Error(...)`):**
  - Inside a `server action` whose return type is `Result<T, E>`, `return commit Error(<expr>)` (syntactically requiring an `Error(...)` constructor directly after `commit`, so every error-path commit is unmistakable to a reviewer) executes `COMMIT` before returning `Error(...)` to the client, streaming synced row deltas and applying any `Session.*!` effects identically to `Ok(...)`.
  - Using `return commit` outside a `Result`-returning `server action` (including inside `server function`), on a non-`Error(...)` expression (such as `Ok(...)` or a `Result` variable), or without leading `return` is a compile error with an explanatory hint.
  - Confinement analysis (`src/check/confine.rs`) treats `return commit Error(...)` identically to `return Error(...)` for `result_sink` and `exit_taint` (and writes committed by `return commit Error(...)` remain client-visible sinks).

#### 6.2 `Viewer.required()` in `for Viewer`-only `server action`s

- `Viewer.current()` retains type `Option<User>` uniformly in every context where it is allowed (views, derives, queries, handlers, `client function`, `server function`, and `server action`s).
- `Viewer.required() -> User` is a built-in zero-arg method valid **only** directly inside a `server action` body (not inside `server function`, so the check is strictly local against that action's `policy`) whose top-level `policy` contains at least one `allow [Action::Call] for Viewer` rule and **no** `for Public` rule.
- Calling `Viewer.required()` in a `server action` that allows `for Public`, or outside a `server action`, is a compile error with hint naming `Viewer.current()` or the action's `policy`.
- Because `Action::Call` runs before the action body and verifies the session row, `Viewer.required()` incurs zero extra SQL statements and returns the already-loaded `User` row (including its `server` columns, which carry the same secret confinement labels as `Viewer.current()`).

#### 6.3 Closing the `stamped` column unwrap loophole

- Reading a `stamped` column on a synced row directly inside a shared `function` or `client function` is a **compile error** with hint ``pass the `Stamped<T>` or confirmed `T` value as a parameter instead of reading a `stamped` column inside `function`/`client function` ``.
- Exact `stamped` column typing across all contexts:
  - `view`, `derive`, event handlers: `Stamped<T>` (explicitly documented in `docs/language.md`).
  - `query`, `policy`, `predicate`, `server action`, `server function`, `seed`, `bootstrap seed`, migration `backfill`: confirmed `T`.
  - `mutation`, `function`, `client function`: compile error (prevents client calls from silently unwrapping pending `Stamped<T>` values).

#### 6.4 `server function`

```rust
server function record_audit!(actor: Id<User>, event: String) {
  spawn AuditLog(id: Id.new(), actor: actor, event: event, created_at: Instant.now())
}
```

- `server function name(params...) [-> Type] { ... }` is a `snake_case` server-authority helper callable exclusively from `server action`, `server function`, `seed`, and `bootstrap seed` (not from `view`, `derive`, `query`, `function`, `client function`, `mutation`, `policy`, `predicate`, or migration `backfill`, which runs against intermediate schemas $S_i$). Per §1.1, a `server function` that mutates state (writes DB or calls `Session.*!` or another `!` helper) must end in `!`; a read-only `server function` must not end in `!` (and must end in `?` if returning `Bool`).
- Allowed capabilities: reading/writing `server` and `synced` tables/columns (bypassing table policies), `query` calls, `Id.new()`, `Instant.now()`, `while`, `Viewer.current()`, `Password.*`, and `Session.*!`. Seed-only `ensure`/`Id.named` and action-local `Viewer.required()`/`return commit` are forbidden inside `server function`.
- Caller capability and DAG checks propagate transitively across `server function` calls: both crypto calls (`Password.hash`/`Password.verify?`) and write/session effects (DB writes, `Session.*!`) inside a `server function` participate in the caller's crypto-before-write check (so writing via a `server function` before hashing/verifying fails, just as hashing/verifying inside a `server function` after a write fails); calling a `server function` that uses `Session.*!`, `Password.verify?`, or `Viewer.current()` (directly or through a `query`) from `seed`/`bootstrap seed`, or `.despawn!()`/`Password.hash` from `bootstrap seed`, is rejected statically. Direct or mutual recursion among `server function`s that perform database reads/writes, `Password.*`, or `Session.*!` is a compile error (keeping statement counts and crypto-before-write analysis exact and acyclic); pure-compute recursion is allowed in `function`.
- Confinement analysis (`src/check/confine.rs`) analyzes `server function` per call site with argument labels, propagating secret reads, `Password.verify?` reveal points, and synced/session sinks into the calling `server action`'s `reveals` check. `noon plan` propagates every `server function`'s SQL statements, `writes:`, and `routes:` into the calling `server action`.

#### 6.5 Directional mutability (`<-`) and removal of compound assignments

- `x = expr` (or `x: Type = expr`) declares an **immutable** local binding. Reassigning an immutable local (`x = expr2` or `x <- expr2`) is a compile error with hint ``declare `x` with `x <- ...` to mutate it``.
- `x <- expr` (or `x: Type <- expr`) declares a **mutable** local binding (when `x` is not yet bound in scope) and mutates an existing mutable local (when `x` is already bound via `<-`). A mutable local may also be mutated in place via statement-only collection methods (`xs.push!(v)`, `m.set!(k, v)`, `m.remove!(k)`).
- Writing `x = expr2` when `x` is already bound via `<-` is a compile error with hint ``use `x <- ...` to reassign mutable local `x` `` (so `=` only ever introduces an immutable binding or default value, and `<-` is the sole mutation arrow).
- Mutating a `client resource` field also uses `<-` (`LoginForm.email <- v`, `LoginForm.error <- None`); writing `LoginForm.email = v` emits a teaching hint pointing to `<-`.
- Declaring a local with `<-` and never subsequently reassigning it with `<-` or mutating it via `.push!`/`.set!`/`.remove!` is a compile error with hint ``use `x = ...` for immutable local `x` `` (keeps `<-` honest for human reviewers).
- **`List.push!` fixed to match `Map.set!`/`Map.remove!`:** `xs.push!(v)`, `m.set!(k, v)`, and `m.remove!(k)` are all strictly statement-only, require a `<-`-declared mutable local variable target, and are forbidden in `view`, `policy`, `predicate`, `query`, and `const` contexts (eliminating the `src/nir_lower.rs:2899` lowering panic on `_ = xs.push!(1)`).
- **Compound assignments removed:** `+=`, `-=`, `*=`, `/=`, and `%=` are removed; write `x <- x + 1` (with a teaching hint on `+=` etc.).

---

### 7. Policies, declarations, and migration DSL alignment

#### 7.1 Uniform `policy` syntax

```rust
policy Screenplay {
  allow [Action::Read] for Viewer { user, s => member?(user, s) }
  allow [Action::Insert] for Viewer
  allow [Action::Update] for Viewer { user, s => can_edit?(user, s) }
  forbid [Action::Update, Action::Delete] for Any { s => s.has?(Archived) }
}
```

- Both `allow` and `forbid` take a bracketed action list `[Action::...]` and a mandatory `for <Principal>` clause (no comma or colon):
  - `allow [Action::...] for Viewer [{ ... }]`
  - `allow [Action::...] for Public [{ ... }]`
  - `forbid [Action::...] for Viewer { ... }`
  - `forbid [Action::...] for Any { ... }` (replaces omitted `, for:` on `forbid`; `Any` is added to the compile-time built-in names alongside `Public` and `Viewer` for policy principal position, and `forbid ... for Public` remains rejected with a hint pointing to `for Any`).
- `for Any` is valid on `forbid` only; `allow ... for Any` is a compile error with hint ``use `for Viewer` or `for Public` on `allow` ``. `forbid` still requires a `{ ... }` condition block.
- Condition blocks use `{ user, row => ... }`, `{ row => ... }`, `{ user => ... }`, or `{ <Bool> }` (matching §1.2).

#### 7.2 Uniform `[...]` list clauses across the language

Every clause taking a set/list of items uses a non-empty `[...]` list literal (even for one item):
- `index [order_key, id]` / `unique index [screenplay, user]`
- `ensure User by [email] (...)` / `ensure Screenplay by [id] (...)`
- `allow [Action::Read] for Viewer`
- `forbid [Action::Update, Action::Delete] for Any`
- `reveals [User.banned]`
- `with: [Archived]` / `without: [Draft]` (on `Table.in` and `Table.all`)
- `ui: ["Inter", Font::SystemSans]` (in `theme` `font`)

Bare single items in `with:`/`without:` (`with: Archived`) and bare comma lists in `allow`/`forbid` (`allow Action::Insert, Action::Update, for: Viewer`) emit teaching hints showing `[...]`.

#### 7.3 Declaration header uniformity

- **Preposition headers (no comma/colon):**
  - `synced entity Name [in Scope] { ... }` (matches `Block.in(script)`, while `block.scope` and `scope:` in `spawn`/`ensure` match the row's scope field).
  - `synced component Name on Target { ... }` / `server component Name on Target { ... }`
  - `synced tag Name on Target` / `client tag Name on Target`
  - `server action Name(...) [-> Type] [reveals [Entry, ...]] { ... }`
- **Unnamed column-list indexes:** `index [col1, col2]` and `unique index [col1, col2]` omit arbitrary user-invented index names and take no colon (structural clause, not a column). The compiler deterministically derives the SQLite index identifier from the columns (`idx_<table>_<col1>__<col2>`, injective over underscored column names and unchanged in `proofs/`) and rejects duplicate indexes with the same column list on one table. Writing `index name(col1, col2)` emits a teaching hint pointing to `index [col1, col2]`.
- **`predicate`:** Must end in `?` (§1.1) and omits `-> Bool` (`predicate member?(user: Viewer, script: Screenplay) { ... }`). Writing `-> ...` on a `predicate` is a compile error with hint `` `predicate` always returns `Bool`; omit `-> Bool` ``.
- **`mutation`:** Always returns `Unit`; writing `-> Type` on `mutation` is a compile error with hint ``mutations do not return values to callers; omit `-> ...` ``.
- **`seed` / `bootstrap seed`:** Default parameter values (`param: Type = expr`) are removed so parameter syntax is identical across all parameterized declarations.
- **`query` / `derive`:** Optional `-> Type` (inferred from body when omitted); `function` / `client function` / `server function` / `server action` / `seed`: omitted `->` means `Unit`, and non-`Unit` bodies must declare `-> Type`.

#### 7.4 Migration DSL alignment

- Header and block syntax (no comma/colon stutter): `migration 0001 "init" { ... }` and `backfill { ... }`.
- Creation operators matching main Noon:
  - `create enum Name { ... }` (replaces `create_enum`)
  - `create scope Name { ... }` (replaces `create_scope`)
  - `create synced entity Name [in Scope] { ... }` / `create server entity Name { ... }` (replaces `create_entity`)
  - `create synced component Name on Target { ... }` / `create server component Name on Target { ... }` (replaces `create_component`)
  - `create synced tag Name on Target` (replaces `create_tag`)
- Foreign-key columns in `create ...`, `add_column`, and `alter_column` use `Id<Target>` / `Option<Id<Target>>` (matching §5.1), and `r.scope` in `fill`/`using` has type `Id<Scope>`.
- Prefix modifier on `add_column` (never after `Table.`):
  - `add_column User.bio: String`
  - `add_column server User.password_hash: String`
  - `add_column stamped Screenplay.updated_at: Instant`
- Preposition clauses on all migration steps (no commas/colons):
  - `rename_enum_variant Enum::Old to Enum::New` (requires the same enum prefix on both sides; rejects mismatched enums and emits a hint on unqualified `to New` or `, to:`)
  - `drop_enum_variant Enum::Old [map_to Enum::New]`
  - `rename_table OldName to NewName`
  - `change_tier Table to synced | server`
  - `rename_column Table.old to new`
  - `change_column_modifier Table.col to synced | server | stamped`
  - `add_column [server | stamped] Table.col: Type [fill <expr> | fill { r => <expr> }]`
  - `alter_column Table.col: Type [using <expr> | using { r => <expr> }]`
  - `add_index Table [col1, col2]` / `add_unique_index Table [col1, col2]` / `drop_index Table [col1, col2]` (replacing named `Table.name(...)` / `Table.name`, with teaching hints on the old form)
- `fill` and `using` accept either a pure expression (`fill 0`, `fill "draft"`) or a row block (`fill { r => expr }`, matching §1.2; bare `|r| expr` emits a teaching hint). The exact SQL-lowerable expression subset documented in `docs/language.md` is: literals, string interpolation (except `Float`), `Some`/`None`, unit enums, schema-independent constants, `r.col`/`r.id`/`r.scope`, `.to_f()`, `.to_i()`, `.trim()`, `.to_lower()`, `.to_upper()`, unary `!`/`-`, binary `+`/`-`/`*`/`/`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`&&`/`||` (modulo `%` is not lowered), ternary `? :`, single-expression `if`/`else`, and single-expression `match`.
- Complete remaining operator list (unchanged names, `{ ... }` / `Id<T>` aligned; fixing the nonexistent `drop_table` entry in `docs/language.md:457`): `drop_enum`, `add_enum_variant`, `drop_scope`, `drop_entity`, `drop_component`, `drop_tag`, `drop_column`, `add_index`, `add_unique_index`, `drop_index`, `set_auth`, `drop_auth`, `backfill { ... }`.
- `noon migrate create` emits all `0.9` forms directly.

---

### 8. Views, styling, colors, themes, routes, and forms

#### 8.1 Dedicated view-element namespace

- Built-in HTML view elements (`Main`, `Header`, `Nav`, `Section`, `Article`, `Aside`, `Footer`, `Form`, `Label`, `Button`, `Link`, `Column`, `Row`, `Wrap`, `Grid`, `Box`, `H1`..`H6`, `P`, `Span`, `Input`, `TextArea`, `Spacer`) live in a **dedicated view-element namespace** rather than the global data/type namespace.
- A built-in element name is reserved **only** against user `view` declarations (`view Button` or `view Article` is a compile error).
- User `scope`, `entity`, `component`, `tag`, `enum`, `struct`, `client resource`, `query`, `derive`, `mutation`, `server action`, `seed`, `style`, `theme`, and `page` declarations may freely use names like `Article`, `Section`, `Form`, `Label`, `Link`, `Header`, `Footer`, `Box`, `Table`, `Code`, etc.
- Inside a `view` body, expression and type positions (`a: Article`, `Article.all()`, `x = Form(...)`) always resolve data/type declarations. In view-node statement position, a `PascalCase` built-in element name resolves as a view element **only** when: (a) immediately followed by `{` (`Article { ... }`), (b) followed by `(...)` whose matching `)` is followed neither by `[` nor (skipping newlines) by `.`, or (c) bare (next token is `Newline`, `}`, or `Eof`, and the next non-newline token is neither `.` nor `::`). Otherwise (such as `Article.all().each { ... }`, `Article\n  .all().each { ... }`, `Form(script: script)\n  .each { ... }`, or `Link().each { ... }`), it parses as a data expression / `.each` loop.
- `docs/language.md` lists the exact 27 built-in elements implemented in `0.9` (removing phantom `Ul`/`Ol`/`Li`, which belong to `0009`).

#### 8.2 Strict inline layout vs. `style`-only visual boundary & cascade safety

- **Inline on view elements = layout geometry ONLY:**
  - Containers only: `layout: Layout::Row | Layout::Column | Layout::Wrap | Layout::Grid` (named; positional `Layout::*` is removed!), `columns:`, `gap:`, `align: Align::*`, `justify: Justify::*`.
  - `Column`, `Row`, `Wrap`, and `Grid` **reject** `layout:` (compile error: `` `Column` already sets `Layout::Column`; remove `layout:` ``), eliminating the `Column(Layout::Row)` / `Row(Layout::Column)` alphabetical CSS lottery.
  - All elements: `align_self: Align::*`, `grow:`, `width:`, `height:`, `min_height:`, `max_width:`, `pad:`, and `style:`.
- **`style Name[(params...)] { ... }` = ALL visual, typography, and surface styling (plus sizing & `pad`):**
  - Visual/typography props (`bg`, `ink`, `font`, `font_size`, `weight`, `line_height`, `text_align`, `uppercase`, `border`, `border_top`, `border_right`, `border_bottom`, `border_left`, `outline`, `radius`, `opacity`, `hide`, `keep_with_next`) are valid **only** inside `style` blocks. Passing `ink:`, `weight:`, `font_size:`, or `text_align:` inline on a view element is a compile error with hint ``move `<prop>:` into a `style` block``.
  - `width`, `height`, `min_height`, `max_width`, and `pad` are valid in both `style` and inline layout props.
- **Collision-free CSS layering (`src/vir.rs`):**
  - Canonical layer order is `@layer reset, layout, base, inline, state, print;`.
  - Intrinsic container display modes (`Row`/`Column`/`Wrap`/`Grid` and `layout: Layout::*`, emitting `display:flex`/`display:grid`) and `Spacer`'s default `flex-grow:1` emit into `@layer layout` (before `@layer base`), so `hide: true` (`display:none`) in `@layer base` always overrides container `display:flex`/`display:grid`, and explicit `grow:` on `Spacer` (in `@layer inline`) deterministically overrides `flex-grow:1`.
  - All other inline element layout props (`columns`, `gap`, `align`, `justify`, `align_self`, `grow`, `width`, `height`, `min_height`, `max_width`, `pad`) emit into `@layer inline` (after `@layer base`, before `@layer state` and `@layer print`), so inline sizing/`pad` deterministically overrides conditional `style` sizing/`pad` while `:hover`/`:disabled` and `@media print` still override inline props.
  - If an element sets an inline `width`, `height`, `min_height`, `max_width`, or `pad` property whose emitted CSS property (`width`, `height`, `min-height`, `max-width`, or any `padding`/`padding-*` overlap where shorthand `padding` collides with any side) is also set unconditionally by its attached `style:`, `noon check` rejects the duplicate with a compile error.
- **Richer, uniform `style` blocks:**
  - Block `if cond { ... } [else if cond { ... }]* [else { ... }]` works over groups of properties inside `style` and does not require an `else` branch (omitting `else` emits those properties only when `cond` is true); inline ternary `cond ? a : b` still requires both branches. Within a `style`'s base body—and independently within each `when` overlay—setting the same CSS property (including `pad` shorthand/side overlaps) more than once along any possible execution path (such as unconditionally and again inside an `if`, or in two sequential `if` blocks) is a compile error with hint ``use `if cond { ... } else { ... }` or `match` for mutually exclusive values of `<prop>` ``.
  - `match enum_param { Enum::A { ... } Enum::B, Enum::C { ... } _ { ... } }` matches §2.3 cleanly inside `style`.
  - Style conditions accept `&&`, `||`, `!`, and `==`/`!=` over `Bool` and unit-`enum` style parameters (still finite-domain, precompiled into static lookup tables).
  - Boolean style properties (`uppercase`, `hide`, `keep_with_next`) accept any style `Bool` expression (`is_heading`, `!open`, `a && b`). `uppercase` emits `text-transform:uppercase` when `true` and `text-transform:none` when `false`; `hide` emits `display:none` when `true` and no rule when `false`; `keep_with_next` emits `break-after:avoid` when `true` and no rule when `false`.
  - Multi-part style values use **named tuples** uniformly: `border: (width: 1px, line: Line::Solid, color: Theme.color.border)` and `outline: (width: 2px, line: Line::Solid, color: Theme.color.accent)` (or `Line::None`). Positional tuples `(a, b, c)` are removed from the parser completely.
  - **Nested overlays (`when` is dedicated exclusively to overlays):** `when State::Hover { ... }`, `when State::Hover, State::Focus { ... }`, `when State::Active { ... }`, `when State::Disabled { ... }`, and `when Media::Print { ... }` are valid **only** at the top level of a `style Name(params) { ... }` body (never nested inside another `when`, `if`, or `match`). Inside a `when` body, all base `style` parameters are in scope and `if`/`else if`/`else`, `match`, and ternary expressions are allowed. Declaring the same `State::*` or `Media::Print` condition more than once in a `style` (across separate or comma-combined `when` blocks) is a compile error. Overlays still compile in canonical layer order (`Hover`, `Focus`, `Active`, `Disabled`, `Print`), and `State::Focus` compiling to `:focus-visible` is documented in `docs/language.md`. Flat top-level `style Name, when: ...` emits a teaching diagnostic pointing to nested `when ... { ... }`.

#### 8.3 `Color` and `Theme.*` tokens

- **`Color` constructors & sentinels:**
  - `Color.rgb(r, g, b)` (0..=255)
  - `Color.rgba(r, g, b, a)` (0..=255)
  - `Color.hex("#rgb" | "#rrggbb" | "#rrggbbaa")`
  - `Color::Transparent`, `Color::Inherit` (valid in `style` only, not `theme` `color`).
  - Positional `Color(r, g, b[, a])` is removed with a teaching hint pointing to `Color.rgb(...)` / `Color.rgba(...)`.
- **`theme` nested dark overlay & `Theme.*` token access:**
  ```rust
  theme Parchment {
    color {
      bg: Color.hex("#f6f4ef")
      ink: Color.hex("#1c1917")
    }
    space {
      sm: 8px
      md: 16px
    }
    radius {
      sm: 4px
    }
    font {
      ui: ["Inter", Font::SystemSans]
    }
    when Media::Dark {
      color {
        bg: Color.hex("#141312")
        ink: Color.hex("#f5f2eb")
      }
    }
  }
  ```
  - `font` stacks use a `[...]` list (`["Inter", Font::SystemSans]`), matching §7.2's uniform list syntax.
  - Tokens are accessed via **`Theme.color.<tok>`**, **`Theme.space.<tok>`**, **`Theme.radius.<tok>`**, and **`Theme.font.<tok>`**. Lowercase `color`, `space`, `radius`, and `font` are completely free as local/parameter/column names with zero shadowing against theme tokens. `Theme.*` tokens are valid in `style` properties and view layout props (not in `page`, since CSS `@page` cannot resolve `:root` custom properties). Referencing `Theme.*` in a program with no `theme` declaration is a compile error. Together with `Any` (§7.1), `Theme` is added to the globally reserved `PascalCase` names in `src/tir.rs` (`is_reserved_pascal_name`), while the 27 built-in view elements move out of `is_reserved_pascal_name` into the view-only check (§8.1).

#### 8.4 `route` and `Routes::ViewName`

```rust
route "/login" to LoginPage {
  when Route::Authenticated { goto Routes::WorkspaceHome }
}

route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Unauthenticated { goto Routes::LoginPage }
  when Route::NotFound {
    P("Screenplay not found or access denied.")
  }
}
```

- Route headers use the preposition `to` (`route "/path" to ViewName[(params...)] { ... }`), keeping `->` exclusively for return types; writing `route "/path" -> ViewName` emits a teaching hint pointing to `to`.
- A `route` body is a closed declaration grammar allowing only `when Route::* { ... }` overlays (`Route` is added to the compile-time built-in enum names and `is_reserved_pascal_name`):
  - `when Route::Loading { <view stmts> }` (at most one, optional; omitting it emits no unused CSS).
  - `when Route::NotFound { <view stmts> }` (at most one; **required** on routes with at least one `scope` or `entity` parameter and **optional** on all other routes, rendering a fallback `404` status body if ever triggered).
  - `when Route::Authenticated { goto Routes::Target }` or `when Route::Unauthenticated { goto Routes::Target }` (at most one auth overlay per route; single-line or multi-line; strictly no statements other than one `goto`, and `Target` must be a zero-parameter `Routes::ViewName` with no static redirect cycle).
  - Legacy `loading { ... }` / `not_found { ... }` / `authenticated: ...` / `unauthenticated: ...` emit teaching hints pointing to `when Route::Loading { ... }` / `when Route::NotFound { ... }` / `when Route::Authenticated { goto Routes::... }` / `when Route::Unauthenticated { goto Routes::... }`.
- Typed route targets use **`Routes::ViewName`** (zero parameters) and **`Routes::ViewName(param: val, ...)`** (parameterized, named args per §3.2), retiring `Routes.PascalCase` dot syntax (retaining `TypeIdent` after `.` solely to emit teaching hints for `Routes::View` and `Enum::Variant`).

#### 8.5 Form accessibility and view text checks

- **`aria_label:` replaces `label:`:** `Input` and `TextArea` require `aria_label: String` or an enclosing `Label { ... }`. Passing `label:` emits a teaching hint explaining that `aria_label:` sets an invisible `aria-label` attribute while `Label { ... }` renders a visible `<label>`.
- **`disabled:` restricted to interactive/form controls:** Valid on `Button`, `Input`, and `TextArea` (and `Select`/`SelectOption` in `0009`), rejected on non-interactive elements (`P`, `Span`, `Box`, `Section`, etc.).
- **Bare view-body expressions strictly require `Ty::String`:** `check_view_stmt` (`src/check/view.rs`) checks that any bare expression statement inside a view element `{ ... }` body has type `String` (matching positional text arguments).
- **Scoped parser view-prop handling:** `allow_view_props` in `src/parser.rs` is enabled **only** on built-in view element and child `view` calls—never on arbitrary function/struct/query calls inside a view body.

---

### 9. Diagnostics and migration hints

Every removed `0.8` form emits a single-line lowercase diagnostic with backticks around source names, no trailing period, and a concrete fix hint in the label:

| Removed `0.8` form | Diagnostic hint direction |
|---|---|
| `do ... end` / `... end` blocks | ``use `{ ... }` blocks instead of `do`/`end` `` |
| `\|x\|` block params | ``use `{ x => ... }` instead of `\|x\|` `` |
| `def` / `client def` | ``use `function` `` / ``use `client function` `` |
| `case ...` / `when Pat` / `else` inside `match` | ``use `match expr { Pat { ... } }` `` / ``use `_ { ... }` `` |
| `elsif` / `unless` / `then` | ``use `else if` `` / ``use `if !...` `` / ``use `{ ... }` instead of `then` `` |
| Postfix `stmt if cond` / `stmt unless cond` | ``wrap in `if cond { ... }` `` |
| View `when: <Bool>` prop | ``wrap the element in `if cond { ... }` `` |
| `every Entity ...` | ``define a `query` and iterate with `.each { x => ... }` `` |
| `policy QueryName` | ``queries inherit the policies of the tables they read; declare policies on those tables instead`` |
| `Table.where` / `Table.any?` / `Table.count` | ``start relational chains with `Table.all()` `` |
| Bare zero-arg callable or built-in call (`Id.new`, `Viewer.current`, `Logout.pending?`, `OrderKey.first`, `email.trim`, `call Logout`, `function foo`) | ``add `()` to call/declare `...` `` |
| `Table.get!(id)` | ``use `Table.must_get(id)` instead of `get!` `` |
| `contains` / `starts_with` / `ends_with` / `Password.verify` / read-only `Bool` `function` or `predicate` without `?` / `?` on non-`Bool` or mutating name | ``add trailing `?` to read-only `Bool`-returning function/predicate/method`` / ``remove `?` from non-`Bool` or mutating name`` |
| `push` / `set` / `remove` / `update` / `add` / `despawn` / `clear` / `Session.create`/`revoke`/`revoke_all` / mutating `client function` or `server function` without `!` / `!` on read-only name | ``add trailing `!` to state-mutating function/method`` / ``remove `!` from read-only name`` |
| `apply Seed` / `navigate(Routes::...)` | ``use `run Seed()` `` / ``use `goto Routes::...` `` |
| Positional args on `PascalCase` call / named args on `snake_case` call | ``pass `<param>:` by name`` / ``pass arguments positionally`` |
| FK column `author: User` | ``use `Id<User>` for a foreign-key column`` |
| Comma-clause headers (`, in:`, `, on:`, `, for:`, `, reveals:`, `ensure T(by: ...)`, `index name(...)`, `migration 0001, name:`) | ``omit comma and colon: `in Scope` / `on Target` / `for Viewer` / `reveals [...]` / `ensure T by [...] (...)` / `index [...]` / `migration 0001 "..."` `` |
| `on_click: expr` (without `{ ... }`) | ``wrap event handler in `{ ... }` `` |
| Reassigning immutable local / `ClientResource.field =` / `+=` | ``declare `x` with `x <- ...` `` / ``use `<-` to mutate `ClientResource.field` `` / ``use `x <- x + ...` instead of `+=` `` |
| `forbid [...]` without `for` | ``add `for Any` or `for Viewer` `` |
| Bare list in `allow`/`forbid`/`with:`/`without:` | ``wrap items in `[...]` `` |
| `predicate p(...) -> Bool` / `mutation M(...) -> T` | ``omit `-> Bool` on `predicate` `` / ``omit `-> ...` on `mutation` `` |
| `Color(r, g, b[, a])` | ``use `Color.rgb(r, g, b)` or `Color.rgba(r, g, b, a)` `` |
| `color.bg` / `space.md` / `radius.sm` / `font.ui` | ``use `Theme.color.bg` `` (etc.) |
| `Layout::Column` positional / `Column(layout: ...)` | ``use named `layout: Layout::Column` `` / ``remove `layout:` on `Column` `` |
| Inline `ink:` / `weight:` / `font_size:` / `text_align:` | ``move `<prop>:` into a `style` block`` |
| Positional tuple in `border:` / `outline:` | ``use named tuple `(width: ..., line: ..., color: ...)` `` |
| Flat `style S, when: ...` / `theme T, when: ...` | ``nest `when ... { ... }` inside the `style`/`theme` block`` |
| `route "/path" -> View` / `loading` / `not_found` / `authenticated:` / `unauthenticated:` / `Routes.View` | ``use `to` instead of `->` `` / ``use `when Route::Loading { ... }` `` / `` `when Route::NotFound { ... }` `` / `` `when Route::Authenticated { goto Routes::... }` `` / `` `when Route::Unauthenticated { goto Routes::... }` `` / `` `Routes::View` `` |
| `label:` on `Input`/`TextArea` | ``use `aria_label:` for screen-reader labels or wrap in `Label { ... }` `` |
| `Err(...)` constructor or pattern | ``use `Error(...)` instead of `Err(...)` `` |
| `add_column User.server col:` / `create_entity synced` / `, to:` / `, fill:` | ``put modifier before table: `add_column server User.col:` `` / `` `create synced entity` `` / ``use `to` / `fill` without comma or colon`` |

Also fixed in this spec:
- Remove stale `Id.new()` / `"only allowed inside client view event handlers"` / `"only allowed inside a mutation"` / `"in set Comp"` messages across `src/check/expr.rs`, and update stale `0.8` hint strings in `src/migrate/mod.rs:449` (``expected `migration {} {:?}` ``), `src/lexer.rs:357` (``.where { x => ... }``), and `src/parser.rs:1695, 3254` (`Color.rgb(r, g, b)`).
- Add `"seed"`, `"bootstrap"`, `"query"`, `"page"` to parser top-level recovery (`starts_top_level`).
- Delete dead AST/checker/IR paths (`StmtKind::Continue`, `ExprKind::Get`/`Exists`/`Query`, dead lowercase `query` lookup, dead `StyleEntry::State` duplicate handling).

---

### 10. Interaction with Lean certificates, `noon plan`, `noon drive`, and documentation

- **Lean prelude (`proofs/`):** No change to the mathematical SQL, policy, confinement, or `OrderKey` models (`policy Query` was already excluded, `forbid ... for Any` lowers to the identical `PolicyAudience::Any`, FK DDL is identical). Regenerated certificates (`examples/screenplay.lean`, `tests/lean/*.lean`) reflect updated statement tables (fewer statements where `spawn` eliminates trailing `SELECT`s) and continue to pass `noon prove` and `leanchecker`.
- **`noon plan`, `noon prove`, and confinement (`src/check/confine.rs`, `src/check/mod.rs`, `src/plan.rs`):** Built-in reveal-point matching, crypto-before-write checks, sink diagnostics, and `noon plan` / `noon prove` reveal-point output update to `0.9` spellings (`Password.verify?`, `Session.create!` / `Session.revoke!` / `Session.revoke_all!`, `List.push!`, and `reveals [...]` without colon, e.g., `server action Login: Password.verify? hash (User.password_hash)`), propagating flows and statement counts from `server function` and `Viewer.required()`. All `tests/fail/v08_*`, `examples/screenplay.plan`, and `examples/screenplay.prove` goldens, plus `docs/principles.md` and `docs/guarantees.md`, update to match.
- **`docs/language.md` (`0.9`):** Updated completely to serve as the authoritative single-session agent reference—including the complete keyword table (24 hard + contextual), the bare-vs-`()` and `?`/`!` tables, the full 27-element view table (removing phantom `Ul`/`Ol`/`Li`), the complete `style` property and built-in enum variant reference, the complete view layout/control prop reference, the exact `fill`/`using` SQL-lowerable expression table, and the exact migration operator list (fixing `drop_table`).

---

### 11. Implementation plan

1. **Slice 1 — Lexer, parser, AST, and parser-level newlines (`src/lexer.rs`, `src/ast.rs`, `src/parser.rs`, `src/loader.rs`):**
   - Delete `filter_newlines`, `TokenKind::GetBang`, `TokenKind::Pipe` (keeping `PipePipe`), compound-assignment tokens, and removed keywords (`case`, `def`, `do`, `end`, `elsif`, `every`, `then`, `unless`); add `function`, `match`, `TokenKind::LBrace` (`{`), `TokenKind::RBrace` (`}`), `TokenKind::FatArrow` (`=>`), `TokenKind::LeftArrow` (`<-`), keyword-first `?`/`!` suffix lexing + double-suffix diagnostics, `vw`/`em`/`ch`, `_`-stripped dimension raw text, and parser-level `allow_percent_dim` `%` fusion.
   - Convert all declarations, preposition headers (`in`, `on`, `for`, `by`, `reveals`, `to`, `map_to`, `fill`, `using`), control flow (`if`/`else if`/`else`, `if Pat = expr`, `match` with bare `Pat { ... }` and `_ { ... }`), `{ params => ... }` closures/handlers/policy blocks, `<-` mutable local and `client resource` assignment statements, `run`/`call`/`goto`, `route` closed body grammar (`route "/path" to View { when Route::* { ... } }`), nested `style`/`theme`/`route` overlays, `return commit Error(...)`, and migrations to `{ ... }`.
   - Implement `{` closure lookahead (`Ident (, Ident)* =>`) and view-statement newline-skipping element lookahead; scope `allow_view_props` strictly to view elements/child views; fix foreign-idiom guards so `not`, `case`, `def`, `fn`, `continue` work as locals; add `seed`/`bootstrap`/`query`/`page` to `starts_top_level`.
2. **Slice 2 — Type, policy, view, style, and confinement checker (`src/tir.rs`, `src/check/`, `src/style.rs`, `src/migrate/fold.rs`, `src/migrate/create.rs`):**
   - Implement `query` vs. `derive` split (rejecting `client tag` in `query`), remove `every` and `policy Query`, enforce `Table.all()` / `Table.in()` roots and bare relational `.any?()`.
   - Implement explicit `()` checking (including `Viewer.current()`, `Logout.pending?()`, `OrderKey.first()`), compiler-enforced `?` / `!` suffix triad, and casing-aligned positional/named argument checking across all callables and built-ins; implement `Option.map`, `if Pat = expr`, `<-` mutability tracking + statement-only `List.push!`, `Id<T>` FK columns + `row.scope` + `comp.entity` (deleting `handle_spans`), `spawn` returning row handle, `Table.must_get`, `Viewer.required()`, `stamped` boundary check in `function`/`client function`, `server function` + transitive crypto/seed/confinement/plan analysis, `for Any`, `[...]` list clauses, `predicate`/`mutation`/`seed` header rules, `Error(...)` replacing `Err(...)`, and `return commit Error(...)` validation.
   - Update `src/check/confine.rs`, `src/check/mod.rs`, and `src/plan.rs` for `Password.verify?`, `Session.*!`, `List.push!`, and `reveals [...]`.
   - Implement separate view-element namespace, inline-layout vs. `style`-only visual boundary, named `layout:` + rejection on `Column`/`Row`/`Wrap`/`Grid`, within-`style` duplicate CSS property path rejection, `style` block `if`/`match`/`&&`/`||`/`==`/direct `Bool`/named tuples/nested `when` overlays, `Color.rgb`/`rgba`/`hex`, `Theme.*` (reserving `Any`, `Error`, `Route`, and `Theme`, forbidding `Theme.*` in `page` and no-`theme` apps), `route` `when Route::*` overlays (optional `Loading`/`NotFound`, `Authenticated`/`Unauthenticated`) + `Routes::*`, `aria_label:`, `disabled:` restriction, and bare view-body `String` check.
   - Update migration fold/create for `0.9` forms and add all `tests/fail/v09_*` diagnostics.
3. **Slice 3 — Lowering, CSS/JS emission, runtime, goldens, examples, and docs (`src/rir.rs`, `src/vir.rs`, `src/nir*.rs`, `src/emit/`, `examples/`, `tests/`, `docs/`):**
   - Update `vir.rs` with `@layer reset, layout, base, inline, state, print;` and nested style/theme overlays.
   - Update `nir_lower.rs` / `nir_interp.rs` / `nir_view.rs` / `emit/js.rs` for `if Pat = expr`, `Option.map`, `spawn` returning handle (no extra `SELECT`), `server action` rollback-on-`Error` (discarding pending deltas and `Session.*!` headers) / `commit Error(...)`, `Viewer.required()`, `server function`, `Table.must_get`, `comp.entity` as `Id<Target>`, `?`/`!` JS identifier mangling, canonical `ordered_args` lowering, and optional `route` `NotFound`.
   - Migrate `examples/screenplay.noon` and all `tests/drive/`, `tests/plan/`, `tests/fail/`, `tests/lean/` fixtures and goldens to `0.9`, add targeted `v09_*` test suites, bump version to `0.9.0`, update `README.md`, `docs/principles.md`, `docs/guarantees.md`, `docs/language.md`, `docs/runtime.md`, `docs/testing.md`, and `tests/COVERAGE.md`, and verify `cargo test`, `cargo clippy`, `cargo fmt`, `nix flake check -L` (including `checks.proofs`).

---

### 12. Acceptance criteria

1. **Brace grammar, directional arrows & parser newlines:** Every `.noon` file in `examples/`, `tests/drive/`, and `tests/plan/` parses with `{ ... }` blocks, `{ params => ... }` closures, `x <- expr` mutations, preposition headers (`in`/`on`/`for`/`by`/`reveals`/`to`), `function`, and `match`, with zero `do`/`end`/`elsif`/`then`/`unless`/`every`/`case`/`def`/`|x|`; `v09_lexer_parser_edge_cases` verifies `m.end` inside nested blocks, `return if ...`, `if!ok`, `return!ok`, `true? 1 : 2`, `TypeIdent < 10`, `if q.any?() { ... }` vs. `if xs.any? { x => x > 0 } { ... }`, `{ _, _ => ... }`, `10% 3` / `10% -3` / `disabled: n%2 == 0` vs. `width: wide ? 100% : 50%`, `1_000px` emitting `1000px`, `vw`/`em`/`ch` units, and locals named `not`, `case`, `def`, `fn`, `continue`, `goto`, `color`, `space`, `radius`, `font`.
2. **Conditionals, patterns, and `Option.map`:** `if`/`else if`/`else`, `cond ? a : b`, `if Pat = expr { ... }` (in logic and views), exhaustive `match` with bare `Pat { ... }` and `_ { ... }` (both multi-line and single-line), and `Option.map { x => ... }` compile and run deterministically; `if Pat = expr { ... } else { ... }`, `if _ = expr { ... }`, `else` inside `match`, `unless`, inline `if ... then`, postfix `if`, and view `when:` fail in `tests/fail/v09_*` with teaching hints.
3. **Calling conventions, explicit `()`, and `?` / `!` effect suffixes:** Zero-arg callables, methods, and built-in calls (`Viewer.current()`, `Logout.pending?()`, `OrderKey.first()`, `Table.all()`, `Id.new()`, `Map.empty()`) require `()`; trailing-block-only methods omit `()` before `{ ... }`; bare items forbid `()`; `snake_case` functions/methods reject named args (except `entity.update!` and declared optional flags); `PascalCase` callables/constructors reject positional args (except built-in single-payload wrappers/variants and text-bearing HTML elements); every read-only `predicate`, `Bool`-returning `function`/`client function`/`server function`, and built-in `Bool` method (`contains?`, `starts_with?`, `ends_with?`, `Password.verify?`, `has?`, `any?`, `all?`, `pending?`, `match?`) requires trailing `?`; every state-mutating built-in method (`push!`, `set!`, `remove!`, `update!`, `add!`, `despawn!`, `clear!`, `Session.create!`/`revoke!`/`revoke_all!`) and non-local-state-mutating `client function`/`server function` requires trailing `!` (mutation takes precedence over `?`; local `<-`/collection mutations do not force `!`); non-matching names/locals/columns/fields and `?!`/`!?` reject `?` and `!`; `v09_call_conventions` verifies `OrderKey.between`, `Map.set!`, `String.slice`, and `List.slice` lower arguments in exact order.
4. **`query` vs. `derive` split:** `query` accepts SQL-lowered relational chains only (rejecting `client tag` in `with:`/`without:`) and compiles to route SQL slices; `derive` accepts pure reactive compute only; `Table.all()` / `Table.in(scope)` with `[...]` filters are the sole chain roots; `every`, `policy Query`, `Table.where`, and block relational `.any?` fail in `tests/fail/v09_*`.
5. **Truthful FKs, `spawn`, `ensure`, effect verbs, and `must_get`:** FK columns require `Id<T>`, `row.scope` has type `Id<Scope>`, and `comp.entity` has type `Id<Target>`; `Table.get`/`must_get` require `Id<T>` and `function(u: User)` rejects `Id<User>`; indexes use unnamed `index [...]` / `unique index [...]` column lists; `spawn T(...)` returns `T` without an extra SQL `SELECT` in `noon plan`; `ensure T by [...] (...)` works even on tables with a `by` column; `run` (mutations & sub-seeds), `call`, and `goto <RouteTarget>` compile and run cleanly while `apply` and `navigate(...)` fail with hints; `Table.must_get(id)` works and `Table.get!(id)` fails with a teaching hint.
6. **Transactions, `Viewer.required()`, `stamped`, `server function`, and `<-` mutability:** `v09_action_tx_rollback_and_commit` proves rolled-back `return Error(...)` discards SQLite writes, `Session.create!`/`Session.revoke!` cookie headers, and client row deltas while `return commit Error(...)` commits writes, streams deltas, and emits session headers; `Viewer.required()` compiles in `for Viewer`-only actions and fails in `for Public` actions; `function`/`client function` reject direct `stamped` column reads; `server function` enforces confinement, transitive crypto-before-write (both crypto and writes) and `uses_viewer` seed rules, `!` effect suffix rules, and propagates statements/`writes:`/`routes:` into calling `server action`s in `noon plan`; `<-` is required for mutable local declaration, local reassignment, `client resource` field mutation, and `.push!`/`.set!`/`.remove!` targets, unused `<-` mutability fails, `_ = xs.push!(1)` fails at check time (never panics), and `+=`..`%=` fail with hints.
7. **Views, styles, themes, routes, and forms:** `v09_view_namespace_isolation` compiles an app declaring `synced entity Table`, `synced entity Section`, `synced entity Article`, `synced entity Form`, `synced entity Link`, and `query Form(...)`, rendering them inside HTML `Section`/`Article`/`Form`/`Link` (including calling `Form(script: script)\n  .each { f => ... }` and `Article\n  .all().each { a => ... }` in view statement position); inline visual props fail; `Column(layout: Layout::Row)` fails; `@layer reset, layout, base, inline, state, print;`, duplicate inline-vs-`style` sizing rejection, and within-`style` duplicate property path rejection guarantee deterministic CSS (including base `style` `hide: true` hiding `Row`/`Column`/`Grid`); `style` block `if` (with/without `else`), `match`, `&&`/`||`/`==`, direct `Bool` params, named `border:`/`outline:` tuples, and nested `when State::*` / `when Media::Dark` compile and emit deterministic atomic CSS; `Color.rgb`/`rgba`/`hex`, `Theme.*` (failing when no `theme` is declared), `route "/path" to View` with `when Route::*` overlays (optional `Route::Loading` / `Route::NotFound`, `Route::Authenticated` / `Route::Unauthenticated { goto Routes::... }`), `Routes::*`, `aria_label:`, `disabled:` restriction, and bare view-body `String` check all pass tests.
8. **Migrations & docs:** `noon migrate create`, `plan`, `up`, `status`, `verify`, and `baseline` emit and fold `0.9` syntax cleanly (including `migration NNNN "slug"`, `create enum`, `create scope`, `create synced entity ... in ...`, `add_column server`/`stamped`, `fill { r => ... }` / `using { r => ... }`, `rename_enum_variant Enum::Old to Enum::New`, and `Id<T>` FK columns); `docs/language.md` (`0.9`), `docs/principles.md`, and `docs/guarantees.md` match the exact `0.9` keyword, element, style, view-prop, `fill`/`using`, reveal-point, and migration operator surfaces with zero phantom items.
9. **Proofs & full suite:** `examples/screenplay.noon` passes `noon check`, `noon plan`, `noon prove` (`leanchecker` + axiom audit), `noon drive`, and `live_http_server_smoke`; every certificate golden checks; `noon --version` prints `noon 0.9.0`; `cargo test`, `cargo clippy --all-targets -- -D warnings`, `cargo fmt --check`, `nixfmt --check`, and `nix flake check -L` (including `checks.proofs`) pass offline with zero warnings.

---

## Outcome

Implemented across three slices on branch `spec-0010-syntax-unification` targeting `0.9.0`:

- **Lexer, parser, AST, and checker:** Unified on `{ ... }` blocks, `{ params => ... }` directional closures, `x <- expr` mutability, preposition headers, unnamed column-list indexes (`index [...]` / `unique index [...]`), explicit `()` on callables/methods/built-ins, casing-aligned calling conventions, compiler-enforced `?`/`bare`/`!` effect suffixes, `query` vs. `derive`, `function`/`client function`/`server function`, truthful `Id<T>` foreign keys / `row.scope` / `comp.entity`, `Table.must_get(id)`, `Error(...)`, `if Pat = expr`, `Option.map`, `Viewer.required()`, `return commit Error(...)`, `stamped` read boundaries, dedicated view-element namespace, inline layout-only view boundary, `Color.rgb`/`rgba`/`hex` + `Color::*`, `Theme.*`, nested `when` overlays, `route ... to ... { when Route::* }`, `Routes::*`, `aria_label:`, and `0.9` migration syntax.
- **Lowering, emission, and runtime:** Lowered `query` into `tir.derives` (`DeriveKind::Relational`) with client-reachability filtering so server-only queries stay out of `client.mjs`; emitted `@layer reset, layout, base, inline, state, print;`; wired `spawn` row-handle returns with zero extra SQL `SELECT`; added `server action` rollback-on-`Error(...)` (discarding DB writes, reply deltas, and session headers) vs. `return commit Error(...)`; emitted `server function` helpers sharing the caller's transaction and statement plan; mangled `?`/`!` in JS identifiers; updated Lean certificate schema emission (`Id<T>` foreign-key `REFERENCES` and `r.id` predicate normalization) without altering the Lean prelude.
- **Corpus, tests, and docs:** Migrated `examples/screenplay.noon`, all `tests/drive/`, `tests/plan/`, `tests/fail/`, `tests/lean/`, `tests/wire/`, and `tests/suite.rs` fixtures and goldens; added 13 `tests/fail/v09_*` diagnostic fixtures and 9 integration acceptance tests in `tests/v09_suite.rs`; updated `README.md`, `docs/language.md`, `docs/principles.md`, `docs/guarantees.md`, `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and `.gitattributes` (removing all Ruby syntax references).

**Guarantees status changes:** None — every claim kept the status stated in §10 (`proved`, `tested`, `assumed`, or `not claimed`).
