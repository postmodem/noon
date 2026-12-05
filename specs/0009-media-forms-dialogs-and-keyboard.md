# 0009 — Media, forms, dialogs, tables, keyboard shortcuts, and DOM event parity

- **Status:** implemented
- **Depends on:** `0007-nir-deltas-and-surgical-dom.md`, `0008-proofs-and-confinement.md`, `0010-syntax-unification.md`

## Goal

Give Noon views the HTML vocabulary that application screens need, make
`noon drive` dispatch events, focus, and keyboard input following the WHATWG
algorithms (with the deviations listed in Section 7.6), and prove the pure
security and dispatch boundaries in Lean:

1. **Media and external links:** `Img(src:, alt:, loading:)` (with
   `ImgLoading::Lazy | Eager`) and external `Link(href:, new_tab:)`, both
   guarded by one safe-URL grammar shared by the compiler (string literals),
   the runtime (dynamic strings), and a Lean model (`proofs/Noon/SafeUrl.lean`)
   that proves control-character, userinfo, and dangerous-scheme exclusion over
   all strings, plus `img-src 'self' https: http:` in `HTML_CSP`.
2. **Form selection:** `Select` and `SelectOption` with a controlled
   `value: String` and `on_change: { v => ... }`, matching `Input` and
   `TextArea`.
3. **Modal dialogs:** `Dialog(aria_label:, on_close:)` mounted conditionally
   through `if` / `if Pat =` / `match` and backed by native `<dialog>` and
   `showModal()` top-layer stacking, with Escape routed through `on_close`,
   surgical in-place child patching while open, and identical SSR and client
   markup.
4. **Tables, lists, and text:** `Table`, `Thead`, `Tbody`, `Tr`, `Th`, `Td`,
   `Ul`, `Ol`, `Li`, `Pre`, `Kbd`, `Strong`, and `Code`, with exact
   parent-child and phrasing-content checks across views.
5. **Keyboard shortcuts:** declarative `on_key Key::... [with [KeyMod::...]] { ... }`
   directives with built-in `Key` and `KeyMod` enums, conditional mounting via
   `if` / `if Pat =` / `match`, synchronous `preventDefault()` on a match, and
   automatic suppression in text fields, on focused controls, during IME
   composition, and behind open dialogs—backed by a Lean dispatch model
   (`proofs/Noon/KeyBind.lean`) proving scope and safety invariants.
6. **DOM event parity:** WHATWG event bubbling, microtask checkpoints between
   listeners, `ClientSession` queue draining with `hold`/`release`, a focus
   model, keyboard default actions, and fresh per-navigation documents in
   `SimDOM`; `on_click:` limited to `Button` and `Link`; `on_focus:` limited to
   focusable elements; and internal `Link` navigation that leaves modifier
   clicks to the browser.
7. **Style additions:** `style`-only `object_fit:`,
   `aspect_ratio: (width:, height:)`, `overflow:`, and `white_space:`
   (`WhiteSpace::NoWrap`), ternary conditionals inside `border*`/`outline` and
   `pad:` named tuples, and `@layer reset` defaults for the new elements.
8. **Process lifetime:** Unix `CommandExt::exec` for `noon run`, `noon drive`,
   `noon seed`, and `noon migrate`, with `NOON_CLEANUP_BUNDLE=1`-gated startup
   bundle cleanup (including the `NODE_CHECK_JS` failure branch) so a launched
   `node` process never outlives `noon`, no temp bundle directory is left
   behind on `SIGKILL`, and `noon build` bundles are never deleted on run.

```
style CardPhoto {
  width: Size::Fill
  aspect_ratio: (width: 4, height: 3)
  object_fit: ObjectFit::Cover
  overflow: Overflow::Hidden
}

client resource Ui {
  focused: Option<Id<Item>> = None
  selected: Option<Id<Item>> = None
  sort: String = "newest"
}

view Feed {
  on_key Key::Char("j") { focus_next!() }
  on_key Key::Char("k") { focus_prev!() }
  if Some(id) = Ui.focused {
    on_key Key::Char("o") { Ui.selected <- Some(id) }
  }

  Main {
    Label {
      "Sort"
      Select(value: Ui.sort, on_change: { v => Ui.sort <- v }) {
        SelectOption("Newest", value: "newest")
        SelectOption("Oldest", value: "oldest")
      }
    }
    SortedItems(sort: Ui.sort).each { item =>
      Article {
        Img(src: item.photo_url, alt: item.title, loading: ImgLoading::Lazy,
            style: CardPhoto)
        H3 {
          Button(item.title, on_click: { Ui.focused <- Some(item.id) })
        }
        Link("Source", href: item.source_url, new_tab: true)
      }
    }
  }

  if Some(id) = Ui.selected {
    Dialog(aria_label: "Item details", on_close: { Ui.selected <- None }) {
      on_key Key::ArrowRight { next_photo!(id) }
      Button("Close", on_click: { Ui.selected <- None })
    }
  }
}
```

---

## How this serves `docs/principles.md`

- **Agents write, people review:** Shortcuts are declarative `on_key` blocks a
  reviewer can scan without tracing imperative listeners, while `PascalCase` in
  views stays strictly HTML markup. `on_click:` exists only on elements that
  are interactive in HTML, so every clickable thing a program declares is
  reachable by keyboard and announced by screen readers without extra
  attributes. External URLs use `href:` and internal routes use `to:`, so the
  trust boundary of every link is visible in source.
- **The domain is in the language:** The compiler knows which keys a view
  binds, which dialog scopes them, which elements nest inside which, and which
  URLs are literals. It checks HTML content models, rejects unsafe literal
  URLs, rejects duplicate unconditional bindings, and emits the synchronous
  `preventDefault()` calls that `async` handlers cannot make themselves.
- **Built in broad daylight:** `href:` and `src:` values are untrusted strings,
  checked by the same grammar on server and client; a failing dynamic URL
  renders an inert placeholder. `noon plan` prints each route's keyboard
  bindings. Pure security and dispatch boundaries (`SafeUrl` and `KeyBind`) are
  proved in Lean and differentially tested against the Rust compiler and Node
  runtime.
- **Observable and repeatable:** `SimDOM` follows the WHATWG dispatch
  algorithm (path snapshot through `document`, bubbling, propagation flags,
  microtask checkpoints between listeners) and tracks `activeElement`, modal
  top-layer stacking, inertness, and user activation, integrated with
  `ClientSession`'s FIFO queue and `hold`/`release`, so drive output is
  identical on every run. `noon drive` gains `select` and `key` commands and
  reports what each click and key did.
- **Errors teach:** Every new rule fails with a one-line lowercase diagnostic
  and a concrete hint: `on_click` on an `Article`, `Key::Char("Escape")`,
  `SelectOption` outside `Select`, `Option(...)` inside `Select`, `Image(...)`,
  `Dialog(open: ...)`, `THead`/`TBody`, `on_input:` on `Select`, `Td` outside
  `Tr`, a `javascript:` literal, `Link` with both `to:` and `href:`, and
  unknown view elements followed by `{`.
- **Grown by building things in it:** These are the elements and commands
  that media-rich, keyboard-driven application screens use: images, external
  links, selection, modal detail views, tabular data, lists, and shortcuts.

---

## 1. Shared safe-URL grammar

`safe_url(raw, kind)` in `src/safe_url.rs` (used by `src/check/view.rs` on
uninterpolated string literals) and `safeUrl(raw, kind)` in `runtime/core.mjs`
(used by SSR in `src/emit/ssr.rs` and the client in `runtime/client_view.mjs`
on dynamic strings) implement the same recognizer, with `kind` either `"image"`
(for `Img(src:)`) or `"link"` (for `Link(href:)`). Neither side calls
`new URL`.

A URL is accepted when all of these hold:

1. It is non-empty and contains no ASCII C0 control character
   (`U+0000`–`U+001F`), no space (`U+0020`), and no `U+007F`. The string is
   never trimmed or rewritten.
2. It matches one of these forms, with scheme names compared ASCII
   case-insensitively:
   - `https://` or `http://` followed by an authority of one or more
     characters, none of which is `/`, `\`, `?`, `#`, or `@`, ending at the
     first `/`, `?`, `#`, or the end of the string (both kinds);
   - `mailto:` followed by one or more characters (`"link"` only);
   - (`"image"` only) a root-relative path: `/` followed by nothing, or by a
     character that is neither `/` nor `\`.
3. Everything else is rejected, including `javascript:`, `data:`, `vbscript:`,
   `file:`, `blob:`, `about:`, `https:host` (no `//`), `https://` (empty
   authority), `https://a@b` (userinfo), `//host`, `/\host`, and bare relative
   paths (`photo.png`, `../x`).

**Static check:** a string literal without interpolation passed to `Img(src:)`
or `Link(href:)` that fails is a compile error:

```
error: `Img` `src:` must be an `https:`, `http:`, or root-relative `/` URL
error: `Link` `href:` must be an `https:`, `http:`, or `mailto:` URL
```

A failing literal for `Link(href:)` that starts with `/` gets the label
``link to a route with `to: Routes::<View>(...)` ``.

**Dynamic values and surgical DOM updates:** literals that pass `noon check`
are emitted as static attributes without a runtime check. Dynamic `String`
expressions lower to an omittable/fallible `TAttr` variant (`src/nir.rs`) that
calls `safeUrl(raw, kind)` in SSR (`src/emit/ssr.rs`) and in both node creation
and surgical `updatePart` (`runtime/client_view.mjs`). When a dynamic `String`
fails at run time:

- `Img` omits `src` (and removes `src` via `removeAttribute` if a previous
  render had a valid URL; the browser shows `alt` text).
- `Link(href:)` omits (or removes on update) `href`, `target`, and `rel`,
  rendering an inert WHATWG placeholder `<a>` (not focusable, not navigable).
  If `on_click:` was attached to `Link(href:, new_tab: true)`, the click
  handler is suppressed while `href` is absent.

SSR and client produce identical markup in every state, and no exception is
raised.

**Lean proof and 3-way differential (`proofs/Noon/SafeUrl.lean`,
`proofs/Noon/SafeUrlProps.lean`, `proofs/Diff/SafeUrl.lean`):**

The prelude defines `Noon.SafeUrl.safeUrl (raw : String) (kind : UrlKind) : Bool`
and proves over all strings (wired into `proofs/Noon.lean`, audited in
`proofs/Audit.lean`, and re-checked by `leanchecker`):

- `safeUrl_nonempty`: accepted strings are non-empty.
- `safeUrl_no_ctrl_or_space`: every character in an accepted string satisfies
  `c.toNat > 0x20 ∧ c.toNat ≠ 0x7f`.
- `safeUrl_sound`: exact equivalence between `safeUrl s k = true` and the
  inductive grammatical specification for `k`.
- `safeUrl_rejects_dangerous_schemes`: any string whose ASCII-lowercased prefix
  is `"javascript:"`, `"data:"`, `"vbscript:"`, `"file:"`, `"blob:"`,
  `"about:"`, `"//"`, or `"/\\"` returns `false` for all `k`.
- `safeUrl_rejects_userinfo`: any `http://` or `https://` URL whose authority
  contains `@` returns `false`.
- `safeUrl_kind_separation`: `safeUrl s .image = true` never accepts an
  ASCII-lowercased `"mailto:"` prefix, and `safeUrl s .link = true` never
  accepts a `"/"` prefix.

`proofs/lakefile.toml` declares `[[lean_exe]]` `safeurl-diff`
(`root = "Diff.SafeUrl"`), `flake.nix` adds `./src/safe_url.rs` to `proofsSrc`,
and `checks.proofs` builds `safeurl-diff` and runs a 3-way differential
comparing Lean (`Noon.SafeUrl.safeUrl`), Rust (`src/safe_url.rs`), and Node
(`runtime/core.mjs::safeUrl`) across the shared edge-case table and a seeded
corpus of generated strings.

---

## 2. `Img`

`Img` is a void element emitted as `<img>`; a `{ ... }` body fails with the
existing void-element diagnostic. Writing `Image(...)` in a view emits a
teaching diagnostic (`` unknown view element `Image` ``, label
`` use `Img` instead of `Image` ``) when `Image` is not a declared view.

| Prop | Type | Rule |
|---|---|---|
| `src:` | `String` | Required. Safe-URL grammar, `"image"`. |
| `alt:` | `String` | Required. `alt: ""` marks a decorative image and emits `alt=""`. |
| `loading:` | `ImgLoading` | Optional. `ImgLoading::Lazy` emits `loading="lazy"`, `ImgLoading::Eager` emits `loading="eager"`; omitted emits nothing. |

Standard non-container inline layout props (`width:`, `height:`, `min_height:`,
`max_width:`, `align_self:`, `grow:`, `pad:`, `style:`) work as on other
elements. `on_click:` and `on_focus:` are rejected (Sections 7.3 and 7.4).
Missing `src:` or `alt:` is a compile error:

```
error: `Img` requires `alt:`
  --> ...
   |   ^^^ describe the image, or write `alt: ""` for a decorative image
```

Attribute order in SSR and client output: `class`, `src`, `alt`, `loading`.

**CSP (`runtime/server_host.mjs`):** `HTML_CSP` adds
`img-src 'self' https: http:` so browsers load the exact URL schemes
`safe_url(..., "image")` permits while still blocking `data:`, `blob:`, and
inline script/style sources.

---

## 3. `Link` with `href:` and `new_tab:`

`Link` takes exactly one of:

- `to: Routes::<View>(...)` — an internal typed route, or
- `href: String` — an external URL, checked with `"link"`.

| Situation | Diagnostic | Label |
|---|---|---|
| both | `` `Link` cannot have both `to:` and `href:` `` | — |
| neither | `` `Link` requires `to:` or `href:` `` | `` `to: Routes::<View>(...)` for a route, `href:` for an external URL `` |
| `String` passed to `to:` | existing type error | `` use `href:` for an external URL `` |
| `new_tab: true` with a `mailto:` literal (ASCII case-insensitive) | `` `new_tab` does not apply to `mailto:` links `` | — |
| non-literal `new_tab:` | `` `new_tab:` requires a static `Bool` literal (`true` or `false`) `` | — |

`new_tab: Bool` is an optional static literal (default `false`). Dynamic
`href:` values with `new_tab: true` emit `target="_blank"` whenever `safeUrl`
accepts them.

| Form | Attributes (after `class`) | Click |
|---|---|---|
| `Link(..., to: r)` | `href` | client navigation (below) |
| `Link(..., to: r, new_tab: true)` | `href`, `target="_blank"` | browser opens a new tab |
| `Link(..., href: u)` | `href`, `rel="noopener noreferrer"` | browser navigation |
| `Link(..., href: u, new_tab: true)` | `href`, `target="_blank"`, `rel="noopener noreferrer"` | browser opens a new tab |

**Client navigation and `on_click:`:**

- `Link(to:)` without `new_tab:` handles click through `runtime/client_view.mjs`
  (`src/nir_view.rs` preserves any user `on_click:` alongside link navigation
  instead of dropping it).
- When `ev.button !== 0` or any of `ev.ctrlKey`, `ev.metaKey`, `ev.shiftKey`,
  `ev.altKey` is set, the listener returns immediately without calling
  `ev.preventDefault()`, running `on_click:`, or navigating, so browser
  open-in-new-tab and download behaviors work.
- Otherwise, for `Link(to:)` without `new_tab:`:
  - When no `on_click:` is present and `cx.host.followLink?.(href)` returns
    `true`, the listener returns without calling `ev.preventDefault()` so the
    browser navigates natively.
  - Otherwise (including whenever `on_click:` is present), the listener calls
    `ev.preventDefault()` synchronously, awaits `on_click:` (tracking whether
    `goto` ran via a per-handler navigation spy on `hCtx.host.navigate`), and
    navigates to the link's route unless `on_click:` already navigated via
    `goto` or threw.
- `on_click:` on `Link(href:)` is valid only with `new_tab: true`
  (`` `on_click` on an external `Link` requires `new_tab: true` ``, label
  `` the page unloads before the handler finishes ``). When a dynamic `href:`
  fails `safeUrl` and renders a placeholder `<a>`, `on_click:` does not run.
- `on_click:` on `Link(to:, new_tab: true)` runs on unmodified primary clicks
  without calling `ev.preventDefault()`, letting the browser open the new tab.

**`noon drive`:** `<a>` elements are never folded into `k: 0` static markup in
`src/emit/view.rs`; the client runtime records each `<a>`'s link kind
(`"internal"`, `"internal_new_tab"`, or `"external"`) in a `WeakMap` without
adding DOM attributes. When a `click` (on `<a>` or a descendant of `<a>`)
completes without `defaultPrevented`, `driver.mjs` reports leaving the
application without navigating the simulated client:

| Clicked `<a>` (or descendant) | Drive output |
|---|---|
| `Link(href:)` with a valid `href` | `click <client> <selector> -> external <url>` |
| `Link(to:, new_tab: true)` | `click <client> <selector> -> new tab <url>` |
| `Link(to:)` clicked `with` a modifier | `click <client> <selector> -> browser default <url>` |
| placeholder `<a>` (no `href`) or normal `Link(to:)` | *(no output, matching `click` on `Button`)* |

---

## 4. `Select` and `SelectOption`

`Select` emits `<select>`; `SelectOption` emits `<option>`.

**`Select` props:**

| Prop | Type | Rule |
|---|---|---|
| `value:` | `String` | Required. |
| `on_change:` | handler with one `String` parameter | Required: `on_change: { v => ... }`. |
| `aria_label:` | `String` | Required unless the `Select` is inside a `Label`; emitted as `aria-label`, matching `Input` and `TextArea`. |
| `disabled:` | `Bool` | Optional. |

`on_focus:` and standard non-container inline layout props (`width:`,
`height:`, `min_height:`, `max_width:`, `align_self:`, `grow:`, `pad:`,
`style:`) work as on `Input`. `on_change:` is rejected on all elements other
than `Select` (on `Input` and `TextArea`, with label
`` use `on_input:` on `Input` `` / `` use `on_input:` on `TextArea` ``);
`on_input:` on `Select` is rejected with label `` use `on_change:` on `Select` ``.

**`SelectOption` props:** a required direct `String` text argument (no
`{ ... }` body), required `value: String`, and optional `disabled: Bool`.
`SelectOption` rejects `{ ... }` bodies, `style:`, layout props, and event
handlers. Writing `Option(...)` inside `Select` fails with label
`` use `SelectOption` inside `Select` ``.

**Content model:** only `SelectOption` may appear directly inside `Select`
(including through `if`, `if Pat =`, `match`, and `.each`), and `SelectOption`
may appear only directly inside `Select`. Invalid children (including bare
text and child view calls) inside `Select` fail with
`` `Select` can only contain `SelectOption` ``; `SelectOption` outside `Select`
fails with `` `SelectOption` must be directly inside `Select` ``. `Select` is
phrasing content, like `Input`, and as an interactive element it cannot appear
inside `Button` or `Link`.

**Selection parity and surgical DOM sync:**

- SSR emits the bare `selected` attribute on the first `<option>` whose `value`
  equals `Select`'s `value` (exact string equality).
- On client creation (`createNode`), adoption (`adoptNode`), `value:` updates
  (`updatePart`), dynamic child list/region/descendant updates inside
  `<select>` (`.each` / `if` / `match` adding, removing, reordering, or
  updating `<option value>` in place), and after an `on_change` handler
  finishes (snapping `select.value` back to the bound `value:` if `on_change`
  left state unchanged), the client synchronizes `<option>` `selected`
  attributes and `select.value` **after** child `<option>` nodes are
  mounted/updated:
  - The first `<option>` matching `Select`'s `value` gets `selected` (and all
    other `<option>`s have `selected` removed), and `select.value` is assigned
    to that value.
  - During `adoptNode`, `setAttribute("selected", "")` /
    `removeAttribute("selected")` are called only when `hasAttribute("selected")`
    differs from the desired state, preserving zero `domOps` on matching SSR
    markup.
  - When no option matches, no `<option>` has `selected`, `select.value` is not
    forced to an unmatched string, and the browser selects the first
    non-disabled option.
- A placeholder option (`SelectOption("Choose...", value: "")`) makes an empty
  value explicit.

**Events:** `change` bubbles and is handled through `runtime/client_view.mjs`
delegation, passing `ev.target.value` to `on_change`.

**`SimDOM`:** `selected` serializes as a bare boolean attribute. `<select>`
tracks selectedness separately from `selected` attributes and initializes its
selected option from `<option selected>` children when parsed or mounted (so
`select.value` matches SSR immediately on adoption). Its `value` getter returns
the selected option's value, else the first non-disabled option's, else `""`;
its setter selects the first matching option and clears selection when none
matches. A `disabled` `<select>` ignores `click`/`input`/`change` dispatch just
like disabled `input`/`textarea`.

**`noon drive`:** `select <client> <selector> "<value>"` fails unless the
target is an enabled, non-inert `<select>` with an enabled `<option>` of
exactly that value; it then focuses the `<select>`, selects the option, and
dispatches `input` and then `change` (both bubbling), as a user selection does.

---

## 5. `Dialog`

`Dialog` emits a native `<dialog>` and is always modal. Conditional opening
and closing use standard Noon control flow (`if`, `if Pat =`, `match`) rather
than an `open:` prop (passing `open:` to `Dialog` fails with label
`` wrap `Dialog` in `if cond { ... }` instead of `open:` ``):

```
if Some(item) = Ui.selected {
  Dialog(aria_label: "Item details", on_close: { Ui.selected <- None }) {
    H2(item.title)
    Button("Close", on_click: { Ui.selected <- None })
  }
}
```

| Prop | Type | Rule |
|---|---|---|
| `aria_label:` | `String` | Required; emitted as `aria-label`. |
| `on_close:` | handler (no parameters) | Required; runs when the user asks to close the dialog (Escape). |

Container and layout props (`layout:`, `columns:`, `gap:`, `align:`,
`justify:`, `align_self:`, `grow:`, `width:`, `height:`, `min_height:`,
`max_width:`, `pad:`, `style:`) work as on `Box`. `on_click:` and `on_focus:`
are rejected on `Dialog`.

**Placement:** `Dialog` is a block element (Section 6). It cannot appear in a
phrasing position, inside an interactive element, inside table or list
structure elements, inside another `Dialog`, inside `.each`, or inside
`when Route::Loading` / `when Route::NotFound`:

- Inside an invalid parent: `` `Dialog` cannot appear inside `P` `` (with the
  parent's name, label `` place the `Dialog` in a view body or block container ``).
- Inside `.each`: `` `Dialog` cannot appear inside a loop `` (label
  `` move the `Dialog` out of the loop and select the item with a client resource ``).
- Inside `when Route::Loading` / `when Route::NotFound`:
  `` `Dialog` cannot appear in a route fallback block ``.

These placement checks propagate transitively across child views through
`ViewSummary` in `src/check/view.rs`.

### 5.1 Surgical mounting and SSR adoption

- When the enclosing `if` / `if Pat =` / `match` branch is inactive, nothing is
  emitted in SSR or on the client, and the body is not evaluated.
- When the branch is active:
  - **SSR** emits `<dialog class="..." open aria-label="...">...</dialog>`. A
    parsed `open` attribute renders the dialog non-modally (no top layer,
    backdrop, or inertness) until the client adopts it.
  - **Client creation (`createNode`):** saves `document.activeElement` (when
    focusable), creates `<dialog>` without the `open` attribute, mounts its
    children, attaches direct non-bubbling `cancel` and `close` listeners on
    the `<dialog>` element (delegation on `root` cannot observe non-bubbling
    events), inserts the `<dialog>` into its parent, and queues `el.showModal()`
    in a post-mount pass that runs immediately after the enclosing top-level
    insertion connects the subtree to `document` (avoiding `InvalidStateError`
    when a `Dialog` is created inside a newly created container). `showModal()`
    pushes the dialog onto the top-layer modal stack and sets the `open`
    attribute, so client markup matches SSR.
  - **Client SSR adoption (`adoptNode`):** adopts the existing `<dialog open>`
    node and its children, attaches the `cancel` and `close` listeners, and
    promotes the non-modal SSR dialog to modal by removing `open` (without
    firing `on_close`) and calling `el.showModal()` (in document order when
    multiple dialogs start open). Calling `showModal()` directly on an
    already-`open` non-modal `<dialog>` throws `InvalidStateError` in browsers
    and `SimDOM`.
  - **Surgical updates while mounted:** changes to `aria_label:`, styles, or
    descendants patch in place via `updatePart` without recreating `<dialog>`,
    re-calling `showModal()`, or disturbing focus inside the dialog.
  - **Client unmount and region switches:** `removeRange` (used on region
    branch switches, missing route parameters, and `mountRoute`'s `unmount()`)
    runs unmount cleanup on the outgoing subtree **before** creating any
    incoming branch (capturing `before = p.mk ?? old[old.length - 1].nextSibling`
    first). Dialog unmount removes the `cancel`/`close` listeners, pops the
    dialog from the modal stack, removes `<dialog>` (never firing `on_close`),
    and restores focus to the saved element if it is still connected, not
    inert, and focusable (otherwise `body`). When switching directly from one
    `Dialog` to another in a region, the outgoing dialog unmounts and restores
    focus first so the incoming dialog saves the pre-dialog element and takes
    focus cleanly.

To preserve `src/emit/link.rs`'s identifier-based tree-shaking
(`v07_surgical_client`), `mountView` and its core tree walkers must not
lexically reference dialog helper names; instead, `src/emit/view.rs` passes a
dialog runtime hook object into `mountView(..., hooks)` only when the compiled
program contains at least one `Dialog`. Programs that do not use `Dialog` emit
no dialog code, no `.focus(` calls, and no `activeElement` reads.

### 5.2 Close requests and `on_close`

Each mounted `<dialog>` has a direct `cancel` listener and `close` listener:

- The `cancel` listener calls `ev.preventDefault()` synchronously. If
  `ev.defaultPrevented` is now `true` (meaning `cancel` was cancelable, so
  `close` will not follow), it runs `on_close` when this dialog is the topmost
  open dialog (Section 5.4) and does nothing otherwise. If `ev.cancelable` was
  `false`, it returns without running `on_close` and lets the `close` listener
  handle the request once.
- When a browser fires a non-cancelable `cancel` (because the page lacks user
  activation), it then closes the dialog and fires `close`. The `close`
  listener runs `on_close` once; after `on_close` finishes (and reactive flush
  runs), if the `<dialog>` is still connected and `!el.open`, it calls
  `el.showModal()` again.
- Unmounting a dialog when its enclosing branch turns off removes its
  `cancel`/`close` listeners first and never runs `on_close`.

Source state stays the only source of truth.

### 5.3 Focus

- When a `Dialog` mounts, it saves `document.activeElement` (when connected,
  not inert, and focusable).
- `showModal()` focuses the dialog's first focusable descendant, or the dialog
  itself when it has none.
- While the dialog stays mounted, surgical updates keep focus untouched.
- When the dialog unmounts, focus returns to the saved element if it is still
  connected, not inert, and focusable, otherwise to `body`.

### 5.4 Topmost dialog and inertness

Open modal dialogs form a top-layer stack in `showModal()` order (when SSR
adopts several initially open dialogs, they are promoted in document order).
The topmost dialog is the top of that stack (most recently opened). Elements
outside the topmost dialog are inert: in a browser through `showModal()`, in
`SimDOM` by rule. `noon drive` commands (`click`, `input`, `select`, `focus`,
`submit`) targeting an inert element fail with
`` element `<selector>` is inert behind an open dialog ``.

### 5.5 `SimDOM`

`SimElement` gains `open` (a bare boolean attribute in serialization),
`showModal()`, and `close()`. `showModal()` pushes the dialog onto the
document's modal stack (returning without effect if it is already open and
modal, and throwing `InvalidStateError` if it is open non-modally or not
connected, as browsers do). `close()` pops the dialog from the modal stack,
clears `open`, and dispatches `close`.

`SimDOM` tracks user activation: `click`, `select`, `input`, and any `key`
other than `Escape` grant it, and a canceled `cancel` consumes it.
`key <client> Escape` with an open dialog fires `cancel` on the topmost dialog
(top of the modal stack), cancelable only while activation is held. If the
event is not canceled, the dialog closes and `close` fires.

---

## 6. Tables, lists, and text elements

| Element | HTML | Direct text argument | Permitted parent | Permitted element children |
|---|---|---|---|---|
| `Table` | `table` | no | block position | `Thead`, `Tbody` |
| `Thead`, `Tbody` | `thead`, `tbody` | no | `Table` | `Tr` |
| `Tr` | `tr` | no | `Thead`, `Tbody` | `Th`, `Td` |
| `Th`, `Td` | `th`, `td` | yes, or `{ ... }` | `Tr` | flow content |
| `Ul`, `Ol` | `ul`, `ol` | no | block position | `Li` |
| `Li` | `li` | yes, or `{ ... }` | `Ul`, `Ol` | flow content |
| `Pre` | `pre` | yes, or `{ ... }` | block position | phrasing content |
| `Kbd`, `Strong`, `Code` | `kbd`, `strong`, `code` | yes, or `{ ... }` | any position that accepts phrasing content | phrasing content |

**Positions:**

- A *phrasing position* is the body of `P`, `Span`, `H1`..`H6`, `Pre`, `Kbd`,
  `Strong`, `Code`, `Button`, or `Link`. Only phrasing content may appear
  there: text, `Span`, `Kbd`, `Strong`, `Code`, `Link`, `Button`, `Img`,
  `Input`, `TextArea`, `Select`, and `Label` (interactive elements still cannot
  nest).
- A *block position* is any other element body or view body, subject to the
  parent rules above.
- Block elements (`Table`, `Ul`, `Ol`, `Pre`, `Dialog`, `Spacer`, and the
  existing containers) are rejected in phrasing positions, extending today's
  block-in-`P`/`Span` rule.

**Checker:** `ViewAncestors` in `src/check/view.rs` gains
`parent_elem: Option<&'static str>`, set when entering an element body and
carried unchanged through `if`, `if Pat =`, `match`, and `.each`. Direct-child
HTML structure elements (`SelectOption`, `Thead`, `Tbody`, `Tr`, `Th`, `Td`,
`Li`) must appear directly inside their required parent element (including
through `if`, `if Pat =`, `match`, and `.each`), not across an opaque child
view call. Structural parents (`Table`, `Thead`, `Tbody`, `Tr`, `Ul`, `Ol`,
`Select`) also reject bare text expressions and direct child-view calls with
their `` `<Parent>` can only contain ... `` diagnostic. `ViewSummary`
propagates phrasing-position, interactive-nesting, `Dialog`, and `on_key`
constraints transitively across child views. When a parent rule and a child
rule both fail (`Tr` in `Ul`), only the child-placement diagnostic is reported.

| Rule | Diagnostic | Label |
|---|---|---|
| `Td`/`Th` outside `Tr` | `` `Td` must be directly inside `Tr` `` | — |
| `Tr` outside `Thead`/`Tbody` | `` `Tr` must be directly inside `Thead` or `Tbody` `` | `` wrap rows in `Tbody { ... }` `` |
| `Thead`/`Tbody` outside `Table` | `` `Thead` must be directly inside `Table` `` | `` wrap in `Table { ... }` `` |
| other child of `Table` | `` `Table` can only contain `Thead` or `Tbody` `` | — |
| other child of `Thead`/`Tbody` | `` `Thead` can only contain `Tr` `` | — |
| other child of `Tr` | `` `Tr` can only contain `Th` or `Td` `` | — |
| `Li` outside `Ul`/`Ol` | `` `Li` must be directly inside `Ul` or `Ol` `` | — |
| other child of `Ul`/`Ol` | `` `Ul` can only contain `Li` `` | `` wrap the content in `Li` `` |
| block element in a phrasing position | `` block element `Table` cannot appear inside `H1` `` | `` use a container such as `Column`, `Row`, or `Section` instead `` |
| container layout props on table elements | `` layout props are not valid on `Td` `` | `` table elements use table layout `` |
| `pad:`, sizing, `align_self:`, or `grow:` on `Thead`/`Tbody`/`Tr` | `` `pad` is not valid on `Tr` `` | `` apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:` `` |

**Layout prop rules for new elements:**

- `Ul`, `Ol`, and `Li` are container elements (`ElemKind::Container`) and
  accept container and inline layout props (`layout:`, `columns:`, `gap:`,
  `align:`, `justify:`, `align_self:`, `grow:`, `width:`, `height:`,
  `min_height:`, `max_width:`, `pad:`, `style:`).
- `Pre`, `Kbd`, `Strong`, and `Code` are text elements (`ElemKind::Text`) and
  accept `style:` and non-container inline layout props (`width:`, `height:`,
  `min_height:`, `max_width:`, `pad:`, `align_self:`, `grow:`), rejecting
  container layout props.
- Container layout props (`layout:`, `gap:`, `columns:`, `align:`, `justify:`)
  are rejected on `Table`, `Thead`, `Tbody`, `Tr`, `Th`, and `Td`. `Table`,
  `Th`, and `Td` accept `style:` and standard non-container inline layout props
  (`width:`, `height:`, `min_height:`, `max_width:`, `pad:`, `align_self:`,
  `grow:`); structural wrappers `Thead`, `Tbody`, and `Tr` accept `style:`
  only (rejecting `pad:`, sizing, `align_self:`, and `grow:`).

**`Pre` line feeds:** SSR (`src/emit/ssr.rs`, plus static HTML in
`src/emit/view.rs`) emits a line feed immediately after `<pre>`, matching the
HTML parser and `SimDOM`'s `<pre>` leading-LF strip (`runtime/sim_dom.mjs`), so
a `Pre` whose text starts with `\n` renders identically in SSR and client.

**Documentation:** `docs/language.md` lists all 44 built-in HTML view
elements (documenting `on_key` under views/shortcuts), updates the compile-time
built-in count (`19` to `25`), style property count (`23` to `27`), built-in
enum table, single-payload built-in variants list (`Key::Char`), text-bearing
HTML elements list, and view-props table, with exact parity verified by
`v09_doc_surface_parity` in `tests/v09_suite.rs` (removing `` `Ul` ``,
`` `Ol` ``, `` `Li` `` from its `forbidden` list).

**Unknown elements & casing hints:** in view-statement position, a `PascalCase`
name followed by `{` or `(...) {` is parsed as `StmtKind::Element`. If it names
a declared `view`, `src/check/view.rs` reports
`` view `Name` does not accept a `{ ... }` body ``; otherwise (if not a built-in
view element), it reports `` unknown view element `Name` `` instead of
`` unexpected `{` `` (with casing hints `THead` → `Thead` and `TBody` →
`Tbody`, matching existing `Textarea` → `TextArea`, and `Image(...)` → `Img`).

---

## 7. DOM event parity in `SimDOM`

### 7.1 Event objects and dispatch

Events carry `type`, `target`, `currentTarget` (updated per node),
`eventPhase`, `bubbles`, `cancelable`, `defaultPrevented`, `stopPropagation()`,
and `preventDefault()` (which has no effect when `cancelable` is false).
Keyboard events add `key`, `ctrlKey`, `altKey`, `shiftKey`, `metaKey`,
`isComposing`, `keyCode`, and `repeat`; click events add `button` and the four
modifier flags.

| Event | Bubbles | Cancelable |
|---|---|---|
| `click`, `keydown`, `submit` | yes | yes |
| `input`, `change`, `focusin` | yes | no |
| `focus`, `close` | no | no |
| `cancel` | no | per Section 5.5 |

`dispatchEvent` implements WHATWG DOM event dispatch:

- The propagation path (target, each ancestor up to `body`, then the simulated
  document) is snapshotted before any listener runs. The simulated document
  has `addEventListener` and `removeEventListener`, and `SimElement` gains
  `removeEventListener`.
- Listeners on each node run in registration order. Each listener is invoked
  synchronously and runs until its first `await` suspends it. After each
  listener returns, `SimDOM` performs a microtask checkpoint
  (`await Promise.resolve()`), flushing already-resolved microtasks as a
  browser does between listeners for user-initiated events (HTML "clean up
  after running script").
- After a node's listeners finish, propagation stops if `stopPropagation()` was
  called; otherwise it continues along the snapshotted path. Non-bubbling
  events stop after the target.
- The default action runs after the propagation walk and its final checkpoint,
  unless `defaultPrevented`.
- `dispatchEvent(type, init)` returns a promise resolving to a dispatch result
  `{ event, defaultPrevented, handlersSettled }` once the propagation walk,
  inter-listener microtask checkpoints, and default action complete. Unresolved
  promises from `async` listeners are collected in `handlersSettled`
  (`Promise.all(running)`) without blocking propagation or `driver.mjs`'s
  subsequent `drain(client)`; `driver.mjs` attaches
  `handlersSettled.catch((err) => client.handlerErrors.push(err))` before
  draining the request queue so handler rejections surface deterministically
  when settled.
- `v07_sim_dom_events` in `tests/suite.rs` is updated in Slice 1 for uppercase
  `tagName`, awaited inter-listener checkpoints, and the
  `{ event, defaultPrevented, handlersSettled }` dispatch result, and extended
  with `v10_sim_dom_events` for the new WHATWG behaviors.

### 7.2 Requests during dispatch (`ClientSession` integration)

In `noon drive`, `ClientSession` (`runtime/client_store.mjs`, `autoServe:
false`) queues every handler request (`run`, `call`, route refresh, `navigate`)
in a FIFO queue. No queued request starts until the current drive command's
event propagation walk and default action finish. `driver.mjs` then drains the
FIFO in order (preserving `hold`/`release`) and settles handler continuations
as replies arrive. Because no request or timer runs during propagation, each
inter-listener microtask checkpoint is deterministic, and `call ServerAction()`
never deadlocks with dispatch.

### 7.3 Focus model

- `SimElement.tagName` returns the uppercase tag name for HTML elements, as
  browsers do; serialization, CSS selectors, internal `SimDOM` tag checks, and
  `runtime/client_view.mjs::domPath` compare/emit lowercase tags.
- `SimElement` gains `contains(node)`, `querySelectorAll(tag)` (tag selectors,
  document order), `focus(options)`, `isConnected`, and, on `input` and
  `textarea`, `selectionStart`, `selectionEnd`, `selectionDirection`, and
  `setSelectionRange`.
- The simulated document's `activeElement` returns the focused element while
  it is connected, not inert, and still focusable (not disabled, and if `<a>`,
  still has `href`), and `body` otherwise.
- Focusable elements are `button`, `input`, `textarea`, `select`, and `a` with
  `href`, when not disabled and not inert, plus a `<dialog>` with no focusable
  descendant while `showModal()` focuses it. `focus()` on a focusable element
  that is already `document.activeElement` is a no-op (matching WHATWG focusing
  steps). Otherwise it updates `activeElement` and dispatches `focus`
  (non-bubbling) followed by `focusin` (bubbling, required by delegated
  `on_focus:`).
- `click` on a focusable element focuses it before dispatch.
- The drive `input` and `select` commands focus their target first (triggering
  `focus`/`focusin` if it was not already focused). Because
  `examples/screenplay.noon` attaches `on_focus: { select_only!(block) }` to
  its `TextArea` (setting a client-only tag absent from SSR),
  `tests/drive/v07/{client,counters,hold,replies,textarea}.drive` are updated
  in Slice 1 to account for focus before `input` (focusing the target before
  asserting `dom_ops == 0` on keystrokes, and not asserting `ssr_parity` while
  client-only `Selected` is active).
- `focus <client> <selector>` calls `focus()` and fails on a non-focusable
  element with `` element `<selector>` is not focusable ``.
- `on_focus:` is valid only on `Button`, `Link`, `Input`, `TextArea`, and
  `Select` (`` `on_focus` is only valid on focusable elements ``).
- Under surgical DOM, in-place updates keep existing focus without recreating
  nodes or re-firing `focus`; only `Dialog` open/close moves and restores
  focus (Section 5.3).

### 7.4 `on_click:` only on `Button` and `Link`

```
error: `on_click` is only valid on `Button` and `Link`
  --> ...
   |   ^^^^^^^^ put the main action in a `Button` or `Link`, or use `on_key`
```

Clicks on non-interactive descendants still bubble to `root` and `document`,
which delegated click listeners, form submission, and `on_key` rely on.

### 7.5 Navigation and documents

`mountRoute`'s `unmount` removes the document `keydown` listener (when
installed) and detaches active dialogs. `noon drive`'s `connect`, `navigate`,
and redirects call `unmount()` on the previous mounted route and create a fresh
simulated document (`activeElement` is `body`, no listeners, no open dialogs,
no user activation), matching a browser page load.

`click <client> <selector> [with <Mods>]`, where `<Mods>` is `Ctrl`, `Alt`,
`Shift`, `Meta`, or several joined by `+` (`with Ctrl+Shift`), sets the click's
modifier flags; `button` is always `0`. Trailing `with <Mods>` is recognized
only outside `[...]` brackets and quoted strings so attribute selectors such as
`a[aria-label="Open with Ctrl"]` parse intact. Unknown modifier tokens fail the
script with a `DriveError`.

### 7.6 `SimDOM` deviations from browsers

- `SimDOM` focuses every clicked focusable element; some platforms do not
  focus buttons or links on click, and there a dialog's saved focus is `body`.
- `Tab` and `Shift+Tab` do not move focus; drive tests use `focus`.
- Each Escape requests close on the topmost dialog only.
- `<select>` has no picker; `select` sets the value directly.
- There is no scrolling or layout.
- Queued requests start after propagation and default actions finish (Section
  7.2), not on real network timing.

---

## 8. `on_key` shortcuts, `Key`, and `KeyMod`

### 8.1 The `Key` and `KeyMod` enums

`Key` is a built-in compile-time enum whose values map to W3C UI Events
`KeyboardEvent.key`:

| Variant | `ev.key` |
|---|---|
| `Key::Enter`, `Key::Escape`, `Key::Tab`, `Key::Backspace`, `Key::Delete` | `"Enter"`, `"Escape"`, `"Tab"`, `"Backspace"`, `"Delete"` |
| `Key::Space` | `" "` |
| `Key::ArrowUp`, `Key::ArrowDown`, `Key::ArrowLeft`, `Key::ArrowRight` | `"ArrowUp"`, `"ArrowDown"`, `"ArrowLeft"`, `"ArrowRight"` |
| `Key::Home`, `Key::End`, `Key::PageUp`, `Key::PageDown` | `"Home"`, `"End"`, `"PageUp"`, `"PageDown"` |
| `Key::Char("<c>")` | the character `<c>` |

`Key::Char` takes one positional argument, matching built-in single-value
variants (`Stamped::Confirmed(v)`, `Some(x)`): a string literal of exactly one
Unicode scalar value other than space or ASCII control characters
(`c.toNat > 0x20 ∧ c.toNat ≠ 0x7f`). `ev.key` is the typed character, so with
Caps Lock on the J key produces `"J"` and does not match `Key::Char("j")`.

| Argument | Diagnostic | Label |
|---|---|---|
| `" "` | `` `Key::Char` needs one printable character `` | `` use `Key::Space` `` |
| `"\t"` | `` `Key::Char` cannot be a control character `` | `` use `Key::Tab` `` |
| `"\n"` or `"\r"` | `` `Key::Char` cannot be a control character `` | `` use `Key::Enter` `` |
| other control char (`U+0000`–`U+001F`, `U+007F`) | `` `Key::Char` cannot be a control character `` | — |
| a unit variant's `ev.key` (`"Escape"`) | `` `Key::Char` needs one printable character `` | `` use `Key::Escape` `` |
| anything else not one character (`""`, `"ab"`) | `` `Key::Char` needs one printable character `` | `` write one character, e.g. `Key::Char("j")` `` |

`KeyMod` is a built-in compile-time enum with four unit variants:
`KeyMod::Ctrl`, `KeyMod::Alt`, `KeyMod::Shift`, and `KeyMod::Meta`.

`Key` values are valid only in `on_key`
(`` `Key` values are only valid in `on_key` ``), and `KeyMod` values are valid
only inside `on_key`'s `with [...]` modifier list
(`` `KeyMod` values are only valid in `on_key` `with [...]` ``).

### 8.2 The `on_key` directive

```
on_key Key::Char("j") { focus_next!() }
on_key Key::Char("f") with [KeyMod::Ctrl] { Ui.search_open <- true }
on_key Key::ArrowDown with [KeyMod::Shift] { extend_selection!() }
```

**Grammar:** `on_key` is a contextual view statement starter recognized in
view-statement position only when followed by a `TypeIdent` (so `snake_case`
locals, parameters, and functions named `on_key` stay legal, and `on_key:` with
a colon stays free for future element-local props):

```text
on_key <KeyExpr> [with [<KeyMod>, ...]] { <handler_stmts> }
```

- `<KeyExpr>` is a static `Key::*` value.
- Optional `with [...]` takes a non-empty list of distinct static `KeyMod::*`
  variants.
- `{ <handler_stmts> }` is a zero-parameter handler block (checked with the
  same rules as `on_click: { ... }`, rejecting `{ x => ... }` headers).
- Conditional bindings are wrapped in `if`, `if Pat =`, or `match` (like every
  other view statement).

**Static rejections:**

- Non-`Key` expression: `` `on_key` requires a `Key::*` value ``.
- Empty `with []`: `` `with` modifier list cannot be empty `` (label
  `` omit `with [...]` for an unmodified key ``).
- Non-`KeyMod` entry in `with [...]`:
  `` `with` expects `KeyMod::Ctrl`, `KeyMod::Alt`, `KeyMod::Shift`, or `KeyMod::Meta` ``.
- Duplicate modifier in `with [...]`:
  `` duplicate modifier `KeyMod::Ctrl` `` (with the modifier's name).
- `KeyMod::Alt` with `Key::Char`:
  `` `KeyMod::Alt` cannot be combined with `Key::Char` `` (label
  `` `Alt` changes the typed character on some keyboards ``).
- `KeyMod::Shift` with `Key::Char`:
  `` `KeyMod::Shift` cannot be combined with `Key::Char` `` (label
  `` write the shifted character, e.g. `Key::Char("J")` ``).
- `Key::Tab` without `KeyMod::Ctrl`, `KeyMod::Alt`, or `KeyMod::Meta`:
  `` `Key::Tab` requires `KeyMod::Ctrl`, `KeyMod::Alt`, or `KeyMod::Meta` ``
  (label `` `Tab` moves keyboard focus; add a modifier ``).
- Any `on_key Key::Escape` (with or without `with [...]`) inside a `Dialog`
  (directly or through a child view):
  `` `on_key` for `Key::Escape` is not allowed inside `Dialog` `` (label
  `` the dialog's `on_close` handles Escape ``).

`on_key` emits no DOM nodes, in SSR or on the client. It may appear in block
positions (view bodies, block containers, `Dialog`, `Li`, `Td`, `Th`), and not
in phrasing positions, interactive elements, `Select`, table/list structure
elements, `.each`, or `when Route::Loading` / `when Route::NotFound`:

- Invalid parent: `` `on_key` cannot appear inside `Button` `` (with the
  parent's name, label `` place `on_key` in a view body or block container ``).
- Inside `.each`: `` `on_key` cannot appear inside a loop ``.
- Inside `when Route::Loading` / `when Route::NotFound`:
  `` `on_key` cannot appear in a route fallback block ``.

**Scope:** an `on_key` inside a `Dialog` (directly or through child views)
belongs to that dialog; every other `on_key` belongs to the page.

**Duplicates:** within a scope (page or one `Dialog`), two bindings with the
same key and modifier set are a compile error
(`` duplicate `on_key` for `Ctrl+f` in this scope ``) whenever they are
unconditionally active together—that is, both are unconditional in that scope
(including through unconditional child-view calls, where calling a view with an
`on_key` twice counts as two bindings) or both appear unconditionally in the
same branch of one `if`, `if Pat =`, or `match`. Bindings in different branches
of one `if`/`match` are mutually exclusive and allowed; bindings guarded by
separate conditions (or one unconditional and one conditional binding) are
allowed, and when several conditional bindings are active at run time, the
first active binding in document order wins.

### 8.3 Dispatch and Lean proof

Each mounted route that contains at least one reachable `on_key` installs one
`keydown` listener on `document` via a tree-shakable hook object passed into
`mountView(..., hooks)` by `src/emit/view.rs` (omitted when the program has no
`on_key`, preserving `v07_surgical_client`), and removes it on `unmount`. Under
surgical DOM, `TNode::KeyBind` nodes participate in the live mounted part tree
(`cx.top`) so the active binding list always reflects document order across
`if`/`match` regions, child views, and `Dialog` scopes without rebuilding DOM
nodes or adding listeners. In `src/nir_view.rs`, `TNode::KeyBind` is treated as
non-rendering (like `TNode::Local`) by `rendering()` and `finish_nodes()`,
while regions containing only `on_key`s keep a comment marker (`marker = true`)
so `updatePart` always has a DOM anchor.

`export function matchKeyBind(openDialogs, active, ev, bindings)` in
`runtime/client_view.mjs` (`src/emit/link.rs` strips `export ` when linking
`client.mjs`) evaluates the pure dispatch decision:

1. If `ev.defaultPrevented`, `ev.isComposing`, or `ev.keyCode === 229`, return
   no match.
2. If `openDialogs` is non-empty and `ev.key === "Escape"`, return no match
   (the topmost dialog's close request handles Escape, Section 5.2).
3. Restrict eligible bindings to those belonging to the topmost open dialog
   (the top of the modal dialog stack), or page bindings when no dialog is
   open.
4. If `active` is an `input`, `textarea`, `select`, or `contenteditable`
   element, skip bindings with `!(ctrl || alt || meta)`. If `active` is a
   `button` or an `a` with `href`, skip bindings for `Key::Enter` or
   `Key::Space` when `!(ctrl || alt || meta || shift)`.
5. A binding matches when its key equals `ev.key` and `ctrl`, `meta`, and
   `alt` equal `ev.ctrlKey`, `ev.metaKey`, and `ev.altKey`. For unit variants,
   `shift` must also equal `ev.shiftKey`; for `Key::Char`, `ev.shiftKey` is not
   compared.
6. Return the first matching eligible binding in document order.

When `matchKeyBind` returns a match, the `keydown` listener calls
`ev.preventDefault()` synchronously and then runs the binding's handler block.
Unmatched keys are left to the browser.

**Lean proof and 2-way differential (`proofs/Noon/KeyBind.lean`,
`proofs/Noon/KeyBindProps.lean`, `proofs/Diff/KeyBind.lean`):**

The prelude defines `Noon.KeyBind.dispatchKey` and proves over all dialog
stacks, active element targets, keyboard events, and binding lists (wired into
`proofs/Noon.lean`, audited in `proofs/Audit.lean`, and re-checked by
`leanchecker`):

- `dispatch_default_prevented_none`: `ev.defaultPrevented = true → dispatchKey ... = none`.
- `dispatch_composing_none`: `ev.isComposing = true ∨ ev.keyCode = 229 → dispatchKey ... = none`.
- `dispatch_dialog_escape_none`: `openDialogs ≠ [] ∧ ev.key = "Escape" → dispatchKey ... = none`.
- `dispatch_dialog_scope_isolation`: when `openDialogs` has topmost dialog `d`,
  any returned binding belongs to `d` (never a page binding or lower dialog).
- `dispatch_page_scope_when_no_dialog`: when `openDialogs = []`, any returned
  binding belongs to the page scope (never a dialog).
- `dispatch_text_field_requires_modifier`: when `active` is a text field
  (`input`, `textarea`, `select`, or `contenteditable`), any returned binding
  has `ctrl = true ∨ alt = true ∨ meta = true`.
- `dispatch_interactive_skips_bare_enter_space`: when `active` is `button` or
  `a[href]`, dispatch never returns an `Enter` or `Space` binding with
  `ctrl = false ∧ alt = false ∧ meta = false ∧ shift = false`.
- `dispatch_first_eligible`: `dispatchKey ... = some b` iff global dispatch is
  not suppressed and `bindings` splits as `pre ++ b :: suf` where `b` is
  eligible and matches and no element of `pre` does.

`proofs/lakefile.toml` declares `[[lean_exe]]` `keybind-diff`
(`root = "Diff.KeyBind"`), `flake.nix` adds `./runtime/client_view.mjs` to
`proofsSrc`, and `checks.proofs` builds `keybind-diff` and runs a 2-way
differential comparing Lean (`Noon.KeyBind.dispatchKey`) against Node
(`runtime/client_view.mjs::matchKeyBind`) across combinations of dialog stacks,
active element kinds, `defaultPrevented`, modifiers, composition flags, and
Escape.

### 8.4 `noon drive`

`key <client> [composing] <spec>`, where `<spec>` is
`[Ctrl+][Alt+][Shift+][Meta+]<Key>` and `<Key>` is a `Key` unit variant name
(`Enter`, `ArrowDown`, `Space`, ...) or a single printable character (`j`, `J`,
`?`, `+`, so `Ctrl++` is Ctrl with `+`). A character sets no shift flag on its
own; `Shift+ArrowDown` does. `composing` sets `isComposing`. Unknown keys or
modifiers fail the script with a `DriveError`.

The driver dispatches a bubbling `keydown` on `activeElement`. If it is not
canceled and no modifier (`ctrlKey`, `altKey`, `shiftKey`, `metaKey`) is set,
the driver performs the browser default action:

- `Enter` on a `button` or `a` with `href`, or `Space` on a `button`,
  dispatches `click` on it.
- `Enter` in an `input` inside a `Form` dispatches `submit` on the form.
- `Escape` with an open dialog runs the close request (Section 5.5).

The command prints one line (including `composing ` before `<spec>` when
given):

| Outcome | Output |
|---|---|
| an `on_key` binding matched | `key <client> [composing ]<spec> -> handled` |
| Escape's `cancel` was canceled | `key <client> [composing ]<spec> -> canceled dialog` |
| Escape closed a dialog | `key <client> [composing ]<spec> -> closed dialog` |
| a default action ran | `key <client> [composing ]<spec> -> default <action>` (`click`, `submit`) |
| otherwise | `key <client> [composing ]<spec> -> unhandled` |

### 8.5 `noon plan`

For any route that has at least one reachable `on_key`, `noon plan` (receiving
`&SourceMap` from `src/main.rs`) prints a `keys:` block after `index warnings:`,
grouped by scope (routes with no reachable `on_key` omit `keys:`; empty `page:`
or `dialog` scopes are omitted). Keys format modifiers in canonical order
`Ctrl+Alt+Shift+Meta+` followed by either the unit variant name (`ArrowRight`)
or a JSON-escaped quoted character (`"j"`, `Ctrl+"f"`). Dialogs are identified
by `file:line` (from `SourceMap`), followed by a space and the JSON-quoted
`aria_label:` when it is a string literal, and `(conditional)` marks bindings
inside an `if`, `if Pat =`, or `match`:

```
  keys:
    page: "j", "k", Ctrl+"f", "o" (conditional)
    dialog app.noon:41 "Item details": ArrowRight
```

---

## 9. Style additions

| Property | Value | CSS |
|---|---|---|
| `object_fit:` | `ObjectFit::Cover \| Contain \| Fill \| ScaleDown \| None` | `object-fit:cover\|contain\|fill\|scale-down\|none` |
| `aspect_ratio:` | `(width: <pos Int lit>, height: <pos Int lit>)` | `aspect-ratio:width/height` |
| `overflow:` | `Overflow::Visible \| Hidden \| Auto \| Scroll` | `overflow:visible\|hidden\|auto\|scroll` |
| `white_space:` | `WhiteSpace::Normal \| NoWrap \| Pre \| PreWrap` | `white-space:normal\|nowrap\|pre\|pre-wrap` |

All four properties are valid in `style` declarations only (keeping `0.9`'s
strict inline layout-only boundary; attempting to pass them inline produces the
existing `` move `<prop>:` into a `style` block `` diagnostic). An invalid
`aspect_ratio:` fails with
`` `aspect_ratio` must be `(width: <Int>, height: <Int>)` with positive `Int` literals ``
(label `` e.g. `aspect_ratio: (width: 16, height: 9)` ``). `style_prop_css_names`
(`src/style.rs`) includes `object-fit`, `aspect-ratio`, `overflow`, and
`white-space`.

**Ternary conditionals inside style tuples:** a `cond ? a : b` (nested
recursively) is allowed in any field of a `border`, `border_top`,
`border_right`, `border_bottom`, `border_left`, or `outline` named tuple
`(width:, line:, color:)`, or in any field of a `pad:` named tuple (`(all:)`,
`(x:, y:)`, `(top:, right:, bottom:, left:)`) inside `style` declarations.
`check_style_prop` (`src/style.rs`) validates each field's ternary tree in
place (so an invalid sibling field reports one diagnostic with its original
span, not duplicate diagnostics); `collect_prop_rules` (`src/vir.rs`) and
`StyleLower::prop` (`src/nir_lower.rs`) lift tuple-field ternaries recursively
to ternaries over whole tuples.

**`@layer reset`** (`render_css` in `src/vir.rs`) adds `pre{margin:0}`,
`table{border-collapse:collapse}`, `select{font:inherit;color:inherit}`,
`dialog{border:0;padding:0;color:inherit;background:transparent;max-width:100vw;max-height:100vh}`,
and `dialog::backdrop{background:rgb(0 0 0 / 0.5)}`. `dialog` keeps the user
agent's `margin:auto`, which centers modal dialogs.

---

## 10. Process lifetime

`noon run`, `noon drive`, `noon seed`, and `noon migrate` launch Node through
`node_command` (`src/main.rs`) from `src/emit/mod.rs`.

- On Unix, `noon` sets `NOON_CLEANUP_BUNDLE=1` in the child environment and
  replaces its own process with `node`
  (`std::os::unix::process::CommandExt::exec`), so signals sent to the `noon`
  PID reach `node` directly with no polling loop and no orphan process. If
  `exec` fails, `noon` removes the temp bundle, prints the existing
  `failed to launch node` message, and exits 1. On non-Unix platforms `noon`
  keeps `Command::status()` and removes the bundle afterwards.
- Each entry module (`run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`,
  `migrate_entry.mjs`) removes its own bundle directory **only when**
  `process.env.NOON_CLEANUP_BUNDLE === "1"`:
  - immediately after its dynamic `await import(...)` calls and startup asset
    reads (`run.mjs` and `drive_entry.mjs` read `app.css` and `client.mjs` into
    memory first; static imports stay at 1 to preserve `v07_node_version_check`),
    and
  - before `process.exit(1)` inside the `NODE_CHECK_JS` version-check failure
    path (importing `node:fs`/`node:path`/`node:url` dynamically inside that
    error branch so old-Node runs do not leak the temp bundle).
- Remove the `NOON_PARENT_PID` environment variable and polling loop from
  `run_server` and `run.mjs`. Running a `noon build -o dist` bundle via
  `node dist/run.mjs` does not set `NOON_CLEANUP_BUNDLE` and never deletes the
  built directory.
- `tests/suite.rs` runs every bundle-launching `noon` test child (`run`,
  `drive`, `seed`, `migrate`) with `TMPDIR` set to a per-test directory (via a
  shared helper) and checks that the directory is empty after the child exits.
  `v07_noon_run_leaves_no_orphan_server` verifies `SIGTERM` and `SIGKILL`
  directly against the `exec`'d `noon run` PID and checks that `TMPDIR` is
  empty.

---

## 11. Namespaces and built-in names

- **Dedicated view-element namespace (colliding only with `view`
  declarations):** the 17 new HTML elements (`Img`, `Select`, `SelectOption`,
  `Dialog`, `Table`, `Thead`, `Tbody`, `Tr`, `Th`, `Td`, `Ul`, `Ol`, `Li`,
  `Pre`, `Kbd`, `Strong`, `Code`) join the existing 27 HTML elements (44 HTML
  elements total; every `PascalCase` built-in in views emits DOM). Programs may
  still declare `entity Table`, `struct Code`, `view Loading`, etc.
- **Compile-time built-in names (global `PascalCase` reservation):** the 6 new
  built-in enums (`Key`, `KeyMod`, `ImgLoading`, `ObjectFit`, `Overflow`,
  `WhiteSpace`) join `is_compile_time_builtin` (`src/tir.rs`), growing the
  count from 19 to 25.

---

## 12. Guarantees

| Claim | Status |
|---|---|
| `Noon.SafeUrl.safeUrl`: every accepted string is non-empty, free of C0 controls/space/DEL, matches the exact allowed grammar for its `UrlKind`, rejects `javascript:`/`data:`/`vbscript:`/`file:`/`blob:`/`about:`/`//`/`/\` and HTTP userinfo `@`, and separates `"image"` vs. `"link"` forms | **proved** (`proofs/Noon/SafeUrlProps.lean`, `Audit.lean`, `leanchecker`) |
| `Noon.KeyBind.dispatchKey`: never matches when `defaultPrevented` or during IME composition (`isComposing` / `keyCode = 229`), never matches `Escape` while a dialog is open, restricts matches strictly to the topmost open dialog (or page when no dialog is open), requires `ctrl`/`alt`/`meta` in text fields, skips unmodified `Enter`/`Space` on focused `button`/`a[href]`, and returns the first eligible match in document order | **proved** (`proofs/Noon/KeyBindProps.lean`, `Audit.lean`, `leanchecker`) |
| Compiler (`src/safe_url.rs`) and runtime (`runtime/core.mjs::safeUrl`) agree with `Noon.SafeUrl.safeUrl` on edge-case and seeded corpora | **tested** (`checks.proofs` `safeurl-diff` 3-way differential) |
| Runtime (`runtime/client_view.mjs::matchKeyBind`) agrees with `Noon.KeyBind.dispatchKey` across dialog/focus/modifier combinations | **tested** (`checks.proofs` `keybind-diff` 2-way differential) |
| Failing dynamic `Img(src:)` / `Link(href:)` URLs omit/remove attributes identically in SSR and surgical client updates and suppress `on_click:` on placeholder `<a>`; live HTML responses include `img-src 'self' https: http:` in `Content-Security-Policy` | **tested** (`tests/drive/v10_*`, `assert ssr_parity`, `tests/suite.rs`) |
| HTML content-model, phrasing-position, child-view `ViewSummary`, `on_click:`, `on_focus:`, `on_change:`, `Dialog`, `on_key`, table-prop, and agent-trap teaching diagnostics | **tested** (`tests/fail/v10_*`, `tests/suite.rs`) |
| `Select`/`SelectOption` static and dynamic `.each` selection parity & controlled snap-back, `Dialog` SSR `<dialog open>` adoption / post-connect `showModal()` / top-layer stack order / single-run `on_close` on cancelable & non-cancelable Escape / unmount-before-mount region switches / focus save & restore / topmost inertness, and `Pre` leading-LF parity | **tested** (`tests/drive/v10_*`, `assert ssr_parity`) |
| `SimDOM` WHATWG dispatch (path through `document`, `cancelable`, `stopPropagation()`, inter-listener microtask checkpoints, `{ event, defaultPrevented, handlersSettled }` contract, `ClientSession` queue drain with `hold`/`release`, `focus`/`focusin`/already-focused no-op/`activeElement`/uppercase `tagName`, fresh documents on navigation, `unmount` listener cleanup) | **tested** (`v07_sim_dom_events` + `v10_sim_dom_events` Node runtime tests, `tests/drive/v10_*`) |
| Tree-shaking: apps without `Dialog`/`on_key` emit zero dialog/keybind runtime helpers and keep `v07_surgical_client` invariants | **tested** (`v07_surgical_client`) |
| `style` additions (`object_fit`, `aspect_ratio`, `overflow`, `white_space`), in-place checking & recursive ternary lifting inside `border*`/`outline`/`pad:` tuples, and `@layer reset` rules | **tested** (`tests/suite.rs`, `tests/fail/v10_*`, `tests/drive/v10_*`) |
| `noon plan` `keys:` output and `build_determinism` over all new elements | **tested** (`tests/plan/v10_*`, `tests/suite.rs`) |
| Unix `exec` process replacement, `NOON_CLEANUP_BUNDLE=1`-gated cleanup (including `NODE_CHECK_JS` failure branch and preserving `noon build` bundles), and empty per-test `TMPDIR` | **tested** (`tests/suite.rs`, `v07_noon_run_leaves_no_orphan_server`) |
| Real browsers implement WHATWG `<dialog>` top-layer/inertness/user-activation, `<pre>` leading-LF stripping, `<select>` selection, and modifier-click defaults; Lean 4.35.0 kernel & `leanchecker` soundness; OS Unix `exec`/signal delivery | **assumed** |
| Browser behaviors listed in Section 7.6 (`Tab` focus navigation, native `<select>` picker, scrolling/layout, platform click-focus differences), real-browser timing, and Unix `exec` on non-Unix OSes | **not claimed** |

`docs/guarantees.md`, `src/prove.rs`, and `examples/screenplay.prove` are
updated together in Slice 4 to list the `Noon.SafeUrl` and `Noon.KeyBind`
proved theorems and their differentials.

---

## 13. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0009)

1. **`href:` vs. `to:` on `Link`**, with one proved safe-URL grammar shared by
   compiler and runtime, and inert placeholders for failing dynamic URLs.
2. **`Select`/`SelectOption` with `value: String`**, `aria_label:`, and
   `on_change: { v => ... }`.
3. **Modal-only `Dialog(aria_label:, on_close:)` mounted via `if` / `if Pat =` /
   `match`**, with `showModal()` top-layer stacking, close requests routed
   through `on_close`, source state as the only source of truth, and SSR
   `<dialog open>` promoted to modal on adoption.
4. **Declarative `on_key Key::... [with [KeyMod::...]] { ... }` directives**
   (`Key::Char("c")` positional), conditional mounting via `if` / `if Pat =` /
   `match`, page and dialog scopes, synchronous `preventDefault()` on a match,
   and proved suppression rules for `defaultPrevented`, IME, Escape, dialogs,
   text fields, and focused interactive controls.
5. **WHATWG event dispatch in `SimDOM`**, integrated with `ClientSession`'s
   FIFO queue and `hold`/`release`.
6. **`on_click:` only on `Button` and `Link`, and `on_focus:` only on
   focusable elements.**
7. **Exact HTML parent-child and phrasing-content rules** for tables, lists,
   text elements, and `Select`, keeping the dedicated view-element namespace
   purely HTML (44 elements).
8. **`style`-only `object_fit:`, `aspect_ratio: (width:, height:)`,
   `overflow:`, and `white_space:` (`WhiteSpace::NoWrap`).**

### Deferrable features (not in Spec 0009)

- `srcset`/`sizes`, `decoding:`, `fetchpriority:`, `Picture`/`Source`, and
  `data:` images.
- `download:`, custom `rel` tokens, and `tel:` links.
- `OptGroup`, multi-select, unit-enum values on `Select`, and checkbox and
  radio inputs.
- Non-modal dialogs, closing on backdrop click, and a `backdrop:` style
  property.
- `Tfoot`, `Caption`, `colspan:`/`rowspan:`, `Th` `scope:`, `Em`,
  `Blockquote`, `Hr`, and `Br`.
- Element-local `on_key:` on `Input`/`TextArea`, an OS-adaptive primary
  modifier (`KeyMod::Primary`), key-repeat filtering, and multi-key sequences.
- `stop_propagation:`, capture-phase listeners, and
  `stop_immediate_propagation`.
- A whole-surface click target for cards (a stretched primary action).
- `Tab` focus movement in `SimDOM`.

### What this must not preclude

1. **Typed `Select` values:** widening `value:` to unit enums later accepts
   every `String` program unchanged.
2. **Element-local key handling:** `on_key:` (with colon) on `Input`/`TextArea`
   remains completely free alongside `on_key Key::... { ... }` view directives,
   and `matchKeyBind` checks `ev.defaultPrevented` first so an element handler
   can consume a key before page/dialog bindings see it.
3. **OS-adaptive modifiers and sequences:** adding `KeyMod::Primary` extends
   `with [...]` cleanly without changing any existing `on_key` directive, and a
   sequence form (`on_key [Key::Char("g"), Key::Char("i")] { ... }`) fits the
   same statement head.
4. **Non-modal dialogs and popovers:** `Dialog` is modal by definition; a
   later `modal: false` or a separate popover element can reuse the mounting,
   adoption, and focus machinery.
5. **Nested click targets and propagation control:** `SimDOM` already
   implements bubbling and `stopPropagation()`, so a stretched card action and
   a `stop_propagation:` prop can be added without changing dispatch.
6. **Real-browser checks:** `SimDOM` follows the WHATWG algorithms (including
   top-layer `showModal()` stacking), so a later real-browser parity suite
   compares against the same model, except for the deviations in Section 7.6.

---

## 14. Implementation slices

1. **Slice 1 — Safe URLs, Lean `SafeUrl` proof, `SimDOM` event/focus parity,
   `Link`, and process lifetime:**
   `src/safe_url.rs`, `runtime/core.mjs::safeUrl`, `proofs/Noon/SafeUrl.lean`,
   `proofs/Noon/SafeUrlProps.lean`, `proofs/Diff/SafeUrl.lean` (wired into
   `proofs/Noon.lean`, `proofs/Audit.lean`, `proofs/lakefile.toml`, and
   `flake.nix` `proofsSrc`/`checks.proofs`); `SimDOM` event objects
   (`cancelable`, `stopPropagation()`, path through `document`, inter-listener
   microtask checkpoints, `{ event, defaultPrevented, handlersSettled }`
   contract integrated with `ClientSession` queue drain & `hold`/`release`,
   uppercase `tagName` + lowercase `domPath`, `contains`, `querySelectorAll`,
   `focus` with already-focused no-op and `focus`+`focusin`, `activeElement`
   checking connected/not-inert/focusable, selection APIs, click focus, fresh
   documents per navigation with `unmount`; update `v07_sim_dom_events` and
   `tests/drive/v07/{client,counters,hold,replies,textarea}.drive`); `on_click:`
   and `on_focus:` restrictions; `Link` `href:`/`new_tab:`/omittable `TAttr`/
   modifier clicks/`followLink` + `on_click:` fix/exclude `<a>` from
   `static_element`/drive output/bracket-aware `click ... with`; Unix
   `CommandExt::exec` + `NOON_CLEANUP_BUNDLE=1` bundle cleanup (including
   `NODE_CHECK_JS` failure branch) + remove `NOON_PARENT_PID` + per-test
   `TMPDIR` checks for bundle-launching commands.
2. **Slice 2 — Elements and style:**
   `Img` (+ `ImgLoading` + `img-src 'self' https: http:` in `HTML_CSP` +
   `Image(...)` hint), `Table`/`Thead`/`Tbody`/`Tr`/`Th`/`Td` (+ `THead`/`TBody`
   hints), `Ul`/`Ol`/`Li`, `Pre`/`Kbd`/`Strong`/`Code`; `parent_elem`,
   phrasing-position, structural parent text/child-view rejection, table-prop,
   and `ViewSummary` child-view checks; `Pre` leading LF in SSR/static view;
   unknown view-element and declared-`view`-with-body diagnostics for
   `Name {` / `Name(...) {`; `ObjectFit`/`Overflow`/`WhiteSpace`/
   `aspect_ratio: (width:, height:)` (`style`-only); in-place checking &
   recursive ternary lifting inside `border*`/`outline`/`pad:` named tuples
   across `src/style.rs`, `src/vir.rs`, and `src/nir_lower.rs`; `@layer reset`
   defaults.
3. **Slice 3 — `Select` and `Dialog`:**
   `Select`/`SelectOption` content model, `aria_label:`, `on_change:` (plus
   `on_input:` ↔ `on_change:` cross-hints and `Option(...)` inside `Select`
   hint), SSR and surgical client selection parity (including dynamic
   `.each`/`if` option reconciliation, in-place `<option value>` updates,
   zero-`domOps` adoption, and controlled snap-back), `SimDOM`
   selectedness/disabled guard, and `select` drive command;
   `Dialog(aria_label:, on_close:)` (plus `Dialog(open:)` hint) placement &
   `ViewSummary` checks, tree-shakable hook-injected surgical mount (with
   post-connect `showModal()`), SSR `<dialog open>` adoption, unmount-before-
   mount region switches, top-layer modal stack, single-run `on_close` on
   cancelable & non-cancelable Escape with activation, focus save and restore,
   topmost-dialog inertness, and `SimDOM` modal APIs.
4. **Slice 4 — `on_key`, Lean `KeyBind` proof, `noon plan`, docs, and release
   (`0.10.0`):**
   `Key` and `KeyMod` enums (including ASCII control-char rejection),
   contextual `on_key Key::... [with [KeyMod::...]] { ... }` parser/checker,
   scopes, and duplicate detection, `TNode::KeyBind` non-rendering handling in
   `src/nir_view.rs`, tree-shakable hook-injected surgical live binding
   tracking and `export function matchKeyBind`, `proofs/Noon/KeyBind.lean`,
   `proofs/Noon/KeyBindProps.lean`, `proofs/Diff/KeyBind.lean` (wired into
   `proofs/Noon.lean`, `proofs/Audit.lean`, `proofs/lakefile.toml`, and
   `flake.nix` `proofsSrc`/`checks.proofs`), unmodified keyboard default
   actions, `key` drive command and output, `noon plan` `keys:` block (with
   `&SourceMap`), `tests/fail/v10_*`, `tests/plan/v10_*`, `tests/drive/v10_*`,
   updates to `v09_doc_surface_parity`, `docs/language.md`,
   `docs/guarantees.md`, `src/prove.rs`, `examples/screenplay.prove`,
   `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and `README.md`,
   and version bump to `0.10.0`.

---

## 15. Acceptance criteria

1. **Safe URLs and Lean `SafeUrl` proof:**
   - `proofs/Noon/SafeUrlProps.lean` compiles with `--wfail`, passes
     `leanchecker` and `Audit.lean` (only `propext`, `Classical.choice`,
     `Quot.sound`), and `safeurl-diff` in `checks.proofs` confirms 100%
     agreement across Lean, `src/safe_url.rs`, and `runtime/core.mjs::safeUrl`
     over the shared table (including `https://a.example/x.png`,
     `HTTP://a.example`, `/img/x.png`, `mailto:a@b.example`,
     `javascript:alert(1)`, `data:text/html,x`, `https:a.example`, `https://`,
     `https://a@b.example`, `//host/x`, `/\host/x`, `photo.png`,
     `" https://a.example"`, and `\t`, `\n`, `\u0000`) plus a seeded corpus.
   - A drive test renders synced rows whose dynamic URLs include each rejected
     form and transitions a row between valid and invalid URLs: SSR and
     surgical client updates both omit/remove `src` (`Img`) or
     `href`/`target`/`rel` (`Link`), suppress `on_click:` on placeholder `<a>`,
     and pass `assert ssr_parity`.
2. **`Img`:** missing `src:` or `alt:`, `on_click:`, and `on_focus:` fail with
   the Section 2 and 7 diagnostics, `Image(...)` emits the `Img` hint, and a
   `{ ... }` body fails with the void-element diagnostic; `alt: ""` and each
   `ImgLoading` value emit attributes in order `class`, `src`, `alt`, `loading`
   in SSR and client; `view Loading` / `enum Loading` remain legal; live HTTP
   HTML responses include `img-src 'self' https: http:` in
   `Content-Security-Policy`.
3. **`Link`:** each row of the Section 3 diagnostics table fails as specified
   (including case-insensitive `MAILTO:` with `new_tab: true`); the four forms
   emit exact attributes; `Link(to:, on_click:)` runs `on_click:` before
   navigating (and does not double-navigate if `on_click:` runs `goto`);
   `click ... with Ctrl`, `Meta`, `Shift`, and `Alt` on an internal link print
   `browser default`, run no handler, and stay on the route (and attribute
   selectors containing `"with Ctrl"` parse cleanly); each row of the drive
   output table behaves as specified (including clicking a descendant of `<a>`,
   and silent click on placeholder `<a>`); `on_click:` on `Link(href:)` without
   `new_tab: true` fails.
4. **`Select`:**
   - A drive test selects among static and `.each`-generated options bound to a
     client resource, runs `on_change`, updates surgically while keeping focus
     on `<select>`, and re-syncs selection when `.each` options are added,
     removed, or updated in place without `value:` changing; a second `Select`
     bound to a synced row passes `assert ssr_parity` (and `dom_ops == 0` on
     initial SSR adoption) after each step.
   - A handler that leaves `value:` unchanged snaps `select.value` back and
     leaves exactly one `selected` attribute in `dom` output.
   - `select` fails clearly on a missing value, a disabled option, a disabled
     `<select>`, a non-`select` target, and an inert target.
   - `SelectOption` outside `Select` (directly or via child view), bare text /
     child views / other elements inside `Select`, `Option(...)` inside
     `Select`, `style:`/layout/handlers on `SelectOption`, missing
     `aria_label:` outside `Label`, missing `value:` or `on_change:`,
     `on_input:` on `Select`, and `on_change:` on `Input`/`TextArea`/other
     elements fail `noon check`.
5. **`Dialog`:**
   - When the enclosing `if` / `if Pat =` / `match` branch is inactive, nothing
     renders. When active via a synced row, SSR and client both show
     `<dialog class="..." open aria-label="...">` and `assert ssr_parity`
     passes (including initial SSR adoption of an already-open dialog and a
     `Dialog` nested inside a newly created container
     `if Ui.open { Box { Dialog(...) { ... } } }`).
   - After a click, `key <client> Escape` prints `canceled dialog` and runs
     `on_close` **once**; an `on_close` that leaves the branch active keeps the
     dialog open. A second `Escape` with no click between prints
     `closed dialog`, runs `on_close` **once**, and re-shows the dialog because
     it remains mounted.
   - Surgical updates while open do not run `on_close` and keep focus on a
     focused `Input` or `Button` inside the dialog; on mount, focus moves to
     the first focusable descendant (or the dialog when it has none); on
     unmount, focus returns to the button that opened it; switching directly
     between two dialogs in a `match`/`if` region unmounts the old dialog first
     and leaves focus inside the new dialog (and restores the original button
     when the new dialog closes).
   - `click` on an element outside the topmost open dialog fails with the inert
     diagnostic; opening an earlier-in-DOM dialog while a later-in-DOM dialog
     is already open makes the newly opened earlier dialog topmost (receiving
     Escape and `on_key` bindings while the older dialog is inert).
   - `Dialog` inside `Dialog`, inside `P`, inside `.each`, inside
     `when Route::Loading`/`NotFound`, via a child view in any forbidden
     position, with `open:`, or missing `aria_label:` or `on_close:` fails
     `noon check`.
6. **Tables, lists, text:** a program using every new element passes
   `noon check`, renders identically in SSR and client, and emits the reset
   rules; `Td` in `Table`, `Tr` in `Table`, `Tr` in `Ul`, `Li` in `Box`, bare
   text in `Table`/`Ul`/`Select`, child view in `Table`/`Ul`, `P` in `Pre`,
   `Table` in `H1`, container layout props on `Table`/`Tr`/`Td`, and
   `pad:`/`width:`/`align_self:`/`grow:` on `Tr`/`Thead`/`Tbody` fail with
   Section 6 diagnostics; a `Pre` whose text starts with `\n` passes
   `assert ssr_parity`; `Tabel { ... }`, `Foo { ... }`, `Foo(x: 1) { ... }`,
   `THead { ... }`, and `TBody { ... }` report `unknown view element` (with
   casing hints for `THead`/`TBody`), and `DeclaredView { ... }` reports
   `` view `DeclaredView` does not accept a `{ ... }` body ``; `entity Table`
   and `struct Code` still compile; `v09_doc_surface_parity` passes against all
   44 pure HTML elements, 25 compile-time built-ins, and 27 style properties.
7. **Event dispatch and focus:**
   - `v07_sim_dom_events` and `v10_sim_dom_events` in `tests/suite.rs` run
     directly against `sim_dom.mjs` checking path order through `document`,
     `currentTarget`, `cancelable`, `stopPropagation()` at each node,
     snapshotted path on node removal, `preventDefault()` on non-cancelable
     events, inter-listener microtask checkpoints, `{ event, defaultPrevented,
     handlersSettled }` return contract, uppercase `tagName`, already-focused
     `focus()` no-op, `focus()` firing `focus` then `focusin`, and
     `activeElement` falling back to `body` when a focused element becomes
     disabled or loses `href`.
   - Mounting a route with `on_key`, flushing 100 surgical updates, and
     unmounting leaves exactly 1 `keydown` listener while mounted and 0 after
     `unmount`; `v07_surgical_client` still passes for `screenplay.noon`.
   - A drive test with `call Action()` inside a click handler confirms no
     deadlock with `ClientSession` queueing and `hold`/`release`, with
     identical output across repeated runs.
   - `focus`, `click`, element removal, and `input` update `activeElement`;
     `focus` on `P` fails; `on_click:` on `Article`/`Box`/`Tr`/`Img`/`P` and
     `on_focus:` on `Box` fail `noon check`; after `navigate`, the fresh
     document has no `keydown` listener from the previous route.
8. **`on_key` and Lean `KeyBind` proof:**
   - `proofs/Noon/KeyBindProps.lean` compiles with `--wfail`, passes
     `leanchecker` and `Audit.lean`, and `keybind-diff` in `checks.proofs`
     confirms 100% agreement between Lean and
     `runtime/client_view.mjs::matchKeyBind`.
   - `key alice j`, `key alice ArrowDown`, `key alice Ctrl+f`, and
     `key alice J` print `handled`; `Meta+j` and `Ctrl+j` print `unhandled` for
     a bare `j` binding; in an `Input`, bare `j` prints `unhandled` and
     `Ctrl+f` prints `handled`; `composing j` prints
     `key alice composing j -> unhandled`.
   - On a focused `Button` with a page `Key::Enter` binding, `key alice Enter`
     prints `default click` while `Ctrl+Enter` does not trigger default click;
     unmodified `Enter` in an `Input` inside a `Form` prints `default submit`.
   - With a dialog open, page bindings do not fire, the topmost dialog's
     bindings do, and unmodified `Escape` runs `on_close` without reaching any
     `on_key`.
   - An inactive `if`-guarded `on_key` does not fire; adjacent text nodes
     separated by an `on_key` keep SSR parity; locals/functions named `on_key`
     remain legal.
   - `Key::Char("")`, `" "`, `"\t"`, `"\n"`, `"Escape"`, `"ab"`, empty
     `with []`, duplicate `with [KeyMod::Ctrl, KeyMod::Ctrl]`, `KeyMod::Shift`
     or `KeyMod::Alt` with `Key::Char`, unmodified `Key::Tab`, `Key::Escape`
     (with or without modifiers) inside `Dialog`, `on_key` inside
     `Button`/`P`/`.each`/`when Route::Loading`, `Key` outside `on_key`,
     `KeyMod` outside `on_key` `with [...]`, and duplicate bindings in the same
     scope/branch fail with Section 8 diagnostics; bindings in two branches of
     one `if`/`match` pass.
   - `noon plan` prints `keys:` in Section 8.5 format when a route has
     bindings and omits `keys:` when it does not.
9. **Style:** `object_fit: ObjectFit::ScaleDown` (`object-fit:scale-down`),
   `aspect_ratio: (width: 16, height: 9)`, `overflow:`, and
   `white_space: WhiteSpace::NoWrap` emit Section 9 CSS in `style` blocks and
   are rejected inline; `aspect_ratio: (width: 0, height: 1)` and
   `(width: 4.0, height: 3)` fail;
   `border: (width: 1px, line: Line::Solid, color: f ? Theme.color.accent : Theme.color.border)`,
   `border: (width: f ? 2px : 1px, line: Line::Solid, color: Theme.color.accent)`,
   and `pad: (x: f ? Theme.space.xs : Theme.space.md, y: Theme.space.sm)` check
   (emitting a single diagnostic on an invalid sibling field), emit atomic
   rules for both branches, and switch at run time.
10. **Process lifetime:** every bundle-launching `noon` test child (`run`,
    `drive`, `seed`, `migrate`) leaves its per-test `TMPDIR` empty (including
    when `NODE_CHECK_JS` exits on an old Node version); `SIGTERM` and `SIGKILL`
    sent to a listening `noon run` PID end the server and leave its `TMPDIR`
    empty; running a `noon build -o dir` bundle via `node dir/run.mjs` leaves
    `dir` intact; `v07_node_version_check` stays green.
11. **Determinism and regressions:** `build_determinism` covers a program using
    every new element; existing `tests/fail`, `tests/plan`, `tests/drive`, and
    `examples/` goldens pass (with the intentional Slice 1/4 updates reviewed
    against their sections); `examples/screenplay.prove` and
    `docs/guarantees.md` match `noon prove`; `cargo fmt --check`,
    `cargo clippy --all-targets -- -D warnings`, `nixfmt --check flake.nix`,
    and `nix flake check -L` (including `checks.proofs`) pass.

---

## Outcome

Implemented in Noon `0.10.0`.

- **Guarantees:** Zero downgrades from Section 12. All proved claims pass
  (`Noon.SafeUrl` 6 theorems in `proofs/Noon/SafeUrlProps.lean` and
  `Noon.KeyBind` 8 theorems in `proofs/Noon/KeyBindProps.lean`, audited in
  `proofs/Audit.lean` and re-checked by `leanchecker`), both differentials pass
  with 100% agreement (`safeurl-diff` 3-way across 50,247 URLs / 100,494 checks;
  `keybind-diff` 2-way across 5,780 cases), and all compiler, runtime, `SimDOM`,
  `noon plan`, and process-lifetime acceptance criteria pass.
