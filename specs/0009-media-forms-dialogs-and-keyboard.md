# 0009 — Media, forms, dialogs, tables, keyboard shortcuts, and DOM event parity

- **Status:** draft
- **Depends on:** `0006-modules-queries-and-stdlib.md`

## Goal

Give Noon views the HTML vocabulary that application screens need, and make
`noon drive` dispatch events, focus, and keyboard input following the WHATWG
algorithms, with the deviations listed in Section 7.6:

1. **Media and external links:** `Img(src:, alt:, loading:)` and external
   `Link(href:, new_tab:)`, both guarded by one safe-URL grammar shared by the
   compiler (string literals) and the runtime (dynamic strings).
2. **Form selection:** `Select` and `SelectOption` with a controlled
   `value: String` and `on_change: do |v| ... end`, matching `Input` and
   `TextArea`.
3. **Modal dialogs:** `Dialog(open:, label:, on_close:)` backed by native
   `<dialog>` and `showModal()`, with Escape routed through `on_close` and
   identical SSR and client markup.
4. **Tables and text:** `Table`, `Thead`, `Tbody`, `Tr`, `Th`, `Td`, `Pre`,
   `Kbd`, `Strong`, and `Code`, plus working `Ul`, `Ol`, and `Li`, with exact
   parent-child and phrasing-content checks.
5. **Keyboard shortcuts:** declarative `KeyBind(key: Key::..., on_press:)` with
   a built-in `Key` enum, synchronous `preventDefault()` on a match, and
   automatic suppression in text fields, on focused controls, and behind open
   dialogs.
6. **DOM event parity:** WHATWG event bubbling, a focus model, keyboard
   default actions, and per-navigation documents in `SimDOM`; `on_click:`
   limited to `Button` and `Link`; and internal `Link` navigation that leaves
   modifier clicks to the browser.
7. **Style additions:** `object_fit:`, `aspect_ratio:`, `overflow:`,
   `white_space:`, conditionals inside `border`/`outline` and `pad:` tuples,
   and `@layer reset` defaults for the new elements.
8. **Process lifetime:** a `node` process started by `noon` never outlives the
   `noon` process, and no bundle directory is left behind when `noon` is
   killed.

```ruby
style CardPhoto
  width: Size::Fill
  aspect_ratio: (4, 3)
  object_fit: ObjectFit::Cover
  overflow: Overflow::Hidden
end

client resource Ui
  focused: Option<Id<Item>> = None
  detail_open: Bool = false
  sort: String = "newest"
end

view Feed
  KeyBind(key: Key::Char("j"), on_press: focus_next)
  KeyBind(key: Key::Char("k"), on_press: focus_prev)
  KeyBind(key: Key::Char("o"), when: Ui.focused != None,
          on_press: do Ui.detail_open = true end)

  Main do
    Label do
      "Sort"
      Select(value: Ui.sort, on_change: do |v| Ui.sort = v end) do
        SelectOption("Newest", value: "newest")
        SelectOption("Oldest", value: "oldest")
      end
    end
    SortedItems(Ui.sort).each do |item|
      Article do
        Img(src: item.photo_url, alt: item.title, loading: Loading::Lazy,
            style: CardPhoto)
        H3 do
          Button(item.title, on_click: do Ui.focused = Some(item.id) end)
        end
        Link("Source", href: item.source_url, new_tab: true)
      end
    end
  end

  Dialog(open: Ui.detail_open, label: "Item details",
         on_close: do Ui.detail_open = false end) do
    KeyBind(key: Key::ArrowRight, on_press: next_photo)
    Button("Close", on_click: do Ui.detail_open = false end)
  end
end
```

---

## How this serves `docs/principles.md`

- **Agents write, people review:** Shortcuts are declarations a reviewer can
  scan, not handler bodies to trace. `on_click:` exists only on elements that
  are interactive in HTML, so every clickable thing a program declares is
  reachable by keyboard and announced by screen readers without extra
  attributes. External URLs use `href:` and internal routes use `to:`, so the
  trust boundary of every link is visible in source.
- **The domain is in the language:** The compiler knows which keys a view
  binds, which dialog scopes them, which elements nest inside which, and which
  URLs are literals. It checks HTML content models, rejects unsafe literal
  URLs, rejects duplicate bindings, and emits the synchronous
  `preventDefault()` calls that `async` handlers cannot make themselves.
- **Built in broad daylight:** `href:` values are untrusted strings, checked
  by the same grammar on server and client; a failing dynamic URL renders an
  inert placeholder. `noon plan` prints each route's keyboard bindings.
- **Observable and repeatable:** `SimDOM` follows the WHATWG dispatch
  algorithm (path snapshot, bubbling, propagation flags, microtask checkpoints
  between listeners) and keeps `activeElement`, modal dialogs, inertness, and
  user activation, with requests queued until dispatch finishes, so drive
  output is the same on every run. `noon drive` gains `select` and `key`
  commands and reports what each click and key did.
- **Errors teach:** Every new rule fails with a one-line diagnostic and a
  concrete replacement: `on_click` on an `Article`, `Key::Char("Escape")`,
  `SelectOption` outside `Select`, `Td` outside `Tr`, a `javascript:` literal,
  `Link` with both `to:` and `href:`, and unknown elements followed by `do`.
- **Grown by building things in it:** These are the elements and commands
  that photo-heavy, keyboard-driven application screens use: media, external
  links, selection, modal detail views, tabular data, and shortcuts.

---

## 1. Shared safe-URL grammar

`safeUrl(raw, kind)` in `runtime/core.mjs`, with `kind` either `"image"` (for
`Img(src:)`) or `"link"` (for `Link(href:)`), is used by SSR
(`emit_ssr_element`) and the client (`emit_dom_element`). The compiler applies
the same grammar to string literals without interpolation in
`src/check/view.rs`. Neither side calls `new URL`.

A URL is accepted when all of these hold:

1. It is non-empty and contains no ASCII C0 control character
   (`U+0000`–`U+001F`), no `U+007F`, and no space (`U+0020`). The string is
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
   authority), `https://a@b` (userinfo), `//host`, `/\host`, and bare
   relative paths (`photo.png`, `../x`).

**Static check:** a string literal passed to `Img(src:)` or `Link(href:)` that
fails is a compile error:

```
error: `Img` `src:` must be an `https:`, `http:`, or root-relative `/` URL
error: `Link` `href:` must be an `https:`, `http:`, or `mailto:` URL
```

A failing literal for `Link(href:)` that starts with `/` gets the label
`` link to a route with `to: Routes.<View>(...)` ``.

**Dynamic values:** literals that pass `noon check` are emitted without a
run-time check. When a dynamic `String` fails at run time, the attribute is
omitted:

- `Img` renders without `src` (the browser shows `alt` text).
- `Link(href:)` renders `<a>` with no `href`, `target`, or `rel` (a WHATWG
  placeholder link: not focusable, not navigable).

SSR and client produce identical markup in both cases, and no exception is
raised. The compiler and the runtime are tested against one shared table of
accepted and rejected strings.

## 2. `Img`

`Img` is a void element emitted as `<img>`; a `do ... end` body fails with the
existing void-element diagnostic.

| Prop | Type | Rule |
|---|---|---|
| `src:` | `String` | Required. Safe-URL grammar, `"image"`. |
| `alt:` | `String` | Required. `alt: ""` marks a decorative image and emits `alt=""`. |
| `loading:` | `Loading` | Optional. `Loading::Lazy` emits `loading="lazy"`, `Loading::Eager` emits `loading="eager"`; omitted emits nothing. |

Sizing, `align_self:`, `grow:`, `pad:`, `style:`, and `when:` work as on other
elements. `on_click:` is rejected (Section 7.4). Missing `src:` or `alt:` is a
compile error:

```
error: `Img` requires `alt:`
  --> ...
   |   ^^^ describe the image, or write `alt: ""` for a decorative image
```

Attribute order in SSR and client output: `class`, `src`, `alt`, `loading`.

## 3. `Link` with `href:` and `new_tab:`

`Link` takes exactly one of:

- `to: Routes.<View>(...)` — an internal typed route (unchanged), or
- `href: String` — an external URL, checked with `"link"`.

| Situation | Diagnostic | Label |
|---|---|---|
| both | `` `Link` cannot have both `to:` and `href:` `` | — |
| neither | `` `Link` requires `to:` or `href:` `` | `` `to: Routes.<View>(...)` for a route, `href:` for an external URL `` |
| `String` passed to `to:` | existing type error | `` use `href:` for an external URL `` |
| `new_tab: true` with a `mailto:` literal | `` `new_tab` does not apply to `mailto:` links `` | — |
| non-literal `new_tab:` | `` `new_tab` must be `true` or `false` `` | — |

`new_tab: Bool` is an optional static literal (default `false`).

| Form | Attributes (after `class`) | Click |
|---|---|---|
| `Link(..., to: r)` | `href` | client navigation (below) |
| `Link(..., to: r, new_tab: true)` | `href`, `target="_blank"` | browser opens a new tab |
| `Link(..., href: u)` | `href`, `rel="noopener noreferrer"` | browser navigation |
| `Link(..., href: u, new_tab: true)` | `href`, `target="_blank"`, `rel="noopener noreferrer"` | browser opens a new tab |

**Client navigation:** `Link(to:)` without `new_tab:` gets a click listener
that navigates through `host.navigate`. The listener returns without calling
`preventDefault()` or the handler when `ev.button !== 0` or any of
`ev.ctrlKey`, `ev.metaKey`, `ev.shiftKey`, `ev.altKey` is set, so the browser's
open-in-new-tab and download behaviors work. Otherwise it calls
`ev.preventDefault()` synchronously, awaits `on_click:` if present, then
navigates.

**`on_click:` on external links:** `on_click:` on `Link(href:)` is valid only
with `new_tab: true`
(`` `on_click` on an external `Link` requires `new_tab: true` ``, label
`` the page unloads before the handler finishes ``).

**`noon drive`:** the client build marks each `<a>` with its source form, and
`click` reports leaving the application without navigating the simulated
client:

| Clicked element | Drive output |
|---|---|
| `Link(href:)` with an `href` | `click <client> <selector> -> external <url>` |
| `Link(to:, new_tab: true)` | `click <client> <selector> -> new tab <url>` |
| `Link(to:)` clicked `with` a modifier | `click <client> <selector> -> browser default <url>` |
| placeholder `<a>` (no `href`) | `click <client> <selector>` |

## 4. `Select` and `SelectOption`

`Select` emits `<select>`; `SelectOption` emits `<option>`.

**`Select` props:**

| Prop | Type | Rule |
|---|---|---|
| `value:` | `String` | Required. |
| `on_change:` | handler with one `String` parameter | Required: `on_change: do \|v\| ... end`. |
| `label:` | `String` | Required unless the `Select` is inside a `Label`; emitted as `aria-label`, as on `Input`. |
| `disabled:` | `Bool` | Optional. |

`on_focus:`, sizing, `style:`, and `when:` work as on `Input`.

**`SelectOption` props:** a required direct `String` text argument (no
`do ... end` body), required `value: String`, optional `disabled: Bool`, and
`when:`.

**Content model:** only `SelectOption` may appear directly inside `Select`
(including through `if`, `case`, `.each`, and `every`), and `SelectOption` may
appear only directly inside `Select`. `Select` is phrasing content, like
`Input`, and as an interactive element it cannot appear inside `Button` or
`Link`.

**Selection parity:** SSR emits the bare `selected` attribute on the first
`<option>` whose `value` equals `Select`'s `value` (exact string equality). The
client sets `selected` on that same option only, appends all options, and then
assigns `select.value`. When no option matches, neither side marks an option,
the client does not assign `select.value`, and the browser selects the first
non-disabled option. A placeholder option (`SelectOption("Choose...", value: "")`)
makes an empty value explicit.

**Events:** the client listens for `change` and passes `__ev.target.value` to
the handler, as `on_input` does.

**`SimDOM`:** `selected` serializes as a bare boolean attribute. `<select>`
tracks selectedness separately from `selected` attributes. Its `value` getter
returns the selected option's value, else the first non-disabled option's,
else `""`; its setter selects the first matching option and clears the
selection when none matches.

**`noon drive`:** `select <client> <selector> "<value>"` fails unless the
target is an enabled, non-inert `<select>` with an enabled `<option>` of exactly
that value; it then focuses the `<select>`, selects the option, and dispatches
`input` and then `change` (both bubbling), as a user selection does.

## 5. `Dialog`

`Dialog` emits a native `<dialog>` and is always modal.

```ruby
Dialog(open: Ui.detail_open, label: "Item details",
       on_close: do Ui.detail_open = false end) do
  H2(item.title)
  Button("Close", on_click: do Ui.detail_open = false end)
end
```

| Prop | Type | Rule |
|---|---|---|
| `open:` | `Bool` | Required, dynamic. |
| `label:` | `String` | Required; emitted as `aria-label`. |
| `on_close:` | handler | Required; runs when the user asks to close the dialog (Escape). |

Layout and container props (`Layout::*`, `gap:`, `pad:`, sizing, `style:`)
work as on `Box`. `when:` is rejected
(`` `Dialog` does not take `when:` ``, label `` use `open:` ``).

**Placement:** `Dialog` is a block element (Section 6). It cannot appear in a
phrasing position, inside an interactive element, inside table or list
structure elements, or inside another `Dialog`
(`` `Dialog` cannot appear inside `P` ``, with the parent's name, label
`` place the `Dialog` in a view body or block container ``). It cannot appear
inside `.each` or `every` (`` `Dialog` cannot appear inside a loop ``, label
`` move the `Dialog` out of the loop and select the item with a client resource ``).

**Identity:** each `Dialog` source site, together with the view-call path that
reaches it, is one dialog. The client keeps that dialog's previous `open:`
value and its saved focus descriptor across renders, keyed by that identity.

### 5.1 Mounting

- `open: false`: nothing is emitted, in SSR or on the client, and the body is
  not evaluated.
- `open: true`:
  - SSR emits `<dialog class="..." open aria-label="...">...</dialog>`. A
    parsed `open` attribute renders the dialog non-modally (no top layer,
    backdrop, or inertness) until the client mounts.
  - The client creates `<dialog>` without the `open` attribute, appends its
    children, attaches its listeners (Section 5.2), and records it in the
    render's pending-dialog list. After `__render` appends the new fragment to
    the root, it calls `showModal()` on each pending dialog in document order,
    then restores focus (Section 5.3). A connected dialog without `open` is
    promoted to the top layer and gains the `open` attribute, so client markup
    matches SSR.

### 5.2 Close requests and `on_close`

Each mounted dialog has a `cancel` listener and a `close` listener.

- The `cancel` listener calls `ev.preventDefault()` synchronously, then runs
  `on_close` when this dialog is the topmost open dialog (Section 5.4) and
  does nothing otherwise.
- A browser fires a non-cancelable `cancel` when the page lacks user
  activation, then closes the dialog and fires `close`. The `close` listener
  runs `on_close`; if the dialog is still connected and its `open:` is still
  `true` afterwards, it calls `showModal()` again.
- Removing a dialog during a re-render never runs `on_close`.

The `open:` value stays the only source of truth.

### 5.3 Focus

- When a dialog's `open:` goes from `false` to `true`, the client saves a
  descriptor of the focused element.
- `showModal()` focuses the dialog's first focusable descendant, or the dialog
  itself when it has none. On re-renders while the dialog stays open,
  `__render` then restores focus to the element recorded before the render.
- When the dialog closes, focus returns to the saved element if it still
  exists, otherwise to `body`.
- Focus descriptors (for dialogs and for `__render`'s restore) cover `button`,
  `a` with `href`, `input`, `textarea`, and `select`.

### 5.4 Topmost dialog and inertness

When several dialogs are open, the topmost is the last open `<dialog>` in
document order. Elements outside the topmost dialog are inert: in a browser
through `showModal()`, in `SimDOM` by rule. `noon drive` commands (`click`,
`input`, `select`, `focus`, `submit`) targeting an inert element fail with
`` element `<selector>` is inert behind an open dialog ``.

### 5.5 `SimDOM`

`SimElement` gains `open` (a bare boolean attribute in serialization),
`showModal()`, and `close()`. `showModal()` returns without effect on a dialog
that is already open and modal, and throws `InvalidStateError` on a dialog
that is open but not modal or is not connected, as browsers do.

`SimDOM` tracks user activation: `click`, `select`, `input`, and any `key`
other than `Escape` grant it, and a canceled `cancel` consumes it.
`key <client> Escape` with an open dialog fires `cancel` on the topmost dialog,
cancelable only while activation is held. If the event is not canceled, the
dialog closes and `close` fires.

## 6. Tables, text elements, and lists

| Element | HTML | Direct text argument | Permitted parent | Permitted element children |
|---|---|---|---|---|
| `Table` | `table` | no | block position | `Thead`, `Tbody` |
| `Thead`, `Tbody` | `thead`, `tbody` | no | `Table` | `Tr` |
| `Tr` | `tr` | no | `Thead`, `Tbody` | `Th`, `Td` |
| `Th`, `Td` | `th`, `td` | yes, or `do` | `Tr` | flow content |
| `Ul`, `Ol` | `ul`, `ol` | no | block position | `Li` |
| `Li` | `li` | yes, or `do` | `Ul`, `Ol` | flow content |
| `Pre` | `pre` | yes, or `do` | block position | phrasing content |
| `Kbd`, `Strong`, `Code` | `kbd`, `strong`, `code` | yes, or `do` | any position that accepts phrasing content | phrasing content |

**Positions:**

- A *phrasing position* is the body of `P`, `Span`, `H1`..`H6`, `Pre`, `Kbd`,
  `Strong`, `Code`, `Button`, or `Link`. Only phrasing content may appear
  there: text, `Span`, `Kbd`, `Strong`, `Code`, `Link`, `Button`, `Img`,
  `Input`, and `Select` (interactive elements still cannot nest).
- A *block position* is any other element body or view body, subject to the
  parent rules above.
- Block elements (`Table`, `Ul`, `Ol`, `Pre`, `Dialog`, and the existing
  containers) are rejected in phrasing positions, extending today's
  block-in-`P`/`Span` rule.

**Checker:** `ViewAncestors` in `src/check/view.rs` gains
`parent_elem: Option<&'static str>`, set when entering an element body and
carried unchanged through `if`, `case`, `.each`, and `every`. When a parent
rule and a child rule both fail (`Tr` in `Ul`), only the child-placement
diagnostic is reported.

| Rule | Diagnostic | Label |
|---|---|---|
| `Td`/`Th` outside `Tr` | `` `Td` must be directly inside `Tr` `` | — |
| `Tr` outside `Thead`/`Tbody` | `` `Tr` must be directly inside `Thead` or `Tbody` `` | `` wrap rows in `Tbody do ... end` `` |
| `Thead`/`Tbody` outside `Table` | `` `Thead` must be directly inside `Table` `` | `` wrap rows in `Table do ... end` `` |
| other child of `Table` | `` `Table` can only contain `Thead` or `Tbody` `` | — |
| `Li` outside `Ul`/`Ol` | `` `Li` must be directly inside `Ul` or `Ol` `` | — |
| other child of `Ul`/`Ol` | `` `Ul` can only contain `Li` `` | `` wrap the content in `Li` `` |
| block element in a phrasing position | `` `Table` cannot appear inside `H1` `` | — |
| layout props on table elements | `` `Layout` props are not valid on `Td` `` | `` table elements use table layout `` |

Layout props (`Layout::*`, `gap:`, `columns:`, `align:`, `justify:`) are
rejected on `Table`, `Thead`, `Tbody`, `Tr`, `Th`, and `Td`.

**`Pre` line feeds:** SSR emits a line feed immediately after `<pre>`, and the
`SimDOM` HTML parser drops one line feed immediately after a `<pre>` start tag,
as the HTML parser does, so a `Pre` whose text starts with a line feed keeps it
in both SSR and client.

**Documentation:** `docs/language.md` lists every built-in element, with a
count that matches the list.

**Unknown elements:** a `PascalCase` name followed by `do` or `(...) do` that
is not a built-in element, `view`, or other callable reports
`` unknown element `Name` `` instead of ``unexpected `do` ``.

## 7. DOM event parity in `SimDOM`

### 7.1 Event objects and dispatch

Events carry `type`, `target`, `currentTarget` (updated per node), `bubbles`,
`cancelable`, `defaultPrevented`, `stopPropagation()`, and `preventDefault()`
(which has no effect when `cancelable` is false). Keyboard events add `key`,
`ctrlKey`, `altKey`, `shiftKey`, `metaKey`, `isComposing`, `keyCode`, and
`repeat`; click events add `button` and the four modifier flags.

| Event | Bubbles | Cancelable |
|---|---|---|
| `click`, `keydown`, `submit` | yes | yes |
| `input`, `change` | yes | no |
| `focus`, `close` | no | no |
| `cancel` | no | per Section 5.5 |

`dispatchEvent` implements WHATWG DOM event dispatch:

- The propagation path (target, each ancestor up to `body`, then the simulated
  document) is snapshotted before any listener runs. The simulated document
  has `addEventListener` and `removeEventListener`, and `SimElement` gains
  `removeEventListener`.
- Listeners on each node run in registration order. Each is called
  synchronously and runs until its first `await` suspends it. After each
  listener returns, `SimDOM` performs a microtask checkpoint
  (`await new Promise((r) => setImmediate(r))`), as a browser does between
  listeners for user-initiated events (HTML "clean up after running script").
- After a node's listeners, dispatch stops if propagation was stopped;
  otherwise it continues along the path. Non-bubbling events stop after the
  target.
- The default action runs after the walk and its last checkpoint, unless
  `defaultPrevented`, and before listener promises are awaited.
- `dispatchEvent` then awaits every listener promise; if any rejected, it
  rethrows the first rejection in path order.

### 7.2 Requests during dispatch

In `noon drive`, every request a handler makes (`run`, `call`, route refresh,
`navigate`) is queued in a driver-owned FIFO, and none starts until the
current drive command's dispatch has finished (walk, default action, and
final await). The driver then drains the FIFO in order, awaiting each request.
Because no request or timer is outstanding during a dispatch, each microtask
checkpoint is deterministic.

### 7.3 Focus model

- `SimElement.tagName` returns the uppercase name for HTML elements, as
  browsers do; serialization and selectors stay lowercase.
- `SimElement` gains `contains(node)`, `querySelectorAll(tag)` (tag selectors,
  document order), `focus(options)`, `isConnected`, and, on `input` and
  `textarea`, `selectionStart`, `selectionEnd`, `selectionDirection`, and
  `setSelectionRange`.
- The simulated document's `activeElement` returns the focused element while
  it is connected and not inert, and `body` otherwise.
- Focusable elements are `button`, `input`, `textarea`, `select`, and `a` with
  `href`, when not disabled and not inert, plus a dialog with no focusable
  descendant while `showModal()` focuses it. `focus()` on a focusable element
  sets focus and dispatches `focus`.
- `click` on a focusable element focuses it before dispatch.
- The drive `input` and `select` commands focus their target first.
  `focus <client> <selector>` calls `focus()` and fails on a non-focusable
  element with `` element `<selector>` is not focusable ``.
- `on_focus:` is valid only on `Button`, `Link`, `Input`, `TextArea`, and
  `Select` (`` `on_focus` is only valid on focusable elements ``).
- `__render`'s focus restore therefore runs under `noon drive`; restoring
  focus fires `focus`, so `on_focus:` handlers run after renders that restore
  focus, as in a browser.

### 7.4 `on_click:` only on `Button` and `Link`

```
error: `on_click` is only valid on `Button` and `Link`
  --> ...
   |   ^^^^^^^^ put the main action in a `Button` or `Link`, or use `KeyBind`
```

Clicks on non-interactive descendants still bubble to the document, which
`KeyBind` and form submission rely on.

### 7.5 Navigation and documents

`mountRoute`'s `unmount` removes the document `keydown` listener. `noon drive`'s
`connect`, `navigate`, and redirects create a fresh simulated document
(`activeElement` is `body`, no listeners, no open dialogs, no user activation),
as a browser page load does.

`click <client> <selector> [with <Mods>]`, where `<Mods>` is
`Ctrl`, `Alt`, `Shift`, `Meta`, or several joined by `+` (`with Ctrl+Shift`),
sets the click's modifier flags; `button` is always `0`.

### 7.6 `SimDOM` deviations from browsers

- `SimDOM` focuses every clicked focusable element; some platforms do not
  focus buttons or links on click, and there a dialog's saved focus
  descriptor is `body`.
- `Tab` and `Shift+Tab` do not move focus; drive tests use `focus`.
- Each Escape requests close on the topmost dialog only.
- `<select>` has no picker; `select` sets the value directly.
- There is no scrolling or layout.
- Requests start after dispatch finishes (Section 7.2), not on network timing.

## 8. `KeyBind` and the `Key` enum

### 8.1 The `Key` enum

`Key` is a built-in compile-time enum whose values map to W3C UI Events
`KeyboardEvent.key`:

| Variant | `ev.key` |
|---|---|
| `Key::Enter`, `Key::Escape`, `Key::Tab`, `Key::Backspace`, `Key::Delete` | `"Enter"`, `"Escape"`, `"Tab"`, `"Backspace"`, `"Delete"` |
| `Key::Space` | `" "` |
| `Key::ArrowUp`, `Key::ArrowDown`, `Key::ArrowLeft`, `Key::ArrowRight` | `"ArrowUp"`, `"ArrowDown"`, `"ArrowLeft"`, `"ArrowRight"` |
| `Key::Home`, `Key::End`, `Key::PageUp`, `Key::PageDown` | `"Home"`, `"End"`, `"PageUp"`, `"PageDown"` |
| `Key::Char("<c>")` | the character `<c>` |

`Key::Char` takes one positional argument, as built-in single-value variants
do (`Stamped::Confirmed(v)`, `Some(x)`): a string literal of exactly one
Unicode scalar value. `ev.key` is the typed character, so with Caps Lock on the
J key produces `"J"` and does not match `Key::Char("j")`.

| Argument | Diagnostic | Label |
|---|---|---|
| `" "` | `` `Key::Char` needs exactly one character `` | `` use `Key::Space` `` |
| a unit variant's `ev.key` (`"Escape"`) | `` `Key::Char` needs exactly one character `` | `` use `Key::Escape` `` |
| anything else not one character (`""`, `"ab"`) | `` `Key::Char` needs exactly one character `` | `` write one character, e.g. `Key::Char("j")` `` |

`Key` values are valid only as `KeyBind`'s `key:` argument
(`` `Key` values are only valid as `KeyBind` `key:` ``).

### 8.2 `KeyBind`

```ruby
KeyBind(key: Key::Char("f"), ctrl: true, on_press: do Ui.search_open = true end)
```

| Prop | Type | Rule |
|---|---|---|
| `key:` | `Key` | Required, static. |
| `on_press:` | handler | Required; no parameter. |
| `ctrl:`, `meta:` | `Bool` | Optional static literals, default `false`. |
| `alt:` | `Bool` | Optional static literal, default `false`; rejected with `Key::Char` (label `` `alt` changes the typed character on some keyboards ``). |
| `shift:` | `Bool` | Optional static literal, default `false`; rejected with `Key::Char` (label `` write the shifted character, e.g. `Key::Char("J")` ``). |
| `when:` | `Bool` | Optional, dynamic; a binding whose `when:` is false is not registered. |

Non-literal modifier values fail with `` `ctrl` must be `true` or `false` ``.
`Key::Tab` without `ctrl:`, `alt:`, or `meta:` is rejected (label
`` `Tab` moves keyboard focus; add a modifier ``).

`KeyBind` emits no DOM nodes, in SSR or on the client. It may appear in block
positions (view bodies, block containers, `Dialog`, `Li`, `Td`, `Th`), and not
in phrasing positions, interactive elements, `Select`, or table and list
structure elements (`` `KeyBind` cannot appear inside `Button` ``, with the
parent's name, label `` place `KeyBind` in a view body or block container ``).
It cannot appear inside `.each` or `every`
(`` `KeyBind` cannot appear inside a loop ``).

**Scope:** a `KeyBind` inside a `Dialog` belongs to that dialog; every other
`KeyBind` belongs to the page. `KeyBind(key: Key::Escape)` inside a `Dialog` is
rejected (label `` the dialog's `on_close` handles Escape ``).

**Duplicates:** two bindings in the same scope with the same key and
modifiers, neither with `when:`, are a compile error
(`` duplicate `KeyBind` for `Ctrl+f` in this scope ``). Bindings in different
branches of one `if` or `case` are not duplicates. A view containing a
`KeyBind` that is called more than once on a page counts each call as a
binding. With `when:` guards, the first registered match in document order
wins.

### 8.3 Dispatch

Each mounted route installs one `keydown` listener on the document, removed by
`unmount`. Each render rebuilds the list of active bindings, so re-renders
never add listeners. On `keydown`:

1. If `ev.isComposing` or `ev.keyCode === 229`, stop.
2. If an open dialog exists and `ev.key` is `"Escape"`, stop (the dialog's
   close request handles it, Section 5.2).
3. The eligible bindings are those of the topmost open dialog, or the page's
   bindings when no dialog is open.
4. If `activeElement` is an `input`, `textarea`, `select`, or contenteditable
   element, bindings with no `ctrl:`/`alt:`/`meta:` are skipped. If it is a
   `button` or an `a` with `href`, unmodified `Key::Enter` and `Key::Space`
   bindings are skipped.
5. A binding matches when its key equals `ev.key` and `ctrl`, `meta`, and
   `alt` equal `ev.ctrlKey`, `ev.metaKey`, and `ev.altKey`. For unit variants,
   `shift` must also equal `ev.shiftKey`; for `Key::Char`, `ev.shiftKey` is not
   compared.
6. On the first match, call `ev.preventDefault()` synchronously, then run the
   binding's `on_press`. Unmatched keys are left to the browser.

### 8.4 `noon drive`

`key <client> [composing] <spec>`, where `<spec>` is
`[Ctrl+][Alt+][Shift+][Meta+]<Key>` and `<Key>` is a `Key` unit variant name
(`Enter`, `ArrowDown`, `Space`, ...) or a single character (`j`, `J`, `?`,
`+`, so `Ctrl++` is Ctrl with `+`). A character sets no shift flag on its own;
`Shift+ArrowDown` does. `composing` sets `isComposing`.

The driver dispatches a bubbling `keydown` on `activeElement`. If it is not
canceled, the driver performs the browser default action:

- Enter on a `button` or `a` with `href`, or Space on a `button`, dispatches
  `click` on it.
- Enter in an `input` inside a `Form` dispatches `submit` on the form.
- Escape with an open dialog runs the close request (Section 5.5).

The command prints one line:

| Outcome | Output |
|---|---|
| a `KeyBind` matched | `key <client> <spec> -> handled` |
| Escape's `cancel` was canceled | `key <client> <spec> -> canceled dialog` |
| Escape closed a dialog | `key <client> <spec> -> closed dialog` |
| a default action ran | `key <client> <spec> -> default <action>` (`click`, `submit`) |
| otherwise | `key <client> <spec> -> unhandled` |

### 8.5 `noon plan`

Each route lists the key bindings reachable from its view, grouped by scope.
Characters are quoted, dialogs are identified by source location with the label
when it is a literal, and `(when)` marks guarded bindings:

```
  keys:
    page: "j", "k", "o" (when)
    dialog app.noon:41 "Item details": ArrowRight
```

## 9. Style additions

| Property | Value | CSS |
|---|---|---|
| `object_fit:` | `ObjectFit::Cover \| Contain \| Fill \| ScaleDown \| None` | `object-fit:cover` ... |
| `aspect_ratio:` | `(w, h)`, positive `Int` literals | `aspect-ratio:w/h` |
| `overflow:` | `Overflow::Visible \| Hidden \| Auto \| Scroll` | `overflow:visible` ... |
| `white_space:` | `WhiteSpace::Normal \| Nowrap \| Pre \| PreWrap` | `white-space:normal\|nowrap\|pre\|pre-wrap` |

All four work in `style` declarations and as inline props wherever style props
are accepted. An invalid `aspect_ratio` fails with
`` `aspect_ratio` must be two positive `Int` literals `` (label
`` e.g. `aspect_ratio: (16, 9)` ``).

**Conditionals inside tuples:** a `cond ? a : b` or `if cond then a else b end`
in any slot of a `border`, `border_top`, `border_right`, `border_bottom`,
`border_left`, or `outline` tuple, or in any field of a `pad:` named tuple, is
lifted to a conditional over whole tuples before checking, CSS collection, and
JS emission (`check_style_prop` in `src/style.rs`, `collect_prop_rules` in
`src/vir.rs`, `emit_style_prop_js` in `src/emit/js.rs`). Nested conditionals
lift recursively. Diagnostics keep the spans of the original condition and
slot.

**`@layer reset`** (`render_css` in `src/vir.rs`) adds `pre{margin:0}`,
`table{border-collapse:collapse}`, `select{font:inherit;color:inherit}`,
`dialog{border:0;padding:0;color:inherit;background:transparent;max-width:100vw;max-height:100vh}`,
and `dialog::backdrop{background:rgb(0 0 0 / 0.5)}`. `dialog` keeps the user
agent's `margin:auto`, which centers modal dialogs.

## 10. Process lifetime

`noon run`, `noon drive`, `noon seed`, and `noon migrate` launch Node through
`node_command` (`src/main.rs`) from `src/emit/mod.rs`.

- On Unix, `noon` replaces its own process with `node`
  (`std::os::unix::process::CommandExt::exec`), so signals sent to the `noon`
  PID reach `node`. If `exec` fails, `noon` removes the bundle, prints the
  existing `failed to launch node` message, and exits 1. On other platforms
  `noon` keeps `Command::status()` and removes the bundle afterwards.
- Each entry module (`run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`,
  `migrate_entry.mjs`) removes its bundle directory as its first statement
  after its static imports and startup file reads; `run.mjs` reads the assets
  it serves into memory first.
- `tests/suite.rs` runs every `noon` child with `TMPDIR` set to a per-test
  directory and checks that the directory is empty after the child exits.

## 11. Reserved names

These become built-in names and can no longer name any `PascalCase`
declaration: `Img`, `Select`, `SelectOption`, `Dialog`, `Table`, `Thead`,
`Tbody`, `Tr`, `Th`, `Td`, `Pre`, `Kbd`, `Strong`, `Code`, `Ul`, `Ol`, `Li`,
`KeyBind`, `Key`, `Loading`, `ObjectFit`, `Overflow`, and `WhiteSpace`. A
program that declares one fails with the existing
`` cannot redeclare built-in name `Table` ``; a persisted table with one of
these names is renamed with a `rename_table` migration. `docs/language.md`'s
count of compile-time built-in names grows from 17 to 22.

---

## 12. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0009)

1. **`href:` vs. `to:` on `Link`**, with one safe-URL grammar shared by
   compiler and runtime, and inert placeholders for failing dynamic URLs.
2. **`Select`/`SelectOption` with `value: String`** and
   `on_change: do |v| ... end`.
3. **Modal-only `Dialog` mounted by `open:`**, with close requests routed
   through `on_close`, `open:` as the only source of truth, and SSR
   `<dialog open>` markup identical to the client's `showModal()` result (the
   SSR dialog is non-modal until the client mounts).
4. **Declarative `KeyBind` with the `Key` enum** (`Key::Char("c")`
   positional), page and dialog scopes, synchronous `preventDefault()` on a
   match, and suppression of bare keys in text fields.
5. **WHATWG event dispatch in `SimDOM`**, with requests queued until dispatch
   finishes.
6. **`on_click:` only on `Button` and `Link`.**
7. **Exact HTML parent-child and phrasing-content rules** for tables, lists,
   text elements, and `Select`.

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
- Element-local `on_key` on `Input`/`TextArea`, an OS-adaptive primary
  modifier, key-repeat filtering, and multi-key sequences.
- `stop_propagation:`, capture-phase listeners, and
  `stop_immediate_propagation`, which have no use until elements can nest
  click targets.
- A whole-surface click target for cards (a stretched primary action).
- `Tab` focus movement in `SimDOM`.

### What this must not preclude

1. **Typed `Select` values:** widening `value:` to unit enums later accepts
   every `String` program unchanged.
2. **Element-local key handling:** `on_key` on `Input`/`TextArea` can be added
   alongside page and dialog `KeyBind` scopes; the dispatch order in Section
   8.3 leaves room for an element scope checked first.
3. **OS-adaptive modifiers and sequences:** `KeyBind` props are static and
   named, so `primary: true` or a sequence form can be added without changing
   existing bindings.
4. **Non-modal dialogs and popovers:** `Dialog` is modal by definition; a
   later `modal: false` or a separate popover element can reuse the mounting,
   identity, and focus machinery.
5. **Nested click targets and propagation control:** `SimDOM` already
   implements bubbling and `stopPropagation()`, so a stretched card action and
   a `stop_propagation:` prop can be added without changing dispatch.
6. **Real-browser checks:** `SimDOM` follows the WHATWG algorithms, so a later
   real-browser parity suite compares against the same model, except for the
   deviations in Section 7.6.

---

## 13. Implementation slices

1. **Slice 1 — Event and focus foundations, `Link`, process lifetime:**
   `SimDOM` event objects, path through the document, bubbling, microtask
   checkpoints, and the request FIFO; uppercase `tagName`, `contains`,
   `querySelectorAll`, `focus`, computed `activeElement`, selection APIs, click
   focus, and drive `focus`/`input` focusing; fresh documents per navigation
   and `unmount` listener removal; `on_click:` and `on_focus:` restrictions;
   `Link` `href:`/`new_tab:`, modifier clicks, `click ... with`, link drive
   output, and `safeUrl` with its shared test table; `exec` launching, bundle
   removal, and per-test `TMPDIR` checks.
2. **Slice 2 — Elements and style:** `Img`, `Table`/`Thead`/`Tbody`/`Tr`/
   `Th`/`Td`, `Pre`/`Kbd`/`Strong`/`Code`, `Ul`/`Ol`/`Li`, `parent_elem` and
   phrasing-position checks, `Pre` line feeds, the unknown-element diagnostic,
   `Loading`/`ObjectFit`/`Overflow`/`WhiteSpace`/`aspect_ratio`, tuple
   conditional lifting, reset defaults, and the `docs/language.md` element
   list.
3. **Slice 3 — `Select` and `Dialog`:** selection parity and selectedness, the
   `select` drive command, dialog identity, mounting and `showModal()`, close
   requests with activation, focus save and restore, topmost-dialog
   inertness, and `SimDOM` modal APIs.
4. **Slice 4 — `KeyBind`, docs, and release (`0.9.0`):** the `Key` enum,
   `KeyBind` checks and scopes, document `keydown` dispatch, keyboard default
   actions, the `key` drive command and its output, `noon plan` key listing,
   `tests/fail/v07_*`, `tests/plan/v07_*`, `tests/drive/v07_*`, updates to
   `docs/language.md`, `docs/runtime.md`, `docs/testing.md`,
   `tests/COVERAGE.md`, and `README.md`, and the version bump to `0.9.0`.

---

## 14. Acceptance criteria

1. **Safe URLs:**
   - The shared table includes at least: accepted `https://a.example/x.png`,
     `HTTP://a.example`, `/img/x.png` (`"image"` only), and
     `mailto:a@b.example` (`"link"` only); rejected `javascript:alert(1)`,
     `data:text/html,x`, `https:a.example`, `https://`, `https://a@b.example`,
     `//host/x`, `/\host/x`, `photo.png`, `" https://a.example"`, and strings
     containing `\t`, `\n`, or `\u0000`. `noon check` and `safeUrl` agree on
     every row.
   - A drive test renders synced rows whose dynamic URLs include each rejected
     form: SSR and client both omit `src` (`Img`) or `href`/`target`/`rel`
     (`Link`), and `assert ssr_parity` passes.
2. **`Img`:** missing `src:` or `alt:` and `on_click:` fail with the Section 2
   and 7.4 diagnostics, and a `do` body fails with the void-element
   diagnostic; `alt: ""` and each `Loading` value emit the specified
   attributes in the specified order in SSR and client.
3. **`Link`:** each row of the Section 3 diagnostics table fails as specified;
   the four forms emit exactly the listed attributes; `click ... with Ctrl`,
   `with Meta`, `with Shift`, and `with Alt` on an internal link print
   `browser default`, run no handler, and stay on the route; each row of the
   drive output table prints as specified and leaves the client on its route;
   `on_click:` on `Link(href:)` without `new_tab: true` fails.
4. **`Select`:**
   - A drive test selects among static and `.each`-generated options bound to
     a client resource, runs `on_change`, re-renders, and keeps focus on the
     `<select>`; a second `Select` whose `value:` comes from a synced row
     updated by `on_change` passes `assert ssr_parity` after each step.
   - A handler that leaves the value unchanged leaves exactly one `selected`
     attribute in `dom` output.
   - `select` fails clearly on a missing value, a disabled option, a disabled
     `<select>`, a non-`select` target, and an inert target.
   - `SelectOption` outside `Select`, other elements inside `Select`, a
     missing `label:` outside `Label`, missing `value:` or `on_change:`, and
     `on_change` on another element fail `noon check`.
5. **`Dialog`:**
   - With `open: false` nothing renders. A dialog whose `open:` reads a synced
     row shows `<dialog class="..." open aria-label="...">` in both SSR and
     client after the row changes, and `assert ssr_parity` passes. A dialog
     opened through a client resource shows the same markup in `dom` output.
   - After a click, `key <client> Escape` prints `canceled dialog` and runs
     `on_close`; an `on_close` that leaves `open:` true keeps the dialog open.
     A second `Escape` with no click between prints `closed dialog`, and the
     dialog is shown again because `open:` is still true.
   - Re-renders while open do not run `on_close` and keep focus on a focused
     `Input` or `Button` inside the dialog; on open, focus moves to the first
     focusable descendant (or the dialog when it has none); on close, focus
     returns to the button that opened it.
   - `click` on an element outside the topmost open dialog fails with the
     inert diagnostic; with two open dialogs, only the later one's bindings
     and elements are active.
   - `Dialog` inside `Dialog`, inside `P`, inside `.each`, with `when:`, or
     missing `open:`, `label:`, or `on_close:` fails `noon check`.
6. **Tables, text, lists:** a program using every new element passes
   `noon check`, renders identically in SSR and client, and emits the reset
   rules; `Td` in `Table`, `Tr` in `Table`, `Tr` in `Ul`, `Li` in `Box`, `P` in
   `Pre`, `Table` in `H1`, and layout props on `Tr` and `Td` fail with the
   Section 6 diagnostics; a `Pre` whose text starts with a line feed passes
   `assert ssr_parity`; `Tabel do`, `Foo do`, and `Foo(x) do` report the
   unknown-element diagnostic where the name is not a callable;
   `docs/language.md`'s element count equals its list.
7. **Event dispatch and focus:**
   - A runtime test in `tests/suite.rs` runs Node against `sim_dom.mjs`
     directly. It registers listeners on a target, two ancestors, and the
     document, then checks path order, `currentTarget`, `stopPropagation()` at
     each node, a snapshotted path when a listener removes a node,
     `preventDefault()` on a non-cancelable event, and the Section 7.1 order
     for two listeners that each `await` once.
   - The same test mounts a route, re-renders it 100 times, and finds exactly
     one `keydown` listener on the simulated document; after `unmount` it
     finds none.
   - A drive test with a handler that runs a mutation shows the request
     starting after dispatch finishes, and the test passes identically on
     repeated runs.
   - `focus`, `click`, element removal, and `input` update `activeElement` as
     in Section 7.3; `__render` restores focus to inputs, text areas, selects,
     buttons, and links under `noon drive`; `focus` on a `P` fails.
   - `on_click:` on `Article`, `Box`, `Tr`, `Img`, and `P`, and `on_focus:` on
     `Box`, fail with the Section 7 diagnostics.
   - After `navigate`, the new document has no `keydown` listener from the
     previous route.
8. **`KeyBind`:**
   - `key alice j`, `key alice ArrowDown`, `key alice Ctrl+f`, and
     `key alice J` print `handled` for matching bindings; `key alice Meta+j`
     and `key alice Ctrl+j` do not run a bare `j` binding and print
     `unhandled`.
   - With focus in an `Input`, bare `j` prints `unhandled` and `Ctrl+f`
     prints `handled`; `key alice composing j` prints `unhandled`.
   - With focus on a `Button` and a page binding for `Key::Enter`, `key alice
     Enter` prints `default click` and runs the button's `on_click:`; Enter in
     an `Input` inside a `Form` prints `default submit`.
   - With a dialog open, page bindings do not fire, the dialog's bindings do,
     and `Escape` runs `on_close` without reaching any `KeyBind`.
   - A `when:`-false binding does not fire.
   - `Key::Char("")`, `Key::Char(" ")`, `Key::Char("Escape")`,
     `Key::Char("ab")`, `shift:` or `alt:` with `Key::Char`, unmodified
     `Key::Tab`, `Key::Escape` inside `Dialog`, `KeyBind` inside `Button`,
     `P`, or `.each`, `Key` outside `KeyBind`, and unguarded duplicates fail
     with the Section 8 diagnostics; bindings in two branches of one `if`
     pass.
   - `noon plan` prints each route's `keys:` block in the Section 8.5 format.
9. **Style:** `object_fit:`, `aspect_ratio: (16, 9)`, `overflow:`, and
   `white_space:` emit the Section 9 CSS; `aspect_ratio: (0, 1)` and
   `(4.0, 3)` fail; `border: (1px, Line::Solid, f ? color.accent : color.border)`,
   `border: (f ? 2px : 1px, Line::Solid, color.accent)`, and
   `pad: (x: f ? space.xs : space.md, y: space.sm)` check, emit atomic rules for
   both branches, and switch at run time.
10. **Process lifetime:** every per-test `TMPDIR` is empty after its `noon`
    child exits; `SIGTERM` or `SIGKILL` sent to a listening `noon run` PID ends
    the server and leaves its `TMPDIR` empty.
11. **Determinism and regressions:** `build_determinism` covers a program that
    uses every new element; existing `tests/fail`, `tests/plan`, `tests/drive`,
    and `examples/` goldens pass unchanged except where this spec changes
    output (focus restore firing `on_focus:`, request ordering, and new drive
    output lines), and each changed golden is reviewed against the section
    that changes it; `cargo clippy --all-targets -- -D warnings` and
    `nix flake check` pass.
