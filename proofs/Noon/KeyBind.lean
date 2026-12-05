/-
The model of `on_key` keyboard shortcut dispatch (`runtime/client_view.mjs::matchKeyBind`):
evaluates suppression (`defaultPrevented`, IME composition, Escape with an open
dialog), topmost modal dialog scope isolation, active-element guards (text
fields require `ctrl`/`alt`/`meta`; focused buttons and links skip unmodified
`Enter`/`Space`), modifier matching (`shift` ignored for `Key::Char`), and
first-match document order.
-/
namespace Noon
namespace KeyBind

/-- Classification of `document.activeElement` for keyboard shortcut dispatch. -/
inductive ActiveKind where
  | text
  | interactive
  | other
  deriving DecidableEq, Repr

/-- Relevant fields of a DOM `KeyboardEvent`. -/
structure KeyEvent where
  key : String
  ctrlKey : Bool
  altKey : Bool
  shiftKey : Bool
  metaKey : Bool
  isComposing : Bool
  keyCode : Nat
  defaultPrevented : Bool
  deriving DecidableEq, Repr

/-- One active `on_key` binding in document order. `scope = none` is the page
scope; `scope = some d` belongs to modal dialog `d`. -/
structure Binding where
  id : Nat
  scope : Option Nat
  key : String
  isChar : Bool
  ctrl : Bool
  alt : Bool
  shift : Bool
  «meta» : Bool
  deriving DecidableEq, Repr

/-- Whether keyboard shortcut dispatch is suppressed globally for `ev` given
the modal dialog stack `openDialogs` (bottom to top). -/
def globalSuppressed (openDialogs : List Nat) (ev : KeyEvent) : Bool :=
  ev.defaultPrevented || ev.isComposing || ev.keyCode == 229 ||
    (!openDialogs.isEmpty && ev.key == "Escape")

/-- Whether a single binding `b` is eligible and matches `ev` in `targetScope`
with focused element kind `active`. -/
def bindingMatches (targetScope : Option Nat) (active : ActiveKind) (ev : KeyEvent)
    (b : Binding) : Bool :=
  b.scope == targetScope &&
  !(active == .text && !(b.ctrl || b.alt || b.meta)) &&
  !(active == .interactive && !b.isChar && (b.key == "Enter" || b.key == " ") &&
      !(b.ctrl || b.alt || b.meta || b.shift)) &&
  b.key == ev.key &&
  b.ctrl == ev.ctrlKey && b.alt == ev.altKey && b.meta == ev.metaKey &&
  (b.isChar || b.shift == ev.shiftKey)

/-- Pure `on_key` dispatch decision matching `runtime/client_view.mjs::matchKeyBind`. -/
def dispatchKey (openDialogs : List Nat) (active : ActiveKind) (ev : KeyEvent)
    (bindings : List Binding) : Option Binding :=
  if globalSuppressed openDialogs ev then
    none
  else
    bindings.find? (bindingMatches openDialogs.getLast? active ev)

end KeyBind
end Noon
