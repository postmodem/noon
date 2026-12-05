/-
The model of `SafeUrl` (`src/safe_url.rs`, `runtime/core.mjs::safeUrl`):
accepts non-empty strings free of C0 controls, space, and DEL matching
`https://` or `http://` with a non-empty authority free of `/`, `\`, `?`, `#`,
and `@` (both kinds), `mailto:` with a non-empty body (`.link` only), or a
root-relative `/` not followed by `/` or `\` (`.image` only).
-/
namespace Noon
namespace SafeUrl

/-- Context in which a URL is validated. -/
inductive UrlKind where
  | image
  | link
  deriving DecidableEq, Repr

/-- ASCII lowercasing: maps `'A'`..`'Z'` to `'a'`..`'z'` and leaves every other
character unchanged. -/
def asciiLower (c : Char) : Char :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then Char.ofNat (n + 32) else c

/-- Allowed characters: no ASCII C0 control (`U+0000`–`U+001F`), no space
(`U+0020`), and no `U+007F`. -/
def allowedChar (c : Char) : Bool :=
  decide (c.toNat > 0x20 ∧ c.toNat ≠ 0x7f)

/-- Authority terminator: `/`, `?`, or `#`. -/
def isAuthEnd (c : Char) : Bool :=
  c == '/' || c == '?' || c == '#'

/-- Character forbidden inside an HTTP(S) authority: `\`, `@`, or an authority
terminator. -/
def isAuthForbidden (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#' || c == '@'

/-- Strips a lowercase ASCII prefix from `cs` comparing ASCII
case-insensitively. -/
def stripPrefixLower : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | p :: ps, c :: cs =>
    if asciiLower c == p then stripPrefixLower ps cs else none

/-- Scans an HTTP(S) authority after `http://` or `https://`. Accepts iff the
prefix up to the first `/`, `?`, `#`, or end of string has at least one
character and contains no `/`, `\`, `?`, `#`, or `@`. -/
def checkAuthority : List Char → Bool → Bool
  | [], seen => seen
  | c :: cs, seen =>
    if isAuthEnd c then seen
    else if isAuthForbidden c then false
    else checkAuthority cs true

/-- Decides whether `cs` satisfies the safe-URL grammar for `kind`. -/
def safeUrlChars (cs : List Char) (kind : UrlKind) : Bool :=
  if cs.isEmpty || !cs.all allowedChar then
    false
  else
    match stripPrefixLower "https://".toList cs with
    | some rest => checkAuthority rest false
    | none =>
      match stripPrefixLower "http://".toList cs with
      | some rest => checkAuthority rest false
      | none =>
        match kind with
        | .link =>
          match stripPrefixLower "mailto:".toList cs with
          | some (_ :: _) => true
          | _ => false
        | .image =>
          match cs with
          | ['/'] => true
          | '/' :: c :: _ => c != '/' && c != '\\'
          | _ => false

/-- Decides whether `raw` satisfies the safe-URL grammar for `kind`. -/
def safeUrl (raw : String) (kind : UrlKind) : Bool :=
  safeUrlChars raw.toList kind

end SafeUrl
end Noon
