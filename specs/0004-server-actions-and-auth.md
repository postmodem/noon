# 0004 — Server actions and first-party authentication

- **Status:** implemented
- **Depends on:** `0003-client-tier-and-syntax-cleanup.md`

## Goal

Complete Noon's `client` / `synced` / `server` execution triangle by introducing
server-only `server action`s and first-party password and session
authentication, end-to-end across compiler, SQLite, HTTP server, browser
client, `noon plan`, and deterministic `noon drive`:

1. **Server-only `server action`s with mandatory `policy` (`Action::Call`):**
   Top-level `server action Name[(params...)] [-> RetType] ... end`
   declarations run exclusively on the server over `POST /_noon/action`. Every
   `server action` requires a default-deny `policy Name` using `Action::Call`,
   validates synced entity/scope arguments against `Action::Read`, forbids
   server-only types across its wire boundary, and executes its body with
   server authority over `server` columns, `server entity`/`server component`
   tables, synced tables, `Id.new`, `Instant.now`, and `while`.
2. **Explicit client invocation (`call`) and built-in pending state:**
   Client event handlers and `client def`s invoke `server action`s with
   `call ActionName` / `call ActionName(...)` (expression-valued, with a
   compile-time must-use check on `Result<T, E>`), keeping remote server RPCs
   syntactically distinct from local optimistic `run MutationName(...)`. Every
   `server action` exposes a reactive `ActionName.pending? -> Bool` managed in
   `try`/`finally` by the client store.
3. **First-party `Password` and `Session` primitives:**
   `Password.hash` and `Password.verify(plaintext, Option<String>)` provide
   zero-dependency RFC 7914 `scrypt` hashing in PHC string format with NFKC
   normalization, constant-time comparison, and built-in dummy-hash timing
   protection on `None`. `Session.create(user)`, `Session.revoke`, and
   `Session.revoke_all(user)` manage 256-bit CSPRNG tokens stored as SHA-256
   hashes in `noon_sessions` with session-fixation rotation, extend-at-half-life
   sliding expiration (`30d` idle / `90d` absolute), unified 4-layer CSRF
   protection, and full client sync-cache resets on session change.
4. **Reading `Viewer.current` across tiers:**
   `Viewer.current -> Option<User>` exposes the authenticated user in `view`,
   `derive`, `query`, `client def`, event handlers, and `server action`s
   (respecting `policy User` `Action::Read` and stripping `server` columns on
   client tiers; granting full row access inside `server action`s), while
   upgrading `user: Viewer` in `policy` and `predicate` to read `User` columns.
5. **Declarative route auth gating (`unauthenticated:` / `authenticated:`):**
   Routes may declare `unauthenticated: Routes.<View>` or
   `authenticated: Routes.<View>` evaluated before any DB query or hoisted
   guard, preventing both resource-existence leaks and open redirects, and
   checked statically for redirect cycles.
6. **Auth-form ergonomics and proving-ground integration:**
   Add `InputKind::{Text, Email, Password}`, the `Unit` value (`Ok(Unit)`),
   pure `String.trim` and `String.to_lower`, focus-preserving DOM updates for
   text inputs, cookie-jar and redirect support in `noon drive`, and upgrade
   `examples/screenplay.12pm` with full signup, login, logout, password change,
   workspace home, and `CreateScreenplay` flows.

After this spec, first-party auth and server actions read in one explicit,
reviewable file (excerpt):

```ruby
enum AuthError
  InvalidCredentials
  EmailTaken
  PasswordTooShort
  PasswordTooLong
end

synced entity User
  email: String
  display_name: String
  server password_hash: String

  unique index by_email(email)
end

policy User
  allow Action::Read, for: Viewer do |user, u|
    u.id == user.id
  end
end

auth User

server action Login(email: String, password: String) -> Result<User, AuthError>
  norm = email.trim.to_lower
  found = User.where do |u| u.email == norm end.first
  stored = case found
  when Some(u) then Some(u.password_hash)
  when None then None
  end
  if !Password.verify(password, stored)
    case found
    when Some(u)
      spawn AuditLog(id: Id.new, actor: u, event: "login_failed", created_at: Instant.now)
    when None
    end
    return Err(AuthError::InvalidCredentials)
  end
  case found
  when Some(u)
    spawn AuditLog(id: Id.new, actor: u, event: "login", created_at: Instant.now)
    Session.create(u)
    Ok(u)
  when None
    Err(AuthError::InvalidCredentials)
  end
end

policy Login
  allow Action::Call, for: Public
end

server action Logout
  Session.revoke
end

policy Logout
  allow Action::Call, for: Viewer
end

route "/login" -> LoginPage
  authenticated: Routes.WorkspaceHome
  loading
    P("Loading...", pad: space.lg)
  end
  not_found
    P("Not found.", pad: space.lg)
  end
end

route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)
  unauthenticated: Routes.LoginPage
  loading
    P("Loading script...", pad: space.lg)
  end
  not_found
    P("Screenplay not found or access denied.", pad: space.lg)
  end
end

view LoginPage
  Form(on_submit: do
    return if Login.pending?
    LoginForm.error = None
    case call Login(email: LoginForm.email, password: LoginForm.password)
    when Ok(_)
      LoginForm.password = ""
      navigate(Routes.WorkspaceHome)
    when Err(err)
      LoginForm.error = Some(err)
    end
  end) do
    Input(
      kind: InputKind::Email,
      label: "Email",
      value: LoginForm.email,
      on_input: do |v| LoginForm.email = v end,
    )
    Input(
      kind: InputKind::Password,
      label: "Password",
      value: LoginForm.password,
      on_input: do |v| LoginForm.password = v end,
    )
    Button(
      Login.pending? ? "Signing in..." : "Sign in",
      submit: true,
      disabled: Login.pending?,
    )
  end
end
```

### How this serves the principles

- **Built in broad daylight.** Every trust boundary is visible in syntax:
  `server action` vs. `mutation`, `call` (server RPC) vs. `run` (local synced
  mutation), mandatory default-deny `policy` on every `server action`,
  `unauthenticated:` / `authenticated:` on `route`, and compile-time blocking
  of `server` types and columns across the wire. `noon plan` exposes every
  server action, its policy, its wire signature, and every route auth gate.
- **Agents write, people review.** Auth flows are plain top-to-bottom Noon
  declarations with no hidden middleware or magic endpoints. Taking
  `Option<String>` in `Password.verify` makes constant-time dummy verification
  the only way to write `Login`, `ActionName.pending?` prevents stuck-disabled
  forms, and `ClientStore.resetAll()` enforces zero cross-user cache leaks by
  construction.
- **Local-first where it fits, server-authoritative where it must.** Synced
  `mutation`s stay pure, offline-capable, and free of ambient `Viewer.current`,
  `Id.new`, and `Instant.now`, while `server action`s handle password hashing,
  session minting, `AuditLog` writes, and multi-table bootstrapping
  (`CreateScreenplay` + `Owner` `Membership`).
- **Observable and repeatable.** Both `noon run` and `noon drive` run the exact
  same compiled `server.mjs`, `Password` PHC format, `timingSafeEqual`,
  `noon_sessions` lifecycle, and `Set-Cookie` cookie jar behind `Host.crypto`
  and `Host.clock`. In `noon drive`, `Host.crypto` draws deterministic salts
  and session tokens from `host.rng` and executes real `scrypt` at a fast
  simulation cost (`N=1024`), so signup, login, session expiry via `advance`,
  revocation, and redirects are 100% deterministic.
- **Errors teach.** Confusing `call` and `run`, omitting a `server action`
  policy, discarding a `Result<T, E>` from `call`, calling `Password.*` after a
  DB write, exposing a `server` type in an action signature, or creating a
  route redirect cycle each produce a targeted one-line diagnostic with a
  single-step fix hint.
- **Grown by building things in it.** Every capability added here—including
  `InputKind`, `Ok(Unit)`, `String.trim`/`.to_lower`, `CreateScreenplay`, and
  focus-preserving input updates—is exercised directly in
  `examples/screenplay.12pm`.

One principle is worked against, and the design answers it: executing a
`server action` body with server authority bypasses per-row synced mutation
policies inside that body. This is required because operations like `SignUp`
(inserting a `User` as `Public`), `Login` (reading `User` by email and writing
`AuditLog`), and `CreateScreenplay` (inserting a `Screenplay` and its initial
`Owner` `Membership` together) cannot be expressed under client-facing row
policies. The boundary stays auditable because every `server action` requires
an explicit `policy Name` (`Action::Call`), every synced entity/scope parameter
is still gated by `Action::Read`, `server` columns are stripped on return, and
`noon plan` lists every `server action` and its policy prominently.

## Foundational choices vs. deferrable features

### Foundational (locked in by this spec)

- `server action Name[(params...)] [-> RetType] ... end` declaration form and
  mandatory top-level `policy Name` using `Action::Call`.
- Client-side `call ActionName` / `call ActionName(...)` expression syntax
  distinct from `run MutationName(...)`, must-use `Result<T, E>` rule, and
  built-in `ActionName.pending? -> Bool`.
- `Viewer.current -> Option<User>` as the sole spelling for reading the active
  viewer outside `policy`/`predicate`, excluded from synced `mutation`s and
  pure `def`s.
- `Password.hash(String) -> String` and `Password.verify(String, Option<String>) -> Bool`
  using self-describing PHC format behind `Host.crypto`.
- `Session.create(User)`, `Session.revoke`, and `Session.revoke_all(User)`
  backed by `noon_sessions` (`token_hash`, `user_id`, `created_at`,
  `expires_at`), `HttpOnly; SameSite=Lax; Path=/` cookies, and
  `ClientStore.resetAll()` on `session_changed`.
- Declarative `unauthenticated: Routes.<View>` and `authenticated: Routes.<View>`
  clauses on `route`, evaluated before DB reads.
- `InputKind::{Text, Email, Password}`, `Unit` value expression, and
  `String.trim` / `String.to_lower`.
- Unified 4-layer CSRF protection (`Content-Type`, `X-Noon-Request: 1`,
  `Sec-Fetch-Site: same-origin`, `Origin`/`Host`) and `Cache-Control: private,
  no-store` + `Vary: Cookie` on dynamic responses.

### Deferrable (explicitly out of scope for Spec 0004)

- External `port` declarations, outbound HTTP/email/storage, transactional
  outbox `enqueue`, and inbound `webhook` handlers.
- Configurable session TTL durations on `auth User` (awaits duration literals
  shared with future `interval:` syntax); Spec `0004` uses fixed 30d idle /
  90d absolute runtime defaults.
- Return-to query parameters (`?next=...`) on auth redirects.
- Built-in rate limiting, account lockout counters, email verification,
  password-reset tokens, MFA/TOTP, OAuth2/OIDC, and Passkeys/WebAuthn.
- Automatic background pruning of expired `noon_sessions` rows (future
  `server system prune_sessions`).
- Client-side `ActionName.failed?` or structured transport-error recovery hooks.
- Native HTML `<form method="post">` progressive enhancement without JS.

## What this must not preclude

- **Alternative authentication factors (OAuth2/OIDC, Passkeys/WebAuthn, Magic
  Links, MFA/TOTP):** `Session.create(user)` takes any `User` handle without
  coupling session creation to `Password`. `noon_sessions` stores opaque
  session rows independent of how the user authenticated, and `User` schemas
  may make `password_hash` optional (`Option<String>`) or omit it entirely.
- **KDF upgrades (`argon2id`) and rehashing:** Storing password digests in
  self-describing PHC strings (`$scrypt$n=...,r=...,p=...$...$...`) allows
  raising `scrypt` costs or adding `$argon2id$` when Node 24.7+ or a native
  server backend is adopted, without breaking existing hashes or changing
  `.12pm` source code.
- **External `port`s and transactional outbox (`enqueue`):** Separating async
  work (`Password.*`) from synchronous SQLite `BEGIN IMMEDIATE` write segments
  preserves clean non-blocking concurrency when outbound `port` calls are added
  to `server action`s later.
- **Stage 2 live sync and WebSocket revocation:** `noon_sessions` keys rows by
  `token_hash` and indexes `user_id`, so a future live-sync server can index
  active push connections by `token_hash` / `user_id` and forcibly disconnect
  them on `Session.revoke` / `Session.revoke_all`.
- **Stage 3 offline IndexedDB isolation:** The `session_changed: true` wire
  flag and `ClientStore.resetAll()` hook provide the exact lifecycle boundary
  where Stage 3 will abort pending offline mutations and delete per-user
  IndexedDB databases.
- **Scheduled maintenance (`server system`) and PostgreSQL backend:** The
  `noon_sessions` table uses strict SQLite∩Postgres types (`TEXT`, `INTEGER`)
  and includes `idx_noon_sessions_expires_at` so a future `server system` can
  prune expired rows in `O(expired)` time.
- **Rate limiting and audit/lockout tables:** Because normal `Err(...)` returns
  from a `server action` commit DB writes, apps can already record failed login
  attempts in `server entity` tables (e.g., `AuditLog` or `LoginAttempt`) and
  enforce per-account throttling without special runtime hooks.
- **Native Rust/Go server backend behind `Host`:** All cryptography (`scrypt`,
  `sha256Hex`, `randomBytes`, `timingSafeEqual`) lives behind `Host.crypto`
  with identical PHC string and cookie contracts across targets.

---

## Detailed Design

### 1. Lexical rules, contextual words & reserved names

- **Zero new hard keywords.** The 29 hard keywords from `0.3` are unchanged.
- **New contextual words:**
  - `action`: recognized only immediately after `server` at top-level
    declaration start (`server action Name ... end`). Lowercase `action`
    remains a valid local, parameter, and column name; `BlockKind::Action` is
    unaffected.
  - `call`: recognized in expression/statement position only when the next
    token on the same line is a `PascalCase` identifier (`call Login(...)`,
    `call Logout`). Lowercase locals or functions named `call` (`call = 1`,
    `call(x)`) remain valid.
  - `unauthenticated` and `authenticated`: recognized only at clause start
    inside `route ... end` when followed by `:`.
- **Reserved `PascalCase` built-in names:**
  - Add `InputKind` to the compile-time-only built-in set (17 total: `Color`,
    `Action`, `State`, `Media`, `Nulls`, `Layout`, `Align`, `Justify`,
    `TextAlign`, `Weight`, `Size`, `FontSize`, `Line`, `Paper`, `Font`,
    `Public`, `InputKind`). Using `InputKind` as a runtime type or redeclaring
    it is a compile error.
  - Reserve `Password` and `Session` as built-in runtime namespace names
    (alongside `Id`, `Instant`, `OrderKey`, `Viewer`, `Routes`, `Stamped`,
    `Option`, `Result`, `Unit`). Declaring a user type, scope, entity,
    component, tag, resource, enum, struct, derive, query, mutation, server
    action, style, theme, page, or view with these names is a compile error.
- **Zero-argument bare spelling (`Spec 0003` invariant):**
  - `server action Logout`, `call Logout`, `Session.revoke`, `Viewer.current`,
    `Login.pending?`, `s.trim`, and `s.to_lower` take no parentheses. Passing
    empty `()` on any of them emits the standard Spec `0003` empty-paren
    diagnostic with a pinpoint hint.

---

### 2. `server action` declarations, policies & checking

#### 2.1 Grammar

```text
server_action_decl := "server" "action" PASCAL_IDENT [ "(" param_list ")" ] [ "->" type_expr ] NEWLINE
                      block_stmts
                      "end"
```

- When zero parameters are declared, `()` MUST be omitted (`server action
  Logout`). Empty `()` emits the empty-paren diagnostic.
- When `-> type_expr` is omitted, the return type defaults to `Unit`.
- Parameters are read-only inside the body (matching `def` and `mutation`).
- Bare top-level `action`, `synced action`, and `client action` are rejected
  with a diagnostic: `` `action` must be declared with `server action` ``.

#### 2.2 Type boundary (no server leaks)

Extend `is_server_only_type` to check **recursively** through `Ty::Struct`
fields, `Ty::Enum` variant payloads, `Ty::Option`, `Ty::Result`, `Ty::List`,
and `Ty::Tuple` (guarding against any cycle via a visited set).

In a `server action`'s parameter types and return type, the following are
compile errors:
- Any `server entity` or `server component` (directly or nested).
- `Ty::Viewer` (directly or nested; read `Viewer.current` inside the body
  instead). Also forbid `Ty::Viewer` as a parameter or return type on `view`,
  `route`, `derive`, `query`, `mutation`, `def`, and `client def` (valid only
  in `predicate` parameters and `policy` `for: Viewer` bindings).
- `Ty::ClientResource`, `Ty::RouteTarget`, or `Ty::Stamped` (directly or
  nested).

Synced entity and scope values ARE allowed in both parameters and return types:
- **Parameters:** On the wire, the client sends the entity/scope's `Id<T>`
  string (identical to `mutation`). Before evaluating `policy Name` and running
  the action body, the server loads each synced entity/scope parameter and
  evaluates its `Action::Read` policy (including inherited `Scope.read` for
  scoped entities). Missing or unauthorized entity/scope parameters abort with
  HTTP `404` `{ status: "not_found" }`.
- **Return values:** Any synced entity or scope returned from a `server action`
  (directly or nested inside `Result`, `Option`, `Struct`, `Enum`, `List`, or
  `NamedTuple`) is projected via a fail-closed per-table allowlist (`id`,
  `_scope` if scoped, and non-`server` columns only, with `Bool` columns
  normalized and `stamped` columns serialized as raw confirmed scalar values
  matching route `slices`). `server` columns never cross the wire.

#### 2.3 Mandatory `policy ActionName` and `Action::Call`

- Every `server action Name` requires a top-level `policy Name ... end`
  (default-deny; missing policy is a compile error).
- `Action::Call` is added to the `Action` built-in enum. Using
  `Action::Execute` emits a targeted hint:
  `` `Action::Execute` is not supported `` (label:
  `` use `Action::Call` on a `server action` policy instead ``).
- `policy Name` targeting a `server action`:
  - Supports **only** `Action::Call`. Using `Action::Read`, `Action::Insert`,
    `Action::Update`, or `Action::Delete` emits:
    `` `server action` policies support only `Action::Call` ``.
  - Conversely, using `Action::Call` on a `scope`, `entity`, `component`,
    `tag`, or `query` policy emits:
    `` `Action::Call` is only valid in `server action` policies ``.
  - Rule forms match `policy QueryName`:
    - `allow Action::Call, for: Public [do <Bool> end]` (0 block params)
    - `allow Action::Call, for: Viewer [do |user| <Bool> end]` (1 block param
      `user: Viewer`)
    - `forbid Action::Call do <Bool> end` (0 block params)
    - `forbid Action::Call, for: Viewer do |user| <Bool> end` (1 block param
      `user: Viewer`)
  - Inside a `do ... end` condition, action parameters are in scope as read-only
    bindings (unused action parameters do not trigger unused-variable errors,
    matching `policy QueryName`), while `|user|` is checked for unused-variable
    hygiene and cannot shadow an action parameter.
  - Policy evaluation order on `POST /_noon/action`:
    1. Validate CSRF (`403`), parse JSON (`400`), check `schema_version`
       (`409`), look up the action (`400`), and validate wire argument types
       (`400`).
    2. Resolve `viewer` from the `noon_session` cookie (including half-life
       sliding check, see §5.3).
    3. Resolve any synced entity/scope parameters via `Action::Read` (if any
       fails, return HTTP `404` `{ status: "not_found" }` before evaluating the
       action policy so unauthorized callers cannot probe row existence through
       policy conditions).
    4. Evaluate `policy Name` (`forbid` dominates `allow`, default-deny). If
       denied, return HTTP `403` `{ status: "denied" }`.
    5. Execute the `server action` body.

#### 2.4 Body rules (server authority & crypto-before-write)

Inside a `server action` body (`ContextKind::ServerAction`):

| Capability | Allowed? | Notes |
|---|---|---|
| Read/write `server` columns on synced entities/scopes | Yes | `spawn` and `entity.add(Comp(...))` require all non-defaulted, non-`Option` `server` columns alongside regular columns; `.update` may update them; bypasses all `policy_*` checks and calls `ensureTx()` before writing |
| Read/write `server entity` & `server component` | Yes | Direct SQLite reads (`Table.get`/`get!`/`all`/`where`...) and writes (`spawn`/`.update`/`.add`/`.remove`/`.despawn`); `Table.get!` and missing targets on `.update`/`.despawn`/`.add`/`.remove` throw `__NoonNotFound` (`404`) |
| Read/write synced scopes, entities, components, tags | Yes | Server authority (bypasses per-row synced mutation policies); `stamped` columns auto-stamp with `host.clock.now()` and remain forbidden as explicit fields; `Table.get!` and missing write targets throw `__NoonNotFound` (`404`) |
| Relational queries (`Table.all`, `Table.in`, `Table.where`, `.order`, `.then_order`, `.limit`, `.select`, `.first`, `.any?`, `query` calls, pure-synced relational `derive` calls) | Yes | Executed directly against SQLite (`__host`); `server` entities/tables allowed. `server.mjs` emits server-side SQLite evaluators for `query` and pure-synced relational `derive` declarations; calling a relational `derive` that references a `client tag` or `client resource` inside a `server action` is a compile error |
| `Id.new`, `Instant.now`, `while`, `def` helpers | Yes | Deterministic behind `Host.rng` and `Host.clock` (emitted with `__host`, not `__ctx.host`) |
| `Viewer.current` | Yes | Returns `Option<User>` with full row (including `server` columns); requires `auth <UserEntity>` |
| `Password.hash`, `Password.verify` | Yes | Async on libuv threadpool in production, deterministic fast `scrypt` in `noon drive` |
| `Session.create`, `Session.revoke`, `Session.revoke_all` | Yes | Require `auth <UserEntity>` |
| `client tag`, `client resource`, `client def`, `run`, `call`, `navigate`, `ActionName.pending?` | **No** | Compile error naming the client-only construct |

- **Tail `return` & `async` control-flow lowering:**
  - In `src/check/expr.rs`, model unconditional `return` (and exhaustive
    `if`/`case` where every branch diverges) as a bottom/diverging type
    (`Ty::Never`) that unifies with any expected type or sibling branch type,
    so tail `return` and mixed `return`/value branches type-check cleanly
    across `def`, `client def`, `mutation`, and `server action`.
  - In `src/emit/js.rs`, lower tail `if`/`case` statements in
    `emit_block_returning` directly as JS `if`/`else` statements (recursively
    returning in each branch) rather than wrapping them in a synchronous IIFE,
    and emit `(await (async () => { ... })())` for non-tail value-producing
    `if`/`case` expressions that contain `await` (`Password.*`, `call`, or
    `client def`).
- **Crypto-before-write static rule:** Track `(wrote: bool, diverges: bool)`
  across statements and expressions inside each `server action` body:
  - Calling `Password.hash` or `Password.verify` when `wrote` is `true` is a
    compile error.
  - After `if`/`case`, `wrote` becomes `true` only if at least one
    **non-diverging** branch wrote (so `if !Password.verify(...)` followed by
    `spawn AuditLog(...)` and `return Err(...)`, and then
    `Password.hash(new_password)`, is valid).
  - Inside any `while` or `.each` loop, if a non-diverging loop iteration can
    perform a DB/session write (including before `next`) and the loop body also
    reaches a `Password.*` call, emit the compile error:
    `` `Password` calls cannot appear after database or session writes in a `server action` ``
    (label: `` compute `Password.hash` or `Password.verify` before writing to the database or session ``).
- **Pure language primitives (`String.trim`, `String.to_lower`, `Unit` value):**
  Valid in **all** expression contexts (not only `server action`s):
  - `s.trim -> String` (strips leading/trailing Unicode whitespace; bare, no `()`).
  - `s.to_lower -> String` (Unicode lowercase via `.toLowerCase()`; bare, no `()`).
  - `infer_expr_ty` in `src/emit/js.rs` maps `.trim` and `.to_lower` to
    `Ty::String` so chained `s.trim.length` emits `strLen(...)`.
  - `Unit` in expression position produces the single value of type `Ty::Unit`
    (emitted as `null` in JS, matching existing `Ty::Unit` returns), enabling
    `Ok(Unit)` for `Result<Unit, E>` actions like `ChangePassword` and
    `DeleteAccount`. `Unit()` emits the empty-paren diagnostic. `Unit` is a
    value expression only, not a pattern (match `Result<Unit, E>` with
    `when Ok(_)`).

---

### 3. Client invocation (`call`), pending state & form ergonomics

#### 3.1 `call` expression

```text
call_expr := "call" PASCAL_IDENT [ "(" arg_list ")" ]
```

- `call_expr` parses at primary-expression precedence (inside `parse_primary`
  when `call` is followed on the same line by a `PascalCase` identifier),
  binding tighter than postfix `.`/`[]` and unary `!`/`-`. Consequently,
  `!call Check`, `call FetchUser(id: u).email`, `case call Login(...)`,
  `call Logout if ok`, and single-statement `on_click: call Logout` all parse
  unambiguously without extra parentheses. A bare `call ActionName` stops
  before a newline (never consuming a `(...)` on the following line).
- Valid only in event handlers (`on_click`, `on_submit`, `on_input`,
  `on_focus`) and `client def` bodies. Using `call` in `view` render bodies,
  `derive`, `query`, `def`, `mutation`, `server action`, `policy`, or
  `predicate` is a compile error.
- Evaluates to the `server action`'s declared return type (awaited inside the
  already-`async` handler / `client def` JS function).
- **Cross-verb diagnostics:**
  - `call MutationName(...)` → `` `MutationName` is a `mutation`, not a `server action` ``
    (label: `` use `run MutationName(...)` instead ``).
  - `run ActionName(...)` → `` `ActionName` is a `server action`, not a `mutation` ``
    (label: `` use `call ActionName(...)` instead ``).
- **Must-use `Result<T, E>` check:** If `call ActionName(...)` has type
  `Result<T, E>` and is used as an expression statement whose value is
  discarded, `noon check` emits:
  `` result of `server action ActionName` must be handled ``
  (label: `` bind the `Result` or match it with `case` ``).
  Actions returning `Unit` (such as `call Logout`) are valid as statements.
- **No recursive `server action` calls:** `call` is forbidden inside `server
  action` bodies; share pure logic via `def`.

#### 3.2 Built-in `ActionName.pending?`

- For any declared `server action ActionName`, `ActionName.pending?` has type
  `Bool` (bare, no `()`).
- Readable in `view`s, compute `derive`s, `client def`s, and event handlers.
  Forbidden in `def`, relational `derive`, `query`, `mutation`, `server
  action`, `policy`, `predicate`, and static `route` `loading`/`not_found`
  blocks.
- **Runtime behavior:**
  - Always evaluates to `false` during SSR.
  - On the client (`ClientStore`), `pendingActions` tracks an integer reference
    count per action name (clamped at `0` on decrement). `dispatchAction(name,
    args)` increments the counter and calls `store.notifyLocalChange()` before
    sending the request, and decrements it in a `finally` block (calling
    `store.notifyLocalChange()` unless a `session_changed` reset is pending
    navigation/refresh), so compute derives reading `ActionName.pending?`
    always recompute and `.pending?` never sticks `true`.
  - Compute derives that read `ActionName.pending?` set `usesLocal: true` so
    they recompute reactively when pending state transitions.

#### 3.3 In-flight races, transport failures & post-action refresh

- **Per-handler invocation tracker & route-generation cancellation:**
  Wrap every generated event listener in a shared
  `runHandler(__ctx, async (__ctx) => { ... })` helper that creates a fresh
  per-invocation object
  `inv = { calledAction: false, sessionChanged: false, navigated: false, routeGen: __ctx.host.routeGeneration }`
  attached to a shallow copy of `__ctx` (automatically threaded into any nested
  `client def`). `host.navigate(...)` increments `host.routeGeneration` (for
  both `navigate(...)` statements and `<Link>` clicks) and sets
  `inv.navigated = true`. When `dispatchAction` resolves:
  1. Always decrement `pendingActions` in `finally` (suppressing re-render if
     `store.awaitingSessionSync` is `true`).
  2. Mark `inv.calledAction = true`. If the response carries
     `session_changed: true`, mark `inv.sessionChanged = true` and immediately
     execute `ClientStore.resetAll()` (§6.3), even if the route changed while
     in flight; if `inv.routeGen !== __ctx.host.routeGeneration`, refresh the
     current route and abort the stale handler continuation via `__NOON_CANCEL`.
  3. If `session_changed` is `false` and
     `inv.routeGen !== __ctx.host.routeGeneration`, abort the stale handler
     continuation via `__NOON_CANCEL` (caught silently by `runHandler`) so
     stale handlers never overwrite the new route's state or call `navigate`.
- **Protocol / transport errors:**
  - `HTTP 200` `{ status: "ok", value, session_changed }` → resolves to `value`
    (including `Ok(...)` and `Err(...)` domain results).
  - `HTTP 409` `{ status: "schema_mismatch" }` → triggers page reload (matching
    `/_noon/mutate`).
  - `HTTP 403` (`denied`), `HTTP 404` (`not_found`), `HTTP 409` (`conflict`),
    `HTTP 500` (`error`), or network/fetch exception → decrements `.pending?`
    in `finally` and aborts the handler cleanly via `__NOON_CANCEL` without
    corrupting typed `Result<T, E>` state.
- **Post-action route refresh:** In `runHandler`'s `finally` block, if
  `(inv.calledAction || inv.sessionChanged) && !inv.navigated && inv.routeGen === __ctx.host.routeGeneration`,
  refresh the active route snapshot (`Accept: application/vnd.noon+json`) once
  (which clears `store.awaitingSessionSync` and applies the fresh snapshot or
  follows `{ status: "redirect", location }`). This guarantees zero wasted
  refetches before `navigate(Routes.WorkspaceHome)` after login/logout, while
  immediately reflecting DB changes for in-place actions (e.g.,
  `CreateScreenplay` on `/` or `Logout` on a hybrid route).

#### 3.4 `InputKind` and input focus preservation

- Add built-in compile-time enum **`InputKind`** with three variants:
  - `InputKind::Text` (default when `kind:` is omitted; always emits
    `type="text"` in both SSR and client DOM)
  - `InputKind::Email` (emits `type="email"`)
  - `InputKind::Password` (emits `type="password"`)
- `kind:` is valid only on `Input` (not `TextArea` or other elements) and must
  be a static `InputKind::*` literal.
- **SSR & `SimDOM` security rule for `InputKind::Password`:** `ssr_view` emits
  `type="password"` and **never** serializes a `value="..."` attribute into SSR
  HTML. Matching real browser DOM semantics (where `.value` is a live DOM
  property rather than an HTML content attribute), `SimElement.set value`
  (`runtime/sim_dom.mjs`) updates `this._value` without mirroring onto
  `this.attributes` when
  `this.tagName === "input" && this.attributes.get("type") === "password"`,
  preserving both secret non-leakage and exact `assert ssr_parity` on password
  forms.
- **Browser focus preservation:** When `mountRoute`'s `__render()` replaces
  children in a real browser (`__ctx.doc.activeElement` is defined and is an
  `INPUT` or `TEXTAREA` inside `__root`), capture its stable locator
  (`tagName`, `aria-label`, and index among matching elements) plus—wrapped in
  `try/catch` because browsers throw `InvalidStateError` for selection APIs on
  `type="email"`—its `selectionStart`, `selectionEnd`, and
  `selectionDirection`. After mounting `__frag`, restore
  `.focus({ preventScroll: true })` and (inside `try/catch`)
  `setSelectionRange(...)` on the matching element. Under `SimDOM` (where
  `activeElement` is absent), this block is a complete no-op and never affects
  `assert ssr_parity`.

---

### 4. `Viewer.current`, `Viewer` columns & route auth gating

#### 4.1 `Viewer.current`

- `Viewer.current` has type `Option<User>` where `User` is the entity declared
  by `auth <UserEntity>`.
- Using `Viewer.current` without an `auth <UserEntity>` declaration is a
  compile error:
  `` `Viewer.current` requires an `auth <UserEntity>` declaration ``.
- Allowed contexts:
  - **`view`**, **compute `derive`**, **relational `derive`**, **`query`**,
    **`client def`**, **event handlers**: Read-only access to the authenticated
    user's non-`server` columns. Existing column checks already reject reading
    `server` columns on `Ty::Entity(...)`.
    - **Policy enforcement:** When loading `Viewer.current` for a route
      snapshot, the server loads the `User` row for the active session's
      `user_id` and evaluates `policy User` (`Action::Read`). If denied (e.g.,
      by a `forbid Action::Read` rule), `Viewer.current` resolves to `None`.
    - **Compile-time guardrail:** If a program uses `Viewer.current` in a
      `view`, `derive`, `query`, `client def`, or event handler and `policy
      User` contains no `allow Action::Read` rule, `noon check` emits a compile
      error:
      `` `Viewer.current` requires an `allow Action::Read` rule on `policy User` ``
      (label: `` add `allow Action::Read, for: Viewer do |user, u| u.id == user.id end` to `policy User` ``).
    - **Wire, store & reactivity representation:** Reading `Viewer.current`
      does **not** add the `auth` `User` table to a route's `read_tables`
      (avoiding a full-table `User` slice; the active viewer travels
      exclusively in `snap.viewer`). `loadRouteSnapshot` evaluates `policy
      <User>` (`Action::Read`) inside the route's `BEGIN DEFERRED` read
      transaction. When `hasAuth` is true, every `ok` route snapshot and
      `__noon_init` payload includes `"viewer": <projected User row | null>`
      projected through the same fail-closed non-`server` column allowlist
      (with `Bool` columns normalized and `stamped` columns as raw scalar
      values matching route `slices`). `renderRouteSSR`, browser hydration,
      and `driver.mjs` (`connectPath` / `refreshClient`) all pass `viewer`
      into `store.applySnapshot(slices, viewer)`. `ClientStore.applySnapshot`
      diffs `this.viewer` against `viewer` using `structuralEq` and passes
      `viewerChanged` to `propagateDeltas`; relational and compute derives
      that reference `Viewer.current` emit `usesViewer: true` and recompute
      whenever `viewerChanged` is true. `client def` functions bind
      `const __store = __ctx.store;` at entry so `Viewer.current`,
      `ActionName.pending?`, and `client resource` reads resolve uniformly.
  - **`server action`**: Server-authority load of the full `User` row for the
    active session's `user_id` (including `server` columns such as
    `password_hash`), returning `None` if unauthenticated or if the user row no
    longer exists.
- Forbidden contexts:
  - `mutation` → `` `Viewer.current` is not allowed in `mutation` `` (label:
    `` synced mutations must be pure functions of their arguments; pass the user explicitly or use a `server action` ``).
  - `def` → `` `Viewer.current` is not allowed in `def` `` (label:
    `` pass `user: User` or `viewer: Option<User>` as a parameter instead ``).
  - `policy` / `predicate` → `` `Viewer.current` is not allowed in `policy` or `predicate` ``
    (label: `` use the `for: Viewer` binding parameter instead ``).
  - `route` `loading` / `not_found` → `` `Viewer.current` is not allowed in static route views ``
    (label: `` read `Viewer.current` inside the route's `view` instead ``).

#### 4.2 `Viewer` column access in `policy` and `predicate`

Once `resolveSessionViewer` loads the `User` row via `server.mjs`'s exported
`app.loadAuthUser(host, userId)` helper (which queries the `auth` entity's SQL
table with `__srvGetRow` so SQLite `0`/`1` `Bool` columns are normalized to JS
booleans), `user: Viewer` in `policy` and `predicate` may read any non-`server`
column declared on the `auth` entity (in addition to `user.id`). In
`src/emit/js.rs`, `infer_expr_ty` resolves `Ty::Viewer` column reads against
the `auth` entity's columns, and `emit_expr` lowers non-`id` fields on
`Ty::Viewer` to `({t_js}).user.<col>` (preventing any collision with
`tokenHash` or `user` metadata on `__viewer`). Reading a `server` column on
`user: Viewer` in `policy` or `predicate` is rejected by the existing
`server`-column check.

#### 4.3 Route authentication gating (`unauthenticated:` / `authenticated:`)

```text
route_decl := "route" STRING "->" PASCAL_IDENT [ "(" param_list ")" ] NEWLINE
              route_clauses   # required `loading`, required `not_found`, optional `unauthenticated:` or `authenticated:`
              "end"
auth_gate  := ("unauthenticated" | "authenticated") ":" "Routes" "." PASCAL_IDENT NEWLINE
```

- **Static checks (`src/check/`):**
  - The auth-gate clause may appear before or alongside `loading` and
    `not_found` inside `route ... end` (parsed in the route-clause loop;
    duplicate clauses are rejected).
  - Requires `auth <UserEntity>`; otherwise emits:
    `` route auth redirect requires an `auth <UserEntity>` declaration ``.
  - At most one of `unauthenticated:` or `authenticated:` may appear on a
    `route`. Declaring both emits:
    `` route cannot declare both `unauthenticated:` and `authenticated:` ``.
  - The target must be a static zero-parameter `Routes.<View>` expression (no
    arguments and no dynamic expressions, since route-level redirects run
    before parameter resolution); parameterized `Routes.<View>(...)` or any
    other expression emits:
    `` route auth redirect target must be a zero-parameter `Routes.<View>` ``.
  - **Static redirect-cycle detection:** Build the directed graph of
    `unauthenticated:` targets (and separately `authenticated:` targets) across
    all routes. Any cycle (including self-redirect `route "/login" -> Login`
    with `unauthenticated: Routes.Login`) is a compile error:
    `` redirect cycle detected on route `/login` ``.
- **Runtime evaluation order (zero row-existence leak):**
  1. Match route path.
  2. Resolve `viewer` from cookie (`resolveSessionViewer`).
  3. **Check route auth gate BEFORE any DB read or hoisted guard:**
     - `unauthenticated: target` and `viewer === null` → redirect to `target`.
     - `authenticated: target` and `viewer !== null` → redirect to `target`.
  4. Only if the auth gate passes, run hoisted guards and shredded SQL slices.
     An authenticated non-member of `/scripts/:script` still receives `404`
     (`not_found`), identical to a missing ID.
- **Wire responses:**
  - HTML `GET <route>`: HTTP `302 Found` with `Location: <path>`,
    `Cache-Control: private, no-store`, `Vary: Cookie`, empty body.
  - JSON `GET <route>` (`Accept: application/vnd.noon+json`): HTTP `200 OK`
    with `Content-Type: application/vnd.noon+json; charset=utf-8`,
    `Cache-Control: private, no-store`, `Vary: Cookie`, body
    `{"status":"redirect","location":"<path>"}`.
  - When the client runtime receives `status === "redirect"`, it immediately
    calls `host.navigate(data.location)`.
- **Cache-isolation headers on all dynamic responses:**
  - Every `GET <route>` (HTML or JSON; `200`, `302`, or `404`),
    `POST /_noon/mutate`, and `POST /_noon/action` response MUST include
    `Cache-Control: private, no-store` and `Vary: Cookie`.

---

### 5. `Password`, `Session`, `noon_sessions` & CSRF

#### 5.1 `Password` built-in (valid only in `server action`)

| Call | Signature | Behavior |
|---|---|---|
| `Password.hash(plaintext)` | `(String) -> String` | NFKC-normalizes `plaintext`, checks `1 <= utf8_bytes <= 256` (traps `InvalidPassword` if empty or `> 256` UTF-8 bytes), generates 16-byte salt via `Host.crypto.randomBytes(16)`, derives 32-byte key via `scrypt`, returns PHC string `$scrypt$n=<N>,r=<r>,p=<p>$<salt_b64>$<hash_b64>` |
| `Password.verify(plaintext, hash)` | `(String, Option<String>) -> Bool` | NFKC-normalizes `plaintext`. If `utf8_bytes == 0` or `utf8_bytes > 256`, returns `false`. If `hash` is `None` or fails strict PHC validation, runs a real `scrypt` derivation against a precomputed constant dummy PHC hash with the host's current default `(N, r, p)` and returns `false`. Otherwise derives `dkLen = expected.length` using parsed `(n, r, p, salt)` and compares with `crypto.timingSafeEqual` (checking equal buffer lengths first). |

- **Exact Node 22+ `scrypt` parameters & `maxmem` formula:**
  - The precomputed dummy PHC hash uses a fixed constant 16-byte salt (never
    drawing from `Host.crypto.randomBytes` or `host.rng`), ensuring
    `Password.verify(pw, None)` never perturbs deterministic simulation RNG
    state.
  - The `1 <= utf8_bytes <= 256` check on NFKC-normalized UTF-8 bytes is a
    runtime DoS safety bound (trapping `InvalidPassword` in `Password.hash` and
    returning `false` in `Password.verify`); applications still validate
    human-facing character bounds (e.g., `password.length < 12` / `> 128`)
    before calling `Password.hash` to return typed `AuthError` values.
  - Production default (`noon run`): `N = 65536 (2^16)`, `r = 8`, `p = 2`,
    `saltLen = 16`, `dkLen = 32` (OWASP-compliant 64 MiB tier).
  - Exact OpenSSL memory requirement: `required = 128 * r * (N + p + 2)`.
    Always pass `maxmem: required` explicitly (Node 22's 32 MiB default throws
    `ERR_CRYPTO_INVALID_SCRYPT_PARAMS` even at `N = 32768`).
  - Strict PHC parser limits on `verify`: `N` must be a power of 2 with
    `1024 <= N <= 1048576` (`2^20`), `1 <= r <= 32`, `1 <= p <= 16`,
    `salt` 8–64 bytes, `hash` 16–64 bytes, and
    `128 * r * (N + p + 2) <= 268435456` (256 MiB hard verification ceiling).
    Base64 uses standard RFC 4648 unpadded PHC `B64` (`[A-Za-z0-9+/]+`).
  - Production execution uses async `node:crypto.scrypt` behind a concurrency
    semaphore (max `4` concurrent derivations) so logins never block the Node
    event loop or OOM small containers.
- **Deterministic simulation (`noon drive`):**
  - Simulation `Host.crypto` draws salt bytes deterministically from `host.rng`
    and runs the **exact same** OpenSSL `scrypt` + PHC encode/parse + NFKC +
    `timingSafeEqual` + dummy-hash code path with `N = 1024, r = 8, p = 1`
    (~0.5 ms, 128 KiB).
  - The simulation fast-path exists **only** inside the `noon drive` host
    constructor (`opts.deterministicCrypto === true`) and cannot be triggered
    by any production environment variable or runtime flag.
- **Production CSPRNG fix:**
  - Fix `createSqliteHost` (`runtime/server_host.mjs:23`) so production mode
    (`opts.seed === undefined`) NEVER falls back to `createSeededRng(1n)`: both
    `Host.crypto.randomBytes(n)` and `host.rng.nextU32()` draw from
    `node:crypto.randomBytes` (`randomBytes(4).readUInt32BE(0)` for
    `nextU32()`) in production, and use `createSeededRng(opts.seed)` only when
    `opts.seed !== undefined` (deterministic simulation).
  - In `src/emit/js.rs`, emit `Id.new` and `Instant.now` as `newUuidV7(__host)`
    and `__host.clock.now()` inside `server action` bodies (retaining
    `__ctx.host` in client event handlers).

#### 5.2 `Session` built-in & `noon_sessions` schema

`Session.*` calls are valid only inside `server action` bodies and require
`auth <UserEntity>`.

| Call | Signature | Behavior |
|---|---|---|
| `Session.create(user)` | `(User) -> Unit` | Revokes any existing session cookie attached to the incoming request (preventing session fixation), generates a 32-byte (256-bit) token via `Host.crypto.randomBytes(32).toString("base64url")`, inserts `(sha256Hex(token), user.id, now, now + IDLE_TTL_MS)` into `noon_sessions`, stages `Set-Cookie: noon_session=<token>; ...`, sets `session_changed = true`. |
| `Session.revoke` | `Unit` (bare, no `()`) | Deletes the caller's current `token_hash` row (if any) from `noon_sessions`, stages cookie clear (`Max-Age=0`) + HTTPS `Clear-Site-Data`, sets `session_changed = true`. |
| `Session.revoke_all(user)` | `(User) -> Unit` | Deletes all rows in `noon_sessions` where `user_id = user.id`. If the incoming request's authenticated viewer has `id == user.id`, also stages cookie clear (`Max-Age=0`) + HTTPS `Clear-Site-Data` and sets `session_changed = true`. |

- **Consolidated `Set-Cookie` per action:** An action may call
  `Session.revoke_all(me)` followed by `Session.create(me)` (e.g., on
  `ChangePassword`). Session cookie effects are staged on an action-local
  `sessionEffect` object and emitted **only after** the SQLite transaction
  commits, emitting only the final cookie directive (in that example, the new
  session cookie with no `Clear-Site-Data`). If the action traps and rolls
  back, zero `Set-Cookie` or `Clear-Site-Data` headers are emitted.
- **Updated `noon_sessions` DDL (`src/rir.rs`):**
  ```sql
  CREATE TABLE IF NOT EXISTS noon_sessions (
    token_hash TEXT PRIMARY KEY,
    user_id TEXT NOT NULL REFERENCES <user_table>(id) ON DELETE CASCADE,
    created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),
    expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)
  ) STRICT;
  CREATE INDEX IF NOT EXISTS idx_noon_sessions_user_id ON noon_sessions (user_id);
  CREATE INDEX IF NOT EXISTS idx_noon_sessions_expires_at ON noon_sessions (expires_at);
  ```

#### 5.3 Session expiration & cookie attributes

- **Extend-at-half-life sliding window + absolute cap:**
  - `SESSION_IDLE_TTL_MS = 30 * 86_400_000` (`2_592_000_000` ms = 30 days).
  - `SESSION_ABSOLUTE_TTL_MS = 90 * 86_400_000` (`7_776_000_000` ms = 90 days).
  - `SESSION_RENEW_THRESHOLD_MS = 15 * 86_400_000` (`1_296_000_000` ms = 15 days).
  - On `resolveSessionViewer(app, host, cookieHeader)`:
    1. Hash `noon_session` cookie with `sha256Hex`, query
       `SELECT token_hash, user_id, created_at, expires_at FROM noon_sessions WHERE token_hash = ?`.
    2. Compute `now = host.clock.now()`. If missing, `expires_at <= now`, or
       `created_at + SESSION_ABSOLUTE_TTL_MS <= now`, return `null` (expired).
    3. Load the `User` row via `app.loadAuthUser(host, row.user_id)`; if
       missing, return `null`.
    4. If `expires_at - now < SESSION_RENEW_THRESHOLD_MS`:
       compute `nextExpires = Math.min(now + SESSION_IDLE_TTL_MS, created_at + SESSION_ABSOLUTE_TTL_MS)`.
       If `nextExpires > expires_at`, update `noon_sessions.expires_at = nextExpires`
       and return a `renewedCookie` string on the viewer record. Otherwise
       `renewedCookie` is `null` and zero writes occur on `GET`.
    5. Return `{ id: user.id, tokenHash: row.token_hash, user, renewedCookie }`.
       `handleRequest` attaches `renewedCookie` as `Set-Cookie` on `GET` (`200`,
       `302`, `404`), `POST /_noon/mutate`, and `POST /_noon/action` responses
       **unless** a `server action` commits a `sessionEffect` (`Session.create`,
       `Session.revoke`, or self-`Session.revoke_all`), in which case the
       action's consolidated `sessionEffect` supersedes `renewedCookie`
       completely.
- **Cookie formatting:**
  - Set: `noon_session=<token>; Path=/; HttpOnly; SameSite=Lax; Max-Age=<sec>[; Secure]`
    where `<sec> = Math.max(0, Math.floor((expiresAt - now) / 1000))`.
  - Clear: `noon_session=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0[; Secure]`.
  - `Secure` is appended when `opts.secureCookies === true` (exposed via
    `noon run FILE [--port N] [--db PATH] [--secure-cookies]`, omitted by
    default on local `http://127.0.0.1` development so Safari and Chrome
    localhost cookies work without TLS). Never infer `Secure` from untrusted
    `X-Forwarded-Proto` headers.
  - On session clear (`Max-Age=0`) when `opts.secureCookies === true`, also
    emit `Clear-Site-Data: "cache", "storage"`.

#### 5.4 Unified 4-layer CSRF protection

Extract a single `checkCsrf(headers)` helper used identically by both
`POST /_noon/mutate` and `POST /_noon/action`:

1. `Content-Type` starts with `application/json` (case-insensitive) AND
   `X-Noon-Request` equals `"1"`. Otherwise return HTTP `403`
   `{ status: "denied", reason: "csrf" }`.
2. If `Sec-Fetch-Site` is present, it MUST equal `"same-origin"` (strictly
   rejecting both `"cross-site"` and `"same-site"` to defend against
   compromised-subdomain CSRF). Otherwise return HTTP `403`
   `{ status: "denied", reason: "csrf_fetch_site" }`.
3. If `Origin` is present (including `"null"`), `Host` must be present and
   `Origin` must equal `http://${host}` or `https://${host}`. Otherwise return
   HTTP `403` `{ status: "denied", reason: "origin_mismatch" }`.
4. Cookies carry `SameSite=Lax`.

---

### 6. Wire protocol (`POST /_noon/action`), transactions & sync-cache reset

#### 6.1 `POST /_noon/action` envelope

- **Request:**
  - Headers: `Content-Type: application/json`, `X-Noon-Request: 1`, `Cookie`.
  - Body: `{ "schema_version": "<16-hex>", "action": "<ActionName>", "args": { ... } }`.
- **Responses** (all include `Content-Type: application/json; charset=utf-8`,
  `Cache-Control: private, no-store`, `Vary: Cookie`, plus any committed
  `Set-Cookie` / `Clear-Site-Data`):
  - `200 OK`: `{ "status": "ok", "value": <serialized>, "session_changed": <bool> }`
  - `400 Bad Request`: `{ "status": "error", "message": "invalid json" | "unknown action" | "invalid argument" }`
  - `403 Forbidden`: `{ "status": "denied", "reason": "policy" | "csrf" | "csrf_fetch_site" | "origin_mismatch" }`
  - `404 Not Found`: `{ "status": "not_found" }` (missing or `Action::Read`-denied entity/scope parameter, or `Table.get!` / missing write target inside the action body)
  - `409 Conflict`:
    - `{ "status": "schema_mismatch" }`
    - `{ "status": "conflict", "reason": "unique_violation" | "foreign_key_violation" }`
  - `500 Internal Server Error`: `{ "status": "error", "message": "<trap>" }` (runtime trap such as `InvalidPassword`, `DivByZero`, `IntOverflow`, `OutOfBounds`)

#### 6.2 Async `handleRequest` and SQLite transaction lifecycle

- `handleRequest` in `runtime/server_host.mjs` becomes `async` (returning a
  `Promise` awaited inside `try/catch` by `startHttpServer`—returning HTTP
  `500` `{ "status": "error", "message": "internal error" }` with
  `Cache-Control: private, no-store` and `Vary: Cookie` on unexpected
  rejections—and awaited directly by `driver.mjs`).
- Inside `executeServerAction(host, viewer, payload, reqMeta)`:
  1. `schema_version` (`409`), action lookup (`400`), and recursive wire
     argument validation against each parameter's declared type run first
     (53-bit safe integer for `Int`/`Instant`, finite `Float`, `Bool`,
     `String`, valid base-62 `OrderKey`, string ID for `Id<T>`/`Scope`/`Entity`,
     `null` for `Unit`, valid unit-enum discriminant range, valid payload-enum
     `__tag` + fields, and recursive validation of `Option`/`Result`/`List`/
     `Struct`/`NamedTuple`), returning `400 invalid argument` on any mismatch
     or missing required parameter.
  2. Entity/scope parameter resolution (`Action::Read` → `404`) and
     `policy ActionName` evaluation (`403`) run synchronously.
  3. The action body executes as an `async` JS function. Reads and
     `await host.crypto.hashPassword(...)` / `verifyPassword(...)` run outside
     any SQLite write lock (setting an action-local `didAwait = true` flag).
  4. A tiny action-local transaction helper `ensureTx()` executes
     `BEGIN IMMEDIATE` lazily on the **first** DB write (`spawn`, `.update`,
     `.add`, `.remove`, `.despawn`) or `Session.*` write. Because the compiler
     forbids `Password.*` after any DB/session write (§2.4), no `await` can
     occur between `BEGIN IMMEDIATE` and `COMMIT`/`ROLLBACK` — making the
     entire write phase strictly synchronous and atomic on SQLite's single
     `DatabaseSync` connection with zero interleaving across concurrent HTTP
     requests. If `didAwait` is `true` when `ensureTx()` opens the transaction
     and the request entered with a non-null `viewer`, `ensureTx()` re-verifies
     inside `BEGIN IMMEDIATE` that `viewer.tokenHash` still exists and is
     unexpired in `noon_sessions`; if it was revoked or expired while awaiting,
     `ensureTx()` re-evaluates `policy Name` with `viewer = null` and, if
     denied, rolls back and aborts with HTTP `403`
     `{ status: "denied", reason: "policy" }`.
  5. On normal return (including returning `Ok(...)` or `Err(...)`), if a
     transaction was opened, execute `COMMIT`, then emit any staged
     `Set-Cookie` / `Clear-Site-Data` headers and return HTTP `200`.
  6. On any thrown error/trap, if a transaction was opened, execute `ROLLBACK`,
     discard all staged cookie effects, and map SQLite `errcode === 2067`
     (`SQLITE_CONSTRAINT_UNIQUE`) / `1555` (`SQLITE_CONSTRAINT_PRIMARYKEY`) to
     HTTP `409` `unique_violation`, `errcode === 787`
     (`SQLITE_CONSTRAINT_FOREIGNKEY`) to HTTP `409` `foreign_key_violation`,
     `NotFound` (`Table.get!` or missing write target) to HTTP `404`, and other
     traps to HTTP `500`.

Also catch SQLite `UNIQUE` / `FOREIGN KEY` constraint errors cleanly in
`executeMutation` (rolling back `SAVEPOINT m_body` and returning HTTP `409`
`conflict` while advancing `last_mutation_id` in `noon_clients`) rather than
crashing the server.

#### 6.3 Sync-cache security invariant (`ClientStore.resetAll()`)

Whenever `dispatchAction` receives `session_changed: true` (on login, logout,
or account switch), the client runtime IMMEDIATELY runs:

1. `store.resetAll()`:
   - Clears `store.tables`, `store.localTags`, `store.derives`, and
     `store.viewer`, and resets `store.resources` back to fresh copies of
     `INITIAL_RESOURCES` (wiping any in-memory form inputs such as passwords or
     prior user drafts).
   - Leaves `store.pendingActions` intact (strictly owned by `dispatchAction`'s
     `try`/`finally` counter) and pauses subscriber renders
     (`store.awaitingSessionSync = true`) until the subsequent `navigate(...)`
     or post-action `applySnapshot(...)` settles.
   - Preserves `store.listeners`. In addition, `mountRoute`'s `__render()`
     guards that every `Scope`/`Entity` route parameter resolves to a non-null
     row in `store` before invoking `mount_<View>`, preventing null-dereference
     crashes if a render occurs after a cache reset.
2. Rotates `clientId` (generating a fresh ID from `host.rng`) and resets
   `nextMutationId = 1` so `noon_clients` idempotency records from User A can
   never collide with or replay for User B.

Also fix `ClientStore.applySnapshot(snapshotTables, viewer)` so tables that
were present previously but absent from the new snapshot are cleared cleanly,
`store.awaitingSessionSync` is cleared, and `store.viewer` is updated
atomically alongside `store.tables`.

---

### 7. `noon plan`, `noon drive` & `examples/screenplay.12pm`

#### 7.1 `noon plan`

Extend `noon plan` (`src/plan.rs`) to print:
- `auth` line naming the `User` entity and `noon_sessions` schema (when `auth`
  is declared).
- A `server actions` section listing each `server action` in declaration order
  with its parameter types, return type, `policy` summary (`Public` / `Viewer`
  / `forbid`), and whether it uses `Password` or `Session`.
- Under each `route`, an `auth gate: unauthenticated -> <path>` or
  `auth gate: authenticated -> <path>` line above `hoisted guards` when
  present.

Each new section (`auth`, `server actions`, and per-route `auth gate:`) is
emitted only when present, leaving plans for non-auth programs unchanged.

#### 7.2 `noon drive` upgrades

- **Per-client cookie jar:** Replace static `client.cookie` with a per-client
  cookie map updated automatically from `Set-Cookie` headers on every HTTP
  response (`GET`, `POST /_noon/action`, `POST /_noon/mutate`), deleting the
  cookie when `Max-Age=0`. `client <name> as <user_id>` inserts a row into
  `noon_sessions` with `created_at = host.clock.now()` and
  `expires_at = host.clock.now() + SESSION_IDLE_TTL_MS` and populates the jar.
- **Redirect following on `connect` and `refresh`:** When `connect <name>
  <path>` receives HTTP `302` (`Location: <target>`), `driver.mjs` updates
  `client.path` to `<target>` and follows the redirect deterministically (up to
  a bounded cap of 8 hops), printing
  `connect <name> <path> -> redirect <target> -> <status>` (e.g.,
  `connect anon /scripts/s1 -> redirect /login -> ok`). When the explicit
  `refresh <name>` command receives `{ status: "redirect", location }`, it
  calls `connectPath(location)` and prints
  `refresh <name> -> redirect <location> -> <status>` (internal
  post-mutation/post-action refreshes follow redirects silently).
- **Direct `action` command:** Add `action <name> <ActionName> [<json>]` to
  `noon drive` (`<json>` defaults to `{}` for zero-parameter actions). It
  dispatches `POST /_noon/action` with the client's cookie jar, applies any
  returned `Set-Cookie`, runs `store.resetAll()` + rotates `clientId` on
  `session_changed: true`, refreshes `client.path` if connected, and prints
  `action <name> <ActionName> -> <summary>` where `<summary>` is `ok (Ok)` /
  `ok (Err)` for `Result` values, `ok` for other `status === "ok"` values, or
  `<status>` (`denied`, `not_found`, `conflict`, `schema_mismatch`, `error`)
  otherwise.
- **`SimDOM` button click & disabled guard:** In `runtime/sim_dom.mjs`,
  `dispatchEvent("click")` on a `<button>` with `disabled === true` is a no-op.
  Clicking an enabled `<button type="submit">` inside a `<form>` dispatches
  `click` and, unless `preventDefault()` was called, walks up `parentNode` to
  await `form.dispatchEvent("submit")` (keeping direct `submit <name> <form>`
  working identically).
- **Deterministic simulation `Host.crypto`:** `driver.mjs` passes
  `deterministicCrypto: true` to `createSqliteHost`, so `Password.hash`,
  `Password.verify`, and `Session.create` execute deterministically across
  runs.

#### 7.3 `examples/screenplay.12pm`

Upgrade `examples/screenplay.12pm` to be a complete, end-to-end authenticated
application:
- Add `unique index by_email(email)` on `User`.
- Add `AuthError` and `ScreenplayError` enums.
- Add `server action`s with mandatory `policy` blocks:
  - `SignUp(email: String, display_name: String, password: String) -> Result<User, AuthError>`
    (validates email/password length, checks existing email, hashes password,
    spawns `User` + `AuditLog`, calls `Session.create(u)`).
  - `Login(email: String, password: String) -> Result<User, AuthError>`
    (normalizes email, uses `Password.verify(password, stored)` for
    constant-time dummy verify, logs `AuditLog`, calls `Session.create(u)`).
  - `Logout` (`for: Viewer`, calls `Session.revoke`).
  - `ChangePassword(current_password: String, new_password: String) -> Result<Unit, AuthError>`
    (`for: Viewer`, verifies against `Some(me.password_hash)`, hashes new
    password, updates `me.password_hash`, calls `Session.revoke_all(me)` then
    `Session.create(me)`).
  - `CreateScreenplay(title: String) -> Result<Screenplay, ScreenplayError>`
    (`for: Viewer`, creates `Screenplay`, `Owner` `Membership`, and `AuditLog`).
- Add routes and views:
  - `route "/login" -> LoginPage` (`authenticated: Routes.WorkspaceHome`)
  - `route "/signup" -> SignUpPage` (`authenticated: Routes.WorkspaceHome`)
  - `route "/" -> WorkspaceHome` (`unauthenticated: Routes.LoginPage`) listing
    the viewer's screenplays (with zero `noon plan` index warnings), a
    `CreateScreenplay` form, and a `Sign out` button.
  - `route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)`
    (`unauthenticated: Routes.LoginPage`), showing `Viewer.current`'s
    `display_name` and a `Sign out` button in the top bar.
- Update `examples/screenplay.drive`, `examples/screenplay.out`,
  `examples/screenplay.plan`, `tests/plan/screenplay_plan.plan`, and
  `tests/suite.rs` (`cli_version_and_help` for `0.4.0` and
  `live_http_server_smoke`) to exercise real `SignUp`, `Login`,
  `CreateScreenplay`, `ChangePassword`, block editing, `Logout`, `302`
  redirects, cookie expiry via `advance`, and `assert ssr_parity`.

---

### 8. Diagnostics catalog

All new diagnostics follow Noon's one-line, lowercase, backticked, no-trailing-period
style with actionable labels:

| Condition | Message | Label |
|---|---|---|
| `action` / `synced action` / `client action` | `` `action` must be declared with `server action` `` | `` write `server action Name ... end` `` |
| Missing policy on `server action` | `` `server action Login` requires a `policy Login` declaration `` | `` add `policy Login` with `allow Action::Call, for: ...` `` |
| `Action::Execute` used | `` `Action::Execute` is not supported `` | `` use `Action::Call` on a `server action` policy instead `` |
| Non-`Call` action in `server action` policy | `` `server action` policies support only `Action::Call` `` | `` use `allow Action::Call, ...` or `forbid Action::Call ...` `` |
| `Action::Call` on non-action policy | `` `Action::Call` is only valid in `server action` policies `` | `` use `Action::Read`, `Action::Insert`, `Action::Update`, or `Action::Delete` `` |
| `server` / `Viewer` / `client` / `Stamped` type in action sig | `` `server action Login` cannot expose `<Type>` across the wire `` | `` `server` tables, `Viewer`, `client resource`, `Stamped`, and route targets cannot appear in parameters or return types `` |
| `call` on a `mutation` | `` `UpdateBlockText` is a `mutation`, not a `server action` `` | `` use `run UpdateBlockText(...)` instead `` |
| `run` on a `server action` | `` `Login` is a `server action`, not a `mutation` `` | `` use `call Login(...)` instead `` |
| Discarded `Result` from `call` | `` result of `server action Login` must be handled `` | `` bind the `Result` or match it with `case` `` |
| `call` outside handler / `client def` | `` `call` is only allowed in event handlers and `client def` `` | `` move `call` into an event handler or `client def` `` |
| `ActionName.pending?` in non-client context | `` `Login.pending?` is only allowed in `view`, compute `derive`, `client def`, and event handlers `` | `` remove `.pending?` from server or pure declarations `` |
| `Password.*` after DB/session write | `` `Password` calls cannot appear after database or session writes in a `server action` `` | `` compute `Password.hash` or `Password.verify` before writing to the database or session `` |
| `Password.*` / `Session.*` outside `server action` | `` `Password.hash` is only allowed inside `server action` `` | `` move password and session operations into a `server action` `` |
| `Session.*` without `auth` | `` `Session.create` requires an `auth <UserEntity>` declaration `` | `` declare `auth <UserEntity>` at top level `` |
| `Viewer.current` without `auth` | `` `Viewer.current` requires an `auth <UserEntity>` declaration `` | `` declare `auth <UserEntity>` at top level `` |
| `Viewer.current` without `policy User` `Read` | `` `Viewer.current` requires an `allow Action::Read` rule on `policy User` `` | `` add `allow Action::Read, for: Viewer do \|user, u\| u.id == user.id end` to `policy User` `` |
| `Viewer.current` in `mutation` | `` `Viewer.current` is not allowed in `mutation` `` | `` synced mutations must be pure functions of their arguments; pass the user explicitly or use a `server action` `` |
| `Viewer.current` in `def` | `` `Viewer.current` is not allowed in `def` `` | `` pass `user: User` or `viewer: Option<User>` as a parameter instead `` |
| `Viewer.current` in `policy`/`predicate` | `` `Viewer.current` is not allowed in `policy` or `predicate` `` | `` use the `for: Viewer` binding parameter instead `` |
| `Viewer.current` in `route` `loading`/`not_found` | `` `Viewer.current` is not allowed in static route views `` | `` read `Viewer.current` inside the route's `view` instead `` |
| `unauthenticated:`/`authenticated:` without `auth` | `` route auth redirect requires an `auth <UserEntity>` declaration `` | `` declare `auth <UserEntity>` at top level `` |
| Both `unauthenticated:` and `authenticated:` | `` route cannot declare both `unauthenticated:` and `authenticated:` `` | `` keep only one auth redirect clause per route `` |
| Redirect target is not 0-param `Routes.<View>` | `` route auth redirect target must be a zero-parameter `Routes.<View>` `` | `` use `Routes.<View>` targeting a route with no `:param` segments `` |
| Redirect cycle across routes | `` redirect cycle detected on route `/login` `` | `` break the cycle so auth redirects terminate at an unredirected route `` |
| `kind:` on non-`Input` element | `` `kind` is only valid on `Input` `` | `` remove `kind:` or use `Input` `` |
| Empty `()` on new 0-arg forms | `` empty `()` is not allowed on zero-argument call `Session.revoke` `` (and `` zero-parameter `server action` `Logout` ``) | `` write `Session.revoke` without `()` `` |

---

## Implementation Plan (Slices)

1. **Slice 1 — AST, Parser, `tir.rs` & Built-in Names:**
   - Parse `server action` (contextual `action`), `call` expressions (contextual
     `call` at primary precedence), `route` `unauthenticated:` /
     `authenticated:` clauses (static zero-param `Routes.<View>`), `Unit`
     value expression, `Action::Call`, and `InputKind::{Text, Email, Password}`.
   - Add `ServerActionInfo`, `PolicyTarget::ServerAction`, `PolicyAction::Call`
     (plus a hint diagnostic for `Action::Execute`), and reserve `InputKind`,
     `Password`, and `Session` in `tir.rs`.
2. **Slice 2 — Typechecker, Policy Checker & Static Invariants:**
   - Check `server action` signatures (recursive `is_server_only_type`,
     `Ty::Viewer` / `Ty::Stamped` ban across wire), mandatory `policy Name`
     (`Action::Call`), server-authority body rules, `(wrote, diverges)`
     crypto-before-write static analysis, `Ty::Never` tail `return` fix, `call`
     vs `run` diagnostics, must-use `Result<T, E>`, `ActionName.pending?`,
     `Viewer.current` + `Viewer` column reads, route auth redirect validation +
     cycle detection, `InputKind` validation, `Ok(Unit)`, and `String.trim` /
     `.to_lower`.
   - Add negative fixture tests under `tests/fail/` covering every diagnostic in
     §8.
3. **Slice 3 — RIR, `noon_sessions` DDL, `Host.crypto` & Server Runtime:**
   - Update `noon_sessions` DDL (`created_at` + two indexes) in `src/rir.rs`.
   - Fix production CSPRNG (`Host.crypto.randomBytes` and `host.rng.nextU32`)
     in `runtime/server_host.mjs`; implement RFC 7914 `scrypt` PHC hash/verify
     with `maxmem = 128 * r * (N + p + 2)`, NFKC, 256-byte cap,
     `timingSafeEqual`, fixed-salt dummy verify on `None`, concurrency
     semaphore, and deterministic `N=1024` simulation fast-path.
   - Make `handleRequest` async (with `try/catch` in `startHttpServer`);
     implement `POST /_noon/action`, unified 4-layer CSRF (`Sec-Fetch-Site:
     same-origin`), `Cache-Control: private, no-store` + `Vary: Cookie`,
     extend-at-half-life sliding sessions (superseded by action
     `sessionEffect`), `--secure-cookies` CLI flag on `noon run` and `run.mjs`
     (forwarded into `startHttpServer` / `createServerHandler`),
     `Clear-Site-Data`, route `302` / JSON `redirect`, and clean SQLite
     `UNIQUE`/`FOREIGN KEY` error mapping in actions and mutations.
4. **Slice 4 — Codegen (`src/emit/`), `ClientStore` Reset, Focus Preservation & `noon plan`:**
   - Emit `server action` JS functions (with lazy `BEGIN IMMEDIATE` +
     post-`await` session re-verification, `Password`, `Session`,
     `Viewer.current`, server-side `query`/pure-synced relational `derive`
     evaluators, fail-closed non-`server` wire projection, `__host` for
     `Id.new`/`Instant.now`, and async-safe tail/non-tail `if`/`case` lowering)
     and `app.loadAuthUser` + `Viewer.current` / `Viewer` column reads
     (`({t_js}).user.<col>`) in `server.mjs`.
   - Emit `call` (`dispatchAction`), `runHandler` invocation tracker,
     `ActionName.pending?`, `Viewer.current` (`usesViewer: true`), `client def`
     `__store` binding, `InputKind` (`type="text"` default; omitting `value` on
     `Password` SSR), `ClientStore.resetAll()` + `awaitingSessionSync` +
     `mountRoute` null-param guard + `clientId` rotation on `session_changed`,
     `routeGeneration` cancellation (including `<Link>` clicks), post-handler
     refresh, and `try/catch`-safe browser input focus preservation in
     `client.mjs`.
   - Update `src/plan.rs` to print `auth`, `server actions`, and route auth
     gates (omitted when absent).
5. **Slice 5 — `noon drive`, `examples/screenplay.12pm`, Docs & End-to-End Verification:**
   - Upgrade `runtime/driver.mjs` (cookie jar, `Set-Cookie`, redirect
     following updating `client.path`, `action` command, deterministic crypto)
     and `runtime/sim_dom.mjs` (disabled button guard, submit-button click,
     non-mirrored password `value`).
   - Upgrade `examples/screenplay.12pm`, `examples/screenplay.drive`,
     `examples/screenplay.out`, `examples/screenplay.plan`,
     `tests/plan/screenplay_plan.plan`, and `tests/suite.rs`
     (`cli_version_and_help` for `0.4.0` and `live_http_server_smoke` testing
     live HTTP `SignUp`, `Login`, `Set-Cookie`, `CreateScreenplay`,
     `ChangePassword`, `Logout`, `302` redirect, CSRF `Sec-Fetch-Site:
     cross-site` rejection, and `Cache-Control`).
   - Add dedicated `tests/drive/` auth scenarios (wrong password, duplicate
     email, `ChangePassword` + `revoke_all` invalidating second client, session
     expiry & half-life renewal via `advance`, `ClientStore.resetAll()` wiping
     prior user's rows/tags/resources on account switch, SSR parity on login
     and workspace routes).
   - Update `docs/language.md`, `docs/runtime.md`, `docs/testing.md`,
     `tests/COVERAGE.md`, `README.md`, and bump `Cargo.toml` to `0.4.0`.

---

## Acceptance Criteria

- [x] `noon check` accepts valid `server action`s, `policy ActionName`
      (`Action::Call`), `call`, `ActionName.pending?`, `Viewer.current`,
      `Password.hash`, `Password.verify(pw, Option<String>)`, `Session.create`,
      `Session.revoke`, `Session.revoke_all`, route `unauthenticated:` /
      `authenticated:`, `InputKind`, `Ok(Unit)`, and `String.trim`/`.to_lower`.
- [x] Every diagnostic row in §8 has a `.12pm` / `.err` regression fixture in
      `tests/fail/`.
- [x] `noon plan` prints `auth`, `server actions` (signature + policy), and
      route auth gates, verified by updated `.plan` goldens.
- [x] Production `Host.crypto` uses `node:crypto.randomBytes` (never seeded
      `1n`) and OWASP `scrypt` (`N=65536, r=8, p=2`) with `maxmem = 128 * r *
      (N + p + 2)` in PHC format; `Password.verify` runs constant-time dummy
      verification on `None` and malformed hashes, verified by unit/live tests.
- [x] `POST /_noon/action` and `POST /_noon/mutate` enforce all 4 CSRF checks
      (`Content-Type`, `X-Noon-Request: 1`, `Sec-Fetch-Site: same-origin`,
      `Origin`/`Host`), and all dynamic routes/actions emit
      `Cache-Control: private, no-store` and `Vary: Cookie`.
- [x] `server action`s strip `server` columns from returned entities, commit
      writes on `Err(...)`, roll back with zero `Set-Cookie` on traps, and
      map SQLite `UNIQUE`/`FOREIGN KEY` conflicts cleanly to HTTP `409`.
- [x] `ClientStore.resetAll()` wipes tables, `client tag`s, derives, `viewer`,
      and `client resource`s and rotates `client_id` on `session_changed: true`
      (verified in a multi-account `noon drive` test).
- [x] Session fixation rotation, extend-at-half-life sliding renewal (`30d`
      idle / `90d` absolute), `Session.revoke`, and `Session.revoke_all(user)`
      are verified deterministically via `advance` in `noon drive`.
- [x] `examples/screenplay.12pm` exercises full signup, login, logout, password
      change, `CreateScreenplay`, `Viewer.current`, and route auth redirects in
      both `noon drive` (with `assert ssr_parity` and `build_determinism`) and
      `live_http_server_smoke`.
- [x] `cargo test`, `cargo clippy --all-targets -- -D warnings`,
      `cargo fmt --check`, and `nix flake check -L` all pass with zero warnings.

## Outcome

Implemented in `0.4.0`.

- Added `server action` declarations, mandatory `policy ActionName` rules using
  `Action::Call`, client `call` expressions with must-use `Result<T, E>`
  checking, reactive `ActionName.pending?`, `Viewer.current`, `Viewer`
  non-`server` column reads in policies and predicates, route
  `unauthenticated:` / `authenticated:` gates with static redirect-cycle
  detection, `InputKind::{Text, Email, Password}`, `Unit` value expressions,
  and `String.trim` / `.to_lower` across AST, parser, TIR, checker, RIR,
  `noon plan`, and JS/view codegen.
- Added static crypto-before-write analysis (`Password.hash` and
  `Password.verify` must run before database writes or `Session.*`), recursive
  wire-safety validation, fail-closed non-`server` wire projectors, `Ty::Never`
  branch unification, and direct statement lowering for `if`/`case` local
  assignments containing early `return`.
- Upgraded the Node 22+ runtime (`runtime/server_host.mjs`,
  `runtime/client_store.mjs`, `runtime/driver.mjs`, `runtime/sim_dom.mjs`):
  production `node:crypto.randomBytes`, RFC 7914 `scrypt` PHC hashing/constant-time
  verification (with fixed-salt dummy verify on `None`/malformed hashes and
  deterministic `N=1024` simulation mode), `noon_sessions` with `created_at`
  and 30-day idle / 90-day absolute extend-at-half-life sliding renewal,
  `POST /_noon/action` with lazy `BEGIN IMMEDIATE` and post-`await` session
  re-verification, 4-layer CSRF (`Sec-Fetch-Site: same-origin`),
  `Cache-Control: private, no-store` + `Vary: Cookie`, `--secure-cookies`,
  `ClientStore.resetAll()` with `client_id` rotation, `routeGeneration`
  cancellation, and browser input focus preservation.
- Upgraded `examples/screenplay.12pm` and `examples/screenplay.drive` with full
  signup, login, logout, password change, `CreateScreenplay`, and route auth
  redirects, and added `tests/drive/v04_auth_and_actions.12pm` covering failed
  login audit commits, duplicate signup, `Session.revoke_all`, sliding session
  renewal and 90-day expiry, 404 vs. 403 entity action authorization, and
  multi-account `ClientStore.resetAll()`.
- Verified with 16 unit tests, 48 `tests/fail/` diagnostics, 3 plan goldens, 7
  deterministic simulations (`tests/drive/` + `examples/screenplay.12pm`),
  `primitive_exactness` (including `Host.crypto`), `build_determinism`,
  `live_http_server_smoke` (end-to-end live HTTP auth/actions/CSRF/scrypt),
  `cargo clippy --all-targets -- -D warnings`, `cargo fmt --check`, and
  `nix flake check -L` with zero warnings.
