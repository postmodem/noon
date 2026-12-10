# 0011 — Typed route query parameters, conditional auth guards, and SQL-pushed relational & paginated slices

- **Status:** implemented
- **Depends on:** `0007-nir-deltas-and-surgical-dom.md`, `0008-proofs-and-confinement.md`, `0009-media-forms-dialogs-and-keyboard.md`, `0010-syntax-unification.md`

## Goal

Build the URL and server-side query foundation for multi-page, feed-driven
full-stack applications, as needed by the Conduit (RealWorld) application:
URL state (`/?feed=following`, `/?page=N`, `/tag/:tag?page=N`),
feeds filtered by follows, tags, authors, and favorites, pagination, and the
tag list. Every new codec, SQL form, and route guard is proved in Lean where a
theorem states it and tested everywhere else:

1. **Typed route query parameters and typed path parameters:** inline query
   declarations on routes (`route "/?feed&page" to HomePage(feed: FeedTab =
   FeedTab::Global, page: Int = 1) { ... }` and `route "/tag/:tag?page" to
   TagPage(tag: String, page: Int = 1) {}`), with required constant defaults,
   optional named arguments on `Routes::*`, canonical default-omitting URL
   formatting, total default-falling-back query parsing, typed path segment
   parsing for `Int`/`Bool`/unit `enum` that answers `404` when a segment does
   not parse, route selection by URL shape alone with compile-time rejection of
   route paths that overlap with neither more specific and of routes under
   the reserved `/_noon/` prefix, one request-target check (`matchRoute`)
   that page requests, mutation and action envelopes, and reply frames all
   go through, canonical `init.path`
   preservation through SSR, navigation, and mutation replies, and a
   machine-checked Lean codec model (`proofs/Noon/QueryCodec.lean`) validated
   by a 3-way Lean/Rust/Node differential (`querycodec-diff`).
2. **Conditional route auth guards:** `when Route::Unauthenticated [if
   <BoolExpr>] { goto <RouteTarget> }` and `when Route::Authenticated [if
   <BoolExpr>] { goto <RouteTarget> }` over route parameters and `const`s, at
   most one gate of each kind per route, enabling public routes with
   authenticated views such as Conduit's `/` (Global Feed) vs.
   `/?feed=following` (redirect to `/login`), with a Lean model (`RouteGuard`,
   `Load.exec` in `proofs/Noon/Route.lean`) proving that a guarded load reveals
   nothing beyond the unguarded load's reveal points
   (`route_guard_confinement`), a per-program certificate check that each
   route's guard term, including its redirect targets, prints to its
   `guardText`, and tests that `checkRouteAuthGate` contains that text and
   that every page request and reply calls it before any route statement.
3. **Correlated SQL `EXISTS` / `NOT EXISTS` pushdown:** push nested
   `Table.all().where { ... }.any?()` and `!Table.all().where { ... }.any?()`
   inside relational `.where` directly into SQLite `EXISTS (...)` / `NOT EXISTS
   (...)` (using a dedicated `Alias.e` `e1, e2, ...` namespace disjoint from
   policy `pN` aliases, while threading `nextP` for nested policy `EXISTS`),
   always conjoining the inner table's lowered read policy in policy-checked
   statements (proved to mean the inner read question by `exists_bridge`), and
   keeping the in-store evaluator's nested `.any?()` reactivity correct—so
   Conduit's Following, Tag, Favorited, and Author-by-username feeds run in SQL
   with Lean certificate and `sql-diff` verification.
4. **`.distinct()` on relational `.select` chains (and 1-field named tuples):**
   `.select { r => (k: r.col, ...) }.distinct()` followed by `.order` /
   `.then_order` / `.offset` / `.limit` / `.first()`, plus 1-field named tuples
   `(tag: String)` so single-column projections can be typed cleanly, compiling
   to SQLite `SELECT DISTINCT` with deterministic ordering over projected
   columns—so Conduit's tag list runs in SQL with Lean confinement and
   `sql-diff` verification.
5. **SQL-pushed paginated and branch-conditional route slices
   (`RouteSliceKind::Query`):** compile single-table relational queries with
   `.limit(...)`/`.offset(...)`, `.distinct()`, or correlated `EXISTS` (plus
   `RouteBindExpr` integer arithmetic and clamping, and `Viewer.current()` SQL
   bind propagation) into per-query-call route slices guarded by static
   `if`/`match`/`if Some(me) = Viewer.current()` branch conditions, executing
   `0` SQL statements for inactive branches, shipping only the requested page
   (`LIMIT ? OFFSET ?`) instead of the entire table (of the paginated table;
   tables a page reads per row, such as authors, favorites, and tags, still load
   as table-wide `Rows` slices), maintaining exact page boundaries on writes via
   `Maintenance::Requery`, and never double-applying `.offset()`/`.limit()` in
   SSR or client evaluation. A route query call that uses one of these forms and
   cannot load as a `Query` slice is a compile error that names the reason, so
   every table-wide load is visible in source.
6. **Lean proofs for pagination, `EXISTS`, `DISTINCT`, and route guards:**
   extend `proofs/Noon/{Stmt,Select,LowerSound,Route,Cert}.lean`, add
   `proofs/Noon/QueryCodec{,Props}.lean` and `proofs/Diff/QueryCodec.lean`,
   expand `proofs/Diff/Sql.lean` (`sql-diff`), and update `proofs/Audit.lean`,
   `proofs/Examples/{Tiny,Forms}.lean`, `proofs/Mutants/*`, `src/prove.rs`,
   `docs/guarantees.md`, and `noon plan`.

### Motivating example (Conduit home and tag feeds)

```
enum FeedTab { Global, Following }

const PAGE_SIZE: Int = 10
const MAX_PAGE: Int = 100000

route "/login" to Login {}

route "/?feed&page" to HomePage(
  feed: FeedTab = FeedTab::Global,
  page: Int = 1,
) {
  when Route::Unauthenticated if feed == FeedTab::Following {
    goto Routes::Login
  }
}

route "/tag/:tag?page" to TagPage(tag: String, page: Int = 1) {}

query GlobalArticles(offset: Int, limit: Int) -> [Article] {
  Article.all()
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}

query GlobalArticlesCount() -> Int {
  Article.all().count()
}

query FollowingArticles(me: Id<User>, offset: Int, limit: Int) -> [Article] {
  Article.all()
    .where { a =>
      Follow.all().where { f => f.follower == me && f.followed == a.author }.any?()
    }
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}

query FollowingArticlesCount(me: Id<User>) -> Int {
  Article.all()
    .where { a =>
      Follow.all().where { f => f.follower == me && f.followed == a.author }.any?()
    }
    .count()
}

query PopularTags() -> [(tag: String)] {
  ArticleTag.all()
    .select { t => (tag: t.tag) }
    .distinct()
    .order { row => row.tag }
}

view HomePage(feed: FeedTab, page: Int) {
  safe_page = if page < 1 { 1 } else if page > MAX_PAGE { MAX_PAGE } else { page }
  offset = (safe_page - 1) * PAGE_SIZE

  Main {
    Nav {
      Link("Global Feed", to: Routes::HomePage)
      Link("Your Feed", to: Routes::HomePage(feed: FeedTab::Following))
    }
    match feed {
      FeedTab::Global {
        ArticleFeed(
          articles: GlobalArticles(offset: offset, limit: PAGE_SIZE),
          total: GlobalArticlesCount(),
          page: safe_page,
          feed: feed,
        )
      }
      FeedTab::Following {
        if Some(me) = Viewer.current() {
          ArticleFeed(
            articles: FollowingArticles(me: me.id, offset: offset, limit: PAGE_SIZE),
            total: FollowingArticlesCount(me: me.id),
            page: safe_page,
            feed: feed,
          )
        }
      }
    }
    Aside {
      PopularTags().each(key: { t => t.tag }) { t =>
        Link(t.tag, to: Routes::TagPage(tag: t.tag))
      }
    }
  }
}

view ArticleFeed(articles: [Article], total: Int, page: Int, feed: FeedTab) {
  articles.each(key: { a => a.id }) { a => P(a.title) }
  if page > 1 { Link("Newer", to: Routes::HomePage(feed: feed, page: page - 1)) }
  if page * PAGE_SIZE < total { Link("Older", to: Routes::HomePage(feed: feed, page: page + 1)) }
}
```

---

## How this serves `docs/principles.md`

- **Proven where it can be, checked everywhere else:** The query-parameter URL
  codec (`Noon.QueryCodec`), the meaning of policy-checked SQL `EXISTS`
  (`exists_bridge`), `DISTINCT` and `LIMIT`+`OFFSET` confinement, and the
  confinement of conditional route auth guards (`RouteGuard` in
  `proofs/Noon/Route.lean`) are proved in Lean and checked against every
  program's certificate. Rust, Node, and SQLite are checked against the Lean
  models by differential suites, and the emitted server's guard text and
  guard-before-SQL order are tested.
- **Agents write, people review:** Every route's URL shape—both path segments
  and query parameters—is readable in one string (`"/?feed&page"`), defaults
  are explicit (`page: Int = 1`), conditional redirects read directly on the
  route (`when Route::Unauthenticated if ...`), and `.select { ... }.distinct()
  .order { ... }.limit(...)` reads top-to-bottom in exact execution order.
- **The domain is in the language:** URL query parsing, pagination, relational
  `EXISTS`, `SELECT DISTINCT`, and route auth gating are first-class compiler
  concepts—replacing full-table snapshots of a paginated table with the
  requested page, and removing manual query-string glue and double-applied
  pagination.
- **Built in broad daylight:** `noon plan` shows every route's query
  parameters, defaults, conditional auth gates, branch-guarded SQL slices
  (`EXISTS`, `SELECT DISTINCT`, `LIMIT ? OFFSET ?`), and `Requery` write
  maintenance costs. Every policy-checked `EXISTS` subquery enforces the inner
  table's read policy explicitly in SQL and accounts for its reveal points. A
  route query call that pages, deduplicates, or filters by `EXISTS` either loads
  in SQL or fails to compile, so a table-wide load is always written as one.
- **Errors teach:** Every rejected route query call names the one reason it
  cannot load in SQL and the explicit view-side alternative; crossed route
  overlaps name an example URL both routes match.
- **Observable and repeatable:** `QueryCodec` produces canonical percent-encoded
  URLs in declared order with default omission, `noon drive` preserves
  canonical path+query across `connect`, redirects, `Link`, `goto`, mutations,
  and `assert ssr_parity`, route selection depends on the URL's shape alone,
  and `.distinct()` requires ordering strictly over projected columns so
  SQLite results are deterministic.
- **Grown by building things in it:** Every construct in this spec directly
  serves Conduit's URL routing, feed filtering, pagination, and tag list.

---

## 1. Typed route query parameters and typed path parameters

### 1.1 Route declaration syntax

A `route` template string may optionally end with a query-parameter list
starting with `?`. Every `route` keeps its required `{ ... }` body (empty `{}`
when it declares no overlays):

```text
route "<path>[?<q1>&<q2>&...]" to <ViewName>[(<path_params...>, <query_params...>)] { <overlays...> }
```

Examples:

```
route "/?feed&page" to HomePage(feed: FeedTab = FeedTab::Global, page: Int = 1) {
  when Route::Unauthenticated if feed == FeedTab::Following { goto Routes::Login }
}
route "/tag/:tag?page" to TagPage(tag: String, page: Int = 1) {}
route "/search?q&author" to SearchPage(q: String = "", author: Option<String> = None) {}
```

**Template string validation:**

- Split the template string at the first `?` into `path_part` and optional
  `query_part`.
- A second `?` or a `#` anywhere in the template string is a compile error:
  - Second `?`: `` route path cannot contain more than one `?` ``
  - Any `#`: `` route path cannot contain `#` ``
- Empty `query_part` (trailing `?`, e.g. `"/"` written as `"/?"`):
  `` route query string cannot be empty after `?` ``
- `query_part` splits on `&` into query parameter names. Each segment must be a
  non-empty `snake_case` identifier (`[a-z][a-z0-9_]*`):
  - Empty segment (leading/trailing/consecutive `&`, e.g. `/?&page` or
    `/?a&&b`): `` empty query parameter name in route ``
  - Invalid identifier (e.g. `/?Feed` or `/?a=1` or `/?foo-bar`):
    `` invalid query parameter name `<seg>` `` (label:
    `` query parameter names must be `snake_case` identifiers; write defaults in the parameter list ``)
- Duplicate query parameter name in the template:
  `` duplicate query parameter `<name>` in route ``
- Collision with a `:path` parameter name in the same route:
  `` query parameter `<name>` duplicates path parameter `:<name>` ``
- `RouteInfo.path` holds `path_part` only, and a new
  `RouteInfo.query: Vec<QueryParamInfo>` holds the query schema (name, type,
  constant default, in `?` order). The certificate's `RouteLoad.path` stays
  `path_part`. `noon plan`'s `route` line prints the full template.

**Route shape, uniqueness, and specificity** operate exclusively on
`path_part` (before `?`):

- A route's *shape* is its segment count and the position and text of its
  static segments; a `:param` segment matches any one segment, whatever the
  parameter's type.
- Two routes with the same shape (e.g., `route "/"` and `route "/?page"`) fail
  with the existing duplicate/ambiguous route path diagnostics.
- The first path segment `_noon` is reserved for runtime endpoints (hashed
  client and stylesheet assets, `POST /_noon/mutate`, `POST /_noon/action`).
  The server answers its assets and endpoints itself, and `matchRoute`
  returns `null` for every request target whose first decoded path segment
  is `_noon` (Section 1.6), so `/_noon`, `/_noon/x`, and `/%5fnoon/x` never
  reach a route on a page request or in a reply. A route whose first
  segment is the static text `_noon` fails:
  `` route path `<P>` uses the reserved prefix `/_noon/` `` (label:
  `` `/_noon/` serves runtime endpoints; choose another first segment ``).
  A route whose first segment is a `:param` stays valid and never receives
  `_noon` as that parameter.
- Two routes *overlap* when they have the same segment count and no position
  where both are static with different text. Route `A` is *more specific*
  than an overlapping route `B` when, at every position where exactly one of
  them is static, `A` is the static one (static beats `:param`).
- Two overlapping routes where neither is more specific (crossed overlaps such
  as `/a/:n` and `/:s/b`) are a compile error at the later route:
  `` route paths `<B>` and `<A>` overlap with neither more specific `` (label:
  `` both match `<example>`; make one path static wherever the other is static ``,
  note: `` first declared here `` at `A`). `<example>` takes each position's
  static segment from whichever route has one, and `A`'s `:param` where both
  are parameters (`/a/b` for `/a/:n` and `/:s/b`).
- With crossed overlaps rejected, the routes whose shapes match any one URL
  are totally ordered by specificity, and the existing specificity sort
  (`route_specificity_key`, static before `:param` segment by segment) puts the
  most specific of them first.

**Parameter list rules:**

- Each parameter in `route ... to View(...)` may carry an optional `= <expr>`
  default (`RouteParam { name, ty, default: Option<Expr>, span }`).
- Every `:param` in `path_part` must appear in the parameter list **without**
  `= <expr>`:
  - Path param given a default:
    `` path parameter `<name>` cannot have a default value `` (label:
    `` only query parameters after `?` take default values ``)
- Every `q` in `query_part` must appear in the parameter list **with** an
  explicit `= <expr>` default:
  - Query param absent from the parameter list:
    `` route query parameter `?<q>` is missing from parameter list `` (label:
    `` add `<q>: <Type> = <default>` after `to <View>` ``), matching the
    existing `` route path parameter `:<p>` is missing from parameter list ``.
  - Query param missing a default:
    `` query parameter `<name>` must have a default value `` (label:
    `` add a constant default, e.g. `<name>: Int = 1` or `<name>: Option<String> = None` ``)
- Parameter appearing in the parameter list but in neither `path_part` nor
  `query_part`: update the diagnostic in `src/check/mod.rs:3848` from
  `` route parameter `<name>` does not appear as `:<name>` in path `<path>` ``
  to `` route parameter `<name>` does not appear in `<path>` `` (label:
  `` add `:<name>` to the path or `?<name>` to the query ``).
- **Ordering:** all path parameters must appear before all query parameters in
  the route parameter list:
  - Query param before path param:
    `` query parameter `<q>` must follow all path parameters ``
- **1-to-1 view binding:** `view <ViewName>(p1: T1, ..., q1: Q1, ...)` still
  matches the route's full parameter list positionally by count and type. `view`
  parameters do **not** declare `= <expr>` defaults (defaults belong to the
  route's URL decoding boundary).

### 1.2 Allowed parameter types and default values

**Allowed query parameter types:**

| Type | Wire encoding (`formatQuery`) | Wire parsing (`parseQuery`) |
|---|---|---|
| `String` | Percent-encoded UTF-8 (Section 1.4) | Decoded UTF-8; malformed `%`/UTF-8/NUL → default |
| `Int` | Base-10 canonical integer (`"0"`, `"-12"`, `"42"`) | Strict `/^(0\|-?[1-9][0-9]*)$/` within `[-(2^53 - 1), 2^53 - 1]`; else default |
| `Bool` | `"true"` or `"false"` | Exact `"true"` or `"false"`; else default |
| Unit `enum` | Variant's kebab-case wire name (Section 1.3) | Exact match against enum's wire names; else default |
| `Option<String>` | `None`: omitted; `Some(s)`: percent-encoded `s` | Missing key → `None`; present key (including `k=`) → `Some(decoded)` (malformed → `None`) |
| `Option<Int>` | `None`: omitted; `Some(n)`: canonical decimal | Missing or malformed → `None`; valid → `Some(n)` |
| `Option<Bool>` | `None`: omitted; `Some(b)`: `"true"` / `"false"` | Missing or malformed → `None`; valid → `Some(b)` |
| `Option<UnitEnum>` | `None`: omitted; `Some(v)`: wire name | Missing or malformed → `None`; valid → `Some(v)` |
| `Option<Id<E>>` | `None`: omitted; `Some(id)`: percent-encoded non-empty `id` | Missing, empty `""`, or malformed → `None`; non-empty → `Some(id)` |

Disallowed query parameter types (`Float`, bare `Id<E>`, `Entity`, `Scope`,
payload `enum`, `struct`, `[T]`, `Map<K, V>`, `Instant`, `RouteTarget`,
`Unit`):

```
error: query parameter `<name>` cannot have type `<Ty>`
  --> ...
   |   ^^^^^^^ allowed query parameter types are `String`, `Int`, `Bool`, unit `enum`, and `Option<...>`
```

**Default expression rules for query parameters:**

- Must be a compile-time constant matching the parameter's type:
  - `String`, `Int` (including unary `-<Int>`), `Bool` literal,
  - unit `enum` variant (`FeedTab::Global`),
  - `None` (required for every `Option<T>` query parameter),
  - reference to a top-level `const` of matching type.
- Any other expression (function call, `client` resource, arithmetic, etc.):
  `` query parameter `<name>` default must be a compile-time constant ``
- Every `Option<T>` query parameter **must default to `None`**:
  `` `Option` query parameter `<name>` must default to `None` `` (label:
  `` use `= None` or drop `Option` and use `<T> = <default>` ``).
  Because omitted keys decode to `None` and present keys decode to `Some(...)`,
  every `Option<T>` value round-trips losslessly (including `Some("")` for
  `Option<String>`).

**Allowed path parameter types:**

Path `:param` segments accept `String`, `Id<E>`, `Entity`, `Scope`, `Int`,
`Bool`, and unit `enum`. Disallowed types (`Option<T>`, `Float`, payload
`enum`, `struct`, `[T]`, `Map<K, V>`, `Instant`):

```
error: path parameter `<name>` cannot have type `<Ty>`
  --> ...
   |   ^^^^^^^ allowed path parameter types are `String`, `Int`, `Bool`, unit `enum`, `Id<E>`, `Entity`, and `Scope`
```

At run time in `matchRoute` (and in `src/nir_interp.rs` / `src/emit/js.rs` for
`Routes::*` URL building):

- Invalid percent-encoding, invalid UTF-8, or decoded NUL in any path
  segment, and any segment that decodes to `.` or `..`, return
  `{ badRequest: true }` (HTTP `400`). `matchRoute` decodes and validates
  every path segment of the target before it selects a route (Section 1.6),
  so a malformed segment answers `400` whichever route the shape would
  select, and before any typed segment is parsed.
- Route selection is a function of the URL's shape alone: `matchRoute` takes
  the first route in specificity order whose shape matches the path (Section
  1.1), and that route is the only candidate.
- Valid UTF-8 path segments for `Int`, `Bool`, and unit `enum` are parsed using
  the exact same scalar parser as `QueryCodec`. If parsing fails (e.g.,
  `/page/abc` for `n: Int`), matching ends: `matchRoute` returns `null` (HTTP
  `404`) and tries no other route. Malformed input is rejected, never
  reinterpreted by another route, and an untyped string never reaches a typed
  `Int`/`Bool`/`enum` parameter.
- `Routes::<View>` formats `Int`, `Bool`, and unit `enum` path arguments using
  `QueryCodec`'s canonical scalar encoder (`String(n)`, `"true"`/`"false"`,
  kebab-case wire name) and `percentEncode` (not `encodeURIComponent`, so `!`,
  `'`, `(`, `)`, `*` encode identically across Rust, Node, and Lean).
- `Routes::<View>` traps `InvalidRoute` when a path argument encodes to `.` or
  `..`, as it does for an empty segment, because browsers and WHATWG `URL`
  remove dot segments before a request is sent and `matchRoute` answers
  `400` for them. It also traps `InvalidRoute` when the first path segment
  is a `:param` whose argument encodes to `_noon`, because `matchRoute`
  answers `404` for that URL. Query values are unaffected.

### 1.3 Unit `enum` kebab-case wire names

For any unit `enum` used as a route path or query parameter, each variant's
ASCII `TypeIdent` name maps to its canonical wire name by `to_kebab_case`:

- Walk the bytes `b[0..n]` of the variant name:
  - If `b[i]` is ASCII uppercase (`'A'..='Z'`):
    - If `i > 0` and `b[i - 1]` is ASCII lowercase (`'a'..='z'`) or digit
      (`'0'..='9'`), emit `'-'`.
    - Emit `b[i] + 32` (ASCII lowercase).
  - Otherwise emit `b[i]`.

Examples: `FeedTab::Global` → `"global"`, `FeedTab::Following` → `"following"`,
`SortBy::MostRecent` → `"most-recent"`, `HttpStatus` → `"http-status"`,
`HTTPStatus` → `"httpstatus"` (consecutive uppercase runs stay grouped).

If two variants of a route-parameter unit `enum` produce the same kebab-case
wire name, the compiler rejects the route parameter:

```
error: enum `<Enum>` variants `<A>` and `<B>` share URL wire name `<wire>`
  --> ...
   |   ^^^^^^^ rename one variant so their kebab-case names differ
```

### 1.4 Exact `QueryCodec` wire grammar

Shared identically by `proofs/Noon/QueryCodec.lean`, `src/query_codec.rs`, and
`runtime/core.mjs`:

1. **Percent-encoding (`percentEncode`):**
   - Input: UTF-8 byte sequence (in JS, a string that fails
     `s.isWellFormed()` throws `NoonTrap("InvalidRoute")`, which is unreachable
     for Noon `String` values because they are well-formed; well-formed strings
     encode via `TextEncoder`).
   - Bytes in RFC 3986 unreserved set (`'A'..='Z'`, `'a'..='z'`, `'0'..='9'`,
     `'-'`, `'_'`, `'.'`, `'~'`) emit as-is.
   - Every other byte `b` emits `'%'`, uppercase hex digit `(b >> 4)`,
     uppercase hex digit `(b & 0x0f)`.
   - Notice `' '` encodes as `%20`, `'+'` encodes as `%2B`, `'&'` as `%26`,
     `'='` as `%3D`, `'#'` as `%23`, `'?'` as `%3F`, `'/'` as `%2F`, `'\\'` as
     `%5C`.
2. **Percent-decoding (`percentDecode`):**
   - Input: UTF-8 bytes of a raw query key or value (in JS, check
     `s.isWellFormed()` and convert to UTF-8 bytes via `TextEncoder` before
     byte-level decoding, so raw non-ASCII text in an HTTP request target or
     in `payload.path` decodes identically to Lean/Rust byte lists).
   - `'+'` decodes to ASCII space `0x20` (WHATWG `application/x-www-form-urlencoded`
     compatibility; lossless with `percentEncode` because `percentEncode`
     always encodes `'+'` as `%2B`).
   - `'%'` followed by two ASCII hex digits (`0-9`, `a-f`, `A-F`) decodes to
     the corresponding byte; truncated `'%'` or non-hex digits fail decoding
     (`None`).
   - Any other byte passes through as-is.
   - After byte decoding, validate strict UTF-8 (no overlong encodings, no
     surrogates `U+D800..U+DFFF`, no code points `> U+10FFFF`) and reject any
     decoded NUL byte (`0x00`). Failure returns `None`.
3. **Splitting raw query string (`splitQueryPairs`):**
   - Strip a single leading `'?'` if present. If empty, return `[]`.
   - Split on `'&'`, skipping empty segments (e.g., `""`, `"a=1&&b=2"`).
   - For each non-empty segment, split at the **first** `'='`:
     - If `'='` is present: `(rawKey, rawVal)`.
     - If `'='` is absent: `(rawKey, "")`.
   - Decode `rawKey` with `percentDecode`. Pairs with undecodable keys are
     ignored.
4. **Parsing a route's query schema (`parseQuery(schema, rawQuery)`):**
   - For each declared parameter `p` in `schema`:
     - Find the **first** pair in `splitQueryPairs(rawQuery)` whose decoded key
       equals `p.name`.
     - If no pair matches: return `p.default`.
     - Otherwise decode `rawVal` with `percentDecode`. If decoding fails:
       return `p.default`.
     - Parse the decoded UTF-8 string according to `p.ty` (Section 1.2). If
       parsing fails: return `p.default`.
   - Unknown keys and extra duplicate keys after the first match are ignored.
   - `parseQuery` is **total** on all byte/string inputs.
5. **Formatting a route's query schema (`formatQuery(schema, values)`):**
   - Iterate `schema` in **declared `?` order**.
   - For each parameter `p` with value `v`:
     - If `v == p.default`, skip `p`.
     - Otherwise emit `percentEncode(p.name) + "=" + percentEncode(encodeScalar(p.ty, v))`
       (since `p.name` is `[a-z][a-z0-9_]*`, `percentEncode(p.name) == p.name`).
   - Join emitted segments with `'&'`. If empty, return `""`; otherwise prepend
     `'?'`.

### 1.5 `Routes::ViewName` construction

- Path parameters remain **required** named arguments.
- Query parameters are **optional** named arguments; any omitted query
  parameter takes its declared route default.
- For a route with **zero path parameters** and one or more query parameters
  (such as `route "/?feed&page" to HomePage(...) {}`):
  - Bare `Routes::HomePage` (no parentheses) is valid and uses all defaults
    (evaluating to `"/"`).
  - `Routes::HomePage()` (empty parentheses) remains a compile error
    (`empty_parens_variant_diag`:
    `` empty `()` is not allowed on unit variant `Routes::HomePage` ``).
  - `Routes::HomePage(feed: FeedTab::Following)` and
    `Routes::HomePage(feed: FeedTab::Following, page: 2)` pass named query
    arguments and format via `formatQuery`.
- For a route with at least one path parameter (such as `route "/tag/:tag?page"
  to TagPage(tag: String, page: Int = 1) {}`):
  - `Routes::TagPage(tag: "rust")` omits `page` (defaults to `1`, produces
    `"/tag/rust"`).
  - `Routes::TagPage(tag: "rust", page: 2)` produces `"/tag/rust?page=2"`.
  - Unknown or duplicate named arguments fail with existing named-call
    diagnostics.
- **NIR lowering, compile-time interpreter, and JS emitter parity:**
  Update `src/nir_lower.rs`, `src/nir_interp.rs` (`Op::RouteUrl`), and
  `src/emit/js.rs` (`emit_routes`, `__matchRoute`) together so all three:
  1. operate strictly on `path_part` (never embedding `?query` into the last
     path segment),
  2. format `Int`/`Bool`/unit `enum` path arguments via `QueryCodec`'s
     canonical scalar encoder and RFC 3986 `percentEncode` (never
     `encodeURIComponent`), and
  3. fill omitted optional query arguments with their declared constant
     defaults and append `formatQuery(schema, queryVals)` identically in Rust
     (`src/query_codec.rs`) and JS (`runtime/core.mjs`).

### 1.6 Runtime URL handling, `__checkPath`, and `init.path`

- **One request-target check.** `matchRoute(target)` (exported; it takes
  path plus query) is the only function that turns a request target into a
  route, and it applies every target rule itself. Page `GET`s
  (`runtime/server_host.mjs`), mutation and server-action envelopes
  (`__checkEnvelope`), reply frames (`__replyFrames`), and the drive oracle
  (`src/emit/oracle.rs`) all pass it the target exactly as received, so no
  caller can reach a route by a path another caller rejects. In order:
  1. **Target form.** `target` is a string that starts with `/` and not
     `//`, is well-formed, contains no `#` and no C0, DEL, or C1 control
     character (`__TARGET_FORBIDDEN_RE = /[#\u0000-\u001f\u007f-\u009f]/`),
     and is at most 2048 UTF-8 bytes. Otherwise the result is
     `{ badRequest: true }`. A target starting with `//` is scheme-relative
     in WHATWG `URL` (host `tag` for `//tag/rust`), so it is never treated
     as a path.
  2. Splits `target` at the first `'?'` into `pathname` and `rawQuery`.
  3. **Path segments.** Splits `pathname` on `'/'`, drops empty segments,
     and decodes every segment as `0.10` decodes a `:param` segment
     (percent-decoding with `'+'` kept as `'+'`, well-formed UTF-8, no NUL).
     A segment that fails, or that decodes to `.` or `..`, gives
     `{ badRequest: true }`.
  4. **Reserved prefix.** When the first decoded segment is `_noon`, the
     result is `null`.
  5. **Shape.** Takes the first route in specificity order whose shape
     matches the segments (static segments compare with the segment text,
     as in `0.10`). No match gives `null`.
  6. **Typed segments.** Parses each `Int`, `Bool`, and unit `enum` `:param`
     segment with the `QueryCodec` scalar parser. A segment that does not
     parse gives `null` (HTTP `404`), and no other route is tried.
  7. Parses declared query parameters using `parseQuery(routeSchema, rawQuery)`
     into `matched.params`.
  8. Reconstructs `matched.canonicalPath` as the canonical path (`"/"` or
     `"/" + canonicalSegs.join("/")`, where each `:param` segment is encoded via
     `percentEncode(encodeScalar(p.ty, matched.params[p.name]))`) plus
     `formatQuery(routeSchema, matched.params)`—guaranteeing
     `matched.canonicalPath === Routes::<View>(...matched.params)` and never
     preserving uncanonical slashes (`/tag//%72ust/` → `"/tag/rust"`).
- `src/emit/js.rs`: `__checkPath(p)` accepts `null` or a string for which
  `matchRoute(p)` is not `{ badRequest: true }`, replacing
  `__PATH_FORBIDDEN_RE` (which rejected `?`). A mutation or server-action
  envelope whose `path` fails is answered `400` before the mutation or
  action runs, and envelopes accept canonical query strings.
- `runtime/server_host.mjs`:
  - Uses the request target as received (`req.url`) and no longer resolves
    it with WHATWG `URL`, so neither a scheme-relative `//x/y` nor a dot
    segment is rewritten into another path. The text before the first `?`
    selects `/_noon/` assets and endpoints by exact match; every other `GET`
    passes the whole target to `app.matchRoute(...)`.
  - Passes `matched.canonicalPath` to `snapshotJson(...)` and
    `notFoundInitJson(...)`, so `init.path` always carries the canonical
    path+query (with unknown/malformed query keys and redundant slashes
    stripped).
- `src/emit/oracle.rs`:
  - `serverDerives` passes the client's path (`c.path`) to
    `app.matchRoute(...)` unchanged, instead of its WHATWG `URL` pathname.
  - Adds `"path"` to `__INSPECT_CMDS`.
- `runtime/driver.mjs`:
  - `connectPath` updates both `client.path = init.path ?? client.path` and
    `client.session.path = client.path` so `mutate`/`action` envelopes,
    `assert ssr_parity`, and `path <client>` all observe the route's canonical
    path+query.
  - Add a `path <client>` drive command printing
    `path <client> -> <canonical_path>`.
- **Run-time parameter values.** `matchRoute` stores every decoded parameter
  in its Noon run-time form, which is also its wire form (`docs/runtime.md`
  §Wire): `Int` as a number, `Bool` as `true`/`false`, a unit `enum` as its
  variant name (`"Following"`, never the URL wire name), `String` and `Id<E>`
  as strings, and `Option<T>` as `null` or the value. `snap.params` and
  `init.params` carry the same values.
- **Missing parameters.** `mountRoute` and `viewFlush`
  (`runtime/client_view.mjs`) treat a parameter as missing only when it has a
  `table` (an `entity` or `scope` parameter) whose row is absent. A `null`
  `Option` parameter is a value, so `/search` (with `author: Option<String> =
  None`) adopts its SSR markup and runs its handlers.

---

## 2. Conditional route auth guards

### 2.1 Syntax and semantics

Extend `when Route::Unauthenticated` and `when Route::Authenticated` with an
optional `if <BoolExpr>` guard:

```
route "/?feed&page" to HomePage(
  feed: FeedTab = FeedTab::Global,
  page: Int = 1,
) {
  when Route::Unauthenticated if feed == FeedTab::Following {
    goto Routes::Login
  }
}
```

**Static rules:**

- Syntax:
  ```text
  when Route::Unauthenticated [if <BoolExpr>] { goto <RouteTarget> }
  when Route::Authenticated   [if <BoolExpr>] { goto <RouteTarget> }
  ```
- Requires `auth <UserEntity>` (existing diagnostic
  `` route auth redirect requires an `auth <UserEntity>` declaration ``).
- A route may carry one gate of each kind. The `0.10` diagnostic
  `` route cannot declare both `when Route::Unauthenticated` and `when Route::Authenticated` ``
  is removed. `RouteInfo.auth_gate: Option<RouteAuthGateInfo>` becomes
  `unauth_gate` and `auth_gate` (each an `Option`, each with an optional
  `cond`). `docs/language.md` §`route` changes "at most one auth overlay" to
  "at most one of each kind".
  - A duplicate gate of one kind keeps the existing
    `` duplicate `when Route::Unauthenticated` overlay on `route` `` /
    `` duplicate `when Route::Authenticated` overlay on `route` ``
    diagnostics.
  - Both gates present with **neither** having `if <BoolExpr>`:
    `` route has both unconditional auth gates and can never be reached ``
    (label: `` add `if <cond>` to at least one gate, or remove one ``).
- **Guard expressions.** `<BoolExpr>` must be a *guard expression*: it
  typechecks to `Bool` and is built only from
  - non-`Entity`, non-`Scope` route parameters (path and query),
  - top-level scalar `const`s,
  - `Bool`/`Int`/`String` literals, unary `-`/`!`, unit `enum` variants,
    `None`, `Some(<guard expression>)`,
  - comparisons `==`, `!=`, `<`, `<=`, `>`, `>=` and boolean operators `&&`,
    `||`.

  Explicitly rejected inside route guard conditions:
  - `Entity` / `Scope` route parameters (the guard executes *before* any DB
    query or hoisted entity lookup):
    `` route auth guard cannot reference entity or scope parameter `<name>` ``
    (label: `` auth guards run before database queries ``)
  - `Viewer.current()` / `Viewer.required()`, database queries, `client`
    resources, `Instant.now()`, `server` data, function calls, or mutations:
    `` route auth guard must be a pure expression over route parameters and constants ``

  A guard expression is evaluated on the parsed parameters (`matched.params`,
  with omitted or malformed query values at their defaults), so it sees exactly
  the values the view receives.
- **`goto <RouteTarget>` restrictions:**
  - Must be a `Routes::<View>` target whose path parameters are empty (0 path
    parameters) and whose optional query arguments (if any) are compile-time
    constants (matching Section 1.2 constant rules)—e.g. `goto Routes::Login`,
    `goto Routes::HomePage`, or `goto Routes::HomePage(feed: FeedTab::Global)`.
- **Static redirect cycle detection.** For each gate `G` of kind `K` on route
  `R`: let `s0 = (target_route, target_params)` with omitted query parameters
  at their defaults, and `visited = {s0}`. Repeat: let `G'` be the kind-`K`
  gate on the current state's route. Stop if there is none or its condition
  evaluates to `false` on the state's params (all are constants, so evaluation
  is total). Otherwise let `s'` be `G'`'s target state; if `s' ∈ visited`,
  report `` redirect cycle detected on route `<R>` `` at `G` (label:
  `` break the cycle so auth redirects terminate at an unredirected route ``);
  else insert `s'` and continue. `R`'s own gate is checked when the walk
  reaches `R`, like any other route. The walk ends because the state set is
  finite.

### 2.2 Evaluation order

On every route request (`GET <url>` HTML or snapshot JSON) and every
`__replyFrames(path)` check:

1. Match the request target with `matchRoute` (Section 1.6), the one check
   page requests, envelopes, and reply frames share. On a page request,
   `null` → `404` and `badRequest` → `400`. In a reply, `null` gives no
   route frames (an envelope whose `path` is `badRequest` was already
   answered `400` before the write ran).
2. Resolve session viewer (`__viewer`, `null` when unauthenticated).
3. Evaluate `checkRouteAuthGate(matched, __viewer)`. `server.mjs` always
   exports it, and `runtime/server_host.mjs`, `__replyFrames`, and the drive
   oracle call it unconditionally (`createServerHandler` throws at startup
   when `app.checkRouteAuthGate` is not a function, so no route is ever
   served ungated):
   - If `__viewer === null` and the route has an `Unauthenticated` gate whose
     condition holds (or is unconditional) → return redirect target (`302` for
     HTML, `{ status: "redirect", location }` for snapshot JSON) **before**
     hoisted entity guards and **before** any slice SQL executes.
   - If `__viewer !== null` and the route has an `Authenticated` gate whose
     condition holds (or is unconditional) → return redirect target before any
     hoisted entity guards or slice SQL.
4. Only when no gate triggers: open the read transaction, run hoisted entity
   guards (`not_found`), and execute the route's active SQL slices.

A gate decides navigation; it is not what confines data. Every slice that
reads viewer-specific rows is still guarded by its own `BranchCond`
(`ViewerPresent`, Section 5.2) and filtered by read policies, so a request the
gate lets through sees only what the viewer may read.

---

## 3. Correlated SQL `EXISTS` / `NOT EXISTS` pushdown

### 3.1 Language surface and pushdown rules

Relational `.where` already permits nested `Table.all().where { ... }.any?()`
in the typechecker (`src/check/expr.rs:6369-6372`). Spec 0011 pushes these
correlated `.any?()` predicates directly to SQLite `EXISTS` / `NOT EXISTS` in
route slices and server-side SQL-lowered queries. Conduit's feeds use them
directly and through a second level of nesting:

```
query ArticlesByTag(tag: String, offset: Int, limit: Int) -> [Article] {
  Article.all()
    .where { a => ArticleTag.all().where { t => t.article == a.id && t.tag == tag }.any?() }
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}

query ArticlesByAuthor(username: String, offset: Int, limit: Int) -> [Article] {
  Article.all()
    .where { a => User.all().where { u => u.id == a.author && u.username == username }.any?() }
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}

query ArticlesFavoritedBy(username: String, offset: Int, limit: Int) -> [Article] {
  Article.all()
    .where { a =>
      Favorite.all().where { f =>
        f.article == a.id
          && User.all().where { u => u.id == f.user && u.username == username }.any?()
      }.any?()
    }
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}
```

**Exact SQL pushdown (`src/sql_pred.rs` and `src/sqlterm.rs`):**

Extend `sql_pred::SqlPred` and `sqlterm::Pred` with two NULL-safe constructors
(retaining De Morgan `negate_pred` for all other predicates—never emitting raw
SQL `NOT (...)` over 3-valued nullable comparisons):

- `CmpCol { lhs_src: usize, lhs_col: String, op: SqlCmpOp, rhs_src: usize, rhs_col: String }`
  (`op` maps to `policy_sql::CmpOp` in `sqlterm`):
  column-to-column comparison across correlated source scopes (e.g.,
  `e1."followed" = t."author"`).
  - Equality/inequality uses `IS` / `IS NOT` whenever either column has type
    `Option<T>`, and `=` / `!=` only when both columns are non-null (matching
    Noon's `None == None` = `true`, `None != Some(x)` = `true` semantics).
  - Ordered comparisons (`<`, `<=`, `>`, `>=`) require both columns to be
    non-`Option` (matching existing `SqlPred::Cmp`; nullable order comparisons
    do not lower).
- `Exists { table: TableRef, pred: Box<SqlPred>, policy: Option<sqlterm::B>, negated: bool }`:
  correlated `EXISTS (SELECT 1 FROM "<tbl>" AS e<N> WHERE <pred> [AND <policy>] LIMIT 1)`
  or `NOT EXISTS (...)` when `negated == true`. Because SQLite `EXISTS` /
  `NOT EXISTS` is strictly 2-valued (never `UNKNOWN`), `negated = true` is
  NULL-safe and integrates with `negate_pred` (negating `Exists` flips
  `negated`).

In `sqlterm::Pred::Exists { tbl, pred, policy: B, negated: bool }`:
- `policy = B::Tt` omits `AND <policy>`. In server-authority statements
  (`server action`, `server function`, `seed`) it carries `Label::Plain`. In
  policy-checked route slices it occurs only when
  `Translator::question(inner_tref, PolicyAction::Read)` simplifies to
  `SqlB::True` (an inner table whose read policy is an unconditional
  `allow [Action::Read] for Public`), and it carries `Label::Question(q)`,
  checked by `Slot.ok` like any other inner policy.
- In policy-checked statements (route slices), `policy` is the lowered `B`
  produced by
  `policy_sql::Translator::new(tir).question(inner_tref, PolicyAction::Read)`
  and printed with
  `RCtx { subj: Some(Alias::E(e_idx)), viewer: None, viewer_id: <as for the outer policy parts>, locals: vec![] }`
  using the threaded `next_p` alias counter.

**Alias namespace isolation:**

- Relational `EXISTS` subqueries allocate aliases from `Alias.e (n : Nat)`
  (`e1`, `e2`, ...), strictly disjoint from policy `EXISTS` aliases (`p1`,
  `p2`, ...).
- When printing `SqlPred.exists`, both `nextE` (for nested relational `eN`) and
  `nextP` (for any `SqlB.exist` `pN` inside the inner table's read policy `pol`)
  are threaded in exact SQL text order. `nextE` is a monotonic text-order
  counter (`SqlPred.eCount`, mirroring `SqlB.existsCount`), so sibling
  `EXISTS (...) AND EXISTS (...)` print `e1` and `e2` and an alias is never
  reused within a statement. `WherePart.existsCount` sums all
  `pol.existsCount` inside `SqlPred.exists` so inner policy `pN` aliases never
  collide with outer `WherePart.policy` or `Proj` `pN` aliases. Existing
  programs without `SqlPred.exists` keep identical SQL and Lean certificates.

**Inner read policy enforcement (security invariant):**

- Whenever `extract_sql_pred` lowers `InnerTable.all().where { inner => ... }.any?()`
  into `SqlPred::Exists`:
  1. `InnerTable` must be a `synced` table inside a synced `query` (or
     `synced`/`server` inside a `server action`/`server function` query,
     matching existing visibility rules).
  2. In every policy-checked statement (route slices), the compiler lowers
     `InnerTable`'s read policy via
     `policy_sql::Translator::new(tir).question(inner_tref, PolicyAction::Read)`
     and conjoins it inside the `EXISTS` subquery.
  3. If `InnerTable`'s read policy cannot lower cleanly to SQL (`policy_fallback`),
     or if the inner `.where` contains a non-SQL expression, `extract_sql_pred`
     returns `(SqlPred::True, false)` (a JS residual), never dropping the inner
     table's read policy. In a route query call, a residual makes the call
     ineligible as a `Query` slice, which is a compile error (Section 5.3).
  4. **Source addressing.** Inside an `EXISTS`, the sources are the outer
     `SELECT`'s sources followed by one source per enclosing `EXISTS`,
     outermost first. The `k`-th enclosing `EXISTS` row has index
     `outer_sources + k − 1`, so `e1` of a single-table query is source `1`.
     Every `SqlPred` atom gains a `src: usize` (`0` everywhere outside
     `EXISTS`, which leaves existing SQL and certificates unchanged).
     `extract_sql_pred` resolves a row variable to its source by scope, and
     `CmpCol` names both sides' sources. In Lean, `SqlPred.eval` of
     `exists tbl p b neg` evaluates `p` over `srcs ++ [r]` for each
     `r ∈ db tbl`. Supported atoms inside `EXISTS` are column comparisons with
     values, `CmpCol`, `IsNull`, `In`, `BoolCol`, and nested `EXISTS`.
     `HasTag`/`HasComp` on any `EXISTS` row, and any atom that cannot be
     addressed, give `(SqlPred::True, false)`.
  5. **Scoped inner tables.** `InnerTable.in(scope).where { inner => ... }.any?()`
     lowers to `SqlPred::Exists` with `eN."_scope" = <scope>` conjoined to
     the inner predicate, as `src/policy_sql.rs` and `src/emit/lean.rs`
     already lower a scoped `.any?()` inside a policy. The scope filter is
     part of `pred`, not of the policy: the inner table's full read policy,
     including what it inherits from its scope, is still lowered by
     `Translator::question` and conjoined exactly as for an unscoped inner
     table.

**`Viewer.current()` SQL bind propagation:**

- Extend `SqlVal` with `ViewerId` and `ViewerCol(String)` (and `SubstVal` with
  `Viewer`):
  - Inside `if Some(me) = Viewer.current() { ... }` and `match Viewer.current()
    { Some(me) { ... } None { ... } }`, `RouteCollector` binds `me` to
    `SubstVal::Viewer` (so `me.id` evaluates to `SqlVal::ViewerId`, and
    `me.<non_server_col>` evaluates to `SqlVal::ViewerCol(col)`).
  - Direct `Viewer.required().id` inside server-side queries likewise evaluates
    to `SqlVal::ViewerId`.
  - `ViewerId` binds `__viewer.id` on both server and client.
    `ViewerCol(col)` binds `JsEmitter::sql_bind_expr(ty, "__viewer.user.<col>")`
    in server SQL (`loadRouteSnapshot`, `__reply_<View>`), where `__viewer`
    is the `resolveViewer` record, and `viewer.<col>` in the client and SSR
    `__WIRE` key builders, where `viewer` is the projected user row. Both
    are guarded by `ViewerPresent` in `branch_conds`, so `__viewer` is
    non-null whenever the query runs. `v08_route_statements_match_plan`
    (`src/emit/lean.rs`) verifies that every `SqlVal::ViewerCol(col)` in a
    route slice's `SliceBind::Where` binds names a column in `viewer_wire`,
    as it already does for `Bind::ViewerCol`.

**In-store evaluator reactivity (`src/emit/js.rs`):**

The client and SSR in-store evaluator stays correct wherever it evaluates a
nested `.any?()` chain (route loads push every such chain to SQL once Section
5.3 applies):

1. `emit_client_relational_derive_spec` walks nested `.any?()` chains inside
   `RelStage::Where`, adds all referenced inner tables to `extraTables`, and
   sets `needs_full = true` on non-SQL paths.
2. `can_incremental_count` (`src/emit/js.rs:598`) is set to `false` whenever
   any `.where` stage contains a nested `.any?()`, routing `.count()` derives
   through `emit_client_relational_derive_spec` (with `extraTables` and
   `fullRecompute: true`) rather than `evalRelationalCountDerive`, which only
   subscribes to `sourceTable`.

---

## 4. `.distinct()` on relational `.select` chains and 1-field named tuples

### 4.1 1-field named tuples and `.distinct()` syntax

Relax named tuple types and expressions (`src/check/mod.rs:1540`,
`src/check/expr.rs:2967`, `docs/language.md:180`) from requiring `>= 2` fields
to requiring `>= 1` field (`(tag: String)` is syntactically unambiguous from
parenthesized `(expr)` because of the field label `tag:`), allowing 1-column
`.select` queries like `query PopularTags() -> [(tag: String)]` to be typed and
passed cleanly across views and functions.

Add `.distinct()` as a zero-argument relational query combinator:

```
query PopularTags() -> [(tag: String)] {
  ArticleTag.all()
    .select { t => (tag: t.tag) }
    .distinct()
    .order { row => row.tag }
}
```

`PopularTags` returns every distinct tag in sorted order, as Conduit's
`GET /api/tags` does.

**Static rules (`src/check/expr.rs`):**

1. `.distinct()` takes no arguments and no block:
   - Missing `()` (`.distinct` field access):
     `` missing `()` on call to `.distinct` `` (label:
     `` add `()` to call `.distinct()` ``)
   - Arguments or block passed: `` `.distinct()` takes no arguments ``
2. `.distinct()` must immediately follow `.select`:
   - Without preceding `.select` (or with stages between `.select` and
     `.distinct()`): `` `.distinct()` must immediately follow `.select` ``
     (label: `` project columns first with `.select { r => (col: r.col) }.distinct()` ``)
   - Duplicate `.distinct()`: `` duplicate `.distinct()` in query chain ``
3. `.distinct()` requires a table root (`Table.all(...)` or `Table.in(...)`),
   not an upstream `query`:
   `` `.distinct()` requires a table root `` (label:
   `` start the chain at `Table.all()` or `Table.in(scope)` ``)
4. When `.distinct()` is present, `.order`, `.then_order`, `.offset`, and
   `.limit` must appear **after** `.distinct()`, not before `.select`:
   - Preceded by `.order`/`.offset`/`.limit`:
     `` `.distinct()` requires `.order`, `.offset`, and `.limit` to follow `.distinct()` ``
     (label: `` move `.order` / `.offset` / `.limit` after `.distinct()` ``)
   - Preceded by `.join`:
     `` `.distinct()` is only supported on single-table queries ``
5. Every field in `.select { row => (k1: expr1, ...) }` before `.distinct()`
   must be a direct column reference `row.col` (no computed expressions):
   - Non-column projection:
     `` `.distinct()` requires `.select` fields to project columns directly ``
     (label: `` project a column directly, e.g. `(tag: t.tag)` ``)

   Which columns a query may read is decided by the existing visibility and
   confinement rules, not by `.distinct()`: they reject `server` tables and
   `server` columns in synced queries and views, and allow them in
   `server action`, `server function`, and `seed`, where `.distinct()` over
   a `server` column is valid.
6. Stages after `.distinct()`:
   - Allowed in standard order: `.order[(desc:, nulls:)] { row => row.<field> }`
     / `.then_order[...]` → `.offset(n)` → `.limit(m)` → `.first()`.
   - Because `.order` operates on the projected tuple `row`, every sort key is
     a projected column, so the order is deterministic in SQLite and Lean.
   - Forbidden stages after `.distinct()`:
     - `` `.where` cannot follow `.distinct()` ``
     - `` `.join` cannot follow `.distinct()` ``
     - `` `.select` cannot follow `.distinct()` ``
     - `` `.count()` cannot follow `.distinct()` ``
     - `` `.any?()` cannot follow `.distinct()` ``
7. Replace the four stale block-syntax relational chain diagnostics in
   `src/check/expr.rs` (`6353`, `6409`, `6539`, `6786`) with
   `` `.where` requires a `{ row => <Bool> }` block ``,
   `` `.join(Table)` requires a `{ left, right => <Bool> }` block ``,
   `` `.<order|then_order>` requires a `{ row => <key> }` block ``, and
   `` `.select` requires a `{ row => (field: expr, ...) }` block ``.

### 4.2 Semantics (SQLite, server-side queries, JS, and Lean)

- In SQLite:
  `SELECT DISTINCT t."<col1>" AS "<k1>", ... FROM "<tbl>" AS t [WHERE <pred> [AND <policy>]] ORDER BY ... [LIMIT ? [OFFSET ?]]`.
- Each `.order { row => row.<field> }` maps the projected tuple field `<field>`
  back to its underlying table column `t."<col>"` in SQL `ORDER BY` (handling
  aliased projections such as `.select { t => (label: t.tag) }.distinct()
  .order { row => row.label }`).
- **Deterministic tie-breaking:** append any unmentioned projected columns in
  declaration order as `ASC` tie-breakers, emitting `COLLATE BINARY` **only**
  on text-family columns (`String`, `OrderKey`, `Id`, unit `enum`) and
  `NULLS LAST` on `Option<T>` columns (matching `src/emit/js.rs:1684-1705`).
- **Server-side SQL-lowered queries (`emit_server_sql_lowered_query` in
  `src/emit/js.rs`):** when a `.distinct()` query runs inside a `server action`,
  `server function`, or `seed`, emit `SELECT DISTINCT t."<col>" AS "<k>", ...`
  directly, map `.order` tuple fields to underlying table columns, append
  projected-column tie-breakers (never `id_order_key()`), and skip the JS
  `.map(...)` wrapper.
- Deduplication equality matches SQLite `DISTINCT`: `NULL` equals `NULL`, text
  compares by bytes, and `-0.0` equals `0.0` (`Val.same` in Lean). The JS
  in-store evaluator dedups by `JSON.stringify` of the projected tuple after
  `-0` → `0` normalization, keeping the first occurrence.

---

## 5. SQL-pushed paginated and branch-conditional route slices

### 5.1 `RouteBindExpr` for `.offset(...)` and `.limit(...)`

Keep `query` declarations single-expression (one relational chain, matching
`docs/language.md:385`), and extend route-slice bind analysis (`src/sql_pred.rs`
& `src/rir.rs`) with `RouteBindExpr` so pure `Int` expressions over route
parameters, `const`s, and view-local `=` bindings push into SQL binds:

- Allowed `RouteBindExpr` forms:
  - `Int` literal, unary `-`,
  - `Int`-typed route path or query parameter,
  - `Int`-typed top-level `const`,
  - checked 53-bit arithmetic `+`, `-`, `*` (`intAdd`/`intSub`/`intMul` in
    `runtime/core.mjs`),
  - conditional `if <guard expression> { <RouteBindExpr> } [else if <guard expression> { <RouteBindExpr> }]* else { <RouteBindExpr> }`
    (guard expressions as in Section 2.1, e.g., `if page < 1 { 1 } else if
    page > MAX_PAGE { MAX_PAGE } else { page }`),
  - an immutable view-local `=` binding whose right side is a `RouteBindExpr`
    (propagated by `RouteCollector`),
  - a parenthesized `RouteBindExpr`, which unwraps to its contents
    (`(safe_page - 1) * PAGE_SIZE`).

  Arithmetic appears only in the arms of a conditional, never in its
  conditions: a condition is a guard expression, which compares parameters,
  constants, and literals directly.
- **Representation.** A `RouteBindExpr` is `SqlVal::Computed(Box<RouteBindExpr>)`
  with a canonical `canon_key` (its printed form), so it enters the
  `RouteCollector` `visited` key like any other `SqlVal`. It may bind any `Int`
  position a `SqlVal` may: `LIMIT`, `OFFSET`, and `.where` comparisons.
  `loadRouteSnapshot`, `__replyFrames`, and the `__WIRE` `query` key builder
  evaluate it from `matched.params` (or `params`) with the same
  `intAdd`/`intSub`/`intMul` helpers.
- **Run-time traps.** Evaluating a `RouteBindExpr` enforces Noon's existing
  `Int` traps (`IntOverflow`, `InvalidOffset` on `offset < 0`, `InvalidLimit`
  on `limit < 0`), surfacing as a deterministic server error (HTTP `500`,
  matching existing `server_host.mjs` trap behavior). A route that multiplies
  an untrusted query `Int` clamps both bounds first (as `1..=MAX_PAGE` in the
  motivating example). When `OFFSET` is present without `LIMIT`, SQLite
  receives `LIMIT -1 OFFSET ?` (already modeled by `Lim.lit (-1)` in
  `proofs/Noon/Select.lean`).

### 5.2 Branch-conditional slice collection (`BranchCond`)

`BranchCond` applies only to `Query` and `Count` slices; `Rows` slices merge
consumers across branches and always run. A condition is *static* when it is a
guard expression (Section 2.1) over route parameters and `const`s, a `match` on
a route parameter of unit `enum`, `Bool`, or `Option` type, an
`if Some(x) = <param>` on an `Option` route parameter, or `Viewer.current()`
presence. Any other `if`/`match` pushes nothing, so slices
under it stay unconditional.

When `RouteCollector` (`src/rir.rs`) walks a route's view tree:

- Maintain a stack of active static branch conditions `branch_conds: Vec<BranchCond>`:
  - `match <param>` (e.g. `match feed { FeedTab::Global { ... }
    FeedTab::Following { ... } }`): each arm pushes the disjunction of
    `param == <pattern>` over the arm's `arm.patterns` (an arm such as
    `FeedTab::A | FeedTab::B` has several); `Some(_)` and `Some(x)` push
    `param != None`. A `_` arm (or the `else` block) pushes the conjunction
    of `!=` against every earlier arm's patterns. When `<param>` resolves to
    an `Option<T>` `SqlVal::RouteParam` and an arm matches `Some(x)`, that
    arm's `SubstEnv` also binds `x` to
    `SubstVal::Sql(SqlVal::RouteParam { param_name, col: None, ty: T })`:
    the unwrapped parameter, non-null under the arm's `param != None`
    condition. (`shadow_pattern` binds `SubstVal::Dynamic` for every other
    payload binding, as today.)
  - `if Some(x) = <opt_param> { ... }`, when `<opt_param>` resolves to an
    `Option<T>` `SqlVal::RouteParam`, pushes `param != None` and binds `x`
    the same way. So `match tag { Some(t) { ArticlesByTag(tag: t, ...) }
    None { GlobalArticles(...) } }` loads both calls as `Query` slices.
  - `if c1 { ... } else if c2 { ... } else { ... }` with static conditions:
    the arms push `c1`, `!c1 && c2`, and `!c1 && !c2`.
  - `if Some(me) = Viewer.current() { ... }` pushes `ViewerPresent` and binds
    `me -> SubstVal::Viewer`. `match Viewer.current() { Some(me) { ... } None
    { ... } }` pushes `ViewerPresent` (binding `me`) in the `Some` arm and
    `ViewerAbsent` in the `None` arm. A `_` arm after `Some(me)` pushes
    `ViewerAbsent`.
- **Shared-view / shared-derive cycle guard:** `RouteCollector`'s `visited`
  memoization key includes the active `branch_conds` (keeping an active-call-
  stack cycle guard), so calling the same child view or derive in multiple
  branches visits every reachable branch and coalesces the slice's
  `branch_conds` as a disjunction (`OR`; simplified to unconditional if always
  reachable).
- On `loadRouteSnapshot` and `__reply_<View>`, a `Query` or `Count` slice's
  `branch_conds` are evaluated from `matched.params` and `__viewer`
  **before** its SQL statement is prepared or run. When they are false:
  - `loadRouteSnapshot` skips the statement (`0` statements executed) and
    writes `null` at that slice's positional slot in `snap.slices`.
  - `__reply_<View>` skips the slice entirely: no `__txWrote` check, no
    statement, and no frame. A reply runs on the writer's route with fixed
    `matched.params` and an unchanged viewer (`__replyFrames` is not called
    when the session changed), so a slice inactive at load stays inactive in
    every reply and its client slot stays `null`.

### 5.3 `RouteSliceKind::Query` (per-query-call SQL-pushed slice)

Add `RouteSliceKind::Query` alongside `Rows` and `Count` in `src/rir.rs`. A
*route query call* is a call of a `query` that `RouteCollector` reaches from a
route's view, directly or through a `derive`.

- **When a route query call becomes `RouteSliceKind::Query`.** A route query
  call that uses `.limit(...)`, `.offset(...)`, `.distinct()`, or a nested
  `.any?()` in `.where` (in its own chain or in an upstream `query` it
  flattens) becomes a `RouteSliceKind::Query` slice when all of the following
  hold:
  1. Every argument resolves to a static SQL bind: a literal, a `const`, a
     route parameter, a viewer bind (`SqlVal::ViewerId`/`ViewerCol`), or a
     `RouteBindExpr`.
  2. The chain is rooted in `Table.all(...)` or `Table.in(scope)` (directly or
     through flattened upstream queries) and has no `.join`.
  3. Its `.where` predicate (including correlated `EXISTS` and inner
     policies) is exact in SQL (`exact == true`), and its `.order` keys (if
     any) are SQL-sortable columns.
  4. Its `.limit`/`.offset` arguments (if any) are `RouteBindExpr`s.
  5. The read policies of its base table and of every `EXISTS` inner table
     lower to SQL (`!policy_fallback`), and no projected tag or component has
     `member_fallback`.
  6. An upstream `query` it flattens (`RelSourceKind::Derive`) contains no
     `.limit`, `.offset`, `.select`, `.distinct`, or `.join` (matching
     `for_count` in `src/rir.rs:1080-1091`).
  7. It returns entity rows (`[E]`, or `Option<E>` via `.first()`) or a
     `.select` tuple whose fields are all direct columns (with or
     without `.distinct()`).

  A `.count()` call that uses a nested `.any?()` becomes a `Count` slice under
  conditions 1–3, 5, and 6.
- **Route query calls that cannot load as `Query` or `Count` slices.** A route
  query call that uses `.limit`, `.offset`, `.distinct()`, or a nested
  `.any?()` and fails any condition above is a compile error, never a
  table-wide fallback:
  ```
  error: `<Query>(...)` cannot load as a route slice: <reason>
    --> ...
     |   ^^^^^^^ load `<Query>` without `<feature>` and page or filter the list in the view with `.slice(a, b)` or `.filter { ... }`
  note: reached from route `<path>`
    --> ...
  ```
  `<feature>` is the first of `.offset`/`.limit`, `.distinct()`, and the nested
  `.any?()` that the query uses. `<reason>` names the first failing condition,
  in condition order:

  | Condition | `<reason>` |
  |---|---|
  | 1 | `` dynamic argument `<param>` `` |
  | 2 | `` it joins `<Table>` `` |
  | 3 | `` `.where` does not lower to SQL `` or `` `.order` key does not lower to SQL `` |
  | 4 | `` `.<limit\|offset>` argument is not a route bind expression `` |
  | 5 | `` read policy of `<T>` is decided row by row `` or `` member policy of `<Tag>` is decided row by row `` |
  | 6 | `` upstream `<Q>` has `.<limit\|offset\|select\|distinct\|join>` `` |
  | 7 | `` `.select` field `<k>` is not a direct column `` |

  Route planning (`rir::build`) returns these diagnostics, and `noon check`
  (and so every command that checks a program) runs route planning after type
  checking, reporting every failing call. A query that pages or filters a
  list the view loads in full is written that way in source: the query without
  `.offset`/`.limit` loads as a table-wide `Rows` slice, and the view applies
  `.slice(a, b)` or `.filter { ... }`. `noon plan` prints table-wide `Rows`
  slices as it does today.
- **Non-interference with `RouteSliceKind::Rows`:** A query call that becomes
  a `RouteSliceKind::Query` slice returns from `RouteCollector` before any
  reachability bookkeeping, like a `.count()` candidate. It adds no
  `RowConsumer`, and it adds neither its base table nor any `EXISTS` inner
  table to `row_reach_tables`. A table reaches a `Rows` slice only through
  some other consumer on the route. A route that only paginates `Article`
  through `GlobalArticles(offset:, limit:)` therefore emits only the
  `LIMIT ? OFFSET ?` slice and no `Article` or `Follow` `Rows` slice. When
  another consumer on the same route reads `Article` unpaginated, that `Rows`
  slice keeps its own positional slot. `Query` slice rows are never merged
  into `Rows` instances or into `decodeSlices`' `tables`.

  The post-collection fallback in `plan_route` (`src/rir.rs`), which adds
  the `direct_read_tables` of the route's reachable derives to
  `row_reach_tables`, follows the same rule. `RouteCollector` records the derives
  it reaches through a call that is not a `Query` or `Count` candidate. The
  fallback walks the route's derives from the views' calls along `deps` as
  today, but does not enter a derive the collector reached only as a
  `Query` or `Count` candidate: such a derive, and an upstream `query`
  reached only by flattening into it, adds no table. A derive the collector
  reached through any other call, or did not reach at all, adds its tables
  as today. This replaces the exclusion of `count_candidates` alone, which
  would re-add the tables of every `Query` candidate and of every upstream
  flattened into a `Query` or `Count` slice.
- **Deterministic tie-breaking:**
  - For entity-returning `Query` slices and non-distinct tuple slices, append
    `("id", Asc, None)` as the final `ORDER BY` tie-breaker (matching `Rows`
    slices).
  - For `.distinct()` `Query` slices, append unmentioned projected columns in
    declaration order per Section 4.2.
- **Derive keys and eviction:**
  - Runtime keys for `Count` and `Query` slices and for `derive_*` /
    `ssr_derive_*` are `JSON.stringify([deriveName, ...args.map(idOf)])`, which
    is injective: a `:` inside a `String` argument cannot collide, and `None`
    (`null`) differs from `Some("")` (`""`). Every `[...].join(":")` key
    builder (`src/emit/js.rs:595, 636, 642, 706, 878, 1169`,
    `src/emit/wire.rs:61`) switches to the JSON form in the same commit.
  - Every derive node records `node.params = args.length`.
    `_evictOverflowDerives` (`runtime/client_store.mjs`) treats a node as
    parameterized (evictable) when `node.params > 0` and as pinned when
    `node.params === 0`, instead of testing `k.includes(":")`, and keeps the
    cache within `maxDerives`.
  - `applyBatch` does not sweep derives after a snapshot, so subscribed
    derives survive an unchanged `refresh` snapshot. The post-snapshot
    `_sweepUnusedDerives` call is removed, together with
    `_sweepUnusedDerives` and `_pinnedDeriveKeys`, which have no other
    caller. Derives are dropped wholesale only on a session change:
    `resetAll()`, the only place that marks the change set `all`, clears
    `this.derives`. A navigation loads the new page into a fresh
    `ClientStore`.
- **Wire representation, decoding, and surgical reactivity:**
  - `snap.slices` remains a positional `Array` (`new Array(N)`). Each `Query`
    slice sits at its positional index `i` (or `null` when skipped by
    `BranchCond`).
  - An entity-returning `Query` slice is encoded like a `Rows` slice (`id`
    first, then `wire:` columns, tags, and components). A tuple slice (with or
    without `.distinct()`) is an array of its projected columns in `.select`
    order, with no `id`, and its `__WIRE` row builder returns the named tuple
    (`{ tag: c[0][i] }`).
  - `__WIRE[route][i]` for a `Query` slice is
    `{ table, cols, row, query: (params, getRow, viewer) => key, first: <bool>, tuple: <bool> }`,
    and `.count` builders take `(params, getRow, viewer)` the same way.
    `decodeSlices` (`runtime/core.mjs`) and `ClientStore.applyBatch`
    (`runtime/client_store.mjs`) decode `viewer` **before** evaluating
    `.count` and `.query` key builders, put `Query` rows only in
    `querySlices[key]` (never in `tables` or `instances`), and skip `null`
    slots (never storing `null` in `aggregates` or `querySlices`).
  - `ClientStore` stores decoded `Query` slice row arrays in
    `this.querySlices` (keyed by the JSON key) and tracks `querySliceDeltas`
    in `applyBatch` (comparing structurally so unchanged slices emit zero
    deltas).
  - Generated `ssr_derive_<Name>(__store, ...args)` checks
    `__store.hasQuerySlice(__key)` first and returns the pre-sliced array (or
    `rows[0] ?? null` when `isFirst`) directly—never double-applying
    `.offset()`, `.limit()`, or `.where()`.
  - Generated client `derive_<Name>(__store, ...args)` checks
    `if (__store.hasQuerySlice(__key)) return __store.evalQuerySliceDerive("Name", __key, isFirst)`
    which registers a `kind: "query_slice"` node in `this.derives`. When
    `querySliceDeltas` updates that key in `propagateDeltas`, the node updates
    `node.rows` in place and emits `D:<Name>`, `changedNames`, and
    `deriveDeltas`—driving surgical keyed `.each` DOM patches and downstream
    compute `derive`s identically to relational derives.
  - For a query that loads as `Query` slices, `derive_<Name>` and
    `ssr_derive_<Name>` read only `querySlices`: a key with no loaded slice
    evaluates to `[]` (`null` for `.first()`), and the query's chain is never
    evaluated over store rows.
  - `ssr_derive_<Name>` returns a `Query` slice lookup through
    `__store.memo(__key, () => ...)`, so the drive oracle sees it in
    `__lastReader.memos`. The oracle's derive check (`src/emit/oracle.rs`)
    includes `kind: "query_slice"` nodes in its client-vs-server comparison
    and skips the local incremental-vs-full check for them (a `Query` slice
    is server-authoritative), so a stale reply frame fails the drive run.
- **Reactive write maintenance (`Maintenance::Requery`):**
  - Every `RouteSliceKind::Query` receives `Maintenance::Requery { on }` where
    `on` is the union of:
    1. the query's base table,
    2. every table referenced in a correlated `EXISTS` subquery (recursively),
    3. every table referenced by read policies of the base table, any `EXISTS`
       inner table, or any joined tag/component,
    4. every joined tag/component table projected by the slice, and
    5. the `auth` user table, when the slice binds `SqlVal::ViewerCol`.
  - A `Count` slice whose pushed predicate contains `SqlPred::Exists` is not
    routed by row image. It gets `Maintenance::Requery { on }` with the same
    `on` union as a `Query` slice. Any write to a table in `on` re-runs it,
    including a write to its base table. `Count` slices without `EXISTS` keep
    their current maintenance.
  - `__replyFrames` (`src/emit/reply.rs`) considers every write in the
    transaction, not only writes in the change list. Writes to `server`
    tables, tags, and components are logged only in `__tx.w`, so
    `__replyFrames` returns `null` only when both `__tx.changes` and
    `__tx.w` are empty. When `__tx.changes` is empty, it calls
    `__reply_<View>` only when `__txWrote(__tx, routeServerDeps)` holds,
    where `routeServerDeps` is the route's tables outside the change list
    that its `read_revocation_deps` or any slice's `requery_on` names. A
    write to a `server` table that a slice's read policy reads therefore
    re-runs that slice, and an unrelated `server`-table write runs `0`
    extra statements.
  - In `__reply_<View>`, every `Query` and `Count` slice is gated on its
    `branch_conds` first (Section 5.2). An active `Query` slice, or `Count`
    slice with `SqlPred::Exists`, checks `__txWrote(__tx, on)` over **all**
    tables in `on`,
    including `s.table_name` (`Rows` slices filter `s.table_name` out and
    route base-table writes by row image), and `src/routing.rs` gives it no
    row-image routing. When `__a[k].req` holds, the slice SQL re-runs inside
    the writing transaction and the reply carries
    `{ s: no, k: null, all: slices[k] }` for a `Query` slice (its key is
    rebuilt on the client) or `{ s: no, k: __k[k], n: slices[k] }` for a
    `Count` slice.
  - `ClientStore.applyBatch` dispatches a frame on `spec.query` before the
    `Rows` `if (f.all)` branch, as it already does for `spec.count`, and
    decodes it with `specs[f.s - 1].query(this.params, getRow, curViewer)`
    into `querySlices`, so `Query` rows never enter `this.instances` or
    `this.tables`.
  - Replies carry frames only to the writer (`docs/runtime.md` §Write
    routing); another client sees a write on its next snapshot (`refresh` or a
    reload).

### 5.4 `noon plan` output

Extend `src/plan.rs` so every route prints:

1. Its full route template including `?query` parameters, types, and defaults,
   and one `auth gate:` line per declared gate (`unauthenticated`, then
   `authenticated`). The condition prints with the canonical printer of
   Section 6.3 in Noon syntax (fully parenthesized compound operands, not
   source text):
   ```
   route /?feed&page -> HomePage
     query params: feed: FeedTab = FeedTab::Global, page: Int = 1
     auth gate: unauthenticated if feed == FeedTab::Following -> /login
   ```
2. Statement counting:
   - Skip `transaction`, `guards`, and `slices` from `statements:` only when an
     `Authenticated` gate is **unconditional** (conditional `Authenticated`
     gates allow authenticated requests to reach the route).
   - Wrap each branch-guarded `Query`/`Count` slice statement as
     `CountNode::Alt([Stmt(i), Seq([])])`, so `statements:` reports `at most N`.
3. For each `Query` or `Count` slice:
   - `when: <branch_cond>` (omitted when unconditional),
   - exact `sql:` (including `EXISTS`, `SELECT DISTINCT`, `LIMIT ? OFFSET ?`),
   - `wire: [...]`,
   - `index: ...`,
   - `maintenance: requery on [...]`.
4. Under mutations and server actions, `write_routes` reports `Query` slices
   and `Count` slices with `EXISTS` with `(+1 statement on write)` whenever
   the mutation writes to any table in `maintenance.on`, including a
   `server` table.

---

## 6. Lean proofs and differential test suites

### 6.1 `Noon.QueryCodec` (`proofs/Noon/QueryCodec.lean`, `QueryCodecProps.lean`, `Diff/QueryCodec.lean`)

Define the exact byte-level query codec in `proofs/Noon/QueryCodec.lean`
(`percentEncode`, `percentDecode`, `toKebab`, `parseScalar`, `formatScalar`,
`splitQueryPairs`, `parseQuery`, `formatQuery`) and prove in
`proofs/Noon/QueryCodecProps.lean` (exported and audited in
`proofs/Audit.lean`, zero `sorry`/`axiom`/`native_decide`, re-checked by
`leanchecker`):

1. `percent_decode_encode_roundtrip`: for every valid UTF-8, NUL-free byte
   sequence `bs`, `percentDecode (percentEncode bs) = some bs`.
2. `percent_encode_safe_bytes`: every byte produced by `percentEncode bs` is
   RFC 3986 unreserved or part of an uppercase `%XX` escape—never `#`, `?`,
   `&`, `=`, `+`, `/`, `\`, space, or any C0/DEL control byte.
3. `parse_format_roundtrip`: for every well-formed `QuerySchema` (distinct
   valid `snake_case` keys, distinct wire names on unit enums, `Option`
   defaults equal to `None`) and every valid typed value assignment `vals`,
   `parseQuery schema (formatQuery schema vals) = vals`.
4. `format_parse_canonical`: `parseQuery s (formatQuery s (parseQuery s q)) =
   parseQuery s q`, and `formatQuery s (parseQuery s (formatQuery s v)) =
   formatQuery s v` for valid `v` (canonical key order, defaults omitted,
   unknown/malformed keys stripped).
5. `parse_default_on_missing_or_invalid`: when a parameter's key is absent or
   its first value fails percent-decoding, UTF-8/NUL validation, or typed
   scalar parsing, `parseQuery` returns the parameter's declared default.
6. `format_query_no_injection`: `formatQuery schema vals` is either `""` or
   starts with `'?'` followed exclusively by safe `key=value` segments joined
   by `'&'`, containing zero `#`, second `?`, `/`, `\`, spaces, or C0/DEL
   control characters.

**3-way differential (`proofs/Diff/QueryCodec.lean`, `checks.proofs`):**
- Add `[[lean_exe]] querycodec-diff` (`root = "Diff.QueryCodec"`) to
  `proofs/lakefile.toml` and add `./src/query_codec.rs` to `proofsSrc` in
  `flake.nix`. The Rust and Node sides live in
  `proofs/Diff/querycodec/{harness.rs,harness.mjs,run.sh}` (as in
  `Diff/safeurl/`), run from `checks.proofs` after `safeurl-diff`.
- Compare Lean (`Noon.QueryCodec`), Rust (`src/query_codec.rs`), and Node
  (`runtime/core.mjs`) across an edge-case corpus (empty, `?`, `&&`, `=`,
  `%`, `%2`, `%ZZ`, `+` vs `%20`, duplicate keys, unknown keys, `±(2^53 - 1)`,
  `±2^53` overflow, `-0` (rejected), leading zeros `"01"`, `"+1"`, NUL `%00`,
  invalid UTF-8 `%FF`/`%ED%A0%80`, raw non-ASCII UTF-8, `#frag`, `/../`,
  C0/DEL controls, multi-byte Unicode/emoji, unit enum kebab-case including
  acronyms) plus a seeded random corpus of 50,000+ inputs, asserting
  byte-identical output via `cmp -s`. Corpus lines are hex-encoded bytes so
  inputs containing `\n`, NUL, and invalid UTF-8 survive the line format.

### 6.2 SQL `EXISTS`, `DISTINCT`, and pagination theorems (`proofs/Noon/{Stmt,Select,LowerSound,Route,Cert}.lean`)

1. **`Alias.e (n : Nat)` and `SqlPred` extensions (`Stmt.lean`, `Select.lean`,
   `Route.lean`, `Cert.lean`):**
   - Extend `SqlPred` with `cmpCol (src1 : Nat) (c1 : Col) (op : CmpOp)
     (src2 : Nat) (c2 : Col)` and `exists (tbl : Table) (pred : SqlPred)
     (pol : SqlB) (neg : Bool)`. `exists` evaluates `pred` over `srcs ++ [r]`
     for each `r ∈ db tbl` (Section 3.1 source addressing).
   - Extend `SqlPred.eval` to take `env : QEnv` (for evaluating `pol.eval`),
     and thread `env` through `predsHold` to match.
   - Thread `(nextE, nextP)` through `SqlPred.into`, sum `pol.existsCount` in
     `WherePart.existsCount`, count relational aliases with `SqlPred.eCount`
     (so sibling `EXISTS` take `e1`, `e2`, ...), and append
     `pol.binds false true` in `SqlPred.binds` in exact SQL text order.
   - Collect inner policy reads `pol.reads S ⟨tbl, []⟩` recursively in
     `SqlPred.policyReads` / `WherePart.policyReads` so `revealedBy` and
     `SqlPred.eval_erase` (taking `EnvSim` and `R.shown S (p.policyReads S)`)
     account for inner-table policy reads of `server` columns and preserve
     `confinement`.
   - Extend `SqlPred.typed`, `SqlPred.cols`, `SqlPred.subTables`, and
     `SqlPred.noSrc0`: `cmpCol src1 _ _ src2 _` requires `0 < src1` and
     `0 < src2`, and `exists _ pred _ _` requires `pred.noSrc0` (`pol`
     evaluates with `locals := []` over the inner row only and never reads
     source 0).
   - Add `Slot.existsPol (tbl : Table) (b : SqlB)` emitted in text order by
     `Select.slots`, which walks `SqlPred.exists` in SQL text order: the
     slots of `pred` (from nested `EXISTS`) come before the `EXISTS`'s own
     `pol` slot, as `WHERE <pred> AND <pol>` prints, matching `SqlPred.into`
     and `SqlPred.binds`.
     - In `Slot.ok`: `.existsPol tbl b` with `Label.question q` checks
       `tbl = S.rowTable q.table && q.action = .read && !q.own && check (lower S R q) b`;
       with `Label.plain` checks `b = .tt` (for server-authority statements).
     - In `RouteLoad.ok`: verify that no statement in a route load uses
       `Label.plain` on any `Slot.existsPol` (so every route-load `EXISTS`
       enforces its inner table's read policy).
   - `exists_bridge` (`LowerSound.lean`): for a `Select` whose
     `Slot.existsPol tbl b` slot is labeled `question q` with
     `check (lower S R q) b = true`, `(SqlPred.exists tbl p b neg).eval` equals
     `.ofBool (((db tbl).any fun r => (p.eval … (srcs ++ [r])).isTrue && meaning S R w q r) != neg)`.
     `Slot.Sound` gains the matching `existsPol` case, and `Slot.ok_sound`
     covers it. Audited in `Audit.lean`.
2. **`Select.distinct` (`Stmt.lean`, `Select.lean`, `Route.lean`):**
   - Add `distinct : Bool` to `Select` (default `false` for all existing
     statements).
   - In `Select.typed`, require when `sel.distinct = true`: (1) every `Proj` in
     `sel.projs` is `.col` or `.colAs` (no `.count`, `.present`, `.named`,
     `.one`), and (2) every `OrderKey` in `sel.order` matches a projected
     `(src, col)`.
   - In `Select.eval`, when `sel.distinct = true`, deduplicate kept tuples by
     their projected `Val.key` list (`Val.same`, matching SQLite `DISTINCT`)
     before `mergeSort (orderLe sel.order)` and `Select.window`, so
     `Select.dedup` and `orderLe` are well-typed and independent of table scan
     order.
   - Extend `Select.outIdx` / `Stmt.plainReads` so when `sel.distinct = true`,
     every `Proj` in `sel.projs` is included in `plainReads` (so
     `Select.out_erase` holds under erasure).
3. **Pagination window theorems (`Select.lean` / `LowerSound.lean`, audited in
   `Audit.lean`).** `window o l xs = (xs.drop o).take l` is the list form of
   `Select.window`. The first four theorems are facts about one result list;
   the fifth connects windowing to policy:
   - `window_length_le`: `(window o l xs).length ≤ l`.
   - `window_subset`: every element of `window o l xs` belongs to `xs`.
   - `window_sorted`: if `xs` is pairwise ordered by `orderLe`, so is
     `window o l xs`.
   - `window_pages_partition`: for `n > 0` and any list `xs`,
     `(List.range k).flatMap (fun p => window (p*n) n xs) = xs.take (k*n)`.
   - `filter_slice_window_policy`: every row returned by a paginated filter
     slice (`LIMIT`/`OFFSET`) satisfies `meaning S R w q` and every `SqlPred`
     (including inner-policy-checked `EXISTS`)—pagination never returns a
     policy-denied row.
4. **Extended `sql-diff` (`proofs/Diff/Sql.lean`):**
   - Expand the `sql-diff` generator to cover `SqlPred.exists` (positive,
     negated, and nested), `SqlPred.cmpCol` (nullable and non-null),
     `Select.distinct = true` (including `.distinct().order{…}.limit(?)`), and
     `LIMIT`/`OFFSET` windowing, checking agreement between Lean `Select.eval`
     and live `node:sqlite`.

### 6.3 Conditional route auth guard proofs (`proofs/Noon/Route.lean`, `proofs/Noon/Cert.lean`)

1. Add `view : Name`, `guard : RouteGuard`, and `guardText : Bytes` to
   `RouteLoad` (`Cert.lean`):
   - `structure Gate where cond : GuardExpr; target : Bytes` and
     `structure RouteGuard where unauth : Option Gate; auth : Option Gate`
     (`none` when the route has no gate of that kind; an unconditional gate
     has `cond := .lit (.bool true)`). `target` is the redirect URL exactly
     as `checkRouteAuthGate` returns it, including constant query arguments
     (`/?feed=global`); the two gates of a route may have different targets.
   - `GuardExpr ::= lit Val | param Name | const Nat | neg GuardExpr |
     not GuardExpr | and/or GuardExpr GuardExpr |
     cmp CmpOp Bool GuardExpr GuardExpr`, where `Val` covers `Int`, `Bool`,
     `String` (including `Id<E>` values and unit-variant names), and `null`,
     and the `Bool` of `cmp` marks `String` operands. `Some(e)` erases to `e`
     in `GuardExpr` and in JavaScript, since Noon represents `Some(v)` as `v`
     and `None` as `null`. `GuardExpr.eval` takes
     `(consts : Nat → Val) (params : Name → Val)` and never reads the `DB` or
     `server` columns; `Request` gains `routeParams : Name → Val`.
   - `renderRouteGuard : Names → Schema → RouteLoad → Bytes` prints one line
     per declared gate (`unauth` first), joined by `\n` with no trailing
     newline, and the empty string for a route with no gate. An
     unconditional gate prints exactly the `0.10` form
     `  if (matched.name === "<View>" && (__viewer === null)) return "<url>";`
     (with `(__viewer !== null)` for `auth`), where `<View>` is the text of
     `view` and `<url>` is the gate's `target`. A conditional gate appends
     ` && (<cond>)` after the viewer test. `<cond>` prints
     `matched.params["<name>"]` for parameters, a constant by the text of its
     `c.schema.consts` name, `intNeg(<e>)` for unary `-`, `===`/`!==` for
     `==`/`!=` on every type, `(strCmp(a, b) <op> 0)` for `String`
     `<`/`<=`/`>`/`>=`, plain `<`/`<=`/`>`/`>=` for `Int`, unit variants as
     their variant-name strings, `None` as `null`, `&&`, `||`, and `!`, with
     every compound operand parenthesized. `noon plan` prints the same tree
     in Noon syntax with the same parenthesization.
2. Define `LoadOutcome := .blocked | .ok (List (Option (List (List Val))))` and
   `Load.exec (S : Schema) (g : RouteGuard) (load : Load) (db : DB) (req : Request) : LoadOutcome`,
   which resolves `S.viewerOf db req.user`, checks
   `g.blocks (S.viewerOf db req.user) req.consts req.routeParams`, and
   returns `.blocked` or `.ok (Load.results S load db req)`.
3. Prove in `proofs/Noon/Route.lean` and export in `Audit.lean`:
   - `route_guard_blocked_no_load` (a lemma of the model): whenever
     `g.blocks (S.viewerOf db req.user) req.consts req.routeParams = true`,
     `Load.exec` returns `.blocked`.
   - `route_guard_confinement`: for any two databases equal after `erase S R`
     under `S.authLow`, `Load.exec` produces the same outcome (`.blocked` or
     identical `.ok results`), so a guarded load reveals nothing beyond the
     unguarded load's reveal points. The proof uses that a guard reads only
     route parameters, constants (`req.consts`, which does not depend on the
     database), and viewer presence, and that presence survives erasure
     (`Schema.viewerOf_erase`).
4. Per-program certificate checking (`RouteLoad.ok` in `Cert.lean` +
   `src/emit/lean.rs`):
   - Emit each route's `view`, `guard`, and `guardText` into `cert.routes`,
     and check `Bytes.eqb (renderRouteGuard c.names c.schema r) r.guardText`
     and well-formedness (every `const i` in `guard` within
     `c.schema.consts`) in `RouteLoad.ok` via `by decide +kernel`.
   - Extend `v08_certificate_matches_bundle` (`src/emit/lean.rs:1695`) to
     assert that every non-empty `r.guardText` occurs inside the body of the
     `checkRouteAuthGate` function in `server.mjs`.
   - Extend `v08_route_statements_match_plan` to assert that
     `runtime/server_host.mjs` calls `app.checkRouteAuthGate(matched, viewer)`
     unconditionally and returns on a non-null result before calling
     `app.loadRouteSnapshot(...)`, and that `__replyFrames` in `server.mjs`
     calls `checkRouteAuthGate(matched, __viewer)` before any
     `__reply_<View>` call.
   - Add certificate mutants to `v08_certificate_mutants` and
     `tools/cert-mutants.sh`: `route_guard_tampered` (change a gate's `cond`
     without changing `guardText`) and `route_guard_target_tampered` (change
     a gate's `target` without changing `guardText`), both rejected at
     `RouteLoad.ok`.

The emitted server is outside the certificate. What keeps a blocked request
from running SQL is that `server_host.mjs` and `__replyFrames` call
`checkRouteAuthGate` before `loadRouteSnapshot` and `__reply_<View>`; that
order is tested (Section 7), not proved.

---

## 7. Guarantees

| Claim | Status |
|---|---|
| `Noon.QueryCodec`: percent-encoding round-trip and safe-byte output, `parseQuery (formatQuery v) = v` over all valid typed values, canonical fixed points (`format_parse_canonical`), default fallback on missing or malformed inputs, and injection-free query strings (no `#`, second `?`, `/`, `\`, spaces, or C0/DEL controls) | **proved** (`percent_decode_encode_roundtrip`, `percent_encode_safe_bytes`, `parse_format_roundtrip`, `format_parse_canonical`, `parse_default_on_missing_or_invalid`, `format_query_no_injection` in `proofs/Noon/QueryCodecProps.lean`; `Audit.lean`, `leanchecker`) |
| Windowing one result list: length `≤ limit`, subset, sortedness preserved, and fixed-size pages concatenating to a prefix (over one database state; pages loaded by separate requests are not claimed to partition a table that changes between them); every row of a paginated policy-checked slice passes its read policy | **proved** (`window_length_le`, `window_subset`, `window_sorted`, `window_pages_partition`, `filter_slice_window_policy`; `Audit.lean`, `leanchecker`) |
| A policy-checked `EXISTS` means "some inner row passes the predicate and the inner table's read question"; route loads use no unchecked `EXISTS`; route loads with `SqlPred.exists` and `Select.distinct` reveal `server` data only through their reveal points (inner policy reads counted in `revealedBy`); a conditional route guard reveals nothing beyond the unguarded load; each route's guard term prints to its `guardText` | **proved** (`exists_bridge`, `Slot.ok_sound`, `confinement`, `route_guard_confinement`; per-program `RouteLoad.ok` in `noon prove`; `Audit.lean`, `leanchecker`) |
| Compiler (`src/query_codec.rs`) and runtime (`runtime/core.mjs`) agree with `Noon.QueryCodec` across edge-case and 50,000+ seeded inputs | **tested** (`checks.proofs` `querycodec-diff` 3-way differential) |
| Lean `Select.eval` agrees with live `node:sqlite` on `SqlPred.exists`, `NOT EXISTS`, nested `EXISTS`, `CmpCol`, `SELECT DISTINCT`, and `LIMIT`/`OFFSET` | **tested** (`checks.proofs` `sql-diff`) |
| Every `guardText` occurs in the body of `checkRouteAuthGate` in `server.mjs`; `server_host.mjs` calls `checkRouteAuthGate` unconditionally before `loadRouteSnapshot`, and `__replyFrames` calls it before any `__reply_<View>`, so every route request and reply evaluates it before any hoisted guard or route statement; a blocked request runs `0` route statements; certificates with a tampered gate condition, gate target, or `EXISTS` policy are rejected | **tested** (`v08_certificate_matches_bundle`, `v08_route_statements_match_plan`, `v08_certificate_mutants`, `tools/cert-mutants.sh`, `v11_conditional_gate_http`, `tests/drive/v11_conditional_gates`) |
| `matchRoute` is the one request-target check for page requests, mutation and action envelopes, and reply frames: `400` for targets starting with `//`, dot segments (raw or percent-encoded), and malformed segments, decided before any route is selected and, for an envelope, before the write runs; `404` for `/_noon`, `/_noon/x`, and `/%5fnoon/x` beside `:param` routes | **tested** (`tests/drive/v11_query_params`, `tests/fail/v11_route_reserved_prefix`, `v11_request_targets` in `tests/suite.rs`) |
| Route loads run a subset of the statements their certificate entry lists, in listed order, skipping only `Query`/`Count` slices whose `BranchCond` is false (a function of route parameters and viewer presence only); binds are route parameters, constants, the viewer id or observed viewer columns, or `RouteBindExpr` values computed from route parameters and constants. This replaces the `docs/guarantees.md` row "Route loads run the statements their certificate entry lists …" | **tested** (`v08_route_statements_match_plan` extended, `tests/drive/v11_*`) |
| Route query parsing and formatting, default omission, typed path parameters answering `404` without trying another route, `null` `Option` parameters adopting, conditional `302` redirects, `init.path` canonicalization, `Query` slice pagination without double `.offset`/`.limit`, `EXISTS` Following/Tag/Favorited/Author feeds (including a scoped inner table), `SELECT DISTINCT` tag list, `Maintenance::Requery` page-boundary updates in the writer's reply (including writes only to a `server` table a slice's read policy reads), branch-conditional `0`-statement skipping with no reply frames for inactive slices, injective derive keys, `ClientStore` refresh derive retention, and client-vs-server agreement of `Query` slice derives after every drive step | **tested** (`tests/drive/v11_*`, `assert ssr_parity`, the drive oracle, `v11_paginated_snapshot`, `v11_derive_keys_and_eviction`) |
| A server action's `Viewer.required().id` and non-`server` `Viewer.required()` columns bind in its SQL (`WHERE` and `EXISTS`) as `__viewer.id` and `__viewer.user.<col>` | **tested** (`tests/drive/v11_conduit_feeds`) |
| Compile-time diagnostics for malformed route templates, missing/forbidden defaults, disallowed query/path types, enum wire collisions, crossed route overlaps, routes under the reserved `/_noon/` prefix, gate combinations and conditions, `.distinct()` placement/projection/root rules, `Routes::*` calls, and every reason a route query call cannot load as a route slice | **tested** (`tests/fail/v11_*`, `tests/suite.rs`) |
| `noon plan` query params, conditional auth gates, branch-guarded `Query`/`Count` slices, `Requery` write costs, and the absence of `Rows` slices for paginated tables; deterministic builds | **tested** (`tests/plan/v11_*`, `tests/drive/v11_*.plan`, `tests/suite.rs`) |
| SQLite `EXISTS`/`DISTINCT`/`LIMIT`/`OFFSET` and Node's HTTP request-target parsing (`req.url`); Lean 4.35.0 kernel & `leanchecker` soundness | **assumed** |
| Multi-value repeated query keys (`?tag=a&tag=b` → `[String]`), automatic FK-semi-join slicing for secondary tables (per-row data for a paginated page, such as authors, favorite counts, and tag lists, is not paged), `COUNT(DISTINCT ...)`, and a partition of pages loaded by separate requests | **not claimed** |
| A bound on the tag list: `PopularTags` returns every distinct tag, so a public page's tag list grows with the tags any registered user creates | **not claimed** |
| Passing RealWorld's official Playwright e2e suite, which selects elements by CSS class and `name` attribute that Noon views do not emit (the behaviors it covers are tested above through `noon drive` and HTTP-level tests) | **not claimed** |

`docs/guarantees.md`, `src/prove.rs`, and `examples/screenplay.prove` are
updated together to report the new proved theorems and differentials.

---

## 8. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0011)

1. **Inline `?a&b` query declarations in `route` template strings** with
   required constant `= <default>` in the route parameter list (path params
   first, query params second, canonical URL order = `?` order, `Option<T>`
   always defaulting to `None`, `{ ... }` body still required on `route`).
2. **Optional named arguments on `Routes::ViewName`** with default omission on
   serialization and bare `Routes::ViewName` valid for routes with zero path
   parameters (while keeping 1-to-1 route-to-view binding).
3. **Kebab-case wire names for unit `enum` route parameters** with compile-time
   collision rejection.
4. **Total default-falling-back query parsing** (first occurrence wins, unknown
   keys ignored, `+` accepted as space on input, RFC 3986 `%20` uppercase hex
   on output) paired with **fail-closed path matching**: route selection by
   URL shape alone, `404` when a typed path segment (`Int`/`Bool`/unit `enum`)
   does not parse with no other route tried, one request-target check
   (`matchRoute`) shared by page requests, envelopes, and reply frames that
   answers `400` for `//` targets, dot segments, and malformed segments,
   compile-time rejection of crossed route overlaps, and the reserved
   `/_noon/` prefix.
5. **Pure parameter-only conditional route auth guards** (`when
   Route::Unauthenticated [if <BoolExpr>] { goto ... }`), at most one of each
   kind per route, executing before any DB query and checked against rendered
   JS in the Lean certificate.
6. **Correlated `EXISTS` / `NOT EXISTS` pushdown with mandatory inner-table
   read policy conjunction** on policy-checked queries, using the disjoint
   `Alias.e` (`e1`, `e2`, ...) namespace and NULL-safe `IS`/`IS NOT` column
   comparisons.
7. **Execution-order `.select { ... }.distinct().order { ... }.offset(...).limit(...)`**
   over direct column projections on a table root, plus 1-field
   named tuples `(field: T)`.
8. **Per-query-call `RouteSliceKind::Query`** with static `BranchCond`
   skipping, injective JSON keys, `Maintenance::Requery` on writes, and
   `evalQuerySliceDerive` reactive nodes that never double-apply
   `.offset()`/`.limit()`; a route query call that uses `.limit`, `.offset`,
   `.distinct()`, or a nested `.any?()` loads in SQL or is a compile error.

### Deferrable features (not in Spec 0011)

- Repeated list query parameters (`?tag=a&tag=b` → `[String]`).
- Automatic FK-semi-join slicing of secondary tables (loading only `User` /
  `ArticleTag` rows referenced by the active page's `Article` IDs).
- `COUNT(DISTINCT ...)` and `GROUP BY` / `SUM` / `AVG` / `MIN` / `MAX`
  aggregates, including a bounded top-N-by-usage tag list.
- `LIKE` / substring search pushdown in `SqlPred`.
- Paginated queries whose page arguments come from client state (loaded by a
  server request instead of a route slice).
- Client-side SPA history navigation (`pushState`) without full-page reload
  when only query params change (currently `Link` / `goto` follows the URL as
  in `0.10`).
- Layout shells, safe Markdown rendering, static assets, form `name:`/`rows:`/
  `on_enter:`, `Instant` formatting, and semantic content elements.
- HTTP JSON API endpoints, `Authorization: Token` bearer auth, status codes,
  strict JSON envelopes, and CORS.
- Checked selector contracts (CSS classes and `name` attributes) that let an
  external browser test suite address view elements.

### What this must not preclude

1. **Future client-side `pushState` query navigation:** because `init.path` and
   `Routes::*` already carry canonical query strings and `ClientStore` keys
   `Query` slices by injective `(derive_name, args)` JSON keys, a future SPA
   router can fetch `Accept: application/vnd.noon+json` for `/?page=2` and swap
   `querySlices` without changing any route syntax or wire format.
2. **Future automatic FK-semi-join slicing:** `RouteSliceKind::Query` already
   isolates the paginated `Article` slice in its own positional slot; later
   adding dependent `WHERE id IN (<page_ids>)` slices for `User`/`ArticleTag`
   extends `plan_route` without changing user syntax or breaking
   `RouteSliceKind::Query`.
3. **Future query parameter types:** adding `[String]` (repeated keys) or new
   scalars such as calendar dates and decimals (`?from=2026-01-01&to=2026-01-31`)
   to the allowed query parameter types later only adds parsers and encoders
   to `QueryCodec`'s closed type list and accepts every `0011` route
   unchanged.
4. **Future HTTP JSON API endpoints:** `SqlPred::Exists`, `Select.distinct`,
   `RouteBindExpr`, and `QueryCodec`'s strict scalar parsers are shared
   compiler/runtime primitives that HTTP API endpoints can reuse directly for
   `GET /api/articles?tag=...&author=...&favorited=...&limit=...&offset=...`,
   `GET /api/articles/feed`, and `GET /api/tags`.
5. **Future optimistic mutations and offline sync:** `RouteSliceKind::Query`
   keeps `Maintenance::Requery` server-authoritative while preserving the
   underlying relational query IR (`DeriveKind::Relational`), so a later
   optimistic client engine can evaluate the same query locally before server
   reconciliation.
6. **Future client-driven pagination:** a dynamic page argument is a compile
   error today, so every accepted program keeps its meaning when a later
   feature loads such calls through a server request; nothing in `0011`
   assigns them a table-wide meaning.
7. **Future aggregates:** `.distinct()` is its own combinator over projected
   columns, so `GROUP BY`/`COUNT` (and a top-N-by-usage tag list) can be added
   without changing what `PopularTags` means.
8. **Future selector contracts:** views keep emitting the markup they emit
   today; nothing in `0011` fixes class names or `name` attributes, so a
   checked selector-contract layer can add them.
9. **Future inbound endpoint kinds share one route table:** inbound webhooks,
   server-sent event streams, stored-file downloads with `Range`, and HTTP
   JSON API endpoints will match URLs alongside page routes. The `0011` rules
   are stated over URL shapes, not over pages: shape uniqueness, crossed
   overlap rejection, static-beats-`:param` specificity, `404` without
   fallback when a typed segment does not parse, the request-target checks
   of `matchRoute` (`400` for `//` targets, dot segments, and malformed
   segments), and the reserved `/_noon/` prefix. Each new endpoint kind joins
   the same table under the same rules and the same `matchRoute`. Adding the
   HTTP method to the shape, for endpoints with different methods on one
   path, widens these rules without changing the meaning of any `0011` route.
10. **Future pushed updates and cursor pagination:** when writes by other
    clients or by background server work are later pushed to open pages,
    `Maintenance::Requery { on }` already names every table whose write
    re-runs each `Query` and `Count` slice (base, `EXISTS`, joined, and
    policy tables, including `server` tables), and the reply frames
    (`{ s, k: null, all }`, `{ s, k, n }`) already carry the result, so a
    push channel reuses that map and frame format unchanged. Keyset
    pagination (`?after=<cursor>`) needs no new syntax: `match after
    { Some(c) { ... } }` binds `c` to the unwrapped route parameter, so a
    query that filters on `c` in SQL loads as a `Query` slice.

---

## 9. Implementation slices

Each slice lands green on its own (`cargo test`, `nix flake check -L`) with
the tests for its constructs. `noon plan` lines for a construct land with that
construct's slice; Slice 4 completes `noon plan`.

1. **Slice 1a — `QueryCodec`, typed query and path parameters, and route
   shapes:**
   `src/query_codec.rs`, `runtime/core.mjs` (`parseQuery` / `formatQuery` /
   `toKebab` / `percentEncode` / `percentDecode`),
   `proofs/Noon/QueryCodec.lean`, `proofs/Noon/QueryCodecProps.lean`,
   `proofs/Diff/QueryCodec.lean` and `proofs/Diff/querycodec/*` (wired into
   `proofs/Noon.lean`, `proofs/Audit.lean`, `proofs/lakefile.toml`, and
   `flake.nix` `proofsSrc`/`checks.proofs`); parser and checker for
   `route "<path>[?<q>&...]"` defaults, typed path params, kebab-case
   collision checks, crossed-overlap rejection, and optional named args on
   `Routes::*`; `src/tir.rs` (`RouteInfo.path` as `path_part`,
   `RouteInfo.query`); `src/nir_lower.rs`, `src/nir_interp.rs`
   (`Op::RouteUrl`, `InvalidRoute` for `.`/`..` and a first-segment
   `_noon`), `src/emit/js.rs` (`emit_routes`, `matchRoute` with the
   request-target checks of Section 1.6, `__checkPath` delegating to
   `matchRoute`), `src/emit/ssr.rs` (route sort and parameter forms),
   `src/emit/view.rs` (route parameter tables for `mountRoute`),
   `runtime/server_host.mjs` (request target as received, canonical
   `init.path`), `runtime/client_view.mjs` (missing-parameter rule),
   `src/emit/oracle.rs` (`serverDerives` passing `c.path`),
   `runtime/driver.mjs` (canonical `client.path` + `path <client>`),
   `src/plan.rs` (route template and `query params:` lines).
   Tests: `tests/fail/v11_route_template`, `tests/fail/v11_route_params`,
   `tests/fail/v11_route_types`, `tests/fail/v11_route_enum_wire`,
   `tests/fail/v11_route_crossed_overlap`,
   `tests/fail/v11_route_reserved_prefix`, `tests/fail/v11_routes_call`,
   `tests/drive/v11_query_params`, `v11_request_targets` in
   `tests/suite.rs`, `tests/plan/v11_query_params`, `querycodec-diff`, and
   the `QueryCodecProps` theorems in `Audit.lean`.
2. **Slice 1b — Conditional auth gates and Lean `RouteGuard`:**
   AST/parser/checker for `when Route::<Kind> [if <BoolExpr>]`, guard
   expressions, one gate of each kind (removing the `0.10` both-gates
   diagnostic), the cycle walk; `src/tir.rs` (`unauth_gate`/`auth_gate`),
   `src/emit/js.rs` (`checkRouteAuthGate`), `runtime/server_host.mjs` (the
   unconditional gate call and the startup check), `src/emit/oracle.rs`
   (unconditional gate call), `src/plan.rs` (`auth gate:` lines and the
   unconditional-`Authenticated` statement-count rule);
   `proofs/Noon/Route.lean` (`GuardExpr`, `Gate`, `RouteGuard`,
   `Request.routeParams`, `Load.exec`, `route_guard_blocked_no_load`,
   `route_guard_confinement`), `proofs/Noon/Cert.lean` (`view`, `guard`,
   `guardText`, `renderRouteGuard`, `RouteLoad.ok`), `src/emit/lean.rs`,
   `proofs/Examples/{Tiny,Forms}.lean`, `proofs/Mutants/*`.
   Tests: `tests/fail/v11_gate_kinds`, `tests/fail/v11_gate_condition`,
   `tests/fail/v11_gate_target`, `tests/fail/v11_gate_cycle`,
   `tests/plan/v11_gates`, `tests/drive/v11_conditional_gates`,
   `v11_conditional_gate_http` in `tests/suite.rs`, `tests/lean/v11_gates.lean`
   golden, the `route_guard_tampered` and `route_guard_target_tampered`
   mutants, and the `v08_certificate_matches_bundle` /
   `v08_route_statements_match_plan` extensions.
3. **Slice 2a — Correlated `EXISTS` / `NOT EXISTS`:**
   `Alias.e`, source addressing, `SqlPred::{CmpCol, Exists}` (NULL-safe
   `IS`/`IS NOT`, 2-valued `negated: bool`, mandatory inner-table read policy
   via `Translator::question` and `Slot.existsPol`, threaded `(nextE, nextP)`,
   scoped inner tables, and recursive `policyReads`) across
   `src/sql_pred.rs`, `src/sqlterm.rs`, `src/rir.rs` (`Count` slices with
   `EXISTS` and their `Requery` maintenance), `src/emit/reply.rs` and
   `src/routing.rs` (`Count`-with-`EXISTS` re-runs on every `on` table
   including its base table, no row-image routing for it, and
   `__replyFrames` considering `__tx.w` writes), `src/emit/js.rs` (server
   SQL-lowered queries, in-store evaluator `extraTables`, and
   `can_incremental_count = false` on nested `.any?()`), and
   `proofs/Noon/{Stmt,Select,LowerSound,Route,Cert}.lean` (`exists_bridge`,
   `Slot.ok_sound`, `confinement`); `sql-diff` for `EXISTS`, `NOT EXISTS`,
   nested `EXISTS`, and `CmpCol`. Until Slice 3, a route query call that
   pages or filters by `EXISTS` loads as today (a `Rows` slice evaluated in
   the store).
   Tests: `tests/plan/v11_exists` (`Count` slice SQL and
   `maintenance: requery on [...]`), `tests/drive/v11_exists` (server action
   and `Count` slice over a policy-restricted inner table, a scoped inner
   table, live count after an unfollow, and a `server action` that writes
   only a `server` table the inner policy reads), `tests/lean/v11_exists.lean`
   golden, and the `exists_policy_plain` / `exists_policy_dropped` mutants.
4. **Slice 2b — `.distinct()`, 1-field named tuples, and pagination
   theorems:**
   1-field named tuples in `src/check/{mod,expr}.rs`; `.select { ... }.distinct()`
   parser/checker/emitter (including `emit_server_sql_lowered_query`, the
   in-store dedup, and the four stale block-syntax diagnostics in
   `src/check/expr.rs`); `Select.distinct` / `Select.dedup` in Lean; the
   pagination window theorems in `proofs/Noon/{Select,LowerSound}.lean` and
   `proofs/Audit.lean`; `sql-diff` for `DISTINCT` and `LIMIT`/`OFFSET`.
   Tests: `tests/fail/v11_distinct`, `tests/fail/v11_stale_block_diagnostics`,
   `tests/plan/v11_distinct` (including a `.distinct().order{…}.limit(?)`
   case), `tests/drive/v11_distinct`, `tests/lean/v11_distinct.lean` golden.
5. **Slice 3 — `RouteSliceKind::Query`, `RouteBindExpr`, `Viewer.current()`
   binds, `BranchCond`, and `Maintenance::Requery`:**
   `RouteBindExpr` (`SqlVal::Computed`: `+`, `-`, `*`, `if`/`else if`/`else`,
   view-local propagation), `Viewer.current()` → `SqlVal::ViewerId`/`ViewerCol`,
   static `BranchCond` tracking (with `branch_conds`-aware `visited` key) in
   `RouteCollector` (`src/rir.rs`) for `Query` and `Count` slices, including
   `Some(x)` unwrapping of `Option` route parameters;
   `RouteSliceKind::Query` planning (eligibility, early return before
   reachability, the `plan_route` fallback that skips candidate-only
   derives, route-planning diagnostics run by `noon check`), SQL
   emission (`LIMIT ? OFFSET ?`, `SELECT DISTINCT`, `EXISTS`, viewer binds
   from `__viewer.user`), `loadRouteSnapshot` branch skipping, JSON
   slice/derive keys with `node.params` eviction and the post-snapshot sweep
   removed (`runtime/client_store.mjs`), `__WIRE` `(params, getRow, viewer)`
   key builders and `null`-slot skipping in `decodeSlices`/`applyBatch`,
   `SliceReader`/`ClientStore` `querySlices` + `evalQuerySliceDerive`
   reactive nodes and `spec.query` frame dispatch, `src/emit/reply.rs` +
   `src/routing.rs` `Maintenance::Requery` over all `on` tables (including
   the base table) and inactive slices skipped in replies,
   `src/emit/oracle.rs` (`query_slice` nodes in the derive check),
   `src/emit/lean.rs` (`ViewerCol` slice binds checked against
   `viewer_wire`), `src/plan.rs` (`when:`, `at most N`, `Query` slice lines).
   Tests: `tests/fail/v11_query_slice_*` (one case per `<reason>` row of
   Section 5.3), `tests/plan/v11_query_slices` (including an `Option` query
   parameter unwrapped by `match`), `tests/drive/v11_paginated_feed`,
   `tests/drive/v11_derive_retention`,
   `v11_paginated_snapshot` and `v11_derive_keys_and_eviction` in
   `tests/suite.rs`, and the existing `tests/drive/every_and_combinators`
   (`RankedTop` now loads as a `Query` slice).
6. **Slice 4 — `noon plan` completion, Conduit-shaped drive suite, docs,
   goldens, and release (`0.11.0`):**
   `src/plan.rs` `write_routes` `(+1 statement on write)` costs and full
   plan goldens; `tests/drive/v11_conduit_feeds` (Global, Following, Tag,
   Author, and Favorited feeds, pagination, tag list, gates, writer-reply
   page-boundary updates, `assert ssr_parity`, and statement-count
   assertions); `tests/plan/v11_conduit`; update `src/prove.rs`,
   `docs/{language,guarantees,runtime,testing}.md`, `tests/COVERAGE.md`,
   `README.md`, `examples/screenplay.{lean,prove}`, all `tests/lean/*.lean`
   goldens, `v09_doc_surface_parity`, and the version bump to `0.11.0`.

---

## 10. Acceptance criteria

1. **Lean `QueryCodec` proof and 3-way differential:**
   - `proofs/Noon/QueryCodecProps.lean` compiles with `--wfail`, passes
     `leanchecker` and `Audit.lean` (only `propext`, `Classical.choice`,
     `Quot.sound`), and `querycodec-diff` in `checks.proofs` reports agreement
     across Lean, `src/query_codec.rs`, and `runtime/core.mjs` over the
     edge-case table and 50,000+ seeded cases.
2. **Typed query and path parameters (`tests/drive/v11_query_params`,
   `tests/fail/v11_route_*`, `tests/fail/v11_routes_call`):**
   - The drive test exercises `route "/?feed&page"` and `route "/tag/:tag?page"`
     with `Link(to: Routes::HomePage)`, `Link(to: Routes::HomePage(feed:
     FeedTab::Following))`, `Link(to: Routes::HomePage(feed: FeedTab::Following,
     page: 2))`, `goto`, unknown query keys (`/?utm=x&page=2`), duplicate keys
     (`/?page=2&page=3`), malformed values (`/?page=abc&feed=bogus`),
     uncanonical paths (`/tag//%72ust/` → `/tag/rust`), and default omission
     (`Routes::HomePage(feed: FeedTab::Global, page: 1)` → `"/"`), printing
     canonical `path <client>` output and passing `assert ssr_parity`.
   - Typed path params (`Int`, `Bool`, unit `enum`) match valid segments and
     answer HTTP `404` on segments that do not parse, with no other route
     tried: beside `route "/a/:n"` (`n: Int`) and `route "/:s/:t"`, `/a/7`
     reaches the first, `/b/c` the second, and `/a/xyz` answers `404` without
     reaching `/:s/:t`. Typed path params answer `400` on invalid
     percent-encoding or NUL.
   - Beside `route "/:s"` and `route "/:s/:t"`, `connect alice /_noon`,
     `connect alice /_noon/x`, and `connect alice /%5fnoon/x` answer `404`
     without reaching either route, and `tests/fail/v11_route_reserved_prefix`
     rejects `route "/_noon/x"` and `route "/_noon/:id"` with
     `` route path `/_noon/x` uses the reserved prefix `/_noon/` ``.
   - `connect alice //x/y` prints `bad_request` (scheme-relative request
     targets are not paths), and so do `connect alice /tag/%2e%2e` and
     `connect alice /tag/..`.
   - `Routes::TagPage(tag: "..")` and, for `route "/:s"`, a `Routes::*` call
     with `s: "_noon"` trap `InvalidRoute`.
   - `v11_request_targets` in `tests/suite.rs` sends requests straight to
     `handleRequest`: a `mutate` envelope and a server-action envelope with
     `path` `"//x/y"`, `"/tag/%2e%2e"`, or `"/tag/.."` answer `400` and
     leave the database unchanged; an envelope with `path: "/_noon/x"`
     commits and carries no route frames; and `GET /%FF/x/y`, whose shape no
     route matches, answers `400`.
   - `connect alice /search` (with `author: Option<String> = None`) adopts the
     SSR page, a `click` on a button in it runs its handler, and
     `assert ssr_parity alice` passes.
   - Every Section 1.1–1.3 and 1.5 compile-time diagnostic, including
     `` route paths `/:s/b` and `/a/:n` overlap with neither more specific ``,
     has a `tests/fail/v11_*` case.
3. **Conditional route auth guards and Lean `RouteGuard`:**
   - `tests/suite.rs` `v11_conditional_gate_http` sends `GET /?feed=following`
     without a cookie straight to `handleRequest` and asserts a `302` with
     `location: /login` and `0` `Host.sql` calls. The authenticated request
     runs exactly the viewer statement plus the `Following` slices (`0`
     `Global` slice statements). `GET /` without a cookie answers `200`.
   - `tests/drive/v11_conditional_gates` covers a route with one gate of each
     kind, both conditional.
   - `tests/fail/v11_gate_*` cover duplicate gates of one kind, two
     unconditional gates, rejected guard expressions (entity/scope parameter,
     `Viewer.current()`, function call), non-constant `goto` arguments, and a
     redirect cycle through a conditional gate.
   - `route_guard_blocked_no_load` and `route_guard_confinement` pass
     `Audit.lean` and `leanchecker`, per-program certificates check every
     route's `guard` against `guardText`, the `route_guard_tampered` and
     `route_guard_target_tampered` mutants are rejected at `RouteLoad.ok`,
     and `v08_certificate_matches_bundle` finds every `guardText` inside the
     body of `checkRouteAuthGate` in `server.mjs`.
   - `v08_route_statements_match_plan` verifies that
     `runtime/server_host.mjs` calls `app.checkRouteAuthGate(matched, viewer)`
     unconditionally and returns on a non-null result before calling
     `app.loadRouteSnapshot(...)`, and that `__replyFrames` in `server.mjs`
     calls `checkRouteAuthGate(matched, __viewer)` before any
     `__reply_<View>` call. `createServerHandler` given an app without
     `checkRouteAuthGate` throws.
   - The certificate golden for a route whose gate condition uses a
     constant, unary `-`, a `String` ordered comparison, and `Some(...)`
     prints those forms as Section 6.3 states, and the gates of a route with
     both kinds print as two lines.
4. **Correlated `EXISTS` / `NOT EXISTS`, `.distinct()`, and SQL proofs:**
   - `FollowingArticles`, `ArticlesByTag`, `ArticlesFavoritedBy` (nested), and
     `ArticlesByAuthor` compile to SQL
     `EXISTS (SELECT 1 FROM "..." AS e1 WHERE ... [AND <inner_policy>] LIMIT 1)`,
     with `AND <inner_policy>` present whenever the inner table's read policy
     does not simplify to `SqlB::True`, and their counts compile to
     `SELECT COUNT(*) AS count ... WHERE EXISTS (...)`
     (`tests/plan/v11_exists`, `tests/plan/v11_query_slices`). Sibling
     `EXISTS` in one statement print `e1` and `e2`.
   - A policy-denied row in an `EXISTS` inner table is invisible to the outer
     query (`tests/drive/v11_exists`, with a restricted inner table) and
     `Slot.existsPol` is checked by `certify`.
   - An `InnerTable.in(scope).where { ... }.any?()` inside a route query
     compiles to an `EXISTS` with `e1."_scope" = ?` and the inner table's
     full read policy, including its scope's, and a row the viewer may not
     read through the scope is invisible to the outer query
     (`tests/plan/v11_exists`, `tests/drive/v11_exists`).
   - In `tests/drive/v11_exists`, a `server action` that writes only a
     `server` table the inner table's read policy reads updates the `Count`
     slice in its reply, and a `server action` that writes an unrelated
     `server` table runs no reply statement.
   - `tools/cert-mutants.sh` includes `exists_policy_plain` (relabel a route
     statement's `Slot.existsPol` as `plain` with `b = .tt`) and
     `exists_policy_dropped` (replace the inner policy with `.tt` under its
     `question` label); `certify` rejects both, at `RouteLoad.ok` and
     `Slot.ok` respectively.
   - `PopularTags` compiles to
     `SELECT DISTINCT t."tag" AS "tag" FROM "article_tag" AS t ORDER BY t."tag" COLLATE BINARY ASC`,
     and a separate `.distinct().order{…}.limit(?)` case compiles to the same
     form with `LIMIT ?` (`tests/plan/v11_distinct`).
   - `tests/fail/v11_distinct` covers every Section 4.1 `.distinct()`
     diagnostic, `tests/fail/v11_stale_block_diagnostics` covers the four
     replaced block diagnostics, and `tests/drive/v11_distinct` shows the tag
     list on a route and a `server action` returning `.distinct()` rows, with
     `assert ssr_parity`, and a `server action` whose `.distinct()` projects a
     `server` column compiles and runs. A synced query projecting a `server`
     column before `.distinct()` fails with the existing visibility
     diagnostic.
   - `sql-diff` in `checks.proofs` validates Lean `Select.eval` vs.
     `node:sqlite` on `EXISTS`, `NOT EXISTS`, nested `EXISTS`, `CmpCol`,
     `DISTINCT`, and `LIMIT`/`OFFSET`; `exists_bridge` and all five pagination
     theorems pass `Audit.lean` and `leanchecker`.
   - `v08_form_coverage` passes with new `tests/lean/v11_*.lean` goldens
     covering every new `SqlPred`, `Select.distinct`, and `RouteGuard` form.
5. **Paginated `RouteSliceKind::Query` and write maintenance:**
   - `tests/plan/v11_query_slices` shows that `HomePage` has no `Article`,
     `Follow`, or `ArticleTag` `Rows` slice, although `GlobalArticles`,
     `FollowingArticles`, their counts, and `PopularTags` are reachable
     derives, and that the `when:`-guarded `FollowingArticlesCount` slice
     prints `maintenance: requery on [article, follow, …]`. A route
     `"/?tag&page"` whose view runs `match tag { Some(t) { ArticlesByTag(tag:
     t, ...) } None { GlobalArticles(...) } }` plans both calls as `Query`
     slices with `when: tag != None` and `when: tag == None`.
   - `v11_paginated_snapshot` parses `GET /` with
     `Accept: application/vnd.noon+json` and asserts that the `GlobalArticles`
     slice has 10 rows and no slice has more than 10 `Article` rows. A route
     that multiplies an unclamped `page` answers HTTP `500` for
     `/?page=9007199254740991` (`IntOverflow`).
   - `tests/drive/v11_paginated_feed`, with 15 articles across 2 authors,
     follows, favorites, and tags, verifies:
     - `GET /` displays page 1 (10 items) and total count `15`, and passes
       `assert ssr_parity`.
     - `GET /?page=2` displays the remaining 5 items (`.offset(10)` is not
       double-applied in SSR or client) and passes `assert ssr_parity`.
     - `GET /?page=0`, `GET /?page=-5`, and `GET /?page=9007199254740991` clamp
       via `RouteBindExpr` without trapping.
     - While `alice` (the author) is on `/?page=1`, `alice` deleting an
       article on page 1 shifts article #11 onto page 1 in her mutation reply
       via `Maintenance::Requery`, patching the DOM surgically (including
       downstream compute `derive`s), and `assert ssr_parity alice` passes.
       Deleting the last article with a tag removes that tag from
       `PopularTags` in the same reply.
     - `alice` unfollowing `bob` on `/?feed=following` updates her following
       feed and count in the reply. `bob` publishing a new article reaches
       `alice` after `refresh alice`, and `assert ssr_parity alice` passes.
     - A `Query` slice bound by `me.<col>` re-runs when the viewer's own row
       changes, binding the column from `__viewer.user`.
     - While `alice` is on `/` (the Global feed), her write to `Article`
       carries frames for the `Global` slices and none for the inactive
       `Following` slices.
     - The drive oracle compares every `query_slice` derive node with the
       server's value after each step, and passes.
   - `tests/drive/v11_derive_retention` shows `ClientStore` retaining
     subscribed compute derives across an unchanged `refresh` snapshot
     (`derive_stats` reports `recomputations=0`), and
     `v11_derive_keys_and_eviction` shows distinct keys for a `String`
     argument containing `:` and for `None` vs. `Some("")`, and eviction
     finding victims under JSON keys once the cache exceeds `maxDerives`.
   - `tests/fail/v11_query_slice_*` has one case per `<reason>` row of Section
     5.3, each a route query call using `.limit`, `.offset`, `.distinct()`, or
     a nested `.any?()`, with the diagnostic's label naming the view-side
     alternative.
   - `tests/drive/every_and_combinators` (`RankedTop`: `.limit(2)` with a
     direct-column `.select`) loads `RankedTop` as a `Query` slice and its
     DOM output is unchanged.
6. **`noon plan`, proofs, and full verification:**
   - `noon plan` golden tests (`tests/plan/v11_*`) show query params,
     conditional auth gates, `when:` branch guards, `at most N` statement
     counts, `EXISTS`/`DISTINCT`/`LIMIT`/`OFFSET` SQL, `requery on [...]`
     maintenance, and `(+1 statement on write)` costs.
   - `tests/drive/v11_conduit_feeds` passes with `assert ssr_parity` after
     every navigation step.
   - `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
     `cargo test`, and `nix flake check -L` (including `proofs` with
     `querycodec-diff`, updated `sql-diff`, `Audit.lean`, `leanchecker`, all
     golden certificates, and certificate mutants) all pass.

**Traceability to RealWorld's e2e suite.** The behaviors above correspond to
these scenarios of RealWorld's official Playwright suite, which is not run as
a criterion (Section 7): `url-navigation.spec.ts` (`/ should show Global Feed
for everyone`, `/?feed=following should show Your Feed (authenticated)`,
`/?feed=following should redirect to /login when not authenticated`,
`/tag/:tag should filter by tag`, `tabs should have correct href attributes`,
`pagination should update URL with ?page=N`, `should load correct page when
navigating directly to ?page=N`, `pagination URL preserves feed=following
parameter`, `pagination should work with /tag/:tag`, `tag pagination shows
correct articles per page`); `navigation.spec.ts` (`should filter articles by
tag`, `should switch between Global Feed and Your Feed`, `should display
popular tags`, `should paginate articles`); and `social.spec.ts` (`should
display followed users articles in feed`, `should display favorited articles
on profile`).

## Outcome

Implemented in Noon `0.11.0`.

- **Routes:** typed path and `?query` parameters with constant defaults,
  `QueryCodec` in Lean (`proofs/Noon/QueryCodec{,Props}.lean`, six
  theorems), Rust (`src/query_codec.rs`), and `runtime/core.mjs`, agreeing
  on 60,643 inputs in `querycodec-diff`; canonical `Routes::*` URLs and
  `init.path`; route selection by shape with crossed-overlap and `/_noon/`
  rejection; and one `matchRoute` request-target check for page requests,
  envelopes, replies, and the drive oracle.
- **Gates:** conditional `when Route::<Kind> if <condition>` gates, at most
  one of each kind, with the Lean `RouteGuard` model
  (`route_guard_blocked_no_load`, `route_guard_confinement`) and per-program
  guard-text checks in `RouteLoad.ok`.
- **SQL:** correlated `EXISTS`/`NOT EXISTS` with mandatory inner read
  policies on route slices (`exists_bridge`), `.select { ... }.distinct()`
  and 1-field named tuples, the five window theorems, and `sql-diff` over
  `EXISTS`, `NOT EXISTS`, nested `EXISTS`, `CmpCol`, `SELECT DISTINCT`, and
  `LIMIT`/`OFFSET`. Server actions bind `Viewer.required().id` and its
  non-`server` columns in their SQL.
- **Route slices:** `RouteSliceKind::Query` with `RouteBindExpr` binds,
  viewer binds, `BranchCond` skipping, `Maintenance::Requery`, JSON derive
  keys, `query_slice` derive nodes, and route-planning diagnostics for every
  call that cannot load in SQL. `tests/drive/v11_conduit_feeds` runs the
  Global, Following, Tag, Author, and Favorited feeds of a Conduit-shaped
  program with pagination, the tag list, gates, writer-reply page
  boundaries, statement counts, and `assert ssr_parity` after every
  navigation.

**Deviations from the design above:**

- **Golden locations.** A plan golden for a drive program sits beside it
  (`tests/drive/v11_exists.plan`, `v11_distinct.plan`,
  `v11_conduit_feeds.plan`), and the query-parameter plan program is
  `tests/plan/v11_query_params_plan`: a `tests/plan` program with a drive
  program's name would share its certificate golden `tests/lean/NAME.lean`.
  These stand for `tests/plan/v11_exists`, `v11_distinct`, `v11_conduit`,
  and `v11_query_params` in Sections 9 and 10.
- **`SELECT DISTINCT` aliases** print unquoted, as every projected alias
  does: `SELECT DISTINCT t."tag" AS tag FROM "article_tag" AS t ORDER BY
  t."tag" COLLATE BINARY ASC`.
- **Constants:** query defaults and gate redirect arguments that name a
  `const` are evaluated at check time over literals, unary `-`/`!`,
  `+ - * / %`, comparisons, `&&`/`||`, unit variants, `None`, and other
  `const`s; any other `const` is reported as not a compile-time constant.
  `Some(...)` as an `Option` default reports
  `` `Option` query parameter `<name>` must default to `None` ``.
- **Additional diagnostics:**
  `` default of query parameter `<name>` has type `<T>`, expected `<U>` ``,
  `` route auth guard has type `<T>`, expected `Bool` ``,
  `` route auth redirect argument `<name>` must be a compile-time constant ``,
  and `` `.order` after `.distinct()` must order by a projected field ``. The
  redirect-target diagnostic reads
  `` route auth redirect target must be a `Routes::<View>` with no path parameters ``,
  since query arguments are allowed. A route-planning diagnostic's note names
  the route template (``reached from route `/?page` ``).
- **Lean forms:** `GuardExpr` has a `bool` constructor beside `lit`, since
  `Val` has no boolean, and an unconditional gate is `.bool true`;
  `route_guard_confinement_of_sub` is the form `RouteLoad.ok_sound` uses,
  and `RouteLoad.Sound` also states the guard text and guarded-load
  confinement. A string-ordering operand inside a compound guard prints
  wrapped, `((strCmp(a, b) < 0))`, in both Lean and Rust.
  `window_pages_partition` holds for every page size, `0` included.
- **Names:** the `EXISTS` predicate field is `predicate`
  (`SqlPred::Exists { predicate, .. }`, Lean `SqlPred.exists tbl predicate
  pol neg`). `SqlVal::ViewerCol { col, ty }` carries the column type for
  `Bool` and `Id` binds, and `evalQuerySliceDerive(name, key, isFirst,
  isTuple)` diffs tuple rows structurally and entity rows by id. `noon plan`
  names a `Query` slice `Article (query: GlobalArticles)` and its derive
  mode ``server (`Query` slice rows)``.
- **`CmpCol`** occurs only inside an `EXISTS`; a same-row column comparison
  elsewhere stays a residual, as in `0.10`.
- **`Query` slices** put the read question in `WHERE` (never a policy
  join) and have no per-row `candidates` statement, so the oracle compares
  them through its `query_slice` derive check. `.first()` without `.limit`
  adds `LIMIT 1`.
- **Viewer presence** in a `BranchCond` is `__viewer !== null &&
  __viewer.readOk`, the condition under which views see `Viewer.current()`
  as `Some`.
- **Refusal order:** a joined tag or component member fallback (condition
  5) is found after the other conditions pass, so a call failing it and 6
  or 7 reports 6 or 7; a non-static scope reports
  ``dynamic argument `scope` ``; a `with:` filter on a tag or component with
  a policy reports condition 3; and a `.any?()`-terminated query reports
  ``it returns `Bool`, not rows``.
- **`Count` slices** that bind a route bind expression or a viewer value
  re-run on any write to their `requery on` tables, as an `EXISTS` count
  does. A `match` arm pattern other than a unit variant, `Bool`, `Some(x)`,
  `None`, or `_` pushes no branch condition for any arm.
- **`Viewer.required()`** in a server action's relational `.where` binds as
  `SqlVal::ViewerId` on its own as well as through `.id`.
- **`noon drive`:** `path` is an inspection command, so `stats` and `assert`
  after it read the preceding step.
- **The motivating example** compiles with its constants declared as
  `PAGE_SIZE = 10` and its `enum` variants one per line, the `0.10`
  declaration forms; `tests/drive/v11_conduit_feeds.noon` follows the
  example in that form, with pages of 3 and the Tag, Author, and Favorited
  feeds added.

**Guarantees status changes:** none. Every claim of Section 7 holds with the
status stated there; the server-action viewer-bind row is added as
**tested**, and plan claims also cite the `tests/drive/v11_*.plan` goldens.
