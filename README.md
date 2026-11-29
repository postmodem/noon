# Noon

**A compiled full-stack web language.**

You write tables, auth policies, queries, mutations, and reactive views in one
language. The compiler checks the boundary between database, server, and
browser, tells you every query, wire payload, and permission rule before you
run, and lets you simulate server and clients together deterministically.

Source files end in `.12pm`.

## The idea

Web applications usually split one domain across SQL, an ORM, a server
framework, an API schema, a client cache, and a UI library. Noon puts the
full-stack domain into a single compiled language built in broad daylight:

- **Explicit boundaries**: Data is explicitly synced or server-only. Private
  fields cannot cross into client views, and every query and mutation carries a
  compiler-checked access policy.
- **Compiler introspection (`noon plan`)**: Inspect every SQL query, wire
  payload, auth policy, and client/server split without running the app.
- **Local-first where it fits, server-authoritative where it must**: Pure
  deterministic mutations run identically on the client (instant optimistic UI,
  offline resilience) and authoritatively on the server; server-only actions
  handle secrets, external integrations, and heavy queries explicitly.
- **Deterministic full-stack simulation (`noon session` / `noon drive`)**: Run
  the database, server, and multiple simulated clients headlessly in one
  deterministic process—stepping user input, clock time, and network conditions
  with exact, repeatable output.

[`docs/principles.md`](docs/principles.md) states the design principles.

## Status

Noon is in early design (pre-0.1). No compiler or runtime has been built yet.

## License

MIT.
