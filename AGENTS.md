# Noon

A compiled full-stack web language (`.noon` source files). The compiler is
written in Rust with no crates and emits Node ESM, SQLite, and atomic CSS.
`README.md` has the overview and `docs/principles.md` defines the guiding
principles. `docs/building.md` and `docs/testing.md` cover the build and test
workflow.

## What defines what

- `docs/principles.md` comes before any spec: every spec says how it serves the
  principles, and any change that works against one says so and why.
- `specs/NNNN-name.md` holds one spec per change, with a status line,
  acceptance criteria, and—once implemented—an Outcome. Work starts from an
  approved spec; a draft spec is not to be implemented. Implement approved specs
  on a feature branch (for example, `spec-0010-syntax-unification`) and merge
  into `main` via a pull request.
- Every spec has a **Guarantees** section: a table of each claim the spec
  makes and its status. The statuses are **proved** (machine-checked
  certificate), **tested** (named tests or drive assertions), **assumed**
  (stated dependency on the environment, such as SQLite or Node), and **not
  claimed**. The Outcome reports any status that changed during
  implementation.
- `docs/language.md` is the authoritative definition of the language.
- `proofs/` holds the Lean prelude: the SQL and policy models, the reference
  lowering, the certificate format, and every statement of what a certificate
  proves. A change to a form the compiler proves (a statement shape, a policy
  lowering, a JavaScript decision form, a route load) changes the prelude in
  the same commit, and `docs/guarantees.md` lists each claim with its status.

## Style

- Use American spellings (`color`, `center`, `neighbor`, `behavior`, `favor`,
  `-ize`) across docs, code, diagnostics, and tests.
- Keep `README.md` short and readable for people; put detailed tables, flags,
  and reference material under `docs/`.
- Comments say what the code does. Files describe the software, not how it came
  to be written.
- Diagnostics: one line, lower case, backticks around source names, no trailing
  period; put hints in the label after the marker.
- Commit messages: a short subject and at most a line or two.
