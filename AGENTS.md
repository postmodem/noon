# Noon

A compiled full-stack web language (`.12pm` source files). Noon is currently in
early design (pre-0.1), before its first spec or compiler implementation.
`README.md` has the overview and `docs/principles.md` defines the guiding
principles.

## What defines what

- `docs/principles.md` comes before any spec: every spec says how it serves the
  principles, and any change that works against one says so and why.
- `specs/NNNN-name.md` will hold one spec per change, with a status line,
  acceptance criteria, and—once implemented—an Outcome. Work starts from an
  approved spec; a draft spec is not to be implemented.
- Once the language begins implementation, `docs/language.md` will be the
  authoritative definition of the language.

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
