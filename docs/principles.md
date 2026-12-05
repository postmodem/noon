# Principles

Noon is a compiled full-stack language for web applications, written mostly by
AI agents and read by agents and people. These principles come before any
single spec: a spec says how it serves them, and a change that works against
one says so and why.

## Proven where it can be, checked everywhere else

For every program, the compiler emits a Lean certificate of the guarantees it
can prove, and a pinned Lean kernel checks it. Next to it, the compiler states
what is tested, what is assumed, and what is not claimed. A claim without a
status is not made:

- What can be proved once and checked per program is proved: that policy SQL
  means what the rules say, that route loads reveal `server` data only through
  their reveal points, and that the statements that run are the ones proved.
- What is not proved is tested, and the report names the test.
- What Noon depends on (SQLite, Node, the Lean kernel, the hardware) is
  assumed and listed, and what it does not cover (timing channels, other
  deployments) is stated as not claimed.
- The program's author writes no proof.

`docs/guarantees.md` lists every claim with its status.

## Agents write, people review

Most Noon code is written by agents, through agentic engineering, and reviewed
by people. So:

- Reading is optimized for both. A program says what it does in the order it
  happens, without hidden lifecycle hooks, implicit fetches, or invisible
  re-render cascades. One person can review an agent's program—especially its
  data flow and security boundaries—without running it in their head.
- Writing is optimized for agents. Where the two pull apart, the form an agent
  writes correctly the first time wins over the form a person types fastest.
- There is one obvious way to write a thing. Two spellings for the same meaning
  are two things an agent must learn and a reviewer must check.
- Explicit beats clever. A longer form that cannot be misread is better than a
  shorter one that can.

An agent learns Noon from its documentation in every session, with no memory of
earlier programs. The documentation is the language's main interface, and it is
written for that reader: rules an agent can follow, guidance on when to use a
construct and when not, and complete examples. Its size is a cost paid at the
start of every session, and grows only for something a program needs.

## The domain is in the language

What full-stack web applications are made of (tables, queries, routes, auth
policies, mutations, server actions, reactive views, external ports, and schema
evolution) is part of the language, not a pile of libraries. The compiler sees
all of it, which is what lets it check security boundaries, eliminate
serialization glue, compile surgical DOM updates, plan sync slices, and reject
entire classes of bugs before code runs.

A thing belongs in the language when the compiler can exploit it or check it.
Anything else belongs in code written in Noon, which an agent reads only when a
program uses it.

## Built in broad daylight

A web browser is an untrusted client, and the network is never free. Noon never
tries to hide the network or the trust boundary:

- The boundary between database, server, and client is syntactically
  unmistakable.
- Server-only data reaches clients only through reveal points: the ones a
  server action declares (`reveals [User.banned]`) and the built-in ones
  (policy reads, `Password.verify?`). The compiler rejects every other flow,
  and `noon plan` lists every reveal point.
- Every scope, global synced table, and server action declares its
  authorization policy explicitly; queries inherit the policies of the tables
  they read.
- Mutability (`x <- expr`), read-only block inputs (`{ x => ... }`), return
  types (`->`), effect suffixes (`?` for read-only `Bool`, `!` for state
  mutation), and cross-boundary verbs (`run`, `call`, `goto`) are unmistakable
  at a glance.
- The compiler explains its decisions: `noon plan` prints the queries, wire
  payloads, access-control matrix, reveal points, and client/server splits of
  the whole program.

## Local-first where it fits, server-authoritative where it must

A web application needs both instant local interactivity and strict server
authority:

- Synced tables and deterministic mutations execute authoritatively on the
  server (streaming row deltas back to reactive clients); matching client-side
  optimistic execution and offline queues are planned on the roadmap.
- Server-only tables and server actions never leave the server, handling
  secrets, external APIs, webhooks, and large queries with explicit loading and
  error states on the client.
- Views compile from one definition to fast initial HTML and surgical client
  DOM updates, with no virtual DOM diffing.

## Observable and repeatable

A program gives the same output every time when driven by the same commands. An
agent checks its work by comparing output, and that only works when behavior is
exact:

- Time, randomness, network delivery, and external services are explicit
  boundaries that can be controlled deterministically.
- The entire full-stack application—database, server, and multiple simulated
  clients—runs headlessly in a single deterministic process via `noon drive`,
  stepping user inputs, clock advances, network delays, and offline
  partitions without needing a live browser or external services.
- Both the compiler and driven programs emit structured JSON lines when asked.

## Errors teach

An error says what is wrong in one line and, where it can, what to write
instead. Fixing it should take one step. An error that agents keep running into
is a defect in the language or in its documentation, not in the agents.

## Grown by building things in it

Noon grows from real applications written in it. A feature waits until a real
program wants it, and a feature that programs want gets built in depth, not as
a token.

The first proving-ground application is a collaborative screenplay editor: it
demands structured relational data, keyboard-first low-latency editing,
multiple synchronized views (script, outline, beat board), deterministic
pagination and export, role-based sharing permissions, and offline-capable
sync—exercising both classic CRUD and rich local-first UI from day one.

## Built through agentic engineering

Noon itself is built the way its programs are: by agents, from specs a person
approves.

- Every change starts from a spec with acceptance criteria, reviewed
  adversarially before a person reads it, and ends with an Outcome that records
  what was measured and where it differs from the design.
- Expected output is a claim about the language, and every construct,
  diagnostic, and run-time error has a test.
- Every tool works from the command line with output an agent can use.
  Integrations built on top of it add convenience, never a capability the
  command line lacks.
