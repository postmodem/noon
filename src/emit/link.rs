//! Links the compiled client program with the runtime declarations it
//! reaches into one self-contained ES module.
//!
//! The runtime sources (`runtime/core.mjs`, `runtime/client_store.mjs`,
//! `runtime/client_view.mjs`) are split into top-level declarations: each
//! starts at a column-0 `function`, `class`, `const`, or `let` line
//! (optionally `export`ed) and owns the column-0 `//` comment lines directly
//! above it. A declaration is
//! included when the program, or an included declaration, names it. Names
//! are identifier tokens outside full-line comments that are not property
//! accesses (`a.name`); identifiers inside strings count, so the set of
//! included declarations can only grow, never miss one. Included
//! declarations keep their source order and lose their `export` keyword.

use std::collections::{BTreeMap, BTreeSet};

use super::{CLIENT_STORE_MJS, CLIENT_VIEW_MJS, CORE_MJS};

/// One top-level declaration of a runtime module.
struct Decl<'a> {
    name: &'a str,
    text: String,
}

/// The name a column-0 declaration line declares, or `None`.
fn decl_name(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("export ").unwrap_or(line);
    let rest = rest.strip_prefix("async ").unwrap_or(rest);
    let rest = ["function* ", "function ", "class ", "const ", "let "]
        .iter()
        .find_map(|kw| rest.strip_prefix(kw))?;
    let end = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
    (end > 0).then(|| &rest[..end])
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || c == '$'
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$'
}

/// Splits a module into its top-level declarations; import lines and lines
/// before the first declaration are dropped.
fn split_decls(src: &str) -> Vec<Decl<'_>> {
    let mut decls: Vec<Decl<'_>> = Vec::new();
    let mut pending_comments = String::new();
    for line in src.split_inclusive('\n') {
        if let Some(name) = decl_name(line) {
            let mut text = std::mem::take(&mut pending_comments);
            text.push_str(line.strip_prefix("export ").unwrap_or(line));
            decls.push(Decl { name, text });
        } else if line.starts_with("//") {
            pending_comments.push_str(line);
        } else {
            if let Some(last) = decls.last_mut() {
                last.text.push_str(&pending_comments);
                if !line.starts_with("import ") {
                    last.text.push_str(line);
                }
            }
            pending_comments.clear();
        }
    }
    decls
}

/// The identifier tokens a piece of code names.
pub(crate) fn names(code: &str) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    for line in code.lines() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i] as char;
            if is_ident_start(c) {
                let start = i;
                while i < bytes.len() && is_ident_char(bytes[i] as char) {
                    i += 1;
                }
                let member = start >= 1
                    && bytes[start - 1] == b'.'
                    && !(start >= 3 && &bytes[start - 3..start] == b"...");
                if !member {
                    out.insert(&line[start..i]);
                }
            } else if c.is_ascii_digit() {
                while i < bytes.len() && is_ident_char(bytes[i] as char) {
                    i += 1;
                }
            } else {
                i += 1;
            }
        }
    }
    out
}

/// The self-contained client module: the runtime declarations `program`
/// reaches, scoped inside one function that returns the names `program`
/// uses, then `program` itself. The program's own top-level names never
/// shadow a runtime declaration.
pub fn link_client(program: &str) -> String {
    let mut pool = split_decls(CORE_MJS);
    pool.extend(split_decls(CLIENT_STORE_MJS));
    pool.extend(split_decls(CLIENT_VIEW_MJS));
    let mut by_name: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, d) in pool.iter().enumerate() {
        let prev = by_name.insert(d.name, i);
        debug_assert!(prev.is_none(), "runtime declares `{}` twice", d.name);
    }
    let own: BTreeSet<&str> = program.lines().filter_map(decl_name).collect();

    let mut included = vec![false; pool.len()];
    let mut work: Vec<usize> = Vec::new();
    let mut imports: Vec<&str> = Vec::new();
    for name in names(program) {
        if own.contains(name) {
            continue;
        }
        if let Some(&i) = by_name.get(name) {
            imports.push(pool[i].name);
            if !included[i] {
                included[i] = true;
                work.push(i);
            }
        }
    }
    while let Some(i) = work.pop() {
        for name in names(&pool[i].text) {
            if let Some(&j) = by_name.get(name)
                && !included[j]
            {
                included[j] = true;
                work.push(j);
            }
        }
    }

    let mut out = String::new();
    if !imports.is_empty() {
        out.push_str(&format!("const {{ {} }} = (() => {{\n", imports.join(", ")));
        for (d, _) in pool.iter().zip(&included).filter(|(_, inc)| **inc) {
            out.push_str(&d.text);
            if !d.text.ends_with("\n\n") {
                out.push('\n');
            }
        }
        out.push_str(&format!("return {{ {} }};\n}})();\n\n", imports.join(", ")));
    }
    out.push_str(program);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_declarations_with_their_comments() {
        let src = "// header\nimport { a } from \"./x.mjs\";\n\n// Adds.\nexport function add(a, b) {\n  return a + b;\n}\n\nconst T = [\n  1,\n];\nexport class K {\n}\n";
        let decls = split_decls(src);
        let got: Vec<(&str, &str)> = decls.iter().map(|d| (d.name, d.text.as_str())).collect();
        assert_eq!(
            got,
            [
                (
                    "add",
                    "// Adds.\nfunction add(a, b) {\n  return a + b;\n}\n\n"
                ),
                ("T", "const T = [\n  1,\n];\n"),
                ("K", "class K {\n}\n"),
            ]
        );
    }

    #[test]
    fn names_skip_members_and_comments() {
        let got: Vec<&str> =
            names("// NoonMap here\nx.strCmp(y, ...rest); f(OrderKey) // NoonRegex\n")
                .into_iter()
                .collect();
        assert_eq!(got, ["NoonRegex", "OrderKey", "f", "rest", "x", "y"]);
    }

    #[test]
    fn links_only_reached_declarations() {
        let program = "export function mountRoute() {\n  return new ClientStore();\n}\n";
        let linked = link_client(program);
        assert!(linked.starts_with("const { ClientStore } = (() => {\n"));
        assert!(linked.contains("class ClientStore {"));
        assert!(linked.contains("class NoonMap {"));
        assert!(linked.contains("\nreturn { ClientStore };\n})();\n\n"));
        assert!(!linked.contains("import "));
        assert!(!linked.contains("export class"));
        assert!(!linked.contains("class NoonCaseTable"));
        assert!(!linked.contains("function deepEq("));
        assert!(linked.ends_with(program));
    }

    #[test]
    fn program_names_do_not_shadow_the_runtime() {
        let program =
            "export const MAX_SAFE_INT = 5;\nexport function f(a) {\n  return intCheck(a);\n}\n";
        let linked = link_client(program);
        assert!(linked.starts_with("const { intCheck } = (() => {\n"));
        assert!(linked.contains("const MAX_SAFE_INT = 9007199254740991;\n"));
        assert!(linked.ends_with(program));
    }

    #[test]
    fn a_program_without_runtime_names_links_to_itself() {
        let program = "export const A = 1;\n";
        assert_eq!(link_client(program), program);
    }
}
