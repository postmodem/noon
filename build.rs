//! Embeds the Lean prelude: `proofs/lakefile.toml`, `proofs/Noon.lean`, and
//! every file under `proofs/Noon/`, as `(path, bytes)` pairs in path order,
//! paths relative to `proofs/`.

use std::path::{Path, PathBuf};

fn files_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read `{}`: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            files_under(&p, out);
        } else if p.extension().is_some_and(|e| e == "lean") {
            out.push(p);
        }
    }
}

fn main() {
    let root = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let proofs = root.join("proofs");
    let mut files = vec![proofs.join("lakefile.toml"), proofs.join("Noon.lean")];
    files_under(&proofs.join("Noon"), &mut files);
    let mut entries: Vec<(String, PathBuf)> = files
        .into_iter()
        .map(|p| {
            let rel = p
                .strip_prefix(&proofs)
                .unwrap()
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            (rel, p)
        })
        .collect();
    entries.sort();
    let mut out = String::from("/// The embedded Lean prelude: `(path, bytes)` in path order.\n");
    out.push_str("pub const PRELUDE: &[(&str, &[u8])] = &[\n");
    for (rel, p) in &entries {
        out.push_str(&format!(
            "    ({rel:?}, include_bytes!({:?})),\n",
            p.display().to_string()
        ));
    }
    out.push_str("];\n");
    let dest = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("prelude.rs");
    std::fs::write(dest, out).unwrap();
    println!("cargo:rerun-if-changed=proofs/lakefile.toml");
    println!("cargo:rerun-if-changed=proofs/Noon.lean");
    println!("cargo:rerun-if-changed=proofs/Noon");
    for (_, p) in &entries {
        println!("cargo:rerun-if-changed={}", p.display());
    }
}
