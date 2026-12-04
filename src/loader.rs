//! Multi-file `.noon` loader with portable path validation, disk-case matching,
//! symlink confinement, diamond DAG deduplication, and cycle diagnostics.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use crate::ast::{Item, Program, RequireDecl};
use crate::diag::Diagnostic;
use crate::parser;
use crate::source::{FileId, SourceMap, Span};

pub enum LoadError {
    Message(String),
    Diagnostics(Vec<Diagnostic>),
}

/// Loads the entry `.noon` file and its transitive `require` closure into `sources`,
/// returning the merged whole-program AST and root `FileId`.
pub fn load_program(
    sources: &mut SourceMap,
    entry_path: &Path,
    explicit_migrations: Option<&Path>,
) -> Result<(Program, FileId), LoadError> {
    if entry_path.is_dir() {
        return Err(LoadError::Message(directory_entry_hint(entry_path)));
    }

    let entry_text = std::fs::read_to_string(entry_path)
        .map_err(|e| LoadError::Message(format!("cannot read `{}`: {e}", entry_path.display())))?;

    let raw_parent = match entry_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let program_dir = std::fs::canonicalize(raw_parent).map_err(|e| {
        LoadError::Message(format!(
            "cannot resolve directory `{}`: {e}",
            raw_parent.display()
        ))
    })?;
    let canonical_entry = std::fs::canonicalize(entry_path).map_err(|e| {
        LoadError::Message(format!("cannot resolve `{}`: {e}", entry_path.display()))
    })?;

    let cli_dir_prefix = entry_cli_dir_prefix(entry_path);
    let root_display = normalize_slashes(&entry_path.to_string_lossy());
    let root_id = sources.add(root_display.clone(), entry_path.to_path_buf(), entry_text);
    sources.set_root(root_id, program_dir.clone());

    let mut excluded_migration_dirs = Vec::new();
    let sibling_mig = program_dir.join("migrations");
    if let Ok(canon) = std::fs::canonicalize(&sibling_mig)
        && canon.is_dir()
    {
        excluded_migration_dirs.push(canon);
    }
    if let Some(exp) = explicit_migrations
        && let Ok(canon) = std::fs::canonicalize(exp)
        && canon.is_dir()
        && !excluded_migration_dirs.contains(&canon)
    {
        excluded_migration_dirs.push(canon);
    }

    let mut loader = Loader {
        sources,
        program_dir,
        cli_dir_prefix,
        excluded_migration_dirs,
        loaded: HashMap::new(),
        loaded_rel: BTreeSet::new(),
        active: Vec::new(),
        items: Vec::new(),
        errors: Vec::new(),
    };

    loader.load_file(root_id, canonical_entry, root_display);

    if !loader.errors.is_empty() {
        return Err(LoadError::Diagnostics(loader.errors));
    }

    let rel_paths: Vec<String> = loader.loaded_rel.into_iter().collect();
    let items = loader.items;
    sources.set_loaded_rel_paths(rel_paths);

    Ok((
        Program {
            requires: Vec::new(),
            items,
        },
        root_id,
    ))
}

struct ActiveFrame {
    canonical: PathBuf,
    display: String,
    /// Span of the `require` directive in the *previous* frame that entered this file.
    entered_via: Option<Span>,
}

struct Loader<'a> {
    sources: &'a mut SourceMap,
    program_dir: PathBuf,
    cli_dir_prefix: Option<String>,
    excluded_migration_dirs: Vec<PathBuf>,
    loaded: HashMap<PathBuf, FileId>,
    loaded_rel: BTreeSet<String>,
    active: Vec<ActiveFrame>,
    items: Vec<Item>,
    errors: Vec<Diagnostic>,
}

impl<'a> Loader<'a> {
    fn load_file(&mut self, file_id: FileId, canonical_path: PathBuf, display: String) {
        self.loaded.insert(canonical_path.clone(), file_id);
        if let Ok(rel) = canonical_path.strip_prefix(&self.program_dir) {
            self.loaded_rel.insert(path_to_posix(rel));
        }

        let text = self.sources.file(file_id).text.clone();
        let parsed = match parser::parse(file_id, &text) {
            Ok(prog) => prog,
            Err(errs) => {
                self.errors.extend(errs);
                return;
            }
        };

        let cur_dir = canonical_path
            .parent()
            .unwrap_or(&self.program_dir)
            .to_path_buf();

        self.active.push(ActiveFrame {
            canonical: canonical_path,
            display,
            entered_via: None,
        });

        let mut seen_in_file: HashMap<PathBuf, Span> = HashMap::new();
        for req in &parsed.requires {
            self.process_require(&cur_dir, req, &mut seen_in_file);
        }

        self.active.pop();
        self.items.extend(parsed.items);
    }

    fn process_require(
        &mut self,
        cur_dir: &Path,
        req: &RequireDecl,
        seen_in_file: &mut HashMap<PathBuf, Span>,
    ) {
        let segments = match validate_require_path(&req.path, req.path_span) {
            Ok(segs) => segs,
            Err(diag) => {
                self.errors.push(diag);
                return;
            }
        };

        let resolved = match resolve_exact_case(cur_dir, &segments, &req.path, req.path_span) {
            Ok(path) => path,
            Err(diag) => {
                self.errors.push(diag);
                return;
            }
        };

        let canonical_target = match std::fs::canonicalize(&resolved) {
            Ok(c) => c,
            Err(e) => {
                self.errors.push(Diagnostic::new(
                    format!("cannot resolve required file `{}.noon`: {e}", req.path),
                    req.path_span,
                ));
                return;
            }
        };

        if !canonical_target.starts_with(&self.program_dir) {
            self.errors.push(
                Diagnostic::new(
                    "`require` path escapes the application directory",
                    req.path_span,
                )
                .label("required files must stay inside the entry file's directory"),
            );
            return;
        }

        if self
            .excluded_migration_dirs
            .iter()
            .any(|mdir| canonical_target.starts_with(mdir))
        {
            self.errors.push(
                Diagnostic::new(
                    "migrations are loaded automatically from `migrations/`; do not `require` them",
                    req.path_span,
                )
                .label("remove this `require` directive"),
            );
            return;
        }

        if let Some(&prev_span) = seen_in_file.get(&canonical_target) {
            self.errors.push(
                Diagnostic::new(format!("duplicate `require \"{}\"`", req.path), req.span)
                    .note("first required here", prev_span),
            );
            return;
        }
        seen_in_file.insert(canonical_target.clone(), req.span);

        if let Some(cycle_start) = self
            .active
            .iter()
            .position(|frame| frame.canonical == canonical_target)
        {
            let target_display = self.active[cycle_start].display.clone();
            let mut chain: Vec<String> = self.active[cycle_start..]
                .iter()
                .map(|f| format!("`{}`", f.display))
                .collect();
            chain.push(format!("`{target_display}`"));
            let mut diag = Diagnostic::new(
                format!("circular `require`: {}", chain.join(" -> ")),
                req.span,
            )
            .label(format!("cycles back to `{target_display}`"));

            // Attach multi-hop notes in reverse (or forward) chain order for intermediate hops.
            for idx in (cycle_start + 1)..self.active.len() {
                if let Some(edge_span) = self.active[idx].entered_via {
                    let from = &self.active[idx - 1].display;
                    let to = &self.active[idx].display;
                    diag = diag.note(format!("`{from}` requires `{to}` here"), edge_span);
                }
            }
            self.errors.push(diag);
            return;
        }

        // Diamond DAG reuse: already loaded once.
        if self.loaded.contains_key(&canonical_target) {
            return;
        }

        let text = match std::fs::read_to_string(&canonical_target) {
            Ok(t) => t,
            Err(e) => {
                self.errors.push(Diagnostic::new(
                    format!("cannot read required file `{}.noon`: {e}", req.path),
                    req.path_span,
                ));
                return;
            }
        };

        let rel_posix = canonical_target
            .strip_prefix(&self.program_dir)
            .map(path_to_posix)
            .unwrap_or_else(|_| format!("{}.noon", req.path));
        let display = match &self.cli_dir_prefix {
            Some(prefix) => format!("{prefix}/{rel_posix}"),
            None => rel_posix,
        };

        let fid = self
            .sources
            .add(display.clone(), canonical_target.clone(), text);

        // Temporarily record the edge span on the frame we're about to push.
        self.load_file_with_edge(fid, canonical_target, display, req.span);
    }

    fn load_file_with_edge(
        &mut self,
        file_id: FileId,
        canonical_path: PathBuf,
        display: String,
        edge_span: Span,
    ) {
        self.loaded.insert(canonical_path.clone(), file_id);
        if let Ok(rel) = canonical_path.strip_prefix(&self.program_dir) {
            self.loaded_rel.insert(path_to_posix(rel));
        }

        let text = self.sources.file(file_id).text.clone();
        let parsed = match parser::parse(file_id, &text) {
            Ok(prog) => prog,
            Err(errs) => {
                self.errors.extend(errs);
                return;
            }
        };

        let cur_dir = canonical_path
            .parent()
            .unwrap_or(&self.program_dir)
            .to_path_buf();

        self.active.push(ActiveFrame {
            canonical: canonical_path,
            display,
            entered_via: Some(edge_span),
        });

        let mut seen_in_file: HashMap<PathBuf, Span> = HashMap::new();
        for req in &parsed.requires {
            self.process_require(&cur_dir, req, &mut seen_in_file);
        }

        self.active.pop();
        self.items.extend(parsed.items);
    }
}

fn validate_require_path(raw: &str, span: Span) -> Result<Vec<&str>, Diagnostic> {
    if raw.is_empty() {
        return Err(Diagnostic::new("`require` path cannot be empty", span)
            .label("write a relative path like `require \"schema\"`"));
    }
    if raw.starts_with('/') {
        return Err(
            Diagnostic::new("`require` path must be relative, not absolute", span)
                .label("remove the leading `/`"),
        );
    }
    if raw.contains('\\') {
        return Err(
            Diagnostic::new("`require` path must use `/` separators, not `\\`", span)
                .label("replace `\\` with `/`"),
        );
    }
    if raw.len() >= 5 && raw.as_bytes()[raw.len() - 5..].eq_ignore_ascii_case(b".noon") {
        let stem = &raw[..raw.len() - 5];
        return Err(Diagnostic::new("omit `.noon` from `require` path", span)
            .label(format!("write `require \"{stem}\"`")));
    }

    let mut segments = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() {
            return Err(
                Diagnostic::new(format!("invalid `require` path `{raw}`"), span)
                    .label("path cannot contain empty segments or a trailing `/`"),
            );
        }
        if seg == "." || seg == ".." {
            return Err(Diagnostic::new(
                format!("`require` path `{raw}` cannot contain `{seg}` segments"),
                span,
            )
            .label("use a relative path without `.` or `..`"));
        }
        if seg.starts_with(' ') || seg.ends_with(' ') || seg.ends_with('.') {
            return Err(
                Diagnostic::new(format!("invalid `require` path segment `{seg}`"), span)
                    .label("segments cannot begin or end with space or end with `.`"),
            );
        }
        if !seg
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b' '))
        {
            return Err(Diagnostic::new(
                format!("invalid character in `require` path segment `{seg}`"),
                span,
            )
            .label("use only ASCII letters, digits, `_`, `-`, `.`, and spaces"));
        }
        if is_windows_reserved_device_name(seg) {
            return Err(Diagnostic::new(
                format!("`require` path segment `{seg}` is a reserved device name"),
                span,
            )
            .label("choose a portable cross-platform filename"));
        }
        segments.push(seg);
    }

    Ok(segments)
}

fn is_windows_reserved_device_name(seg: &str) -> bool {
    let stem = seg.split('.').next().unwrap_or(seg);
    let upper = stem.to_ascii_uppercase();
    matches!(
        upper.as_str(),
        "CON"
            | "PRN"
            | "AUX"
            | "NUL"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
    )
}

fn resolve_exact_case(
    base_dir: &Path,
    segments: &[&str],
    raw: &str,
    span: Span,
) -> Result<PathBuf, Diagnostic> {
    let mut cur = base_dir.to_path_buf();
    let last_idx = segments.len() - 1;

    for (i, &seg) in segments.iter().enumerate() {
        let wanted = if i == last_idx {
            format!("{seg}.noon")
        } else {
            seg.to_string()
        };

        match match_dir_entry(&cur, &wanted) {
            MatchEntry::Exact(actual_path) => {
                if i == last_idx {
                    if actual_path.is_dir() {
                        return Err(Diagnostic::new(
                            format!("`{raw}.noon` is a directory, not a `.noon` file"),
                            span,
                        ));
                    }
                    return Ok(actual_path);
                } else {
                    if !actual_path.is_dir() {
                        return Err(Diagnostic::new(
                            format!("cannot find required file `{raw}.noon`"),
                            span,
                        ));
                    }
                    cur = actual_path;
                }
            }
            MatchEntry::CaseMismatch(actual_name) => {
                return Err(Diagnostic::new(
                    format!("file `{raw}.noon` does not match on-disk casing"),
                    span,
                )
                .label(format!("the file on disk is named `{actual_name}`")));
            }
            MatchEntry::Missing => {
                return Err(Diagnostic::new(
                    format!("cannot find required file `{raw}.noon`"),
                    span,
                ));
            }
        }
    }

    Err(Diagnostic::new(
        format!("cannot find required file `{raw}.noon`"),
        span,
    ))
}

enum MatchEntry {
    Exact(PathBuf),
    CaseMismatch(String),
    Missing,
}

fn match_dir_entry(dir: &Path, wanted: &str) -> MatchEntry {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return MatchEntry::Missing;
    };
    let mut case_matches = Vec::new();
    for entry in entries.flatten() {
        let os_name = entry.file_name();
        let Some(name_str) = os_name.to_str() else {
            continue;
        };
        if name_str == wanted {
            return MatchEntry::Exact(entry.path());
        }
        if name_str.eq_ignore_ascii_case(wanted) {
            case_matches.push(name_str.to_string());
        }
    }
    case_matches.sort();
    if let Some(actual) = case_matches.into_iter().next() {
        MatchEntry::CaseMismatch(actual)
    } else {
        MatchEntry::Missing
    }
}

fn directory_entry_hint(dir: &Path) -> String {
    let display = normalize_slashes(&dir.to_string_lossy());
    let trimmed = display.trim_end_matches('/');
    let app_candidate = dir.join("app.noon");
    if app_candidate.is_file() {
        return format!(
            "`{display}` is a directory; pass the entry `.noon` file (e.g. `{trimmed}/app.noon`)"
        );
    }
    if let Ok(entries) = std::fs::read_dir(dir) {
        let mut noon_files: Vec<String> = entries
            .flatten()
            .filter_map(|e| {
                let p = e.path();
                if p.is_file()
                    && p.extension().and_then(|s| s.to_str()) == Some("noon")
                    && let Some(name) = p.file_name().and_then(|n| n.to_str())
                {
                    return Some(name.to_string());
                }
                None
            })
            .collect();
        noon_files.sort();
        if noon_files.len() == 1 {
            return format!(
                "`{display}` is a directory; pass the entry `.noon` file (e.g. `{trimmed}/{}`)",
                noon_files[0]
            );
        }
    }
    format!("`{display}` is a directory; pass the entry `.noon` file")
}

fn entry_cli_dir_prefix(entry_path: &Path) -> Option<String> {
    let parent = entry_path.parent()?;
    if parent.as_os_str().is_empty() || parent == Path::new(".") {
        None
    } else {
        let s = normalize_slashes(&parent.to_string_lossy());
        let trimmed = s.trim_end_matches('/');
        if trimmed.is_empty() {
            None
        } else {
            Some(trimmed.to_string())
        }
    }
}

fn normalize_slashes(s: &str) -> String {
    s.replace('\\', "/")
}

fn path_to_posix(p: &Path) -> String {
    p.components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf8_require_path_does_not_panic() {
        let span = Span::new(FileId(0), 0, 1);
        assert!(validate_require_path("😀😀", span).is_err());
        assert!(validate_require_path("foo.noon", span).is_err());
    }
}
