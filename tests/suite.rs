use std::path::{Path, PathBuf};
use std::process::Command;

fn noon_bin() -> PathBuf {
    if let Ok(path) = std::env::var("NOON_BIN") {
        return PathBuf::from(path);
    }
    PathBuf::from(env!("CARGO_BIN_EXE_noon"))
}

fn update_expect() -> bool {
    std::env::var("UPDATE_EXPECT").as_deref() == Ok("1")
}

fn assert_golden(expected_path: &Path, actual: &str) {
    if update_expect() {
        std::fs::write(expected_path, actual).expect("write expected golden");
        return;
    }
    let expected = std::fs::read_to_string(expected_path).unwrap_or_else(|_| {
        panic!(
            "missing golden file `{}`; re-run with UPDATE_EXPECT=1",
            expected_path.display()
        )
    });
    assert_eq!(
        actual,
        expected,
        "mismatch in `{}` (run with UPDATE_EXPECT=1 to update)",
        expected_path.display()
    );
}

#[test]
fn cli_version_and_help() {
    let out = Command::new(noon_bin())
        .arg("--version")
        .output()
        .expect("run noon --version");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("noon 0.1.0"));
}

#[test]
fn fail_programs() {
    let fail_dir = PathBuf::from("tests/fail");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&fail_dir)
        .expect("read tests/fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("12pm"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "tests/fail must contain .12pm tests");

    for path in entries {
        let out = Command::new(noon_bin())
            .args(["check", path.to_str().unwrap()])
            .output()
            .expect("run noon check");
        assert!(
            !out.status.success(),
            "expected `{}` to fail `noon check`, but it succeeded",
            path.display()
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        let err_path = path.with_extension("err");
        assert_golden(&err_path, &stderr);
    }
}

#[test]
fn sim_programs() {
    let drive_dir = PathBuf::from("tests/drive");
    if drive_dir.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&drive_dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("12pm"))
            .collect();
        entries.sort();
        for path in entries {
            let out = Command::new(noon_bin())
                .args(["check", path.to_str().unwrap()])
                .output()
                .expect("run noon check");
            assert!(
                out.status.success(),
                "{}: {}",
                path.display(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
