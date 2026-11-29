use std::path::PathBuf;
use std::process::Command;

fn noon_bin() -> PathBuf {
    if let Ok(path) = std::env::var("NOON_BIN") {
        return PathBuf::from(path);
    }
    PathBuf::from(env!("CARGO_BIN_EXE_noon"))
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
fn cli_check_parses_and_rejects_syntax_error() {
    let dir = std::env::temp_dir().join(format!("noon_slice1_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    let ok_path = dir.join("ok.12pm");
    std::fs::write(&ok_path, "enum Kind\n  A\n  B\nend\n").unwrap();
    let ok = Command::new(noon_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("run noon check ok");
    assert!(
        ok.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    let bad_path = dir.join("bad.12pm");
    std::fs::write(&bad_path, "def f() -> Int\n  let x = 1\n  x\nend\n").unwrap();
    let bad = Command::new(noon_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("run noon check bad");
    assert!(!bad.status.success());
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(stderr.contains("bare assignment"), "stderr: {stderr}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sim_programs() {
    // Runs every `tests/drive/*.12pm` and `examples/*.12pm` simulation once
    // Slice 4 adds `noon drive`. In Slice 1 this verifies the check harness
    // runs cleanly inside the Nix build sandbox.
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
