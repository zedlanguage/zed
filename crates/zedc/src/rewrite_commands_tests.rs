//! In-process unit tests covering `zedc rewrite --verify-equiv` happy paths,
//! `--apply`, `--json`, `--scope`, `--after-file`, and fail-closed mismatches.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_stage::{DEFAULT_MEM_LIMIT_BYTES, DEFAULT_WORK_LIMIT};

use crate::rewrite_commands::RewriteArgs;
use crate::{Command, command_wants_json, execute};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> Result<std::path::PathBuf, Box<dyn Error>> {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zedc-rewrite-{tag}-{}-{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn base_args(target: &str) -> RewriteArgs {
    RewriteArgs {
        target: target.to_owned(),
        file: None,
        to: None,
        after_file: None,
        scope: None,
        verify_equiv: false,
        apply: false,
        work_limit: DEFAULT_WORK_LIMIT,
        mem_limit: DEFAULT_MEM_LIMIT_BYTES,
        json: false,
    }
}

#[test]
fn rewrite_dry_run_verify_equiv_json_and_apply() -> TestRes {
    let dir = temp_dir("happy")?;
    let file = dir.join("prog.zed");
    let orig = "calc(x: int) -> int = x + 0;\nmain() -> int = calc(42);\n";
    fs::write(&file, orig)?;

    // 1. Dry-run with --verify-equiv (text output, file untouched on disk).
    let mut a1 = base_args("$A + 0");
    a1.file = Some(file.clone());
    a1.to = Some("$A".to_owned());
    a1.scope = Some("calc".to_owned());
    a1.verify_equiv = true;
    let cmd1 = Command::Rewrite(a1);
    assert!(!command_wants_json(&cmd1));
    let out1 = execute(cmd1)?;
    assert!(out1.contains("dry-run"));
    assert!(out1.contains("equiv-verified cert="));
    assert!(out1.contains("residual-alpha-identical"));
    assert_eq!(fs::read_to_string(&file)?, orig);

    // 2. --verify-equiv + --json + --apply writes atomically after proof succeeds.
    let mut a2 = base_args("$A + 0");
    a2.file = Some(file.clone());
    a2.to = Some("$A".to_owned());
    a2.verify_equiv = true;
    a2.apply = true;
    a2.json = true;
    let cmd2 = Command::Rewrite(a2);
    assert!(command_wants_json(&cmd2));
    let out2 = execute(cmd2)?;
    assert!(out2.contains("\"schema\":\"zedc.rewrite.v1\""));
    assert!(out2.contains("\"verified\":true"));
    assert!(out2.contains("\"applied\":true"));
    let updated = fs::read_to_string(&file)?;
    assert!(!updated.contains("+ 0"));

    // 3. Running without --verify-equiv works in dry-run too, and AlphaIdentical + text --apply.
    let mut a3 = base_args("$A");
    a3.file = Some(file.clone());
    a3.to = Some("$A".to_owned());
    let out3 = execute(Command::Rewrite(a3))?;
    assert!(out3.contains("dry-run"));

    let mut a4 = base_args(&file.display().to_string());
    a4.after_file = Some(file.clone());
    a4.verify_equiv = true;
    let out4 = execute(Command::Rewrite(a4))?;
    assert!(out4.contains("alpha-identical"));

    fs::write(&file, orig)?;
    let mut a5 = base_args("$A + 0");
    a5.file = Some(file.clone());
    a5.to = Some("$A".to_owned());
    a5.verify_equiv = true;
    a5.apply = true;
    let out5 = execute(Command::Rewrite(a5))?;
    assert!(out5.contains("applied"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn rewrite_after_file_fail_closed_preserves_disk_and_reports_witness() -> TestRes {
    let dir = temp_dir("fail")?;
    let before = dir.join("before.zed");
    let after_ok = dir.join("after_ok.zed");
    let after_bad = dir.join("after_bad.zed");

    let src_before = "pick(b: bool) -> int = if b { 10 } else { 20 };\n";
    let src_ok = "pick(b: bool) -> int = if !b { 20 } else { 10 };\n";
    let src_bad = "pick(b: bool) -> int = if b { 10 } else { 99 };\n";
    fs::write(&before, src_before)?;
    fs::write(&after_ok, src_ok)?;
    fs::write(&after_bad, src_bad)?;

    // Equivalent --after-file succeeds with exhaustive-domain-verified.
    let mut ok_args = base_args(&before.display().to_string());
    ok_args.after_file = Some(after_ok);
    ok_args.verify_equiv = true;
    let ok_out = execute(Command::Rewrite(ok_args))?;
    assert!(ok_out.contains("exhaustive-domain-verified"));

    // Corrupted --after-file with --apply + --verify-equiv MUST fail closed and NOT touch disk!
    let mut bad_text = base_args(&before.display().to_string());
    bad_text.after_file = Some(after_bad.clone());
    bad_text.verify_equiv = true;
    bad_text.apply = true;
    assert!(execute(Command::Rewrite(bad_text)).is_err());
    assert_eq!(fs::read_to_string(&before)?, src_before);

    // Corrupted --after-file with --json returns structured counterexample witness.
    let mut bad_json = base_args(&before.display().to_string());
    bad_json.after_file = Some(after_bad);
    bad_json.verify_equiv = true;
    bad_json.json = true;
    let err = execute(Command::Rewrite(bad_json)).err();
    let msg = err.map_or_else(String::new, |e| e.to_string());
    assert!(msg.contains("zedc.rewrite.error.v1"));
    assert!(msg.contains("counterexample_inputs"));

    // Missing required CLI args, invalid pattern, and nonexistent files fail cleanly.
    assert!(execute(Command::Rewrite(base_args("$A + 0"))).is_err());
    let mut no_file = base_args("$A + 0");
    no_file.to = Some("$A".to_owned());
    assert!(execute(Command::Rewrite(no_file)).is_err());

    let mut bad_pat = base_args("$A +");
    bad_pat.file = Some(before.clone());
    bad_pat.to = Some("$A".to_owned());
    assert!(execute(Command::Rewrite(bad_pat)).is_err());

    let missing_path = dir.join("does_not_exist.zed");
    let mut bad_src = base_args("$A + 0");
    bad_src.file = Some(missing_path.clone());
    bad_src.to = Some("$A".to_owned());
    assert!(execute(Command::Rewrite(bad_src)).is_err());

    let mut bad_after_b = base_args(&missing_path.display().to_string());
    bad_after_b.after_file = Some(before.clone());
    assert!(execute(Command::Rewrite(bad_after_b)).is_err());

    let mut bad_after_a = base_args(&before.display().to_string());
    bad_after_a.after_file = Some(missing_path);
    assert!(execute(Command::Rewrite(bad_after_a)).is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
