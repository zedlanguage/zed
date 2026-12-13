//! Regression checks for native handle ownership and script execution modes.
#![forbid(unsafe_code)]
use super::native;
use crate::commands::RunArgs;
use std::fs;
use zed_driver::{OptLevel, SyntaxMode};
use zed_intern::SymId;
use zed_rt::RtContext;

#[test]
fn native_calls_fail_closed_and_check_real_heap_objects() {
    let unit = native::check("test", "main() = 42;", SyntaxMode::Legacy).unwrap();
    assert!(super::session::query_metadata(&unit).is_none());
    let reserved_binding =
        native::check("repl", "__zed_repl_value = 3;", SyntaxMode::Legacy).unwrap();
    assert!(super::session::query_metadata(&reserved_binding).is_none());
    let jit = native::compile(&unit).unwrap();
    let id = SymId(u32::MAX);
    let error = native::evaluate(&jit, &unit, id, 32, zed_span::Span::synthetic()).unwrap_err();
    assert!(error.to_string().contains("E_REPL_RUNTIME"));
    let bad =
        zed_driver::compile_source("bad", "main() -> int = false;", Default::default()).unwrap();
    assert!(native::compile(&bad).is_err());
    let mut rt = RtContext::new(32);
    let owned = rt
        .heap
        .alloc_rope_str_owned("live-heap-rope-payload")
        .unwrap();
    assert!(native::check_heap(&rt).is_err());
    let mut unrelated = RtContext::new(32);
    let failed_release = unrelated.heap.release(owned);
    assert!(native::check_release(&failed_release).is_err());
    rt.heap.release(failed_release.unwrap_err().owned).unwrap();
    native::check_heap(&rt).unwrap();
}

#[test]
fn scripts_execute_with_nan_origin_across_native_kernel_and_oracle() {
    let dir = std::env::temp_dir().join(format!("zedc-script-nan-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.zed");
    let mut args = RunArgs {
        file: &file,
        stack_limit: 64,
        replay_record: None,
        port: Default::default(),
        opt: OptLevel::Fast,
        middle_end: zed_driver::MiddleEndLevel::Release,
        enable_proof_opts: true,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::Legacy,
        interp: false,
        diff_interp: false,
        debug_nan_origin: true,
        cli_args: &[],
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    fs::write(&file, "#!/usr/bin/env -S zedc run\nmain() = 2;").unwrap();
    assert!(crate::cmd_run_pkg(&args, true).is_err());
    assert_eq!(crate::cmd_run_pkg(&args, false).unwrap(), "2");
    args.diff_interp = true;
    assert!(crate::cmd_run_pkg(&args, false).is_ok());
    args.diff_interp = false;
    args.interp = true;
    fs::write(&file, "#!/usr/bin/env -S zedc run\nmain() = \"NaN\";").unwrap();
    assert!(crate::cmd_run_pkg(&args, false).unwrap().contains("NaN"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn interactive_prompt_emits_banner_without_external_tools() {
    struct FailWrite(bool);
    impl std::io::Write for FailWrite {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            if self.0 {
                Err(std::io::Error::other("write failed"))
            } else {
                Ok(buf.len())
            }
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::other("flush failed"))
        }
    }
    let plain = super::ReplArgs {
        batch: false,
        json: false,
        dot_assign: false,
        stack_limit: 64,
    };
    let mut input = &b"\n2+2\nunknown\n:q\n"[..];
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let res = super::run_io(&plain, true, &mut input, &mut out, &mut err).unwrap();
    assert!(res.is_empty());
    assert!(String::from_utf8(out).unwrap().starts_with("4\nerror:"));
    assert_eq!(String::from_utf8(err).unwrap(), "zed> zed> zed> zed> ");

    let json = super::ReplArgs {
        json: true,
        ..plain
    };
    let mut j_in = &b"2+2\nunknown\n"[..];
    let (mut j_out, mut j_err) = (Vec::new(), Vec::new());
    super::run_io(&json, false, &mut j_in, &mut j_out, &mut j_err).unwrap();
    let rendered = String::from_utf8(j_out).unwrap();
    assert!(rendered.contains("\"ok\":true") && rendered.contains("\"ok\":false"));

    let mut e1 = &b"2+2\n"[..];
    assert!(super::run_io(&plain, true, &mut e1, &mut Vec::new(), &mut FailWrite(true)).is_err());
    let mut e2 = &b"2+2\n"[..];
    assert!(
        super::run_io(
            &plain,
            true,
            &mut e2,
            &mut Vec::new(),
            &mut FailWrite(false)
        )
        .is_err()
    );
    let mut e3 = &b"2+2\n"[..];
    assert!(
        super::run_io(
            &plain,
            false,
            &mut e3,
            &mut FailWrite(false),
            &mut Vec::new()
        )
        .is_err()
    );
}
