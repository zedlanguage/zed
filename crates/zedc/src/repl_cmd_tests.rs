//! Comprehensive unit tests for `repl_cmd` covering `FutamuraMode`,
//! `MultiLineBuffer`, `FutamuraState` (`clear_revision_slots`, `reset`,
//! `inspect_ir`, `format_stats`, `check_four_mode_parity`, `try_eval_query`
//! promotion & error fallbacks), `format_live_value`, and `run_repl_script`.

#![forbid(unsafe_code)]

use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_hash::{Domain, Hasher};
use zed_kernel::Value;

use super::{
    FutamuraMode, FutamuraState, MultiLineBuffer, MultiLineStatus, format_live_value,
    run_repl_script, verify_four_mode_canonical,
};

#[test]
fn repl_cmd_mode_parse_and_multiline_buffer_all_delimiters() {
    assert_eq!(
        FutamuraMode::parse("auto").expect("auto"),
        FutamuraMode::Auto
    );
    assert_eq!(
        FutamuraMode::parse(" interp ").expect("interp"),
        FutamuraMode::Interp
    );
    assert_eq!(FutamuraMode::parse("jit").expect("jit"), FutamuraMode::Jit);
    assert!(FutamuraMode::parse("unknown").is_err());
    assert_eq!(FutamuraMode::Auto.as_str(), "auto");
    assert_eq!(FutamuraMode::Interp.as_str(), "interp");
    assert_eq!(FutamuraMode::Jit.as_str(), "jit");

    let mut buf = MultiLineBuffer::new();
    assert_eq!(
        buf.push_line("   "),
        MultiLineStatus::Complete(String::new())
    );
    assert_eq!(
        buf.push_line("  :stats  "),
        MultiLineStatus::Complete(":stats".to_owned())
    );
    // Unclosed brace + unclosed quoted string + flush_eof returning Some(...)
    assert_eq!(buf.push_line("f() = {"), MultiLineStatus::Incomplete);
    assert!(buf.is_pending());
    assert_eq!(
        buf.push_line("  local s = \"unterminated"),
        MultiLineStatus::Incomplete
    );
    assert_eq!(
        buf.push_line("  1 }"),
        MultiLineStatus::Complete("f() = {\n  local s = \"unterminated\n  1 }".to_owned())
    );
    assert!(!buf.is_pending());

    assert_eq!(buf.push_line("(1 +"), MultiLineStatus::Incomplete);
    let flushed = buf.flush_eof();
    assert_eq!(flushed.as_deref(), Some("(1 +"));
    assert_eq!(buf.flush_eof(), None);
}

#[test]
fn repl_cmd_futamura_inspect_stats_promotion_cache_reset_and_parity() -> anyhow::Result<()> {
    let mut st = FutamuraState::new(4096);
    assert_eq!(st.mode(), FutamuraMode::Auto);

    // inspect_ir in BOTH Legacy and DotAssign modes
    let ir_leg = st.inspect_ir("", "20 + 22", SyntaxMode::Legacy)?;
    assert!(ir_leg.contains("rc_verified=true"));
    let ir_dot = st.inspect_ir("", "20 + 22", SyntaxMode::DotAssign)?;
    assert!(ir_dot.contains("trace_cert=true"));
    assert!(
        st.inspect_ir("", "1 + true", SyntaxMode::DotAssign)
            .is_err()
    );

    // Auto mode: 1st call adds slot (InterpretedZir), 2nd hits slot cache, 3rd+ promotes to NativeCodePage
    let unit = compile_source_with_mode(
        "<repl>",
        "__zed_repl_value() -> int = 20 + 22;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let key = Hasher::hash_str(Domain::Source, "auto_q");
    for _ in 0..4 {
        let got = st.try_eval_query(key, &unit, "", "20 + 22", SyntaxMode::Legacy)?;
        assert_eq!(got.as_deref(), Some("42"));
    }
    let stats = st.format_stats(1, 1);
    assert!(stats.contains("mode=auto"));
    assert!(stats.contains("active_slots=1"));
    assert!(stats.contains("native_evals="));

    // clear_revision_slots & reset reclaim slots and preserve mode
    st.set_mode(FutamuraMode::Jit);
    st.reset();
    assert_eq!(st.mode(), FutamuraMode::Jit);
    assert!(st.format_stats(0, 0).contains("active_slots=0"));

    // Runtime failure atom (`#divByZero`) hits format_live_value failure check + bail
    let div0_unit = compile_source_with_mode(
        "<repl>",
        "__zed_repl_value() -> int | #divByZero = 1 div 0;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let key_div0 = Hasher::hash_str(Domain::Source, "div0_q");
    assert!(
        st.try_eval_query(key_div0, &div0_unit, "", "1 div 0", SyntaxMode::Legacy)
            .is_err()
    );

    // Exponential string growth triggers interpret_zir & live_invoke error paths
    let oom_session =
        "grow(s: Utf8String, n: int) -> Utf8String = if n <= 0 then s else grow(s ++ s, n - 1);";
    let oom_unit = compile_source_with_mode(
        "<repl>",
        &format!("{oom_session}\n__zed_repl_value() -> Utf8String = grow(\"abcdefgh\", 28);\n"),
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let key_oom = Hasher::hash_str(Domain::Source, "oom_q");
    let mut st_auto = FutamuraState::new(4096);
    assert_eq!(
        st_auto.try_eval_query(
            key_oom,
            &oom_unit,
            oom_session,
            "grow(\"abcdefgh\", 28)",
            SyntaxMode::Legacy
        )?,
        None
    );
    let mut st_interp = FutamuraState::new(4096);
    st_interp.set_mode(FutamuraMode::Interp);
    assert!(
        st_interp
            .try_eval_query(
                key_oom,
                &oom_unit,
                oom_session,
                "grow(\"abcdefgh\", 28)",
                SyntaxMode::Legacy
            )
            .is_err()
    );
    assert!(
        st_interp
            .check_four_mode_parity(oom_session, "grow(\"abcdefgh\", 28)", SyntaxMode::Legacy)
            .is_err()
    );
    assert!(
        st_interp
            .check_four_mode_parity(oom_session, "grow(\"abcdefgh\", 28)", SyntaxMode::DotAssign)
            .is_err()
    );

    // Float query via try_eval_query + unsupported Value::UnboundKey in format_live_value
    let float_unit = compile_source_with_mode(
        "<repl>",
        "__zed_repl_value() -> f64 = 2.5;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let key_f = Hasher::hash_str(Domain::Source, "float_q");
    assert_eq!(
        st_interp
            .try_eval_query(key_f, &float_unit, "", "2.5", SyntaxMode::Legacy)?
            .as_deref(),
        Some("2.5")
    );
    assert!(format_live_value(&unit, &Value::UnboundKey, 4096).is_err());

    // Direct verify_four_mode_canonical positive & divergence negative control
    verify_four_mode_canonical(&[
        "int:42".to_owned(),
        "int:42".to_owned(),
        "int:42".to_owned(),
        "int:42".to_owned(),
    ])?;
    assert!(
        verify_four_mode_canonical(&[
            "int:42".to_owned(),
            "int:43".to_owned(),
            "int:42".to_owned(),
            "int:42".to_owned(),
        ])
        .is_err()
    );

    // Revoked capabilities exercise fail-closed live_add_fn fallback, compile_zir_to_native error,
    // and verify_external_zir error branches cleanly.
    let mut st_rev_patch = FutamuraState::new(4096);
    st_rev_patch.patch_cap.revoke();
    assert!(
        st_rev_patch
            .check_four_mode_parity("", "1 + 2", SyntaxMode::Legacy)
            .is_err()
    );
    assert!(
        st_rev_patch
            .try_eval_query(key, &unit, "", "20 + 22", SyntaxMode::Legacy)
            .is_err()
    );
    let mut st_rev_eval = FutamuraState::new(4096);
    st_rev_eval.eval_cap.revoke();
    assert!(st_rev_eval.verify_unit_artifact(&unit).is_err());
    assert!(
        st_rev_eval
            .try_eval_query(key, &unit, "", "20 + 22", SyntaxMode::Legacy)
            .is_err()
    );

    // run_repl_script across DotAssign + JSON + :mode + :ir + :stats + :parity + :reset
    let out = run_repl_script(
        ":mode auto\n:ir 1 + 2\n:stats\n:parity 1 + 2\n:reset\n:quit\n",
        true,
        true,
        4096,
    )?;
    assert!(!out.is_empty());

    // :reset must preserve user-selected Futamura mode (`jit` / `interp`) while clearing defs.
    let reset_jit = run_repl_script(
        ":mode jit\nx = 42;\nx + 1\n:reset\n:mode\n:vars\n:mode interp\n:reset\n:mode\n:quit\n",
        true,
        true,
        4096,
    )?;
    let results: Vec<String> = reset_jit
        .lines()
        .map(|line| {
            let v: serde_json::Value = serde_json::from_str(line).expect("valid repl json");
            v["result"].as_str().unwrap_or("").to_owned()
        })
        .collect();
    assert_eq!(results[0], "jit");
    assert_eq!(results[2], "43");
    assert_eq!(results[3], "reset");
    assert_eq!(
        results[4], "jit",
        "mode must stay jit after :reset: {results:?}"
    );
    assert_eq!(
        results[5], "",
        "defs must be cleared after :reset: {results:?}"
    );
    assert_eq!(results[6], "interp");
    assert_eq!(results[7], "reset");
    assert_eq!(
        results[8], "interp",
        "mode must stay interp after :reset: {results:?}"
    );
    // Also exercise `bench_repl_session` JIT path, impure `native::compile`/`Some(jit)` fallback
    // reuse, and invalid `:mode` error propagation cleanly.
    let mut step = crate::repl::bench_repl_session()?;
    assert_eq!(step()?, "11");
    let native_fallback = run_repl_script(
        "if (now() else _ -> 0) >= 0 { 42 } else { 0 }\nif (now() else _ -> 0) >= 0 { 42 } else { 0 }\n:mode bogus\n:quit\n",
        true,
        true,
        4096,
    )?;
    assert!(
        native_fallback.contains("\"result\":\"42\""),
        "{native_fallback}"
    );
    assert!(
        native_fallback.contains("\"cached\":true"),
        "{native_fallback}"
    );
    assert!(
        native_fallback.contains("\"ok\":false"),
        "{native_fallback}"
    );
    // Impure `native::evaluate` error propagation (stack limit hit inside native JIT fallback).
    let native_err = run_repl_script(
        "deep(n: int, acc: int) -> int = if n <= 0 { acc } else { deep(n - 1, acc + n) - deep(n - 1, acc) };\ndeep(((now() else _ -> 0) mod 2 else _ -> 0) + 8, 0)\n:quit\n",
        true,
        true,
        2,
    )?;
    assert!(native_err.contains("\"ok\":false"), "{native_err}");
    Ok(())
}
