//! Live Rust-vs-Zed differential parity for:
//! 1. Standalone upgraded `live_eval.zed` (W^X page lifecycle + `ZEDLIVE` binary envelope),
//!    `idempotent/plan.zed` (`E_EOP_NON_IDEMPOTENT_COMBINATOR`), and `rt/port_policy.zed`;
//! 2. All 4 real finalized `zed/selfhost/` wiring bridges (`live_eval/selfhost_wire.zed`,
//!    `live_patch/selfhost_wire.zed`, `idempotent/selfhost_wire.zed`, `rt/resource_policy_selfhost.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::live_eval::ReactivityProfile as LeProfile;
use zed_driver::{
    DiagFormat, PackageConfig, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, word_to_kernel,
};
use zed_kernel::Value;
use zed_rt::{BackoffSchedule, BoundedPortQueue, CircuitBreaker, OverflowPolicy, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::encode_binary;

use super::{
    PORTED_ZED_FILES, TempDirGuard, TestRes, compile_checked, read_zed_group, repo_root,
    run_jit_surface,
};

fn copy_dir_rec(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for e in fs::read_dir(src)? {
        let p = e?.path();
        let t = dst.join(p.file_name().ok_or("missing name")?);
        if p.is_dir() {
            copy_dir_rec(&p, &t)?;
        } else {
            fs::copy(&p, &t)?;
        }
    }
    Ok(())
}

fn eval_selfhost_bridge(
    tag: &str,
    pkgs: &[&str],
    bridges: &[(&str, &str)],
    entry_src: &str,
) -> Result<Value, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let (root, sh) = (repo_root(), repo_root().join("zed/selfhost"));
    fs::copy(sh.join("zed.manifest"), tmp.path().join("zed.manifest"))?;
    for &pkg in pkgs {
        copy_dir_rec(&sh.join(pkg), &tmp.path().join(pkg))?;
    }
    for &(dst_rel, src_rel) in bridges {
        fs::write(
            tmp.path().join(dst_rel),
            fs::read_to_string(root.join(src_rel))?,
        )?;
    }
    let entry = tmp.path().join("wire_entry.zed");
    fs::write(&entry, entry_src)?;
    let loaded = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let unit = compile_checked(tag, &link_workspace_to_source(&loaded))?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::default();
    let owned =
        jit.call_by_name_owned(unit.interner.get("main").ok_or("no main")?, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, owned.as_ref(&ctx.heap)?)?;
    let _ = ctx.heap.release(owned);
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leaked RtHeap");
    Ok(val)
}

#[test]
fn r9_port_wx_zedlive_eop_port_policy_and_real_selfhost_wire_parity() -> TestRes {
    let mut rust_cb = CircuitBreaker::new(2, 100)?;
    rust_cb.record_failure(10);
    rust_cb.record_failure(25);
    assert!(rust_cb.allow_request(60).is_err());
    rust_cb.allow_request(130)?;
    rust_cb.record_success();
    rust_cb.allow_request(131)?;
    let mut rust_q: BoundedPortQueue<i64> = BoundedPortQueue::new(2, OverflowPolicy::DropOldest)?;
    let (_, _, _) = (rust_q.push(11), rust_q.push(22), rust_q.push(33));
    assert_eq!(rust_q.pop(), Some(22));
    let rust_jitter = BackoffSchedule::DeterministicJitter {
        base_ns: 100,
        max_ns: 1000,
        seed: 42,
    }
    .delay_for_attempt(2);

    let mut st_src = read_zed_group(PORTED_ZED_FILES)?;
    st_src.push_str(
        r#"
main() -> (bool, bool, bool, int) {
  pg0 = le_wx_stage_writable(1, 0, 1, 777, 64);
  (e1, pg1) = le_wx_seal_rx(pg0);
  (e2, _) = le_wx_seal_rx(pg1);
  pg2 = le_wx_retire(pg1);
  wx_ok = !le_wx_is_executable(pg0) && e1 == 0 && le_wx_is_executable(pg1) && e2 == le_err_wx_violation() && !le_wx_is_executable(pg2);
  cs = bitAnd((0 * 31 + 1 + 7) * 31 + 2 + 7, 65535);
  env_ok = le_verify_zedlive_envelope([90, 69, 68, 76, 73, 86, 69, 1, 2, 0, bitAnd(cs, 255), shr(cs, 8), 1, 2]) == 0
    && le_verify_zedlive_envelope([90, 69, 68, 76, 73, 86, 69, 1, 2, 0, bitAnd(cs, 255), shr(cs, 8), 1, 3]) != 0;
  non_id = IdempSummary(writes_external: true, idempotent_write: false, reason: 5);
  id_sum = IdempSummary(writes_external: true, idempotent_write: true, reason: 1);
  pure_sum = IdempSummary(writes_external: false, idempotent_write: true, reason: 0);
  eop_ok = idemp_check_eop_combinator(idemp_eop_retry(), false, non_id, false) == idemp_err_eop_combinator()
    && idemp_check_eop_combinator(idemp_eop_retry(), false, non_id, true) == idemp_ok()
    && idemp_check_eop_combinator(idemp_eop_pure_par(), false, id_sum, true) == idemp_err_eop_combinator()
    && idemp_check_eop_combinator(idemp_eop_pure_par(), false, pure_sum, false) == idemp_ok();
  (wx_ok, env_ok, eop_ok, pp_self_check())
}
"#,
    );
    assert_eq!(
        run_jit_surface("r9_port_wx_eop_pp_standalone", &st_src)?,
        "(true, true, true, 42)"
    );

    let u1 = compile_checked("le_v1", "main(x: int) -> int = (x + 5) * 3;\n")?;
    let u2 = compile_checked("le_v2", "main(x: int) -> int = x + 100;\n")?;
    let s1 = encode_binary(&u1.elaborated().ok_or("e1")?.module, &u1.interner)?
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let s2 = encode_binary(&u2.elaborated().ok_or("e2")?.module, &u2.interner)?
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let all_entry = format!(
        "import bf_le.{{bf_le_break_even_all, bf_le_run_m3_m4_qsbr_bin}};\n\
         import bf_lp.{{bf_lp_run_parity_check}};\n\
         import bf_id.{{bf_idemp_run_selfhost_check}};\n\
         import bf_rp.{{bf_res_policy_run_selfhost_check}};\n\
         main() -> (bool, int, int, int, int, bool, int, int, int, int, bool, bool, bool, bool, bool, int, bool, (int, int, int, int)) {{\n\
           le = bf_le_run_m3_m4_qsbr_bin([{s1}], [{s2}], 7);\n\
           lp = bf_lp_run_parity_check();\n\
           id = bf_idemp_run_selfhost_check();\n\
           rp = bf_res_policy_run_selfhost_check();\n\
           id_ok = id.disjoint_idemp && id.rmw_rejected && id.zero_ne_one_ok && id.eop_retry_rejected && id.eop_pure_par_rejected && id.eop_keyed_ok;\n\
           (le.ok, le.m3_val, le.m4_val, le.reclaimed_pinned, le.reclaimed_unpinned, le.removed_rejected,\n\
            lp.self_check_ok, lp.cp_alpha, lp.cp_body, lp.cp_sig, lp.wx_ok && lp.sub_ok, id_ok,\n\
            rp.res_conserved, rp.breaker_ok, rp.ring_ok, rp.jitter_delay_ns, rp.physical_closes == 32,\n\
            bf_le_break_even_all(100, 30, 10))\n\
         }}\n"
    );
    let got = eval_selfhost_bridge(
        "wire_all_live_evolve_effects",
        &[
            "span", "intern", "hash", "ds", "num", "diag", "domains", "syntax", "types", "resolve",
            "zir", "kernel", "verify", "check", "stage", "opt", "rt", "codegen", "driver",
        ],
        &[
            (
                "bf_le.zed",
                "zed/bootstrap_full/compiler/live_eval/selfhost_wire.zed",
            ),
            (
                "bf_lp.zed",
                "zed/bootstrap_full/compiler/live_patch/selfhost_wire.zed",
            ),
            (
                "bf_id.zed",
                "zed/bootstrap_full/compiler/idempotent/selfhost_wire.zed",
            ),
            (
                "bf_rp.zed",
                "zed/bootstrap_full/rt/resource_policy_selfhost.zed",
            ),
        ],
        &all_entry,
    )?;
    assert_eq!(
        got,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Int(36.into()),
            Value::Int(36.into()),
            Value::Int(0.into()),
            Value::Int(1.into()),
            Value::Bool(true),
            Value::Int(1.into()),
            Value::Int(1.into()),
            Value::Int(2.into()),
            Value::Int(3.into()),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Int((rust_jitter as i64).into()),
            Value::Bool(true),
            Value::Tuple(vec![
                Value::Int((LeProfile::Tiny.break_even_threshold(100, 30, 10) as i64).into()),
                Value::Int((LeProfile::Balanced.break_even_threshold(100, 30, 10) as i64).into()),
                Value::Int((LeProfile::Throughput.break_even_threshold(100, 30, 10) as i64).into()),
                Value::Int((LeProfile::Playground.break_even_threshold(100, 30, 10) as i64).into()),
            ]),
        ])
    );
    Ok(())
}
