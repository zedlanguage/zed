#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling regression benchmarks for hardened `zed/tooling/`
//! modules (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `pat_substr_match_u8` (`doc_cover/test_shrink.zed`) KMP linear scaling on adversarial
//!    `"a"*N + "b"` vs `"a"*(N/2) + "b"` (`<= 9.0x`, fixed from `O(N^2)`);
//! 2. `pat_glob_match_u8` (`doc_cover/test_shrink.zed`) KMP-chunked linear scaling on adversarial
//!    `"a"*N + "b"` vs `"*" + "a"*(N/2) + "c"` (`<= 9.0x`, fixed from `O(N^2)`);
//! 3. `mcp_body_well_formed` (`agent_api/mcp_stdio.zed`) balanced-stack linear scaling on
//!    `1x -> 8x` nested JSON payloads (`<= 9.0x`);
//! 4. `verdict_flat_table_lookup_o1` (`doc_cover/verdict_cache.zed`) `O(1)` zero-allocation
//!    (`<= 1.5x`, `ExpectZero`, `0 -> 0 B`) with geometry validation guard;
//! 5. Explicit negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    Ok(fs::read_to_string(root.join(rel))?)
}

fn compile_entry_jit(
    tag: &str,
    mod_src: &str,
    entry_src: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let full = format!("{mod_src}\n{entry_src}\n");
    let mut unit =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, entry))
}

fn compile_named_jit(
    tag: &str,
    mod_src: &str,
    extra_src: &str,
    fn_names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let full = format!("{mod_src}\n{extra_src}\n");
    let mut unit =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let mut syms = Vec::with_capacity(fn_names.len());
    for &nm in fn_names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing sym {nm}"))?;
        syms.push(sym);
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, syms))
}

fn assert_linear_report(rep: &ScalingReport, check_bytes: bool) -> BenchRes {
    eprintln!(
        "[r9_tooling_hardening_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x >= {HARD_LIMIT_RATIO}",
        rep.name,
        rep.work_ratio
    );
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{}: work {:.2}x > {PREFERRED_RATIO}",
            rep.name,
            rep.work_ratio
        );
    }
    if check_bytes {
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        if !cfg!(debug_assertions) {
            let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
            assert!(br <= PREFERRED_RATIO, "{}: bytes {br:.2}x", rep.name);
        }
    }
    Ok(())
}

struct TwoListFx {
    ctx: RtContext,
    a: Option<OwnedWord>,
    b: Option<OwnedWord>,
    live_before: u64,
}

impl Drop for TwoListFx {
    fn drop(&mut self) {
        if let Some(w) = self.a.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.b.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

struct BytesFx {
    ctx: RtContext,
    bs: Option<OwnedWord>,
    live_before: u64,
}

impl Drop for BytesFx {
    fn drop(&mut self) {
        if let Some(w) = self.bs.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

struct FlatTblFx {
    ctx: RtContext,
    keys: Option<OwnedWord>,
    vals: Option<OwnedWord>,
    mask: i64,
}

impl Drop for FlatTblFx {
    fn drop(&mut self) {
        if let Some(w) = self.keys.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.vals.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn pat_substr_and_glob_scale_linearly_on_adversarial_inputs_1x_to_8x() -> BenchRes {
    let ts_src = load_zed("zed/tooling/doc_cover/test_shrink.zed")?;
    let extra = r#"
mk_adv_text(n: int) -> [int] = loop {
    initial i = 0; initial .out: [int] = [];
    while i < n;
    out' = out.push(97);
    i' = i + 1;
}.out.push(98);

mk_adv_needle(n: int) -> [int] = loop {
    initial i = 0; initial .out: [int] = [];
    while i < n;
    out' = out.push(97);
    i' = i + 1;
}.out.push(98);

mk_adv_glob(n: int) -> [int] = loop {
    initial i = 0; initial .out: [int] = [42];
    while i < n;
    out' = out.push(97);
    i' = i + 1;
}.out.push(99).push(42);

run_substr(t: [int], p: [int]) -> int = if pat_substr_match_u8(t, p) { 1 } else { 0 };
run_glob(t: [int], p: [int]) -> int = if pat_glob_match_u8(t, p) { 1 } else { 0 };
"#;
    let (jit, fids) = compile_named_jit(
        "r9_th_kmp_scale.zed",
        &ts_src,
        extra,
        &[
            "mk_adv_text",
            "mk_adv_needle",
            "mk_adv_glob",
            "run_substr",
            "run_glob",
        ],
    )?;
    let (mk_t, mk_n, mk_g, run_sub, run_glb) = (fids[0], fids[1], fids[2], fids[3], fids[4]);

    let rep_sub = check_scaling_fresh(
        "r9_th_kmp_substr_adversarial_512_to_4096",
        512,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let n_w = OwnedWord::int(n as i64);
            let h_w = OwnedWord::int((n / 2) as i64);
            let a = jit.call_by_name_owned(mk_t, &mut ctx, &[&n_w]).ok();
            let b = jit.call_by_name_owned(mk_n, &mut ctx, &[&h_w]).ok();
            let live_before = ctx.heap.live_objects();
            TwoListFx {
                ctx,
                a,
                b,
                live_before,
            }
        },
        |mut fx| {
            let v = match (fx.a.as_ref(), fx.b.as_ref()) {
                (Some(a), Some(b)) => jit
                    .call_by_name_owned(run_sub, &mut fx.ctx, &[a, b])
                    .ok()
                    .and_then(|w| w.as_int())
                    .unwrap_or(-1),
                _ => -1,
            };
            assert_eq!(v, 1);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
            (fx, black_box(v))
        },
    )?;
    assert_linear_report(&rep_sub, true)?;

    let rep_glb = check_scaling_fresh(
        "r9_th_kmp_glob_adversarial_512_to_4096",
        512,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let n_w = OwnedWord::int(n as i64);
            let h_w = OwnedWord::int((n / 2) as i64);
            let a = jit.call_by_name_owned(mk_t, &mut ctx, &[&n_w]).ok();
            let b = jit.call_by_name_owned(mk_g, &mut ctx, &[&h_w]).ok();
            let live_before = ctx.heap.live_objects();
            TwoListFx {
                ctx,
                a,
                b,
                live_before,
            }
        },
        |mut fx| {
            let v = match (fx.a.as_ref(), fx.b.as_ref()) {
                (Some(a), Some(b)) => jit
                    .call_by_name_owned(run_glb, &mut fx.ctx, &[a, b])
                    .ok()
                    .and_then(|w| w.as_int())
                    .unwrap_or(-1),
                _ => -1,
            };
            assert_eq!(v, 0);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
            (fx, black_box(v))
        },
    )?;
    assert_linear_report(&rep_glb, true)
}

#[test]
fn mcp_balanced_stack_linear_and_verdict_flat_o1_zero_alloc_with_neg_controls() -> BenchRes {
    let mcp_src = load_zed("zed/tooling/agent_api/mcp_stdio.zed")?;
    let (mcp_jit, mcp_entry) = compile_entry_jit(
        "r9_th_mcp_stack.zed",
        &mcp_src,
        "main(bs: Bytes) -> int = if mcp_body_well_formed(bs, 0, bs.len) { 1 } else { 0 };",
    )?;
    let rep_mcp = check_scaling_fresh(
        "r9_th_mcp_balanced_stack_1k_to_8k",
        512,
        5,
        |n| {
            let mut raw = Vec::with_capacity(n * 2 + 8);
            raw.extend_from_slice(b"{\"a\":");
            raw.extend(std::iter::repeat_n(b'[', n));
            raw.push(b'0');
            raw.extend(std::iter::repeat_n(b']', n));
            raw.push(b'}');
            let mut ctx = RtContext::default();
            let bs = ctx.heap.alloc_bytes_owned(&raw).ok();
            let live_before = ctx.heap.live_objects();
            BytesFx {
                ctx,
                bs,
                live_before,
            }
        },
        |mut fx| {
            let v = fx
                .bs
                .as_ref()
                .and_then(|b| {
                    mcp_jit
                        .call_func_owned(mcp_entry, &mut fx.ctx, &[b])
                        .ok()
                        .and_then(|w| w.as_int())
                })
                .unwrap_or(-1);
            assert_eq!(v, 1);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
            (fx, black_box(v))
        },
    )?;
    assert_linear_report(&rep_mcp, true)?;

    // O(1) zero-allocation verdict_flat_table_lookup_o1 with geometry validation guard
    let vc_src = load_zed("zed/tooling/doc_cover/verdict_cache.zed")?;
    let vc_extra = r#"
mk_keys(n: int) -> [int] = verdict_flat_table_build(n * 2, n)[0];
mk_vals(n: int) -> [int] = verdict_flat_table_build(n * 2, n)[1];
local probe_step(ks: [int], vs: [int], mask: int, n: int, rem: int, acc: int) -> int =
    if rem <= 0 {
        acc
    } else {
        k = (((rem * 37) mod n) else #divByZero -> 0) + 1;
        probe_step(
            ks, vs, mask, n, rem - 1,
            acc + verdict_flat_table_lookup_o1(ks, vs, mask, k, 0, 0),
        )
    };
probe_256(ks: [int], vs: [int], mask: int, n: int) -> int =
    probe_step(ks, vs, mask, n, 256, 0);
"#;
    let (vc_jit, vc_ids) = compile_named_jit(
        "r9_th_vc_o1.zed",
        &vc_src,
        vc_extra,
        &["mk_keys", "mk_vals", "probe_256"],
    )?;
    let (mk_k, mk_v, probe) = (vc_ids[0], vc_ids[1], vc_ids[2]);
    let rep_o1 = check_scaling_fresh(
        "r9_th_verdict_flat_o1_1k_to_8k",
        1024,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let keys = vc_jit.call_by_name_owned(mk_k, &mut ctx, &[&nw]).ok();
            let vals = vc_jit.call_by_name_owned(mk_v, &mut ctx, &[&nw]).ok();
            FlatTblFx {
                ctx,
                keys,
                vals,
                mask: (n * 2 - 1) as i64,
            }
        },
        |mut fx| {
            let mw = OwnedWord::int(fx.mask);
            let nw = OwnedWord::int((fx.mask + 1) / 2);
            let v = match (fx.keys.as_ref(), fx.vals.as_ref()) {
                (Some(k), Some(v)) => vc_jit
                    .call_by_name_owned(probe, &mut fx.ctx, &[k, v, &mw, &nw])
                    .ok()
                    .and_then(|w| w.as_int())
                    .unwrap_or(-1),
                _ => -1,
            };
            assert!(v > 0);
            (fx, black_box(v))
        },
    )?;
    eprintln!(
        "[r9_tooling_hardening_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{}",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large,
    );
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1: O(n^2) loop fails WorkLimitExceeded
    let neg_work = check_scaling(
        "neg_ctrl_quad_tooling_hard",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: heap allocation under ExpectZero fails UnexpectedAllocation
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_tooling_hard",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
