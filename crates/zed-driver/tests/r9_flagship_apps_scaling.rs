//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for Ring-3 flagship applications
//! (`R9-02c/flagship-apps`):
//! 1. Full batch reactive browser layout (`270 -> 2,160` panels = `1,081 -> 8,641` DOM nodes, `O(N)`)
//! 2. Sublinear / `O(1)` incremental single-leaf early-cutoff layout update on `8x` larger DOM
//! 3. `O(1)` `InitOnce` hoisted viewport/font metric slot lookup (`1,024 -> 8,192` slots, `ExpectZero`)
//! 4. Forward JVP + Reverse VJP + Forward-over-Reverse HVP autograd (`32 -> 256` dims, `O(N)`)
//! 5. Real-world benchmark suite (DAG + DBSP + LZ/RLE + symplectic N-body, `32 -> 256`, `O(N)`)
//! 6. Negative controls (`WorkLimitExceeded` quadratic, `UnexpectedAllocation` `ExpectZero`,
//!    and `Sublinear` rejection on linear workload).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const SUBLINEAR_CUTOFF_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = PREFERRED_RATIO;

struct CompiledBenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledBenchJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn read_stripped(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    let src = fs::read_to_string(path)?;
    Ok(src
        .lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n"))
}

struct HeapFixture {
    ctx: RefCell<RtContext>,
    args: Vec<OwnedWord>,
    baseline_live: u64,
}

impl HeapFixture {
    fn from_args(ctx: RtContext, args: Vec<OwnedWord>) -> Self {
        let baseline_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            args,
            baseline_live,
        }
    }
}

impl Drop for HeapFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.args.drain(..) {
            let rel = ctx.heap.release(w);
            assert!(rel.is_ok(), "fixture release failed");
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "fixture leaked heap objects on drop"
        );
    }
}

fn invoke_expect_pos(jit: &JitModule, sym: SymId, fx_res: &Result<HeapFixture, String>) -> i64 {
    let Ok(fx) = fx_res else {
        assert!(
            fx_res.is_ok(),
            "fixture build failed: {:?}",
            fx_res.as_ref().err()
        );
        return 0;
    };
    let mut ctx = fx.ctx.borrow_mut();
    let res = match fx.args.as_slice() {
        [a0] => jit.call_by_name_owned(sym, &mut ctx, &[a0]),
        [a0, a1] => jit.call_by_name_owned(sym, &mut ctx, &[a0, a1]),
        [a0, a1, a2] => jit.call_by_name_owned(sym, &mut ctx, &[a0, a1, a2]),
        [a0, a1, a2, a3, a4] => jit.call_by_name_owned(sym, &mut ctx, &[a0, a1, a2, a3, a4]),
        _ => {
            let refs: Vec<&OwnedWord> = fx.args.iter().collect();
            jit.call_by_name_owned(sym, &mut ctx, &refs)
        }
    };
    assert!(res.is_ok(), "JIT scaling call failed: {:?}", res.err());
    if let Ok(out) = res {
        let mut val = 0_i64;
        if let Ok(wref) = out.as_ref(&ctx.heap)
            && let Some(n) = wref.as_int()
        {
            val = n;
        }
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        assert_eq!(
            ctx.heap.live_objects(),
            fx.baseline_live,
            "heap leak during PMU scaling call"
        );
        assert!(val > 0, "scaling driver returned non-positive val={val}");
        black_box(val)
    } else {
        0
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_flagship_apps_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

fn build_layout_fixture(
    jit: &CompiledBenchJit,
    panels: usize,
    slot_count: usize,
    with_state: bool,
) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let vp_sym = jit.sym("lay_init_viewport").map_err(|e| e.to_string())?;
    let a_vw = OwnedWord::int(1280);
    let a_vh = OwnedWord::int(720);
    let a_cw = OwnedWord::int(8);
    let a_lh = OwnedWord::int(20);
    let a_dpi = OwnedWord::int(2);
    let a_sc = OwnedWord::int(slot_count as i64);
    let vp = jit
        .jit
        .call_by_name_owned(
            vp_sym,
            &mut ctx,
            &[&a_vw, &a_vh, &a_cw, &a_lh, &a_dpi, &a_sc],
        )
        .map_err(|e| e.to_string())?;
    for w in [a_vw, a_vh, a_cw, a_lh, a_dpi, a_sc] {
        ctx.heap.release(w).map_err(|e| e.to_string())?;
    }
    if panels == 0 {
        let probe = OwnedWord::int((slot_count / 3) as i64);
        return Ok(HeapFixture::from_args(ctx, vec![vp, probe]));
    }
    let dom_sym = jit.sym("lay_build_dom").map_err(|e| e.to_string())?;
    let a_p = OwnedWord::int(panels as i64);
    let dom = jit
        .jit
        .call_by_name_owned(dom_sym, &mut ctx, &[&a_p])
        .map_err(|e| e.to_string())?;
    ctx.heap.release(a_p).map_err(|e| e.to_string())?;
    if !with_state {
        return Ok(HeapFixture::from_args(ctx, vec![dom, vp]));
    }
    let batch_sym = jit.sym("lay_full_batch").map_err(|e| e.to_string())?;
    let state = jit
        .jit
        .call_by_name_owned(batch_sym, &mut ctx, &[&dom, &vp])
        .map_err(|e| e.to_string())?;
    ctx.heap.release(dom).map_err(|e| e.to_string())?;
    ctx.heap.release(vp).map_err(|e| e.to_string())?;
    // Target fixed-size badge leaf of the middle panel (`1 + (panels/2)*4 + 1`).
    let leaf = OwnedWord::int((1 + (panels / 2) * 4 + 1) as i64);
    Ok(HeapFixture::from_args(ctx, vec![state, leaf]))
}

fn build_ad_fixture(jit: &CompiledBenchJit, n: usize) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym_gen_f64 = jit.sym("bm_gen_f64_vec").map_err(|e| e.to_string())?;
    let wn = OwnedWord::int(n as i64);
    let (s1, s2, s3) = (OwnedWord::int(11), OwnedWord::int(29), OwnedWord::int(47));
    let th = jit
        .jit
        .call_by_name_owned(sym_gen_f64, &mut ctx, &[&wn, &s1])
        .map_err(|e| e.to_string())?;
    let xs = jit
        .jit
        .call_by_name_owned(sym_gen_f64, &mut ctx, &[&wn, &s2])
        .map_err(|e| e.to_string())?;
    let v = jit
        .jit
        .call_by_name_owned(sym_gen_f64, &mut ctx, &[&wn, &s3])
        .map_err(|e| e.to_string())?;
    for w in [wn, s1, s2, s3] {
        ctx.heap.release(w).map_err(|e| e.to_string())?;
    }
    Ok(HeapFixture::from_args(ctx, vec![th, xs, v]))
}

fn build_workloads_fixture(jit: &CompiledBenchJit, n: usize) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym_gen_dag = jit.sym("bm_gen_layered_dag").map_err(|e| e.to_string())?;
    let sym_gen_dbsp = jit.sym("bm_gen_dbsp_batch").map_err(|e| e.to_string())?;
    let sym_dbsp_init = jit.sym("wk_dbsp_init").map_err(|e| e.to_string())?;
    let sym_gen_lz = jit.sym("bm_gen_lz_corpus").map_err(|e| e.to_string())?;
    let wn = OwnedWord::int(n as i64);
    let wg = OwnedWord::int(8);
    let dag = jit
        .jit
        .call_by_name_owned(sym_gen_dag, &mut ctx, &[&wn])
        .map_err(|e| e.to_string())?;
    let dbsp = jit
        .jit
        .call_by_name_owned(sym_gen_dbsp, &mut ctx, &[&wn, &wg])
        .map_err(|e| e.to_string())?;
    let st0 = jit
        .jit
        .call_by_name_owned(sym_dbsp_init, &mut ctx, &[&wn, &wg])
        .map_err(|e| e.to_string())?;
    let corpus = jit
        .jit
        .call_by_name_owned(sym_gen_lz, &mut ctx, &[&wn])
        .map_err(|e| e.to_string())?;
    ctx.heap.release(wg).map_err(|e| e.to_string())?;
    Ok(HeapFixture::from_args(
        ctx,
        vec![dag, dbsp, st0, corpus, wn],
    ))
}

#[test]
fn r9_flagship_apps_pmu_scaling_and_negative_controls() -> TestRes {
    let layout_src = format!(
        "{}\n\n{}\n",
        read_stripped("zed/apps/layout_engine.zed")?,
        r#"
lay_bench_full_batch(dom: LayDom, vp: LayViewport) -> int {
    local st = lay_full_batch(dom, vp);
    local rw = st.ws[0] else #outOfBounds -> 0;
    local rh = st.hs[0] else #outOfBounds -> 0;
    st.recomputed + rw + rh
}
lay_bench_early_cutoff(state: LayState, leaf_id: int) -> int {
    local st1 = lay_apply_edit(state, 1, leaf_id, 9, 0, 0);
    local st2 = lay_apply_edit(st1, 0, leaf_id, 77, -1, 0);
    if st1.recomputed == 1 && st2.recomputed == 1 && st2.early_cutoffs >= 2 {
        st2.early_cutoffs * 100 + st2.recomputed
    } else {
        0
    }
}
"#
    );
    let lay_jit = CompiledBenchJit::compile_src("r9_layout_scaling", &layout_src)?;
    let sym_batch = lay_jit.sym("lay_bench_full_batch")?;
    let sym_cutoff = lay_jit.sym("lay_bench_early_cutoff")?;
    let sym_o1 = lay_jit.sym("lay_metric_slot_o1")?;

    // 1. Full batch layout scaling (`270 -> 2,160` panels = `1,081 -> 8,641` nodes, `O(N)`).
    let r_batch = check_scaling(
        "r9_layout_full_batch_270_to_2160",
        270,
        3,
        |n| build_layout_fixture(&lay_jit, n, 16, false),
        |fx| invoke_expect_pos(&lay_jit.jit, sym_batch, fx),
    )?;
    r_batch.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_batch,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 2. Sublinear / `O(1)` incremental single-leaf early-cutoff update (`257 -> 2,049` nodes).
    let r_cutoff = check_scaling(
        "r9_layout_early_cutoff_64_to_512",
        64,
        3,
        |n| build_layout_fixture(&lay_jit, n, 16, true),
        |fx| invoke_expect_pos(&lay_jit.jit, sym_cutoff, fx),
    )?;
    r_cutoff.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_CUTOFF_CAP,
    })?;
    assert_report(
        &r_cutoff,
        BytesExpectation::MustAllocate,
        SUBLINEAR_CUTOFF_CAP,
        SUBLINEAR_CUTOFF_CAP,
    )?;

    // 3. `O(1)` `InitOnce` hoisted viewport/font metric slot lookup (`1,024 -> 8,192`, `ExpectZero`).
    let r_o1 = check_scaling(
        "r9_layout_init_once_metric_o1_1024_to_8192",
        1024,
        3,
        |n| build_layout_fixture(&lay_jit, 0, n, false),
        |fx| {
            let mut acc = 0_i64;
            for _ in 0..64 {
                acc = acc.wrapping_add(invoke_expect_pos(&lay_jit.jit, sym_o1, fx));
            }
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4 & 5. Autograd (JVP + VJP + HVP) and real-world benchmark ports (`32 -> 256`, `O(N)`).
    let bench_src = format!(
        "{}\n\n{}\n\n{}\n\n{}\n\n{}\n",
        read_stripped("zed/apps/benchmarks.zed")?,
        read_stripped("zed/apps/benchmarks/autograd.zed")?,
        read_stripped("zed/apps/benchmarks/graph_dbsp.zed")?,
        read_stripped("zed/apps/benchmarks/codec_sim.zed")?,
        r#"
ad_bench_all_modes(th: [f64], xs: [f64], v: [f64]) -> int {
    local j = ad_jvp(th, xs, v);
    local g = ad_vjp(th, xs);
    local h = ad_hvp(th, xs, v);
    if g.grad.len() == th.len() && h.hvp.len() == th.len() && j.val >= 0.0 {
        g.grad.len() + h.hvp.len()
    } else {
        0
    }
}
wk_bench_all_ports(dag: BmDagGraph, dbsp: BmDbspDim, st0: WkDbspState, corpus: [int], n: int) -> int {
    local dr = wk_dag_schedule(dag.n_verts, dag.u_arr, dag.v_arr, dag.w_arr) else #cycleDetected -> WkDagReport();
    local st1 = wk_dbsp_apply_wave(st0, dbsp.prices, dbsp.groups, dbsp.delta_prods, dbsp.delta_weights);
    local enc = wk_lz_compress(corpus);
    local dec = wk_lz_decompress(enc) else #corruptStream -> [];
    local sim = wk_symplectic_sim(n, 4, 0.02);
    if dr.topo_len == n && st1.waves == 1 && dec.len() == corpus.len() && sim.momentum_drift < 1e-10 {
        dr.topo_len + enc.len() + dec.len()
    } else {
        0
    }
}
"#
    );
    let bm_jit = CompiledBenchJit::compile_src("r9_benchmarks_scaling", &bench_src)?;
    let sym_ad = bm_jit.sym("ad_bench_all_modes")?;
    let sym_wk = bm_jit.sym("wk_bench_all_ports")?;

    let r_ad = check_scaling(
        "r9_autograd_jvp_vjp_hvp_32_to_256",
        32,
        3,
        |n| build_ad_fixture(&bm_jit, n),
        |fx| invoke_expect_pos(&bm_jit.jit, sym_ad, fx),
    )?;
    r_ad.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_ad,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let r_wk = check_scaling(
        "r9_workloads_dag_dbsp_lz_sim_32_to_256",
        32,
        3,
        |n| build_workloads_fixture(&bm_jit, n),
        |fx| invoke_expect_pos(&bm_jit.jit, sym_wk, fx),
    )?;
    r_wk.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_wk,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 6. Negative controls proving every scaling check can fail.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        r_batch.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_ad.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
