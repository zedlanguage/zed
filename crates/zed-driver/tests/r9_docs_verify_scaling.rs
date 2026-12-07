//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R9-01c/docs-verify` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Zero interior mutability, zero setup/teardown noise inside measured closures, and
//! deterministic `live_objects() == 0` / `live_handles() == 0` checks in `Drop`:
//! 1. Doc-site TOC & directive linear sweep (`128 -> 1,024`, Cranelift JIT of `doc_verify.zed`).
//! 2. Interactive playground single-input hot-path wave edit across `256 -> 2,048` nodes (`O(1)`).
//! 3. Retained DOM warm-wave patch across `256 -> 2,048` static nodes (`O(1)`, `0 -> 0 B`).
//! 4. Direct-mapped anchor hash lookup (`1,024 -> 8,192`, `O(1)`, `0 -> 0 B`).
//! 5. Mandatory negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
use zed_intern::SymId;
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum,
};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, PortId,
    PortRetentionProfile, PortSafety, RetainedHandlePool, RetainedKey, WaveDispatchKind,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledDocVerifyJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledDocVerifyJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let src = fs::read_to_string(root.join("docs/site/tests/doc_verify.zed"))?;
        let unit = compile_source("doc_verify_scaling.zed", &src, CompileConfig::default())?;
        assert!(!unit.has_errors(), "doc_verify.zed compile failed");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

struct JitRunGuard {
    ctx: RtContext,
    outputs: Vec<OwnedWord>,
}
impl Drop for JitRunGuard {
    fn drop(&mut self) {
        for w in self.outputs.drain(..) {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "JIT scaling heap leak");
    }
}

struct AnchorTableGuard {
    ctx: RtContext,
    keys: Option<OwnedWord>,
    vals: Option<OwnedWord>,
    mask: OwnedWord,
    query: OwnedWord,
}
impl AnchorTableGuard {
    fn new(n: usize) -> Result<Self, Box<dyn Error>> {
        assert!(n.is_power_of_two() && n >= 2);
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let ks: Vec<OwnedWord> = (0..n).map(|i| OwnedWord::int(i as i64)).collect();
        let vs: Vec<OwnedWord> = (0..n).map(|i| OwnedWord::int(i as i64 * 3 + 7)).collect();
        let kr: Vec<&OwnedWord> = ks.iter().collect();
        let vr: Vec<&OwnedWord> = vs.iter().collect();
        let (keys, vals) = (
            ctx.heap.alloc_array_owned(&kr)?,
            ctx.heap.alloc_array_owned(&vr)?,
        );
        for w in ks.into_iter().chain(vs) {
            let _ = ctx.heap.release(w);
        }
        Ok(Self {
            ctx,
            keys: Some(keys),
            vals: Some(vals),
            mask: OwnedWord::int((n - 1) as i64),
            query: OwnedWord::int((n / 2) as i64),
        })
    }
}
impl Drop for AnchorTableGuard {
    fn drop(&mut self) {
        if let Some(k) = self.keys.take() {
            let _ = self.ctx.heap.release(k);
        }
        if let Some(v) = self.vals.take() {
            let _ = self.ctx.heap.release(v);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "anchor table heap leak");
    }
}

struct DagGuard {
    heap: RtHeap,
    dag: ReactiveDag,
}
impl Drop for DagGuard {
    fn drop(&mut self) {
        let _ = self.dag.release_all(&mut self.heap);
        assert_eq!(self.heap.live_objects(), 0, "ReactiveDag heap leak");
    }
}

struct DomPoolGuard(RetainedHandlePool<DomPortAdapter>);
impl Drop for DomPoolGuard {
    fn drop(&mut self) {
        let _ = self.0.release_all();
        assert_eq!(self.0.live_handles(), 0, "RetainedHandlePool leak");
    }
}

fn build_playground_scaling_dag(n: usize) -> Vec<RtNodeSpec> {
    use RtAction::{HoistInitOnce as H, InlineRecompute as I, MemoCheckpoint as M};
    use RtOp::{Add, InputSlot, Select, ThresholdGt};
    use RtStratum::{InitOnce as Io, WaveReactive as Wr};
    let mk = |id, stratum, action, op, ins: &[u32]| RtNodeSpec {
        id: RtNodeId(id),
        stratum,
        action,
        op,
        inputs: ins.iter().copied().map(RtNodeId).collect(),
        is_secret: false,
        is_untrusted: false,
    };
    let mut specs = Vec::with_capacity(n);
    specs.push(mk(0, Io, H, InputSlot(0), &[]));
    specs.push(mk(1, Wr, I, InputSlot(1), &[]));
    specs.push(mk(2, Wr, M { max_entries: 16 }, ThresholdGt(1000), &[1]));
    for i in 3..n {
        if i % 2 == 1 {
            specs.push(mk(i as u32, Io, H, Add, &[0, 0]));
        } else {
            specs.push(mk(i as u32, Wr, I, Select, &[2, (i - 1) as u32, 0]));
        }
    }
    specs
}

fn setup_hot_dag(n: usize) -> Result<(RtHeap, ReactiveDag), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let last = RtNodeId((n - 1) as u32);
    let mut dag = ReactiveDag::compile(
        &mut heap,
        build_playground_scaling_dag(n),
        vec![last],
        ReactiveDagConfig::playground(),
    )?;
    dag.set_input(&mut heap, 0, OwnedWord::int(11))?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(10))])?;
    for w in outs {
        let _ = heap.release(w);
    }
    Ok((heap, dag))
}

fn setup_warm_dom(
    n: usize,
) -> Result<(RetainedHandlePool<DomPortAdapter>, RetainedKey), Box<dyn Error>> {
    let tpl = DomTemplate {
        template_id: 42,
        static_nodes: (0..n)
            .map(|i| DomStaticNode {
                tag_id: (i as u32 % 5) + 1,
                base_width: 16 + (i as i64 % 8),
                base_height: 12,
                style_hash: 0x517c_c1b7_u64.wrapping_add(i as u64 * 17),
            })
            .collect(),
    };
    let mut pool = RetainedHandlePool::with_capacity(
        DomPortAdapter::new(PortId(1)),
        PortRetentionProfile::playground(),
        8,
    );
    let key = pool
        .retain_init_once(&tpl, PortSafety::Clean)?
        .ok_or("missing DOM key")?;
    let wd = DomDynamicAttrs {
        theme_scale: 2,
        scroll_offset: 40,
        visible_flags: 0x3f,
    };
    let wh = DomHotCursor {
        cursor_x: 42,
        cursor_y: 67,
        hover_slot: 0,
    };
    pool.dispatch_retained_key(key, &wd, &wh)?;
    Ok((pool, key))
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[r9_docs_verify_scaling] {} ({:?}): {}..{} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

#[test]
fn r9_docs_verify_toc_directive_sweep_linear_128_to_1024() -> TestRes {
    let compiled = CompiledDocVerifyJit::compile()?;
    let sym = compiled.sym("dv_bench_toc_directive_sweep")?;
    let rep = check_scaling_fresh(
        "r9_docs_verify_toc_sweep",
        128,
        RUNS,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, n_arg)| {
            let res = compiled.jit.call_by_name_owned(sym, &mut ctx, &[&n_arg]);
            assert!(res.is_ok(), "dv_bench_toc_directive_sweep failed: {res:?}");
            let mut outputs = Vec::new();
            if let Ok(w) = res {
                let tag = w.as_int().unwrap_or(0);
                assert!(tag > 0, "expected positive TOC sweep digest, got {tag}");
                let _ = black_box(tag);
                outputs.push(w);
            }
            JitRunGuard { ctx, outputs }
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "TOC sweep work {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "TOC sweep bytes {br:.2}x > {PREFERRED_RATIO:.2}x"
        );
    }
    Ok(())
}

#[test]
fn r9_docs_verify_playground_hot_path_edit_sublinear_256_to_2048() -> TestRes {
    let mut setup_ok = true;
    let rep = check_scaling_fresh(
        "r9_docs_verify_hot_path_wave",
        256,
        RUNS,
        |n| match setup_hot_dag(n) {
            Ok(v) => Some(v),
            Err(_) => {
                setup_ok = false;
                None
            }
        },
        |opt| {
            let (mut heap, mut dag) = opt?;
            let mut cutoffs = 0usize;
            for step in 1..=8_i64 {
                let res = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(10 + step))]);
                assert!(res.is_ok(), "wave edit failed: {res:?}");
                if let Ok((outs, tel)) = res {
                    cutoffs += tel.early_cutoffs;
                    for w in outs {
                        let _ = heap.release(w);
                    }
                }
            }
            assert_eq!(
                cutoffs, 8,
                "expected 8 early cutoffs across 8 hot-path edits"
            );
            let _ = black_box(cutoffs);
            Some(DagGuard { heap, dag })
        },
    )?;
    assert!(setup_ok, "hot-path DAG fixture setup failed");
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= O1_CAP, "hot-path wave bytes {br:.2}x > {O1_CAP:.2}x");
    }
    Ok(())
}

#[test]
fn r9_docs_verify_retained_dom_warm_wave_o1_expect_zero_256_to_2048() -> TestRes {
    let mut setup_ok = true;
    let rep = check_scaling_fresh(
        "r9_docs_verify_retained_dom_o1",
        256,
        RUNS,
        |n| match setup_warm_dom(n) {
            Ok(v) => Some(v),
            Err(_) => {
                setup_ok = false;
                None
            }
        },
        |opt| {
            let (mut pool, key) = opt?;
            let (mut acc, mut hits) = (0u64, 0usize);
            for step in 0..8_u32 {
                let d = DomDynamicAttrs {
                    theme_scale: 2,
                    scroll_offset: if step < 4 { 40 } else { 70 },
                    visible_flags: 0x3f,
                };
                let h = DomHotCursor {
                    cursor_x: 42 + i64::from(step),
                    cursor_y: 67,
                    hover_slot: step,
                };
                let res = pool.dispatch_retained_key(key, &d, &h);
                assert!(res.is_ok(), "retained DOM dispatch failed: {res:?}");
                if let Ok(Some(out)) = res {
                    acc ^= out.output.layout_checksum;
                    if matches!(
                        out.kind,
                        WaveDispatchKind::RetainedHitEarlyCutoff
                            | WaveDispatchKind::RetainedHitPatched
                    ) {
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, 8, "all 8 warm DOM waves must hit retained handle");
            let _ = black_box(acc);
            Some(DomPoolGuard(pool))
        },
    )?;
    assert!(setup_ok, "retained DOM fixture setup failed");
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r9_docs_verify_anchor_lookup_o1_expect_zero_1024_to_8192() -> TestRes {
    let compiled = CompiledDocVerifyJit::compile()?;
    let sym = compiled.sym("dv_lookup_anchor_o1")?;
    let mut setup_ok = true;
    let rep = check_scaling_fresh(
        "r9_docs_verify_anchor_lookup_o1",
        1_024,
        RUNS,
        |n| match AnchorTableGuard::new(n) {
            Ok(g) => Some(g),
            Err(_) => {
                setup_ok = false;
                None
            }
        },
        |opt| {
            let mut g = opt?;
            let mut sum = 0i64;
            if let (Some(k), Some(v)) = (g.keys.as_ref(), g.vals.as_ref()) {
                for _ in 0..16 {
                    let res = compiled.jit.call_by_name_owned(
                        sym,
                        &mut g.ctx,
                        &[k, v, &g.mask, &g.query],
                    );
                    assert!(res.is_ok(), "dv_lookup_anchor_o1 failed: {res:?}");
                    if let Ok(w) = res {
                        let iv = w.as_int().unwrap_or(-1);
                        assert!(iv > 0, "anchor lookup must hit");
                        sum += iv;
                    }
                }
            }
            let _ = black_box(sum);
            Some(g)
        },
    )?;
    assert!(setup_ok, "anchor table setup failed");
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r9_docs_verify_scaling_negative_controls_fail_as_expected() -> TestRes {
    let quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().len()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "neg_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i.wrapping_mul(31)));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
