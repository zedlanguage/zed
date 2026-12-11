//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01a/lsp-core`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the real self-hosted pure-Zed `CompileDag` (`zed/tooling/lsp_core/dag.zed`)
//! and Patchable `UnitImage` (`zed/tooling/lsp_core/unit_image.zed`) via Cranelift JIT
//! once outside all measured closures, pre-allocating `1x -> 8x` workspace/image handles
//! on `RtHeap` (`live_objects() == 0` verified in `Drop` and per-call leak checks):
//! 1. Sublinear `O(1)` / `O(log n)` (`<= 2.0x`) unrelated-unit incremental edit latency
//!    as workspace size grows `1,024 -> 8,192` units (both Adapton early-cutoff body edit
//!    and 4-node dirty-cone interface edit + single-function `UnitImage` hot-patch);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) initial
//!    workspace indexing + Patchable `UnitImage` build & Fast Dev Link (`128 -> 1,024`);
//! 3. Constant `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`) dirty-flag & unit-slot lookup
//!    across `1,024 -> 8,192` units/atoms;
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under
//!    `ExpectZero` (`UnexpectedAllocation`), and linear under `Sublinear` all fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CompiledHarness {
    jit: JitModule,
    fn_build_dag: FuncId,
    fn_edit_body: FuncId,
    fn_edit_iface: FuncId,
    fn_lookup_dirty: FuncId,
    fn_build_img: FuncId,
    fn_build_host: FuncId,
    fn_hot_patch: FuncId,
    fn_lookup_addr: FuncId,
    fn_build_all: FuncId,
}

struct OwnedHandleFixture {
    ctx: RtContext,
    primary: Option<OwnedWord>,
    secondary: Option<OwnedWord>,
    target_id: i64,
}

impl Drop for OwnedHandleFixture {
    fn drop(&mut self) {
        if let Some(w) = self.secondary.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.primary.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "JIT fixture leaked RtHeap objects"
        );
    }
}

const BENCH_WRAPPERS: &str = r#"
bench_build_dag(n: int) -> LspDag = dag_build_workspace_linear(n);
bench_edit_body(dag: LspDag, uid: int) -> int = dag_apply_edit(dag, uid, 7777, uid + 101, dom_all()).evaluated;
bench_edit_iface(dag: LspDag, uid: int) -> int = dag_apply_edit(dag, uid, 8888, 999999, dom_all()).evaluated;
bench_lookup_dirty(dag: LspDag, uid: int) -> int = dag_lookup_dirty_flag(dag, uid);
bench_build_img(n: int) -> UnitImage = unit_image_build_table(n);
bench_build_host() -> HostBaseImage = host_base_default();
bench_hot_patch(img: UnitImage, host: HostBaseImage, aid: int) -> int = unit_image_hot_patch(img, host, aid, 52, 99991, 2).patched_relocs;
bench_lookup_addr(img: UnitImage, host: HostBaseImage, aid: int) -> int = unit_image_lookup_atom_addr(img, host, aid);
bench_build_index_and_image(n: int) -> int = {
    d = dag_build_workspace_linear(n);
    img = unit_image_build_table(n);
    fl = fast_dev_link_manifest(img, host_base_default());
    if fl.ok { d.node_count + fl.linked_atoms + fl.resolved_relocs } else { -1 }
};
main() -> int = 0;
"#;

fn find_func_id(unit: &zed_driver::CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    elab.module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_harness() -> Result<CompiledHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dag_src = fs::read_to_string(root.join("zed/tooling/lsp_core/dag.zed"))?;
    let uimg_src = fs::read_to_string(root.join("zed/tooling/lsp_core/unit_image.zed"))?;
    let src = format!("{dag_src}\n\n{uimg_src}\n\n{BENCH_WRAPPERS}\n");
    let mut unit = compile_source_with_mode(
        "r9_lsp_bench.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let fn_build_dag = find_func_id(&unit, "bench_build_dag")?;
    let fn_edit_body = find_func_id(&unit, "bench_edit_body")?;
    let fn_edit_iface = find_func_id(&unit, "bench_edit_iface")?;
    let fn_lookup_dirty = find_func_id(&unit, "bench_lookup_dirty")?;
    let fn_build_img = find_func_id(&unit, "bench_build_img")?;
    let fn_build_host = find_func_id(&unit, "bench_build_host")?;
    let fn_hot_patch = find_func_id(&unit, "bench_hot_patch")?;
    let fn_lookup_addr = find_func_id(&unit, "bench_lookup_addr")?;
    let fn_build_all = find_func_id(&unit, "bench_build_index_and_image")?;
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let mod_c = elab.module.clone();
    let rc_c = elab.rc_plan.clone();
    let jit = JitModule::compile(
        &mod_c,
        &rc_c,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok(CompiledHarness {
        jit,
        fn_build_dag,
        fn_edit_body,
        fn_edit_iface,
        fn_lookup_dirty,
        fn_build_img,
        fn_build_host,
        fn_hot_patch,
        fn_lookup_addr,
        fn_build_all,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_lsp_core_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_sublinear(rep: &ScalingReport, max_work: f64, bytes_exp: BytesExpectation) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: max_work,
    })?;
    rep.assert_bytes(bytes_exp)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_work,
            "{} bytes ratio {:.2}x > {:.2}x",
            rep.name,
            br,
            max_work
        );
    }
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= hard cap {:.1}x",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if !cfg!(debug_assertions) {
        assert!(
            !rep.above_preferred,
            "{} work {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > preferred {:.1}x",
                rep.name,
                br,
                PREFERRED_RATIO
            );
        }
    }
    Ok(())
}

fn make_dag_fixture(h: &CompiledHarness, n: usize) -> RefCell<OwnedHandleFixture> {
    let mut ctx = RtContext::default();
    let n_arg = OwnedWord::int(n as i64);
    let primary = h
        .jit
        .call_func_owned(h.fn_build_dag, &mut ctx, &[&n_arg])
        .ok();
    RefCell::new(OwnedHandleFixture {
        ctx,
        primary,
        secondary: None,
        target_id: (((n / 2) / 4) * 4) as i64,
    })
}

fn make_img_fixture(h: &CompiledHarness, n: usize) -> RefCell<OwnedHandleFixture> {
    let mut ctx = RtContext::default();
    let n_arg = OwnedWord::int(n as i64);
    let primary = h
        .jit
        .call_func_owned(h.fn_build_img, &mut ctx, &[&n_arg])
        .ok();
    let secondary = h.jit.call_func_owned(h.fn_build_host, &mut ctx, &[]).ok();
    RefCell::new(OwnedHandleFixture {
        ctx,
        primary,
        secondary,
        target_id: (n / 2) as i64,
    })
}

fn call_dag_op(
    h: &CompiledHarness,
    func: FuncId,
    cell: &RefCell<OwnedHandleFixture>,
    want: i64,
) -> i64 {
    let mut g = cell.borrow_mut();
    let OwnedHandleFixture {
        ctx,
        primary,
        target_id,
        ..
    } = &mut *g;
    assert!(primary.is_some(), "DAG fixture init failed");
    let Some(dag_ref) = primary.as_ref() else {
        return black_box(-1);
    };
    let live_before = ctx.heap.live_objects();
    let uid = OwnedWord::int(*target_id);
    let out = h.jit.call_func_owned(func, ctx, &[dag_ref, &uid]).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(val, want, "unexpected DAG op result");
    assert_eq!(
        ctx.heap.live_objects(),
        live_before,
        "DAG op leaked RtHeap objects"
    );
    black_box(val)
}

fn call_img_op(
    h: &CompiledHarness,
    func: FuncId,
    cell: &RefCell<OwnedHandleFixture>,
    min_val: i64,
) -> i64 {
    let mut g = cell.borrow_mut();
    let OwnedHandleFixture {
        ctx,
        primary,
        secondary,
        target_id,
    } = &mut *g;
    assert!(
        primary.is_some() && secondary.is_some(),
        "UnitImage fixture init failed"
    );
    let (Some(img_ref), Some(host_ref)) = (primary.as_ref(), secondary.as_ref()) else {
        return black_box(-1);
    };
    let live_before = ctx.heap.live_objects();
    let aid = OwnedWord::int(*target_id);
    let out = h
        .jit
        .call_func_owned(func, ctx, &[img_ref, host_ref, &aid])
        .ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(val >= min_val, "unexpected UnitImage op result {val}");
    assert_eq!(
        ctx.heap.live_objects(),
        live_before,
        "UnitImage op leaked RtHeap objects"
    );
    black_box(val)
}

fn bench_unrelated_edits_and_hot_patch(h: &CompiledHarness) -> BenchRes {
    let r_body = check_scaling(
        "r9_lsp_unrelated_body_edit_cutoff_1024_to_8192",
        1024,
        8,
        |n| make_dag_fixture(h, n),
        |cell| call_dag_op(h, h.fn_edit_body, cell, 1),
    )?;
    assert_sublinear(&r_body, 2.0, BytesExpectation::MustAllocate)?;

    let r_iface = check_scaling(
        "r9_lsp_unrelated_iface_edit_cone_1024_to_8192",
        1024,
        8,
        |n| make_dag_fixture(h, n),
        |cell| call_dag_op(h, h.fn_edit_iface, cell, 4),
    )?;
    assert_sublinear(&r_iface, 2.0, BytesExpectation::MustAllocate)?;

    let r_patch = check_scaling(
        "r9_lsp_single_fn_hot_patch_1024_to_8192",
        1024,
        8,
        |n| make_img_fixture(h, n),
        |cell| call_img_op(h, h.fn_hot_patch, cell, 2),
    )?;
    assert_sublinear(&r_patch, 2.0, BytesExpectation::MustAllocate)
}

fn bench_workspace_build_and_o1_lookups(h: &CompiledHarness) -> BenchRes {
    let r_build = check_scaling(
        "r9_lsp_initial_index_and_unit_image_build_128_to_1024",
        128,
        8,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h.jit.call_func_owned(h.fn_build_all, ctx, &[&arg]).ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(val, *n * 4);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_linear(&r_build, BytesExpectation::MustAllocate)?;

    let r_dirty = check_scaling(
        "r9_lsp_o1_dirty_flag_lookup_1024_to_8192",
        1024,
        8,
        |n| make_dag_fixture(h, n),
        |cell| call_dag_op(h, h.fn_lookup_dirty, cell, 0),
    )?;
    assert_sublinear(&r_dirty, 1.5, BytesExpectation::ExpectZero)?;

    let r_slot = check_scaling(
        "r9_lsp_o1_unit_slot_addr_lookup_1024_to_8192",
        1024,
        8,
        |n| make_img_fixture(h, n),
        |cell| call_img_op(h, h.fn_lookup_addr, cell, 4_198_400),
    )?;
    assert_sublinear(&r_slot, 1.5, BytesExpectation::ExpectZero)
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_lsp_core",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_lsp_core",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "neg_ctrl_linear_under_sublinear_r9_lsp_core",
        2_048,
        8,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err()
    );
    Ok(())
}

#[test]
fn r9_lsp_core_dirty_cone_and_unit_image_pmu_scaling() -> BenchRes {
    let h = compile_harness()?;
    bench_unrelated_edits_and_hot_patch(&h)?;
    bench_workspace_build_and_o1_lookups(&h)?;
    verify_negative_controls()
}
