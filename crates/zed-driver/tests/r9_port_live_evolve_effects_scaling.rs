//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls
//! driving the real ported pure-Zed entrypoints under `zed/bootstrap_full/`
//! (`live_eval`, `live_patch`, `idempotent`, `check_r6_backpatch`, `rt/resource`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PORTED_ZED_FILES: &[&str] = &[
    "zed/bootstrap_full/compiler/live_eval.zed",
    "zed/bootstrap_full/compiler/live_eval/table.zed",
    "zed/bootstrap_full/compiler/live_eval/interp.zed",
    "zed/bootstrap_full/compiler/live_patch.zed",
    "zed/bootstrap_full/compiler/live_patch/reconcile.zed",
    "zed/bootstrap_full/compiler/idempotent.zed",
    "zed/bootstrap_full/compiler/idempotent/plan.zed",
    "zed/bootstrap_full/compiler/check_r6_backpatch.zed",
    "zed/bootstrap_full/rt/resource.zed",
    "zed/bootstrap_full/rt/port_policy.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

const BENCH_LINEAR_ZED: &str = r#"
struct BenchLinearFixture {
    n: int,
    le_cap: LeEvalCap,
    le_pcap: LeLivePatchCap,
    le_tbl: LeLiveCodeTable,
    le_zirs: [LeZirModule],
    lp_cap: LpCap,
    lp_tbl: LpCodeTable,
    lp_edits: [LpEditSpec],
    lp_store: LpValueStore,
    lp_old_fields: [LpRecordFieldVal],
    lp_schema: [LpSchemaField],
    lp_frames: [LpLiveFrame],
    id_ops: [IdempOpNode],
    id_ast: [IdempAstStep],
    id_fws: [IdempFrameWrite],
    r6_sites: [R6gErasedSite],
    r6_defs: [R6gStructDefault],
    r6_tsteps: [R6gTaintStep],
}

local bench_make_zir(base_z: LeZirModule, k: int) -> LeZirModule = {
    ops = [le_op_const_int(), le_op_param(), le_op_add(), le_op_ret()];
    aa = [k, 0, 0, 2];
    ab = [0, 0, 1, 0];
    ac = [0, 0, 0, 0];
    ah = le_hash_tape(ops, aa, ab, ac, 1, le_ty_int());
    base_z with { ops = ops, arg_a = aa, arg_b = ab, arg_c = ac, alpha_hash = ah, node_ranks = [0, 0, 1, 2], rank_from = [0, 1, 2], rank_to = [2, 2, 3] }
};

bench_build_linear_fixture(n: int) -> BenchLinearFixture = {
    cap = LeEvalCap(granted_caps: 255, allow_untrusted: false, allow_secret: false, max_ops: 64, max_memory_bytes: 65536);
    pcap = LeLivePatchCap(eval_cap: cap, allow_native: true, allow_table_mutation: true);
    base_z = le_compile_source_to_zir(cap, [120, 32, 43, 32, 49], 1, 0, le_taint_clean());
    lcap = LpCap(granted_mask: 2047, allow_splice: true);
    p1 = loop {
        initial i = 0; initial .t = le_table_new(le_profile_balanced(), 0); initial .zs: [LeZirModule] = [];
        initial .lpt = lp_table_new(); initial .cells: [LpMemoCell] = []; initial .cbs: [int] = [];
        initial .scs: [int] = []; initial .scl: [int] = [];
        initial .ofields: [LpRecordFieldVal] = []; initial .schema: [LpSchemaField] = [];
        initial .frames: [LpLiveFrame] = [];
        while i < n;
        z0 = bench_make_zir(base_z, i + 1);
        z1 = bench_make_zir(base_z, n + i + 17);
        t' = le_table_add(pcap, z0, le_tier_native(), t).table;
        zs' = zs.push(z1);
        callers = if i + 1 < n { [i + 1] } else { [] };
        lpt' = lp_table_add_fn(lcap, lpt, 1000 + i, 2000 + i, 0, callers)[2];
        cells' = cells.push(LpMemoCell(val_id: i, producer_slot: i, val_digest: i + 100, rc_alive: true));
        cbs' = cbs.push(i); scs' = scs.push(i); scl' = scl.push(1);
        ofields' = ofields.push(LpRecordFieldVal(field_id: i, ty_tag: lp_ty_int(), union_mask: 0, val_int: i + 1));
        schema' = schema.push(LpSchemaField(field_id: n - 1 - i, ty_tag: lp_ty_int(), union_mask: 0, has_default_int: false, default_int: 0));
        frames' = frames.push(LpLiveFrame(fn_slot: i, pinned_epoch: 1, zir_pc: 2, port_log_cursor: 0, has_osr_proof: true, osr_skeleton_ok: true, osr_handles_ok: true, osr_local_ty_ok: true, osr_target_pc: 5, write_start: 0, write_len: 0));
        i' = i + 1;
    };
    p2 = loop {
        initial i = 0; initial .ops: [IdempOpNode] = []; initial .ast: [IdempAstStep] = [];
        initial .fws: [IdempFrameWrite] = []; initial .sites: [R6gErasedSite] = [];
        initial .defs: [R6gStructDefault] = []; initial .tsteps: [R6gTaintStep] = [];
        while i < n;
        ops' = ops.push(IdempOpNode(op_id: 1, port_id: 1, has_key: true, key_id: i, has_arg_digest: true, arg_digest: i + 10, is_read: false, is_order_independent_read: false, is_write: true, op_idempotent_write: true, is_resource_close: false, args_depend_on_prior_read: false, args_deterministic: true, has_distinct_keys_proof: true, has_verified_contract: false, is_barrier: false));
        ast' = ast.push(IdempAstStep(kind: 2, sym_or_op: 1, port_id: 1, src_a: -1, src_b: -1, flag_a: true, flag_b: false));
        fws' = fws.push(IdempFrameWrite(op_id: 1, arg_digest: i + 10, idempotent_write: true, has_key: true, key_id: i, has_distinct_keys_proof: true));
        sites' = sites.push(R6gErasedSite(is_erased: true, direct_impure: false, struct_id: i, supplied_mask: 0, callee_impure: false));
        defs' = defs.push(R6gStructDefault(struct_id: i, field_idx: 0, default_impure: false, default_taint: 0, default_sink_forbid_mask: 0));
        tsteps' = tsteps.push(R6gTaintStep(kind: 0, dst_a: i, dst_b: -1, src_a: 0, src_b: -1, extra: 0));
        i' = i + 1;
    };
    st0 = LpValueStore(cells: p1.cells, slot_cell_start: p1.scs, slot_cell_len: p1.scl, cells_by_slot: p1.cbs, live_rc_objects: n, reused_clean: 0, recomputed_dirty: 0, early_cutoffs: 0);
    BenchLinearFixture(
        n: n, le_cap: cap, le_pcap: pcap, le_tbl: p1.t, le_zirs: p1.zs,
        lp_cap: lcap, lp_tbl: p1.lpt, lp_edits: [LpEditSpec(slot_id: 0, sig_hash: 999999, alpha_hash: 888888, required_caps: 0)],
        lp_store: st0, lp_old_fields: p1.ofields, lp_schema: p1.schema, lp_frames: p1.frames,
        id_ops: p2.ops, id_ast: p2.ast, id_fws: p2.fws,
        r6_sites: p2.sites, r6_defs: p2.defs, r6_tsteps: p2.tsteps,
    )
};

bench_run_linear_ports(fx: BenchLinearFixture) -> int = {
    dummy_z = le_empty_zir(0);
    // 1. Amortized O(1) per-swap `le_table_swap` + `le_interpret_zir` across all `n` slots.
    le_lp = loop {
        initial i = 0; initial .t = fx.le_tbl; initial .acc = 0;
        while i < fx.n;
        z = fx.le_zirs[i] else #outOfBounds -> dummy_z;
        sw = le_table_swap(fx.le_pcap, i, z, le_tier_native(), t);
        ev = le_interpret_zir(fx.le_cap, z, i, 0);
        t' = sw.table; acc' = acc + ev.val; i' = i + 1;
    };
    // 2. LivePatch reactive BFS diff + O(|dirty|) reconcile + O(F) schema migrate + O(|frames|+|dirty|) stack recovery.
    diff = lp_apply_reactive_diff(fx.lp_cap, fx.lp_tbl, fx.lp_edits);
    st1 = lp_reconcile_dirty_cone(fx.lp_store, diff.dirty_slots, 7);
    st2 = lp_shutdown_store(st1);
    mig = lp_migrate_record(fx.lp_old_fields, fx.lp_schema, fx.n);
    rec = lp_recover_paused_stack(diff.table, fx.lp_frames, diff.dirty_slots, [], [], 0, 0, lp_policy_defer_boundary(), false);
    // 3. Idempotent Rule-2 compose + AST walk + coalesce + rewind + O(S+D) R6 erased & taint.
    comp = idemp_compose_sequence(fx.id_ops);
    ast_r = idemp_analyze_ast(fx.id_ast, true, false);
    coal = idemp_plan_adjacent_coalesce(fx.id_ops);
    rwd = idemp_can_promote_rewind(fx.id_fws, fx.id_fws);
    r6e = r6g_check_erased_purity(fx.r6_sites, fx.r6_defs);
    r6t = r6g_propagate_taint(fx.n + 1, [r6g_taint_secret()], fx.r6_tsteps, fx.r6_defs);
    // 4. Universal Perceus resource `n`-deep chain acquire + constant-stack iterative drop.
    sp = res_default_spec(1);
    a0 = res_acquire(res_pool_new(), sp, 1);
    res_lp = loop {
        initial i = 1; initial .p = a0[0]; initial .tip = a0[1];
        while i < fx.n;
        nxt = res_acquire_with_deps(p, sp, i + 1, [tip]);
        p' = res_release(nxt[0], tip); tip' = nxt[1]; i' = i + 1;
    };
    p_fin = res_release(res_lp.p, res_lp.tip);
    // 5. Port-policy O(1)-per-op ring buffer churn + rate limiter across `n` ops.
    (_, q0) = pp_ring_new(16, pp_ovf_drop_oldest());
    pp_lp = loop i {
        initial .q = q0; initial .s = 0;
        while i < fx.n;
        p = pp_ring_push(q, i + 1);
        q' = p.ring; s' = s + p.code;
    };
    if diff.ok && mig.ok && rec.ok && comp.idempotent_write && ast_r.writes_external && rwd.tier == idemp_tier2_rewind() && r6e == r6g_ok() && r6t.ok && res_is_conserved(p_fin) && st2.live_rc_objects == 0 {
        le_lp.acc + le_lp.t.slots.len + st1.recomputed_dirty + mig.fields.len + coal.kept_count + p_fin.tracker.physical_close_count + pp_lp.s
    } else { -1 }
};
"#;

const BENCH_O1_ZED: &str = r#"
struct BenchO1Fixture {
    le_slots: [LeSlot],
    alpha_keys: [int],
    alpha_vals: [int],
    alpha_mask: int,
    target_ahash: int,
    lp_slots: [LpFnSlot],
    res_nodes: [ResNode],
    res_pol: ResWritePolicy,
    idemp_sum: IdempSummary,
    wx_page: LeWxPage,
    breaker: PpBreaker,
    deadline: PpDeadline,
    target_idx: int,
}

bench_build_o1_fixture(n: int) -> BenchO1Fixture = {
    cap = LeEvalCap(granted_caps: 255, allow_untrusted: false, allow_secret: false, max_ops: 64, max_memory_bytes: 65536);
    pcap = LeLivePatchCap(eval_cap: cap, allow_native: true, allow_table_mutation: true);
    base_z = le_compile_source_to_zir(cap, [120, 32, 43, 32, 49], 1, 0, le_taint_clean());
    lcap = LpCap(granted_mask: 2047, allow_splice: true);
    sp = res_default_spec(1);
    mid = n div 2;
    lp = loop {
        initial i = 0; initial .letbl = le_table_new(le_profile_balanced(), 0);
        initial .lptbl = lp_table_new(); initial .rpool = res_pool_new(); initial .target_ah = 0;
        while i < n;
        z = bench_make_zir(base_z, i + 1);
        letbl' = le_table_add(pcap, z, le_tier_native(), letbl).table;
        lptbl' = lp_table_add_fn(lcap, lptbl, 1000 + i, 2000 + i, 0, [])[2];
        acq = res_acquire(rpool, sp, i);
        rpool' = res_close_once(acq[0], acq[1])[0];
        target_ah' = if i == mid { z.alpha_hash } else { target_ah };
        i' = i + 1;
    };
    BenchO1Fixture(
        le_slots: lp.letbl.slots, alpha_keys: lp.letbl.alpha_keys, alpha_vals: lp.letbl.alpha_vals,
        alpha_mask: lp.letbl.alpha_mask, target_ahash: lp.target_ah,
        lp_slots: lp.lptbl.slots, res_nodes: lp.rpool.nodes,
        res_pol: res_policy_idempotent(),
        idemp_sum: IdempSummary(writes_external: true, idempotent_write: true, reason: 1),
        wx_page: le_wx_seal_rx(le_wx_stage_writable(1, 0, 1, 777, 64))[1],
        breaker: pp_breaker_new(3, 100)[1],
        deadline: PpDeadline(deadline_ns: 999),
        target_idx: mid,
    )
};

local bench_o1_step(fx: BenchO1Fixture, rem: int, acc: int) -> int =
    if rem <= 0 { acc }
    else {
        idx = fx.target_idx;
        p = le_lookup_slot_o1(fx.le_slots, idx);
        sl = le_lookup_alpha_o1(fx.alpha_keys, fx.alpha_vals, fx.alpha_mask, fx.target_ahash);
        cut = if lp_is_alpha_cutoff_o1(fx.lp_slots, idx, 1000 + idx, 2000 + idx) { 1 } else { 0 };
        safe = lp_poll_safepoint_o1(true, 7);
        cl = if res_is_closed_o1(fx.res_nodes, idx) { 1 } else { 0 };
        pol = if res_policy_allows_retry_o1(fx.res_pol) { 1 } else { 0 };
        cls = idemp_classify_o1(fx.idemp_sum);
        wx = if le_wx_is_executable(fx.wx_page) { 1 } else { 0 };
        eop = idemp_check_eop_combinator(idemp_eop_retry(), false, fx.idemp_sum, false);
        pp = pp_allows_retry_o1(true, true, false) + pp_deadline_check(fx.deadline, 10) + fx.breaker.state;
        bench_o1_step(fx, rem - 1, acc + p + sl + cut + safe + cl + pol + cls + wx + eop + pp)
    };

bench_run_o1_queries(fx: BenchO1Fixture) -> int = bench_o1_step(fx, 128, 0);
"#;

fn load_ported_with_drivers() -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut src = String::new();
    for rel in PORTED_ZED_FILES {
        src.push_str(&fs::read_to_string(root.join(rel))?);
        src.push('\n');
    }
    src.push_str(BENCH_LINEAR_ZED);
    src.push_str(BENCH_O1_ZED);
    Ok(src)
}

struct CompiledPortBench {
    jit: JitModule,
    sym_build_lin: SymId,
    sym_run_lin: SymId,
    sym_build_o1: SymId,
    sym_run_o1: SymId,
}

impl CompiledPortBench {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let src = load_ported_with_drivers()?;
        let unit = compile_source_with_mode(
            "r9_port_scaling.zed",
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "scaling driver diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let sym_build_lin = unit
            .interner
            .get("bench_build_linear_fixture")
            .ok_or("missing bench_build_linear_fixture")?;
        let sym_run_lin = unit
            .interner
            .get("bench_run_linear_ports")
            .ok_or("missing bench_run_linear_ports")?;
        let sym_build_o1 = unit
            .interner
            .get("bench_build_o1_fixture")
            .ok_or("missing bench_build_o1_fixture")?;
        let sym_run_o1 = unit
            .interner
            .get("bench_run_o1_queries")
            .ok_or("missing bench_run_o1_queries")?;
        Ok(Self {
            jit,
            sym_build_lin,
            sym_run_lin,
            sym_build_o1,
            sym_run_o1,
        })
    }
}

struct PreparedFixture {
    ctx: RtContext,
    fixture: Option<OwnedWord>,
    baseline_live: u64,
}

impl Drop for PreparedFixture {
    fn drop(&mut self) {
        if let Some(fx) = self.fixture.take() {
            let _ = self.ctx.heap.release(fx);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "prepared scaling fixture leaked RtHeap on teardown"
        );
    }
}

fn make_fixture(bench: &CompiledPortBench, builder: SymId, n: usize) -> PreparedFixture {
    let mut ctx = RtContext::default();
    let arg = OwnedWord::int(n as i64);
    let fx = bench
        .jit
        .call_by_name_owned(builder, &mut ctx, &[&arg])
        .ok();
    assert!(fx.is_some(), "failed to build fixture for n={n}");
    let baseline_live = ctx.heap.live_objects();
    assert!(baseline_live > 0, "expected live fixture objects");
    PreparedFixture {
        ctx,
        fixture: fx,
        baseline_live,
    }
}

fn run_with_fixture(bench: &CompiledPortBench, runner: SymId, setup: &mut PreparedFixture) -> i64 {
    let val = if let Some(fx) = setup.fixture.as_ref() {
        let out = bench
            .jit
            .call_by_name_owned(runner, &mut setup.ctx, &[fx])
            .ok();
        let v = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
        if let Some(w) = out {
            let _ = setup.ctx.heap.release(w);
        }
        v
    } else {
        -1
    };
    assert_eq!(setup.ctx.heap.live_objects(), setup.baseline_live);
    assert!(val > 0, "ported benchmark returned non-positive: {val}");
    black_box(val)
}

fn log_rep(rep: &ScalingReport) {
    println!(
        "[r9_port_live_evolve_effects_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn r9_port_live_evolve_effects_linear_pmu_scaling() -> TestRes {
    let bench = CompiledPortBench::compile()?;
    let mut fx_small = make_fixture(&bench, bench.sym_build_lin, 64);
    let mut fx_large = make_fixture(&bench, bench.sym_build_lin, 512);
    let rep = check_scaling(
        "r9_port_all_4_subsystems_linear_64_to_512",
        64,
        5,
        |n| n == 64,
        |&is_small| {
            let setup = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            run_with_fixture(&bench, bench.sym_run_lin, setup)
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            br
        );
    }
    Ok(())
}

#[test]
fn r9_port_live_evolve_effects_o1_expect_zero_pmu_scaling() -> TestRes {
    let bench = CompiledPortBench::compile()?;
    let mut fx_small = make_fixture(&bench, bench.sym_build_o1, 256);
    let mut fx_large = make_fixture(&bench, bench.sym_build_o1, 2048);
    let rep = check_scaling(
        "r9_port_o1_lookup_cutoff_close_policy_256_to_2048",
        256,
        7,
        |n| n == 256,
        |&is_small| {
            let setup = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            run_with_fixture(&bench, bench.sym_run_o1, setup)
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_eq!(rep.bytes_small, 0);
    assert_eq!(rep.bytes_large, 0);
    Ok(())
}

#[test]
fn r9_port_live_evolve_effects_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_port_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_port_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_port_neg_sublinear",
        1024,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 1u64;
            for &x in xs {
                acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
