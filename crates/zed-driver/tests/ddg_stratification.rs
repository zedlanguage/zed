#![forbid(unsafe_code)]
//! End-to-end 3-Tier Algebraic DDG Stratification conformance and 4-way
//! differential parity suite (`R5-03/ddg-strat-audit`).
//!
//! Covers:
//! - **Tier 1 (Static Acyclic DDGs):** acyclic `Decl::Bind`, block-local
//!   `IndexedDef`, mutual/capturing local fns without artificial pure
//!   line-order edges, `E_VALUE_CYCLE` rejection, 4-way differential parity,
//!   and `TraceOrderCert` verification (`Grade::Proved`).
//! - **Tier 2 (Dynamic DDGs):** `Gamma` / `ElseHandle` branch-exclusive writes,
//!   keyed `*.` algebraic injectivity, piecewise `#assertEmpty` disjointness,
//!   `mustConsume` linearity, dynamic `.patch` / `.splice`, 4-way differential
//!   parity, and `TraceOrderCert` verification (`Grade::Proved`).
//! - **Tier 3 (Higher-Order Unfolding DDGs):** 2D CYK / column-major /
//!   2-boundary / bounded dynamic `frames[t - k]` loops + checkpoint acyclicity,
//!   generalized `d`-D hyperplane wavefront execution + `HyperplaneWitness`,
//!   recursive SCCs + embedded `Theta` (`RecursiveWithLoops`), strict `T-Fix`
//!   monotonicity/ACC, multi-var/conditional descent, scoped Naiad
//!   `ScopedPathGraph` + `NestedFixRunner`, and 4-way differential parity.

use std::collections::{BTreeSet, VecDeque};
use std::error::Error;

use zed_check::diag::{E_INVALID_OPERATOR, E_UNHANDLED_FAILURE};
use zed_check::elab::{elaborate_module_source, elaborate_unit_checked};
use zed_check::gen_check::boundary::hyperplane::{HyperplaneOutcome, solve_hyperplane_wavefront};
use zed_check::gen_check::boundary_expr::{E_GEN_SELF_CYCLE, E_GEN_UNVERSIONED_SELF_READ};
use zed_check::gen_check::checkpoint::E_GEN_BREAK_CHECKPOINT_CYCLE;
use zed_check::gen_check::disjoint::{
    DisjointnessProof, E_GEN_UNPROVED_DISJOINTNESS, ExclusiveArm, PiecewiseDomain, PiecewiseWriter,
    branch_paths_exclusive, check_piecewise_disjointness_paths,
};
use zed_check::gen_check::disjoint_ast::E_GEN_NON_INJECTIVE_MUT_KEY;
use zed_check::gen_check::retention::RetentionWindow;
use zed_check::{
    E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_NON_DISJOINT_MUT, E_GEN_UNBOUNDED_LOOKBACK,
    E_PORT_CONTRACT, E_UNCONSUMED_RESOURCE, FixDomainKind, IterationOrder, MustConsumeDecl,
    TypedUnit, check_module_source, check_zir_must_consume,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, emit_module_ddg_ranks,
    verify_compiled_trace_order, verify_differential,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::dbsp::{
    DbspError, FixConfig, FixTerminationWitness, NestedFixRunner, ScopedEdgeSummary,
    ScopedPathGraph, WaveStamp,
};
use zed_rt::wavefront::{
    CellOutcome, HyperplanePlan, HyperplaneSchedule, wavefront_grid_step_general,
    wavefront_hyperplane_step,
};
use zed_rt::{HeartbeatConfig, HeartbeatScheduler, ZBatch, ZEntry, ZSetError};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Expr, ExprId};
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness, LoopWitnessKind,
    TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, TraceOrderCert,
    WaveDelayWitness, verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ElseArm, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder, NodeId, OrderTag,
    ParamSpec, PrimOp, RegionId, RegionKind, StreamEffect, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank,
    WaveScopeDepth, ZirType, alpha_hash_module, validate_module, verify_rc_balance,
};

const E_VALUE_CYCLE: &str = "E_VALUE_CYCLE";
const VALID_DIGEST: [u8; 32] = [0x5A; 32];

type TestRes = Result<(), Box<dyn Error>>;

fn sp(a: u32, b: u32) -> Span {
    Span::new(FileId(0), BytePos(a), BytePos(b))
}

fn check_src(src: &str) -> (Interner, ParseOutput, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors:\n{src}\n{:?}",
        parsed.errors
    );
    (interner, parsed, typed)
}

fn assert_ok(src: &str) -> (Interner, ParseOutput, TypedUnit) {
    let (i, p, t) = check_src(src);
    assert!(
        !t.has_errors(),
        "expected zero diagnostics:\n{src}\ngot: {:#?}",
        t.diags.as_slice()
    );
    (i, p, t)
}

fn assert_has_code(src: &str, code: &str) {
    let (_i, _p, t) = check_src(src);
    assert!(
        t.diags.as_slice().iter().any(|d| d.code == code),
        "expected `{code}` for:\n{src}\ngot: {:#?}",
        t.diags.as_slice()
    );
}

fn eval_elaborated_kernel(
    src: &str,
) -> Result<(Value, zed_zir::ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, _, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    if typed.has_errors() {
        return Err(format!("type errors: {:?}", typed.diags.as_slice()).into());
    }
    validate_module(&elab.module)?;
    verify_rc_balance(&elab.module, &elab.rc_plan)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing kernel entry")?;
    Ok((val, elab.module, interner))
}

fn assert_4way_parity(tag: &str, src: &str, want_canon: &str) -> Result<u64, Box<dyn Error>> {
    let cu = compile_source(tag, src, CompileConfig::default())?;
    for use_res in [false, true] {
        let tr = verify_compiled_trace_order(&cu, use_res)?;
        assert!(tr.tier1_count + tr.tier2_count + tr.tier3_count > 0);
    }
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want_canon);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "ddg_4way_parity[{tag}]: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

fn loop_exprs(p: &ParseOutput) -> Vec<ExprId> {
    (0..p.arena.expr_count())
        .map(|raw| ExprId(u32::try_from(raw).unwrap_or(u32::MAX)))
        .filter(|&id| matches!(p.arena.expr(id), Some(Expr::Loop { .. })))
        .collect()
}

fn mk_stage(id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn emit_finite_for_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
    limit: ValueId,
) -> Result<(NodeId, ValueId, [ValueId; 5]), Box<dyn Error>> {
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f.clone(), s)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], bool_f, s)?;
    b.set_region_results(tb, &[cont, next_i, tp[1]])?;
    let (tid, outs) = b.emit_theta(region, tb, &[init, limit], &[int_f.clone(), int_f], s)?;
    Ok((tid, outs[0], [tp[0], tp[1], one, next_i, cont]))
}

fn nodes_batch(nodes: &[i64], weight: i64) -> Result<ZBatch<i64, ()>, ZSetError> {
    ZBatch::from_unsorted(nodes.iter().map(|&k| ZEntry::new(k, (), weight)))
}

fn batch_lfp(
    seed_batch: &ZBatch<i64, ()>,
    edges: &[(i64, i64)],
) -> Result<ZBatch<i64, ()>, ZSetError> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for e in seed_batch.entries() {
        if e.weight > 0 && visited.insert(e.key) {
            queue.push_back(e.key);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &(src, dst) in edges {
            if src == u && visited.insert(dst) {
                queue.push_back(dst);
            }
        }
    }
    ZBatch::from_unsorted(visited.into_iter().map(|k| ZEntry::new(k, (), 1)))
}

fn propagate_edges(
    edges: &[(i64, i64)],
    delta: &ZBatch<i64, ()>,
) -> Result<ZBatch<i64, ()>, DbspError> {
    let mut next = Vec::new();
    for e in delta.entries() {
        for &(src, dst) in edges {
            if src == e.key {
                next.push(ZEntry::new(dst, (), e.weight));
            }
        }
    }
    Ok(ZBatch::from_unsorted(next)?)
}

#[test]
fn tier1_static_ddg_conformance_and_4way_parity() -> TestRes {
    // 1. Fail-closed static rejection of cyclic top-level `Decl::Bind` (`E_VALUE_CYCLE`).
    for bad in [
        "a = a + 1;\n",
        "a = b + 1;\nb = a + 1;\n",
        "f() = a;\na = f();\n",
        "x, y = (y, 1);\n",
    ] {
        assert_has_code(bad, E_VALUE_CYCLE);
    }

    // 2. Acyclic top-level forward binds, block-local `IndexedDef`, and mutual/capturing
    //    local functions execute identically in ZIR + Kernel without artificial line edges.
    let local_src = r#"
b = a + 7;
a = 5;
compute(flag: bool) -> int = {
    local f() -> int = g();
    local fib[i in 0..<7] = fib[i - 1] + fib[i - 2] with fib[-1] = 1, fib[-2] = 0;
    local base = b;
    local pair = (fib[6], if flag { base } else { base + 3 });
    local p0, p1 = pair;
    local g() -> int = p0 + p1;
    f()
};
main() -> int = compute(false);
"#;
    let (val, mut module, interner) = eval_elaborated_kernel(local_src)?;
    assert_eq!(val, Value::Int(Int::from(36)));

    // Ground the elaborated Tier 1 module via production `emit_module_ddg_ranks` + `verify_trace_order_cert`.
    let cert = emit_module_ddg_ranks(&mut module, &interner)?;
    let report = verify_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(report.grade, Grade::Proved);
    assert!(report.tier1_count >= 2);

    // 3. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT < 1 MB`).
    let tier1_4way = r#"
offset = seed * 3;
seed = 7;
helper(n: int) -> int = {
    local f() -> int = g() + n;
    local fib[i in 0..<8] = fib[i - 1] + fib[i - 2] with fib[-1] = 1, fib[-2] = 0;
    local base = offset + 1;
    local g() -> int = fib[7] + base;
    f()
};
main() -> int = helper(4);
"#;
    let aot_bytes = assert_4way_parity("ddg_tier1_static", tier1_4way, "int:60")?;
    assert!(aot_bytes > 0 && aot_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn tier2_dynamic_ddg_branch_versioned_disjoint_patch_and_4way_parity() -> TestRes {
    // 1. Ancestor branch-path exclusivity & piecewise disjointness (`RequiresAssertEmpty`).
    let arm = |branch_id, arm_idx| ExclusiveArm { branch_id, arm_idx };
    let (p_left, p_right, p_same) = (
        [arm(1, 0), arm(2, 0)],
        [arm(1, 1), arm(3, 0)],
        [arm(1, 0), arm(3, 0)],
    );
    assert!(branch_paths_exclusive(&p_left, &p_right) && !branch_paths_exclusive(&p_left, &p_same));
    let iv_a = PiecewiseDomain::Interval {
        lo: 0,
        hi: 10,
        span: sp(0, 1),
        arm: None,
    };
    let iv_b = PiecewiseDomain::Interval {
        lo: 5,
        hi: 15,
        span: sp(2, 3),
        arm: None,
    };
    assert_eq!(
        check_piecewise_disjointness_paths(
            &[
                PiecewiseWriter {
                    domain: iv_a,
                    branch_path: &p_left
                },
                PiecewiseWriter {
                    domain: iv_b,
                    branch_path: &p_right
                },
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    assert_has_code(
        "f(a: int, b: int) = { local p[a] = 1; local p[b] = 2; p };\n",
        E_GEN_UNPROVED_DISJOINTNESS,
    );
    let _ = assert_ok("f(a: int[0..=3], b: int[4..=7]) = { local p[a] = 1; local p[b] = 2; p };\n");
    let _ =
        assert_ok("f(a: int, b: int) = { local p[a] = 1; local p[b] = 2 with reducer((+)); p };\n");

    // 2. Keyed `*.` algebraic injectivity witness + fail-closed rejection.
    for ok_mut in [
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = grid[2 * i + 1]*.relax(); };\n",
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i ^ 1]*.relax(); };\n",
    ] {
        let _ = assert_ok(ok_mut);
    }
    for bad_mut in [
        "f(grid: [int]) = for i in 0..<8 { _ = grid[i mod 2]*.relax(); };\n",
        "f(grid: [int], idx: [int]) = for i in 0..<8 { _ = grid[idx[i]]*.relax(); };\n",
    ] {
        assert_has_code(bad_mut, E_GEN_NON_INJECTIVE_MUT_KEY);
    }
    assert_has_code(
        "f(acc: [int]) = { local out[i in 0..<4] = acc*.push(i); out };\n",
        E_GEN_NON_DISJOINT_MUT,
    );

    // 3. `mustConsume` scalar + heap linearity & `DistinctKeys` port contract enforcement.
    assert_has_code(
        r#"f(x: int) = x with mustConsume(by: [], else: "must close");"#,
        E_UNCONSUMED_RESOURCE,
    );
    assert_has_code(
        r#"f(x: int) = x with onAbort(close);"#,
        E_UNCONSUMED_RESOURCE,
    );
    assert_has_code(
        "f(raw_p: int) -> int { local p = raw_p with portKind(#output); p <- 1; 0 }\n",
        E_UNHANDLED_FAILURE,
    );
    assert_has_code(
        "f(raw_p: int) -> int | #ioError { local p = raw_p with commutes(#distinctKeys); _ = for i in 0..<3 { p'[0] <- i; }; 0 }\n",
        E_PORT_CONTRACT,
    );
    let _ = assert_ok(
        "f(raw_p: int) -> int | #ioError { local p = raw_p with commutes(#distinctKeys); for i in 0..<3 { p[i + 1] <- i; }; _ = match p { _ -> 0 }; 0 }\n",
    );

    // ZIR-level `mustConsume` leak check on `State(Conn)`.
    let mut li = Interner::new();
    let tag = li.intern("Conn");
    let release_sym = li.intern("release");
    let decl = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![release_sym],
        else_msg: "close Conn via release".to_owned(),
        on_abort: None,
        decl_span: Span::synthetic(),
    };
    let mut zb = ModuleBuilder::new();
    let state_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, rid, _) = zb.begin_function(li.intern("leak"), &[], true, Span::synthetic())?;
    zb.set_entry(fid);
    let _ = zb.emit_const(rid, ConstVal::Unit, state_f, Span::synthetic())?;
    let (_, z0) = zb.emit_const(rid, ConstVal::Int(Int::zero()), int_f, Span::synthetic())?;
    zb.set_region_results(rid, &[z0])?;
    let zmod = zb.finish();
    let mc_diags = check_zir_must_consume(&zmod, &[decl], &li, None, |_| Some("h"));
    assert_eq!(mc_diags.len(), 1);
    assert_eq!(mc_diags[0].code, E_UNCONSUMED_RESOURCE);

    // 4. Dynamic `.patch` / `.splice` type checking + Kernel/ZIR parity + negative checks.
    assert_has_code(
        "f() = [1, 2, 3].patch({ 1 -> #insert(7) });\n",
        E_INVALID_OPERATOR,
    );
    assert_has_code(
        "f() = [1, 2].patch({ 5 -> #set(9) });\n",
        E_INVALID_OPERATOR,
    );
    let patch_src = r#"
main() = {
    local m0 = { 1 -> 10, 2 -> 20 };
    local m1 = m0.patch({ 1 -> #set(11), 3 -> #insert(30), 2 -> #delete });
    local a1 = [10, 20, 30].patch({ 1 -> #set(25), 2 -> #update((x: int) -> x + 5) });
    local s1 = [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] });
    (m1[1] else #notFound -> 0) + (m1[3] else #notFound -> 0) + (a1[2] else #outOfBounds -> 0) + (s1[1] else #outOfBounds -> 0)
};
"#;
    let (pv, _, _) = eval_elaborated_kernel(patch_src)?;
    assert_eq!(pv, Value::Int(Int::from(83)));

    // 5. Ground Tier 2 ZIR (`Gamma` + `ElseHandle` + `Tier2VersionedRead` + `Tier2DisjointWrite`)
    //    via `verify_trace_order_cert`.
    let mut ti = Interner::new();
    let mut tb = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, body, _) = tb.begin_function(ti.intern("tier2_cert"), &[], true, s)?;
    let (_, v0) = tb.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), s)?;
    let (_, vf) = tb.emit_const(body, ConstVal::Bool(true), bool_f, s)?;
    let (b0, _) = tb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = tb.emit_const(b0, ConstVal::Int(Int::from(1)), int_f.clone(), s)?;
    tb.set_region_results(b0, &[c0])?;
    let (b1, _) = tb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = tb.emit_const(b1, ConstVal::Int(Int::from(2)), int_f.clone(), s)?;
    tb.set_region_results(b1, &[c1])?;
    let (_, gout) = tb.emit_gamma(body, vf, &[], &[b0, b1], std::slice::from_ref(&int_f), s)?;
    let (eb, _) = tb.create_region(RegionKind::ElseBody, &[])?;
    let (_, ec) = tb.emit_const(eb, ConstVal::Int(Int::from(3)), int_f.clone(), s)?;
    tb.set_region_results(eb, &[ec])?;
    let (eh, _) = tb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, hc) = tb.emit_const(eh, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    tb.set_region_results(eh, &[hc])?;
    let (_, eout) = tb.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: ti.intern("outOfBounds"),
            handler: eh,
        }],
        None,
        &[],
        std::slice::from_ref(&int_f),
        s,
    )?;
    let (_, v_rd) = tb.emit_prim(body, PrimOp::Add, &[v0, gout[0]], int_f.clone(), s)?;
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let (_, mut v_wr) = tb.emit_prim(body, PrimOp::MapMake, &[], map_f.clone(), s)?;
    let rk = |v, src, edge, ep, st| ValueDdgRank::new(v, src, edge, VersionRank::new(ep, st));
    let (br, t1) = (DdgEdgeRank::Tier2BranchInduced, DdgEdgeRank::Tier1Static);
    let vr = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 };
    let dw = DdgEdgeRank::Tier2DisjointWrite { witness_id: 5 };
    let mut ranks = vec![
        rk(v0, None, t1, 0, 0),
        rk(vf, None, t1, 0, 1),
        rk(c0, None, br, 0, 2),
        rk(c1, None, br, 0, 3),
        rk(ec, None, br, 0, 4),
        rk(hc, None, br, 0, 5),
        rk(gout[0], Some(v0), br, 0, 6),
        rk(eout[0], Some(v0), br, 0, 7),
        rk(v_rd, Some(v0), vr, 1, 0),
        rk(v_wr, None, t1, 1, 1),
    ];
    for (idx, (k, val)) in [(0, v_rd), (2, eout[0]), (4, v_rd)].into_iter().enumerate() {
        let (_, kv) = tb.emit_const(body, ConstVal::Int(Int::from(k)), int_f.clone(), s)?;
        let (_, nxt) = tb.emit_prim(body, PrimOp::MapSet, &[v_wr, kv, val], map_f.clone(), s)?;
        ranks.push(rk(kv, None, t1, 1, 1));
        let edge = if idx == 2 { dw } else { t1 };
        ranks.push(rk(nxt, Some(v_wr), edge, 1, (idx as u64) + 2));
        v_wr = nxt;
    }
    tb.set_region_results(body, &[v_wr])?;
    let mut tmod = tb.finish();
    tmod.ddg_ranks = ranks;
    let t_cert = TraceOrderCert::new(
        alpha_hash_module(&tmod, &ti)?,
        vec![DisjointWriteWitness {
            witness_id: 5,
            target_value: v_wr,
            region: body,
            partition_keys: vec![0, 2, 4],
        }],
        Vec::new(),
        Vec::new(),
    );
    let t_rep = verify_trace_order_cert(&tmod, &t_cert, &ti)?;
    assert_eq!(
        (t_rep.grade, t_rep.tier1_count, t_rep.tier2_count),
        (Grade::Proved, 8, 8)
    );

    // 6. Full 4-way differential parity for Tier 2 dynamic branching, `else` handlers,
    //    and dynamic versioned indexed reads.
    let tier2_4way = r#"
select_and_index(xs: Vec(int), idx: int, flag: bool) -> int = {
    local chosen = if flag {
        xs[idx] else #outOfBounds -> 100
    } else {
        (xs[idx + 1] else #outOfBounds -> 50) + (20 div (idx + 1) else #divByZero -> 0)
    };
    chosen
};
main() -> Vec(int) = {
    local v0 = [10, 20, 30, 40];
    local a = select_and_index(v0, 2, true);
    local b = select_and_index(v0, 9, true);
    local c = select_and_index(v0, 1, false);
    local d = select_and_index(v0, -1, false);
    [a, b, c, d]
};
"#;
    let aot_bytes = assert_4way_parity(
        "ddg_tier2_dynamic",
        tier2_4way,
        "array:[int:30,int:100,int:40,int:10]",
    )?;
    assert!(aot_bytes > 0 && aot_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn tier3_loops_hyperplanes_recursive_sccs_and_waves() -> TestRes {
    // 1. 2D CYK, column-major, 2-boundary, bounded dynamic `frames[t - k]`, and checkpoints.
    let _ = assert_ok(
        r#"
cyk() = {
    local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i][j - 1]
        with dp[4][j in 0..<4] = 0, dp[i in 0..<4][-1] = 0;
    dp
};
col_major() = {
    local g[i in 0..<4][j in 0..<4] = g[i][j - 1] + g[i - 1][j]
        with g[-1][j in 0..<4] = 1, g[i in 0..<4][-1] = 1;
    g
};
two_bnd(k: int[1..=3]) = {
    local a[i in 0..<10] = a[i - k] + 1 with a[j in -3..=-1] = 0;
    a
};
"#,
    );
    assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i][j - 1] with dp[i in 0..<4][-1] = 0; dp };\n",
        E_GEN_MISSING_BOUNDARY,
    );
    assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i + 1][j] + dp[i - 1][j]; dp };\n",
        E_GEN_FORWARD_READ,
    );
    assert_has_code(
        "f() = { local dp[i in 0..<4][j in 0..<4] = dp[i][j]; dp };\n",
        E_GEN_SELF_CYCLE,
    );
    let (fi, _fp, ft) = assert_ok(
        r#"
f(k: int[1..=4]) = {
    local w = loop t {
        initial x = 0;
        initial w::frames[i in -4..<-1].x = 1;
        while t < 10;
        prev = w::frames[t - k].x;
        x' = x + prev;
    };
    w
};
"#,
    );
    let x_sym = fi.get("x");
    assert!(ft.gen_table().loops.values().any(|p| {
        p.gen_vars
            .iter()
            .any(|v| Some(v.name) == x_sym && v.retention == RetentionWindow::Fixed(4))
    }));
    assert_has_code(
        "f(k: int) = { local w = loop t { initial x = 0; while t < 3; y = w::frames[k].x; x' = x + y; }; w };\n",
        E_GEN_UNVERSIONED_SELF_READ,
    );
    assert_has_code(
        "f(u: int) = { local w = loop t { initial x = 0; while t < 3; y = w::frames[t - u].x; x' = x + y; }; w };\n",
        E_GEN_UNBOUNDED_LOOKBACK,
    );
    assert_has_code(
        "f() = loop t { initial x = 0; while t < 5; x' = x + 1; if x' > 3 { break; }; };\n",
        E_GEN_BREAK_CHECKPOINT_CYCLE,
    );
    assert_has_code(
        "f() = for i in 0..<5 { initial s = 0; s' = s + i; if s' > 3 { break; }; };\n",
        E_GEN_BREAK_CHECKPOINT_CYCLE,
    );

    // 2. Generalized `d`-D hyperplane wavefront execution (`2D` CYK + `3D` simplex) + witness.
    let deps_3d = [vec![1i64, -1, 0], vec![0, 1, -1], vec![0, 0, 1]];
    let normal_3d = match solve_hyperplane_wavefront(3, &deps_3d) {
        HyperplaneOutcome::Acyclic(w) => w.normal,
        other => return Err(format!("expected 3D acyclic hyperplane, got {other:?}").into()),
    };
    let deps_3d_i32: [&[i32]; 3] = [&[1, -1, 0], &[0, 1, -1], &[0, 0, 1]];
    let sched_3d = HyperplaneSchedule::plan(&normal_3d, &deps_3d_i32)?;
    let plan_3d = HyperplanePlan::build(&[3, 3, 3], &sched_3d)?;
    assert_eq!(plan_3d.dims(), &[3, 3, 3]);
    assert!(plan_3d.wave_count() > 0);
    let cell_3d = |coords: &[usize], _: usize, buf: &[i64]| {
        let idx = |a: usize, b: usize, c: usize| a * 9 + b * 3 + c;
        let (i, j, k) = (coords[0], coords[1], coords[2]);
        let mut acc = 1i64;
        if i >= 1 && j + 1 < 3 {
            acc += buf[idx(i - 1, j + 1, k)];
        }
        if j >= 1 && k + 1 < 3 {
            acc += buf[idx(i, j - 1, k + 1)];
        }
        if k >= 1 {
            acc += buf[idx(i, j, k - 1)];
        }
        CellOutcome::Ok(acc)
    };
    let mut seq_grid = vec![0i64; 27];
    wavefront_hyperplane_step(None, &[3, 3, 3], &sched_3d, &mut seq_grid, &cell_3d)?;
    let hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let mut par_grid = vec![0i64; 27];
    wavefront_hyperplane_step(Some(&hb), &[3, 3, 3], &sched_3d, &mut par_grid, &cell_3d)?;
    assert_eq!(seq_grid, par_grid);

    // 2D CYK via `wavefront_grid_step_general` (`n = (-1, 1)`).
    let cyk_sched = HyperplaneSchedule::plan(&[-1, 1], &[&[-1, 0], &[0, 1]])?;
    let mut cyk_seq = vec![0i64; 16];
    let mut cyk_par = vec![0i64; 16];
    let cyk_cell = |i: usize, j: usize, buf: &[i64]| {
        let a = if i + 1 < 4 { buf[(i + 1) * 4 + j] } else { 1 };
        let b = if j >= 1 { buf[i * 4 + (j - 1)] } else { 1 };
        CellOutcome::Ok(a + b)
    };
    wavefront_grid_step_general(None, 4, 4, &cyk_sched, &mut cyk_seq, &cyk_cell)?;
    wavefront_grid_step_general(Some(&hb), 4, 4, &cyk_sched, &mut cyk_par, &cyk_cell)?;
    assert_eq!(cyk_seq, cyk_par);
    assert_eq!(cyk_seq[3], 70); // C(8, 4) = 70 with unit boundaries at i=4 and j=-1
    hb.shutdown();

    // 3. Strict `T-Fix` polarity/ACC + multi-var / conditional / `@measure` loop descent.
    let (_, p_bad_fix, t_bad_fix) = check_src(
        r#"f() { loop { initial s: Set(bool) = Set(); s' = if !s.contains(true) { s.union({ false }) } else { s }; until s' == s; } }"#,
    );
    let bad_lid = loop_exprs(&p_bad_fix)[0];
    assert_eq!(
        t_bad_fix
            .fix_classifications()
            .get(&bad_lid)
            .map(|c| c.order),
        Some(IterationOrder::Gen)
    );
    let (_, p_ok_fix, t_ok_fix) = check_src(
        r#"@monotone bump(n: int[0..=100]) -> int[0..=100] = if n < 100 { n + 1 } else { 100 }; f() { loop { initial hi: int[0..=100] = 0; hi' = max(hi, bump(hi)); until hi' == hi; } }"#,
    );
    let ok_lid = loop_exprs(&p_ok_fix)[0];
    assert_eq!(
        t_ok_fix.fix_classifications().get(&ok_lid).map(|c| c.order),
        Some(IterationOrder::Fix(FixDomainKind::Lattice))
    );
    let _ = assert_ok(
        r#"
@total
bsearch(xs: [int], target: int) -> int {
    local r = loop {
        initial lo = 0;
        initial hi = xs.len();
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (xs[mid] else #outOfBounds -> 0) < target { mid + 1 } else { lo };
        hi' = if (xs[mid] else #outOfBounds -> 0) < target { hi } else { mid };
    };
    r.lo
}
@total
cond_step(n: int[0..], flag: bool) -> int {
    local r = loop {
        initial k = n;
        while k > 0;
        k' = if flag { k - 1 } else { k - 2 };
    };
    r.k
}
@total
@measure(hi - lo)
measured_loop(lo: int[0..], hi: int[0..]) -> int {
    local r = loop {
        initial lo = lo;
        initial hi = hi;
        while lo < hi;
        lo' = lo + 1;
        hi' = hi;
    };
    r.lo
}
"#,
    );

    // 4. Scoped Naiad `ScopedPathGraph` + `NestedFixRunner` cyclic retraction parity.
    let adv = |scope_level, delta| ScopedEdgeSummary::Advance { scope_level, delta };
    let mut bad_naiad = ScopedPathGraph::new(vec![0, 1, 1]);
    bad_naiad.add_edge(0, 1, ScopedEdgeSummary::EnterScope)?;
    bad_naiad.add_edge(1, 2, adv(1, 1))?;
    bad_naiad.add_edge(2, 0, ScopedEdgeSummary::LeaveScope)?;
    assert!(matches!(
        bad_naiad.validate_cycles(),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    let mut ok_naiad = ScopedPathGraph::new(vec![0, 1, 1, 0]);
    for (u, v, e) in [
        (0, 1, ScopedEdgeSummary::EnterScope),
        (1, 2, adv(1, 1)),
        (2, 1, ScopedEdgeSummary::Zero),
        (2, 3, ScopedEdgeSummary::LeaveScope),
        (3, 0, adv(0, 1)),
    ] {
        ok_naiad.add_edge(u, v, e)?;
    }
    ok_naiad.validate_cycles()?;

    assert!(FixConfig::with_witness(16, FixTerminationWitness::Unverified).is_err());
    let w_lat = FixTerminationWitness::FiniteLattice {
        max_height: 16,
        monotone_proved: true,
        cert_digest: VALID_DIGEST,
    };
    let edges: &[(i64, i64)] = &[(1, 2), (2, 3), (3, 1), (2, 4)];
    let mut runner = NestedFixRunner::<i64, ()>::new_verified(FixConfig::with_witness(32, w_lat)?)?;
    let mut cur_seeds = ZBatch::<i64, ()>::empty();
    let mut integrated = ZBatch::<i64, ()>::empty();
    for (wave, delta) in [nodes_batch(&[1], 1)?, nodes_batch(&[1], -1)?]
        .into_iter()
        .enumerate()
    {
        cur_seeds = cur_seeds.add(&delta)?;
        let out = runner.step_wave(WaveStamp::root(wave as u64), &delta, |_, _, d| {
            propagate_edges(edges, d)
        })?;
        integrated = integrated.add(&out.delta_out)?;
        assert_eq!(integrated, batch_lfp(&cur_seeds, edges)?);
    }
    assert!(runner.is_empty());

    // 5. Unified Tier 3 `TraceOrderCert` covering `Tier3GenLag`, `Tier3Hyperplane`,
    //    `Tier3RecCall` (`RecursiveWithLoops`), and `Tier3WaveDelay` (`EnterScope`/`LeaveScope`).
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, body, p) = b.begin_function(
        interner.intern("tier3_rec_wave"),
        &[ParamSpec::new(any_f.clone())],
        true,
        s,
    )?;
    let (_, v0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    let (_, v4) = b.emit_const(body, ConstVal::Int(Int::from(4)), int_f.clone(), s)?;
    let (theta_nid, v_loop, tvals) = emit_finite_for_theta(&mut b, body, v0, v4)?;
    let (_, v_hp) = b.emit_prim(body, PrimOp::Add, &[v_loop, v4], int_f.clone(), s)?;
    let (_, vf) = b.emit_const(body, ConstVal::Bool(false), bool_f, s)?;
    let (br_e, ep) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, sub) = b.emit_prim(br_e, PrimOp::AtomPayload, &[ep[0]], any_f.clone(), s)?;
    let (_, v_rec) = b.emit_apply(
        br_e,
        ApplyTarget::Direct(fid),
        &[sub],
        std::slice::from_ref(&int_f),
        s,
    )?;
    b.set_region_results(br_e, &v_rec)?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f)])?;
    let (_, c0) = b.emit_const(br_t, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    b.set_region_results(br_t, &[c0])?;
    let (_, gout) = b.emit_gamma(
        body,
        vf,
        &[p[0]],
        &[br_e, br_t],
        std::slice::from_ref(&int_f),
        s,
    )?;
    let (_, v_wave) = b.emit_prim(body, PrimOp::Add, &[gout[0], v_hp], int_f, s)?;
    b.set_region_results(body, &[v_wave])?;
    let mut zmod = b.finish();
    zmod.frame_plans.push(FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 2,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 1,
            span: s,
        }],
        s,
        &interner,
    )?);
    let st_k = [
        (
            0,
            0,
            StreamStageKind::Delay {
                input: StreamStageId(3),
                depth: 1,
            },
        ),
        (
            1,
            1,
            StreamStageKind::EnterScope {
                input: StreamStageId(0),
                inner_scope: 1,
            },
        ),
        (
            2,
            1,
            StreamStageKind::NestedFixFeedback {
                input: StreamStageId(1),
                step_inc: 1,
            },
        ),
        (
            3,
            0,
            StreamStageKind::LeaveScope {
                input: StreamStageId(2),
            },
        ),
    ];
    zmod.stream_plans.push(StreamPlan {
        stages: st_k
            .into_iter()
            .map(|(i, sc, k)| mk_stage(i, sc, k))
            .collect(),
        outputs: vec![StreamStageId(3)],
    });
    let rk = |v, src, k, e, st| ValueDdgRank::new(v, src, k, VersionRank::new(e, st));
    let br = DdgEdgeRank::Tier2BranchInduced;
    let gl = DdgEdgeRank::Tier3GenLag {
        min_lag: 1,
        max_window: 2,
    };
    let hp = DdgEdgeRank::Tier3Hyperplane { schedule_id: 3 };
    let rc = DdgEdgeRank::Tier3RecCall { scc_id: 9 };
    let wd = DdgEdgeRank::Tier3WaveDelay {
        delta_scope: 0,
        min_delay: 1,
    };
    let mut ranks: Vec<ValueDdgRank> = [
        p[0], v0, v4, vf, tvals[0], tvals[1], tvals[2], tvals[3], tvals[4],
    ]
    .into_iter()
    .enumerate()
    .map(|(i, v)| rk(v, None, DdgEdgeRank::Tier1Static, 0, i as u64))
    .collect();
    ranks.extend([
        rk(v_loop, Some(v0), gl, 1, 0),
        rk(v_hp, Some(v_loop), hp, 1, 1),
        rk(ep[0], Some(p[0]), br, 1, 2),
        rk(sub, Some(ep[0]), br, 1, 3),
        rk(c0, None, br, 1, 4),
        rk(v_rec[0], Some(sub), rc, 1, 5),
        rk(gout[0], Some(v_rec[0]), br, 1, 6),
        rk(v_wave, Some(gout[0]), wd, 2, 0),
    ]);
    zmod.ddg_ranks = ranks;
    let tc = TerminationCert::new(TerminationSccCert {
        scc_id: 9,
        members: vec![TerminationMemberSpec {
            name: "tier3_rec_wave".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: false,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(TerminationProofWitness::StructuralDescent { member_param: 0 }),
            embedded_loops: vec![LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let alpha = alpha_hash_module(&zmod, &interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        alpha,
        Vec::new(),
        vec![HyperplaneWitness {
            schedule_id: 3,
            target_value: v_hp,
            region: body,
            normal: normal_3d,
            deps: deps_3d.to_vec(),
        }],
        vec![GenLagWitness {
            target_value: v_loop,
            theta_node: theta_nid,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        vec![WaveDelayWitness {
            target_value: v_wave,
            plan_index: 0,
            stage_id: 0,
        }],
        vec![tc],
    );
    let rep = verify_trace_order_cert(&zmod, &cert, &interner)?;
    assert_eq!(
        (
            rep.grade,
            rep.tier1_count,
            rep.tier3_count,
            rep.verified_stream_plans
        ),
        (Grade::Proved, 9, 4, 1)
    );
    Ok(())
}

#[test]
fn tier3_higher_order_4way_differential_parity() -> TestRes {
    // End-to-end Tier 3 surface program: generational loop unfolding + recursive
    // well-founded descent + bounded 2D recurrence verified across all 4 tiers.
    let tier3_4way = r#"
@total
tri_rec(n: int) -> int = if n <= 0 { 0 } else { n + tri_rec(n - 1) };

@total
@measure(r + c)
grid_paths(r: int, c: int) -> int =
    if r <= 0 { 1 } else if c <= 0 { 1 } else { grid_paths(r - 1, c) + grid_paths(r, c - 1) };

wave_sum(limit: int) -> int = {
    local w = loop t {
        initial prev = 1;
        initial cur = 1;
        while t < limit;
        prev' = cur;
        cur' = prev + cur;
    };
    w.cur
};

main() -> Vec(int) = [tri_rec(10), grid_paths(3, 3), wave_sum(7)];
"#;
    let aot_bytes = assert_4way_parity(
        "ddg_tier3_higher_order",
        tier3_4way,
        "array:[int:55,int:20,int:34]",
    )?;
    assert!(aot_bytes > 0 && aot_bytes < MAX_STANDALONE_AOT_BYTES);
    let mut i = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), tier3_4way, &mut i);
    assert!(p.errors.is_empty() && r.errors.is_empty() && !t.has_errors());
    let u = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &i)?;
    validate_module(&u.module)?;
    Ok(())
}
