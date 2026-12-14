#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_intern::SymId;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, FuncDef, FuncId, IdSpan,
    IntInterval, JoinMode, ModuleRcPlan, Node, NodeId, NodeKind, NodeRcOps, ParBoolOp, PrimOp,
    RcOp, Region, RegionId, RegionKind, RegionRcPlan, ValueDef, ValueId, ValueOrigin, ZirModule,
    ZirType, plan_module_rc,
};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_flat_licm::FlatLicmCache;
use crate::ssa_lower::FuncValMap;
use crate::ssa_o15b_fast::{
    O15bLowerState, collect_borrowed_tuple_gets, hoist_self_tail_flat_headers, is_compound_node,
    is_single_boxed_word_return, maybe_inline_leaf_calls,
};
use crate::{JitConfig, JitModule, OptLevel, analyze_module_opts};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sync(z: &mut ZirModule) {
    z.edge_facts.resize_with(z.values.len(), EdgeFact::default);
    z.node_spans.resize_with(z.nodes.len(), Span::synthetic);
}

fn node(z: &mut ZirModule, rid: RegionId, kind: NodeKind, ins: &[ValueId]) -> (NodeId, ValueId) {
    let out = z.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        name: None,
    });
    let is = z.value_pool.len() as u32;
    z.value_pool.extend_from_slice(ins);
    let os = z.value_pool.len() as u32;
    z.value_pool.push(out);
    let nid = z.nodes.push(Node {
        kind,
        inputs: IdSpan::new(is, ins.len() as u32),
        outputs: IdSpan::new(os, 1),
        region: rid,
    });
    if let Some(v) = z.values.get_mut(out) {
        v.origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
    }
    if let Some(r) = z.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
    (nid, out)
}

fn prim(z: &mut ZirModule, r: RegionId, op: PrimOp, ins: &[ValueId]) -> ValueId {
    node(z, r, NodeKind::Prim(op), ins).1
}

fn set_res(z: &mut ZirModule, r: RegionId, v: ValueId) {
    if let Some(reg) = z.regions.get_mut(r) {
        reg.results.push(v);
    }
}

fn func(z: &mut ZirModule, name: u32, body: RegionId, exported: bool) -> FuncId {
    z.funcs.push(FuncDef {
        name: SymId(name),
        body,
        span: Span::synthetic(),
        exported,
    })
}

fn reg(z: &mut ZirModule, kind: RegionKind) -> RegionId {
    z.regions.push(Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })
}

fn param(z: &mut ZirModule, region: RegionId, index: u32) -> ValueId {
    let v = z.values.push(ValueDef {
        region,
        origin: ValueOrigin::RegionParam { region, index },
        name: None,
    });
    if let Some(r) = z.regions.get_mut(region) {
        r.params.push(v);
    }
    v
}

fn make_leaf_module() -> (ZirModule, FuncId) {
    let mut z = ZirModule::new();
    let cb = reg(&mut z, RegionKind::Function);
    let cp = param(&mut z, cb, 0);
    let c1 = z.consts.push(ConstVal::Int(Int::from(1i64)));
    let v1 = node(&mut z, cb, NodeKind::Const(c1), &[]).1;
    let sum = prim(&mut z, cb, PrimOp::Add, &[cp, v1]);
    set_res(&mut z, cb, sum);
    let callee = func(&mut z, 1, cb, false);
    let mb = reg(&mut z, RegionKind::Function);
    let mp = param(&mut z, mb, 0);
    let tk = NodeKind::Apply {
        target: ApplyTarget::Direct(callee),
    };
    let cv = node(&mut z, mb, tk, &[mp]).1;
    set_res(&mut z, mb, cv);
    z.entry = Some(func(&mut z, 2, mb, true));
    sync(&mut z);
    (z, callee)
}

fn build_hoist_zir() -> (ZirModule, RegionId, [ValueId; 3], [ValueId; 2]) {
    let mut z = ZirModule::new();
    let body = reg(&mut z, RegionKind::Function);
    let (p_a1, p_a2, p_i) = (
        param(&mut z, body, 0),
        param(&mut z, body, 1),
        param(&mut z, body, 2),
    );
    let br_ok = reg(&mut z, RegionKind::GammaBranch);
    let (g_a1, g_a2, g_i) = (
        param(&mut z, br_ok, 0),
        param(&mut z, br_ok, 1),
        param(&mut z, br_ok, 2),
    );
    let v_i64 = prim(&mut z, br_ok, PrimOp::ArrayGet, &[g_a1, g_i]);
    let v_f64 = prim(&mut z, br_ok, PrimOp::ArrayGet, &[g_a2, g_i]);
    let v_bool = prim(&mut z, br_ok, PrimOp::ArrayGet, &[g_a1, g_i]);
    let _ = prim(&mut z, br_ok, PrimOp::ArrayGet, &[g_i, g_i]);
    if let Some(r) = z.regions.get_mut(br_ok) {
        r.nodes.push(NodeId(999));
    }
    let bs = z.region_pool.len() as u32;
    z.region_pool.extend_from_slice(&[br_ok, RegionId(999)]);
    let gk = NodeKind::Gamma {
        branches: IdSpan::new(bs, 2),
    };
    let _ = node(&mut z, body, gk, &[p_i, p_a1, p_a2, p_i]);
    let (eb1, arm_r, def_r) = (
        reg(&mut z, RegionKind::ElseBody),
        reg(&mut z, RegionKind::ElseHandler),
        reg(&mut z, RegionKind::ElseHandler),
    );
    let a_st = z.else_arm_pool.len() as u32;
    z.else_arm_pool.push(ElseArm {
        atom: SymId(7),
        handler: arm_r,
    });
    let eh1 = NodeKind::ElseHandle {
        body: eb1,
        arms: IdSpan::new(a_st, 1),
        default_arm: Some(def_r),
    };
    let _ = node(&mut z, body, eh1, &[p_a1]);
    let eb2 = reg(&mut z, RegionKind::ElseBody);
    let eh2 = NodeKind::ElseHandle {
        body: eb2,
        arms: IdSpan::EMPTY,
        default_arm: None,
    };
    let _ = node(&mut z, body, eh2, &[]);
    let c0 = z.consts.push(ConstVal::Int(Int::from(0i64)));
    let _ = node(&mut z, body, NodeKind::Const(c0), &[]);
    sync(&mut z);
    z.edge_facts[v_i64.0 as usize].ty = ZirType::Int;
    z.edge_facts[v_f64.0 as usize].ty = ZirType::F64;
    z.edge_facts[v_bool.0 as usize].ty = ZirType::Bool;
    (z, body, [p_a1, p_a2, p_i], [g_a1, g_a2])
}

#[test]
fn o15b_hoist_self_tail_direct_covers_all_guards_aliases_and_else_arms() -> TestRes {
    let (z, body, params, [g_a1, g_a2]) = build_hoist_zir();
    let opt_off = analyze_module_opts(&ZirModule::new(), &ModuleRcPlan::default(), false);
    let opt_on = analyze_module_opts(&ZirModule::new(), &ModuleRcPlan::default(), true);
    let mut func = Function::new();
    let mut fctx = FunctionBuilderContext::new();
    let mut bdr = FunctionBuilder::new(&mut func, &mut fctx);
    let entry = bdr.create_block();
    bdr.switch_to_block(entry);
    bdr.seal_block(entry);
    let zero = bdr.ins().iconst(types::I64, 0);
    let mut vmap = FuncValMap::with_len(z.values.len());
    vmap.insert(params[0], SsaVal::Word(zero, zero));
    vmap.insert(params[1], SsaVal::Word(zero, zero));
    let mut licm = FlatLicmCache::default();
    for (opt, carried) in [
        (&opt_off, &[2][..]),
        (&opt_on, &[0, 1, 2][..]),
        (&opt_on, &[2][..]),
    ] {
        let _ = hoist_self_tail_flat_headers(
            &mut bdr,
            (&z, opt, body),
            (&params, carried),
            &vmap,
            &mut licm,
        );
    }
    assert!(licm.has_matching(params[0], ObjTag::FlatI64));
    assert!(licm.has_matching(g_a1, ObjTag::FlatI64));
    assert!(licm.has_matching(params[1], ObjTag::FlatF64));
    assert!(licm.has_matching(g_a2, ObjTag::FlatF64));
    bdr.ins().return_(&[]);
    bdr.finalize(crate::host_isa(OptLevel::Fast)?.frontend_config());
    Ok(())
}

fn reg_rc(region: RegionId, order: Vec<NodeId>, entry: Vec<RcOp>, exit: Vec<RcOp>) -> RegionRcPlan {
    RegionRcPlan {
        region,
        node_order: order,
        param_modes: Vec::new(),
        entry_ops: entry,
        exit_ops: exit,
    }
}

fn nrc(pre: Vec<RcOp>, post: Vec<RcOp>) -> NodeRcOps {
    NodeRcOps {
        input_modes: Vec::new(),
        pre,
        post,
    }
}

fn build_borrowed_tuple_fixture() -> (ZirModule, RegionId, ModuleRcPlan, ValueId) {
    let mut z = ZirModule::new();
    let body = reg(&mut z, RegionKind::Function);
    let (p0, p_bad) = (param(&mut z, body, 0), param(&mut z, body, 1));
    let (n_ok, tg_ok) = node(&mut z, body, NodeKind::Prim(PrimOp::TupleGet(0)), &[p0]);
    let (n_dt, _) = node(&mut z, body, NodeKind::Prim(PrimOp::TupleGet(0)), &[p0]);
    let _ = prim(&mut z, body, PrimOp::TupleGet(5), &[p0]);
    let _ = prim(&mut z, body, PrimOp::TupleGet(0), &[p_bad]);
    let [tg_imp, tg_xr, tg_dup, tg_ru, tg_res, tg_dbl, tg_oth] =
        [0; 7].map(|_| prim(&mut z, body, PrimOp::TupleGet(0), &[p0]));
    let _ = prim(&mut z, body, PrimOp::AtomIs(SymId(1)), &[tg_ok]);
    let _ = prim(&mut z, body, PrimOp::IsAnyAtom, &[tg_ok]);
    let _ = prim(&mut z, body, PrimOp::Add, &[tg_imp, p0]);
    let child_r = reg(&mut z, RegionKind::GammaBranch);
    let _ = prim(&mut z, child_r, PrimOp::AtomIs(SymId(1)), &[tg_xr]);
    let bs = z.region_pool.len() as u32;
    z.region_pool.push(child_r);
    let gk = NodeKind::Gamma {
        branches: IdSpan::new(bs, 1),
    };
    let _ = node(&mut z, body, gk, &[p0]);
    set_res(&mut z, body, p0);
    sync(&mut z);
    z.edge_facts[p0.0 as usize] = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let bad_u = ZirType::Union(vec![ZirType::Atom(Some(SymId(1))), ZirType::Int]);
    z.edge_facts[p_bad.0 as usize] = EdgeFact::typed(bad_u);

    let mut rc = ModuleRcPlan::default();
    let ru = RcOp::TryReuse {
        from: tg_ru,
        target_node: n_ok,
    };
    let res = RcOp::DropResidual {
        agg: tg_res,
        remaining_mask: 1,
    };
    let rest = RcOp::Restitute {
        value: p0,
        source_node: n_ok,
        tag: SymId(1),
    };
    rc.node_ops.insert(
        n_ok,
        nrc(
            vec![RcOp::Dup(tg_dup), ru, res],
            vec![rest, RcOp::Drop(tg_dbl)],
        ),
    );
    let dt = RcOp::DismantleTake {
        agg: p0,
        field_index: 0,
        slot_mask: 1,
        dst: tg_dup,
    };
    rc.node_ops.insert(n_dt, nrc(Vec::new(), vec![dt]));
    let exits = [tg_ok, tg_imp, tg_xr, tg_dup, tg_ru, tg_res]
        .map(RcOp::Drop)
        .to_vec();
    rc.regions.insert(
        body,
        reg_rc(body, vec![n_ok, n_dt], vec![RcOp::Drop(tg_dbl)], exits),
    );
    rc.regions.insert(
        child_r,
        reg_rc(child_r, Vec::new(), Vec::new(), vec![RcOp::Drop(tg_oth)]),
    );
    (z, body, rc, tg_ok)
}

#[test]
fn o15b_borrowed_tuple_get_covers_all_predicates_rc_ops_and_jit_exec() -> TestRes {
    let (z, body, rc, tg_ok) = build_borrowed_tuple_fixture();
    let mut state = O15bLowerState::default();
    state.init_borrowed(&z, body, &rc);
    assert_eq!(state.borrowed_tuple_gets.len(), 1);
    assert!(state.borrowed_tuple_gets.contains(&tg_ok));
    state.clear();
    assert!(state.borrowed_tuple_gets.is_empty());
    assert!(collect_borrowed_tuple_gets(&z, body, &rc).contains(&tg_ok));

    let mut jz = ZirModule::new();
    let jb = reg(&mut jz, RegionKind::Function);
    let jp = param(&mut jz, jb, 0);
    let jtg = prim(&mut jz, jb, PrimOp::TupleGet(0), &[jp]);
    let jchk = prim(&mut jz, jb, PrimOp::AtomIs(SymId(1)), &[jtg]);
    set_res(&mut jz, jb, jchk);
    jz.entry = Some(func(&mut jz, 1, jb, true));
    sync(&mut jz);
    let (a1, a2) = (ZirType::Atom(Some(SymId(1))), ZirType::Atom(Some(SymId(2))));
    let ju = ZirType::Union(vec![
        a1,
        a2,
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int]),
    ]);
    jz.edge_facts[jp.0 as usize] = EdgeFact::typed(ju);
    let jrc = plan_module_rc(&jz)?;
    assert!(collect_borrowed_tuple_gets(&jz, jb, &jrc).contains(&jtg));
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&jz, &jrc, cfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let inner = ctx.heap.alloc_tuple_owned(&[&OwnedWord::int(5)])?;
    let tup = ctx.heap.alloc_tuple_owned(&[&inner, &OwnedWord::int(6)])?;
    ctx.heap.release(inner)?;
    let res = jit.call_by_name_owned(SymId(1), &mut ctx, &[&tup])?;
    ctx.heap.release(res)?;
    ctx.heap.release(tup)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn o15b_maybe_inline_leaf_calls_and_predicates_cover_noop_and_err() {
    assert!(is_single_boxed_word_return(&[
        ValRepr::BoxedWord,
        ValRepr::UnboxedUnit
    ]));
    assert!(!is_single_boxed_word_return(&[]));
    assert!(is_compound_node(NodeKind::ParBool {
        op: ParBoolOp::And,
        full_scan: false,
        branches: IdSpan::EMPTY
    }));
    assert!(is_compound_node(NodeKind::ParFork {
        join_mode: JoinMode::All,
        fork_mode: ForkMode::Inline,
        spec_arm_mask: 0,
        branches: IdSpan::EMPTY
    }));
    assert!(is_compound_node(NodeKind::DagSchedule {
        fork_mode: ForkMode::Inline,
        chunks: IdSpan::EMPTY,
        schedule_idx: 0
    }));

    let empty = ZirModule::new();
    let (mut az, mut arc) = (None, None);
    assert!(maybe_inline_leaf_calls(true, &empty, &mut az, &mut arc).is_ok());
    assert!(az.is_none());

    let (mut mismatch, callee) = make_leaf_module();
    if let Some(f) = mismatch.funcs.get(callee)
        && let Some(r) = mismatch.regions.get_mut(f.body)
    {
        r.params.pop();
    }
    let (mut az2, mut arc2) = (Some(mismatch.clone()), None);
    assert!(maybe_inline_leaf_calls(true, &mismatch, &mut az2, &mut arc2).is_ok());
    assert!(arc2.is_none());

    let (mut broken, _) = make_leaf_module();
    func(&mut broken, 9, RegionId(999), false);
    let (mut az3, mut arc3) = (None, None);
    assert!(maybe_inline_leaf_calls(true, &broken, &mut az3, &mut arc3).is_err());
}

fn build_boxed_f64_and_checked_i64_zir() -> (ZirModule, [ValueId; 4]) {
    let mut z = ZirModule::new();
    let b = reg(&mut z, RegionKind::Function);
    let (p_a, p_b) = (param(&mut z, b, 0), param(&mut z, b, 1));
    let (q0, q1, x) = (
        param(&mut z, b, 2),
        param(&mut z, b, 3),
        param(&mut z, b, 4),
    );
    let add_bb = prim(&mut z, b, PrimOp::Add, &[p_a, p_b]);
    let sub_lw = prim(&mut z, b, PrimOp::Sub, &[p_a, add_bb]);
    let mul_rw = prim(&mut z, b, PrimOp::Mul, &[sub_lw, p_b]);
    let div_lw = prim(&mut z, b, PrimOp::Div, &[p_a, mul_rw]);
    let eq_ww = prim(&mut z, b, PrimOp::Eq, &[p_a, p_b]);
    let sub_ww = prim(&mut z, b, PrimOp::Sub, &[p_a, p_b]);
    let i_add = prim(&mut z, b, PrimOp::Add, &[q0, q1]);
    let i_sub = prim(&mut z, b, PrimOp::Sub, &[q0, q1]);
    let i_mul = prim(&mut z, b, PrimOp::Mul, &[q0, q1]);
    let i_pow = prim(&mut z, b, PrimOp::Pow, &[q0, q1]);
    let c0 = z.consts.push(ConstVal::Int(Int::from(0i64)));
    let c9 = z.consts.push(ConstVal::Int(Int::from(9i64)));
    let v0 = node(&mut z, b, NodeKind::Const(c0), &[]).1;
    let v9 = node(&mut z, b, NodeKind::Const(c9), &[]).1;
    let ge0 = prim(&mut z, b, PrimOp::Ge, &[x, v0]);
    let le9 = prim(&mut z, b, PrimOp::Le, &[x, v9]);
    let fused = prim(&mut z, b, PrimOp::And, &[ge0, le9]);
    let bad_b = prim(&mut z, b, PrimOp::Add, &[ge0, le9]);
    let tup = prim(
        &mut z,
        b,
        PrimOp::TupleMake,
        &[
            div_lw, eq_ww, sub_ww, i_add, i_sub, i_mul, i_pow, fused, bad_b,
        ],
    );
    set_res(&mut z, b, tup);
    z.entry = Some(func(&mut z, 1, b, true));
    sync(&mut z);
    let u = ZirType::Union(vec![ZirType::F64, ZirType::Int]);
    z.edge_facts[p_a.0 as usize].ty = u.clone();
    z.edge_facts[p_b.0 as usize].ty = u;
    for v in [add_bb, sub_lw, mul_rw, div_lw] {
        z.edge_facts[v.0 as usize].ty = ZirType::F64;
    }
    let full = DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i64::MIN),
            Int::from(i64::MAX),
        )),
        ..DomainSummary::default()
    };
    let small = DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-1000i64), Int::from(1000i64))),
        ..DomainSummary::default()
    };
    for (v, d) in [(q0, &full), (q1, &full), (x, &small)] {
        z.edge_facts[v.0 as usize].ty = ZirType::Int;
        z.edge_facts[v.0 as usize].domain = Some(d.clone());
    }
    for v in [ge0, le9, fused] {
        z.edge_facts[v.0 as usize].ty = ZirType::Bool;
    }
    (z, [p_a, add_bb, q0, x])
}

#[test]
fn boxed_f64_unboxed_out_checked_i64_and_range_fusion_live() -> TestRes {
    let (z, [p_a, add_bb, q0, x]) = build_boxed_f64_and_checked_i64_zir();
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, true);
    assert_eq!(opt.repr(p_a), ValRepr::BoxedWord);
    assert_eq!(opt.repr(add_bb), ValRepr::UnboxedF64);
    assert_eq!(opt.repr(q0), ValRepr::UnboxedI64);
    assert_eq!(opt.repr(x), ValRepr::UnboxedI64);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&z, &rc, cfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (fa, fb, qa, qb, xv) in [(6.0, 2.0, 3, 2, 5), (4.0, 1.0, i64::MAX, 1, 12)] {
        let a = [
            OwnedWord::f64(fa),
            OwnedWord::f64(fb),
            OwnedWord::int(qa),
            OwnedWord::int(qb),
            OwnedWord::int(xv),
        ];
        let o = jit.call_by_name_owned(SymId(1), &mut ctx, &[&a[0], &a[1], &a[2], &a[3], &a[4]])?;
        ctx.heap.release(o)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
