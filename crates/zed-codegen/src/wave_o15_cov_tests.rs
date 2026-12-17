#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncDef, FuncId, IdSpan, IntrinsicId, IntrinsicTag,
    Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin,
    ZirCExport, ZirModule, ZirType,
};

use crate::leaf_inline::{has_eligible_leaf_calls, inline_small_leaf_calls};
use crate::{JitConfig, JitModule, OptLevel};

fn new_reg(zir: &mut ZirModule, kind: RegionKind) -> RegionId {
    zir.regions.push(Region {
        kind,
        params: vec![],
        nodes: vec![],
        results: vec![],
    })
}

fn new_param(zir: &mut ZirModule, region: RegionId, index: u32) -> ValueId {
    let v = zir.values.push(ValueDef {
        region,
        origin: ValueOrigin::RegionParam { region, index },
        name: None,
    });
    if let Some(r) = zir.regions.get_mut(region) {
        r.params.push(v);
    }
    v
}

fn dummy_span() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}

fn sync_parallel_tables(zir: &mut ZirModule) {
    while zir.edge_facts.len() < zir.values.len() {
        zir.edge_facts.push(EdgeFact::default());
    }
    while zir.node_spans.len() < zir.nodes.len() {
        zir.node_spans.push(dummy_span());
    }
}

fn push_vals(zir: &mut ZirModule, vs: &[ValueId]) -> IdSpan {
    let start = zir.value_pool.len() as u32;
    zir.value_pool.extend_from_slice(vs);
    IdSpan::new(start, vs.len() as u32)
}

fn add_node(zir: &mut ZirModule, rid: RegionId, kind: NodeKind, ins: &[ValueId]) -> ValueId {
    let out = zir.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        name: None,
    });
    let in_sp = push_vals(zir, ins);
    let out_sp = push_vals(zir, &[out]);
    let nid = zir.nodes.push(Node {
        kind,
        inputs: in_sp,
        outputs: out_sp,
        region: rid,
    });
    if let Some(v) = zir.values.get_mut(out) {
        v.origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
    }
    if let Some(r) = zir.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
    out
}

fn make_leaf_add_module(caller_calls: usize) -> (ZirModule, FuncId, FuncId) {
    let mut zir = ZirModule::new();
    let c_body = new_reg(&mut zir, RegionKind::Function);
    let c_p0 = new_param(&mut zir, c_body, 0);
    let cid = zir.consts.push(ConstVal::Int(Int::from(1i64)));
    let c_one = add_node(&mut zir, c_body, NodeKind::Const(cid), &[]);
    let c_sum = add_node(
        &mut zir,
        c_body,
        NodeKind::Prim(PrimOp::Add),
        &[c_p0, c_one],
    );
    if let Some(r) = zir.regions.get_mut(c_body) {
        r.results.push(c_sum);
    }
    let callee_fid = zir.funcs.push(FuncDef {
        name: SymId(1),
        body: c_body,
        span: dummy_span(),
        exported: false,
    });
    let m_body = new_reg(&mut zir, RegionKind::Function);
    let m_p0 = new_param(&mut zir, m_body, 0);
    let mut cur = m_p0;
    for _ in 0..caller_calls {
        cur = add_node(
            &mut zir,
            m_body,
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee_fid),
            },
            &[cur],
        );
    }
    if let Some(r) = zir.regions.get_mut(m_body) {
        r.results.push(cur);
    }
    let caller_fid = zir.funcs.push(FuncDef {
        name: SymId(2),
        body: m_body,
        span: dummy_span(),
        exported: true,
    });
    sync_parallel_tables(&mut zir);
    (zir, callee_fid, caller_fid)
}

#[test]
fn leaf_inline_handles_basic_chain_and_budget_caps() {
    let (mut zir, _, _) = make_leaf_add_module(3);
    assert!(has_eligible_leaf_calls(&zir));
    assert_eq!(inline_small_leaf_calls(&mut zir), 3);
    assert!(!has_eligible_leaf_calls(&zir));
    let (mut big_caller, callee, caller) = make_leaf_add_module(130);
    let m_body = big_caller
        .funcs
        .get(caller)
        .map(|f| f.body)
        .unwrap_or(RegionId(0));
    let sub_r = new_reg(&mut big_caller, RegionKind::GammaBranch);
    let c0 = big_caller.consts.push(ConstVal::Int(Int::from(7i64)));
    let v0 = add_node(&mut big_caller, sub_r, NodeKind::Const(c0), &[]);
    let v1 = add_node(
        &mut big_caller,
        sub_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        },
        &[v0],
    );
    if let Some(r) = big_caller.regions.get_mut(sub_r) {
        r.results.push(v1);
    }
    let b_start = big_caller.region_pool.len() as u32;
    big_caller.region_pool.push(sub_r);
    let _g = add_node(
        &mut big_caller,
        m_body,
        NodeKind::Gamma {
            branches: IdSpan::new(b_start, 1),
        },
        &[],
    );
    sync_parallel_tables(&mut big_caller);
    let count = inline_small_leaf_calls(&mut big_caller);
    assert!(count > 0 && count <= 128);
}

#[test]
fn leaf_inline_respects_blocked_and_module_guards() {
    let (mut z, callee, _) = make_leaf_add_module(1);
    z.memoized_funcs.push(callee);
    assert_eq!(inline_small_leaf_calls(&mut z), 0);
    let (mut z, callee, _) = make_leaf_add_module(1);
    z.cryptosafe_funcs.push(callee);
    assert_eq!(inline_small_leaf_calls(&mut z), 0);
    let (mut z, callee, _) = make_leaf_add_module(1);
    z.intrinsics.push(IntrinsicTag {
        func: callee,
        id: IntrinsicId::BitPopcount,
    });
    assert_eq!(inline_small_leaf_calls(&mut z), 0);
    let (mut z, callee, _) = make_leaf_add_module(1);
    z.c_exports.push(ZirCExport {
        func: callee,
        c_symbol: "exp".into(),
        zed_name: "add1".into(),
        arena_mode: false,
    });
    assert_eq!(inline_small_leaf_calls(&mut z), 0);
    let (mut z, _, _) = make_leaf_add_module(1);
    for i in 0..65u32 {
        let r = new_reg(&mut z, RegionKind::Function);
        z.funcs.push(FuncDef {
            name: SymId(100 + i),
            body: r,
            span: dummy_span(),
            exported: false,
        });
    }
    // Wave O32b: large modules still inline tiny (<= 6-node) pure leaves.
    assert_eq!(inline_small_leaf_calls(&mut z), 1);
}

#[test]
fn leaf_inline_handles_gamma_else_and_rejects_oversized_or_forbidden() {
    let (mut z, callee, _) = make_leaf_add_module(1);
    let body_r = new_reg(&mut z, RegionKind::ElseBody);
    let arm_r = new_reg(&mut z, RegionKind::ElseHandler);
    let def_r = new_reg(&mut z, RegionKind::ElseHandler);
    let v_arm = z.values.push(ValueDef {
        region: arm_r,
        origin: ValueOrigin::RegionParam {
            region: arm_r,
            index: 0,
        },
        name: None,
    });
    for rid in [arm_r, def_r, body_r] {
        if let Some(r) = z.regions.get_mut(rid) {
            r.results.push(v_arm);
        }
    }
    let arm_start = z.else_arm_pool.len() as u32;
    z.else_arm_pool.push(ElseArm {
        atom: SymId(1),
        handler: arm_r,
    });
    let c_body = z.funcs.get(callee).map(|f| f.body).unwrap_or(RegionId(0));
    let _eh = add_node(
        &mut z,
        c_body,
        NodeKind::ElseHandle {
            body: body_r,
            arms: IdSpan::new(arm_start, 1),
            default_arm: Some(def_r),
        },
        &[],
    );
    sync_parallel_tables(&mut z);
    assert_eq!(inline_small_leaf_calls(&mut z), 1);
    let (mut z2, callee2, _) = make_leaf_add_module(1);
    let c2_body = z2.funcs.get(callee2).map(|f| f.body).unwrap_or(RegionId(0));
    let _bad = add_node(&mut z2, c2_body, NodeKind::Prim(PrimOp::StoreOp), &[]);
    sync_parallel_tables(&mut z2);
    assert_eq!(inline_small_leaf_calls(&mut z2), 0);
    let (mut z3, callee3, _) = make_leaf_add_module(1);
    let c3_body = z3.funcs.get(callee3).map(|f| f.body).unwrap_or(RegionId(0));
    let c0 = z3.consts.push(ConstVal::Int(Int::from(0i64)));
    for _ in 0..26 {
        let _ = add_node(&mut z3, c3_body, NodeKind::Const(c0), &[]);
    }
    sync_parallel_tables(&mut z3);
    assert_eq!(inline_small_leaf_calls(&mut z3), 0);
    let (mut z4, callee4, _) = make_leaf_add_module(1);
    let c4_body = z4.funcs.get(callee4).map(|f| f.body).unwrap_or(RegionId(0));
    let b_start = z4.region_pool.len() as u32;
    for _ in 0..10 {
        let br = new_reg(&mut z4, RegionKind::GammaBranch);
        z4.region_pool.push(br);
    }
    let _g = add_node(
        &mut z4,
        c4_body,
        NodeKind::Gamma {
            branches: IdSpan::new(b_start, 10),
        },
        &[],
    );
    sync_parallel_tables(&mut z4);
    assert_eq!(inline_small_leaf_calls(&mut z4), 0);
}

fn compile_and_eval_boxed_f64_op(op: PrimOp, mode: u8, a_val: f64, b_val: f64) -> OwnedWord {
    let mut zir = ZirModule::new();
    let body = new_reg(&mut zir, RegionKind::Function);
    let p0 = new_param(&mut zir, body, 0);
    let p1 = new_param(&mut zir, body, 1);
    let cf = zir.consts.push(ConstVal::F64(CanonF64::new(b_val)));
    let c_lhs = zir.consts.push(ConstVal::F64(CanonF64::new(a_val)));
    let (lhs, rhs) = match mode {
        0 => (p0, p1),                                                    // BothWords
        1 => (p0, add_node(&mut zir, body, NodeKind::Const(cf), &[])),    // LeftWord
        _ => (add_node(&mut zir, body, NodeKind::Const(c_lhs), &[]), p1), // RightWord
    };
    let res = add_node(&mut zir, body, NodeKind::Prim(op), &[lhs, rhs]);
    let final_v = if op == PrimOp::Lt && mode == 0 {
        add_node(&mut zir, body, NodeKind::Prim(PrimOp::Not), &[res])
    } else {
        res
    };
    if let Some(r) = zir.regions.get_mut(body) {
        r.results.push(final_v);
    }
    let fid = zir.funcs.push(FuncDef {
        name: SymId(1),
        body,
        span: dummy_span(),
        exported: true,
    });
    zir.entry = Some(fid);
    sync_parallel_tables(&mut zir);
    if let Some(f) = zir.edge_facts.get_mut(p0.0 as usize) {
        f.ty = ZirType::F64;
    }
    if let Some(f) = zir.edge_facts.get_mut(p1.0 as usize) {
        f.ty = ZirType::F64;
    }
    if op == PrimOp::Lt
        && mode == 0
        && let Some(f) = zir.edge_facts.get_mut(res.0 as usize)
    {
        f.ty = ZirType::Bool;
    }
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &zed_zir::plan_module_rc(&zir).expect("rc"), cfg)
        .expect("compile boxed f64 op");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wa = OwnedWord::f64(a_val);
    let wb = OwnedWord::f64(b_val);
    let out = jit
        .call_by_name_owned(SymId(1), &mut ctx, &[&wa, &wb])
        .expect("eval boxed f64 op");
    assert_eq!(ctx.heap.live_objects(), 0);
    out
}

#[test]
fn boxed_f64_fast_paths_cover_all_arith_cmp_and_operand_modes() {
    let ops = [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::Pow,
    ];
    for op in ops {
        for mode in 0..=2u8 {
            let out = compile_and_eval_boxed_f64_op(op, mode, 4.5, 1.5);
            let _ = out;
        }
    }
    let mut zir = ZirModule::new();
    let body = new_reg(&mut zir, RegionKind::Function);
    let p0 = new_param(&mut zir, body, 0);
    let p1 = new_param(&mut zir, body, 1);
    let cf = zir.consts.push(ConstVal::F64(CanonF64::new(1.0)));
    let vf = add_node(&mut zir, body, NodeKind::Const(cf), &[]);
    let cb = zir.consts.push(ConstVal::Bool(true));
    let vb = add_node(&mut zir, body, NodeKind::Const(cb), &[]);
    let r_add = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Add), &[p0, vf]);
    let r_lt = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Lt), &[vf, p1]);
    let r_bad_bool = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Add), &[vb, vb]);
    let c0 = zir.consts.push(ConstVal::Int(Int::from(0)));
    let v0 = add_node(&mut zir, body, NodeKind::Const(c0), &[]);
    let c10 = zir.consts.push(ConstVal::Int(Int::from(10)));
    let v10 = add_node(&mut zir, body, NodeKind::Const(c10), &[]);
    let ge0 = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Ge), &[p0, v0]);
    let le10 = add_node(&mut zir, body, NodeKind::Prim(PrimOp::Le), &[p0, v10]);
    let rng = add_node(&mut zir, body, NodeKind::Prim(PrimOp::And), &[ge0, le10]);
    let _ = (r_add, r_bad_bool, rng);
    if let Some(r) = zir.regions.get_mut(body) {
        r.results.push(r_lt);
    }
    // Also exercise checked_i64_arith non-Add/Sub/Mul fallback via Mod on unproved ints + range-check fusion.
    let mut zir2 = ZirModule::new();
    let b2 = new_reg(&mut zir2, RegionKind::Function);
    let q0 = new_param(&mut zir2, b2, 0);
    let q1 = new_param(&mut zir2, b2, 1);
    let z0 = zir2.consts.push(ConstVal::Int(Int::from(0)));
    let vz0 = add_node(&mut zir2, b2, NodeKind::Const(z0), &[]);
    let z9 = zir2.consts.push(ConstVal::Int(Int::from(9)));
    let vz9 = add_node(&mut zir2, b2, NodeKind::Const(z9), &[]);
    let g0 = add_node(&mut zir2, b2, NodeKind::Prim(PrimOp::Ge), &[q0, vz0]);
    let l9 = add_node(&mut zir2, b2, NodeKind::Prim(PrimOp::Le), &[q0, vz9]);
    let fused = add_node(&mut zir2, b2, NodeKind::Prim(PrimOp::And), &[g0, l9]);
    let _ = q1;
    if let Some(r) = zir2.regions.get_mut(b2) {
        r.results.push(fused);
    }
    let f2 = zir2.funcs.push(FuncDef {
        name: SymId(9),
        body: b2,
        span: dummy_span(),
        exported: true,
    });
    zir2.entry = Some(f2);
    sync_parallel_tables(&mut zir2);
    for (vid, f) in zir2.edge_facts.iter_mut().enumerate() {
        if vid == q0.0 as usize || vid == q1.0 as usize {
            f.ty = zed_zir::ZirType::Int;
        } else if vid == g0.0 as usize || vid == l9.0 as usize || vid == fused.0 as usize {
            f.ty = zed_zir::ZirType::Bool;
        }
    }
    let _ = JitModule::compile(
        &zir2,
        &zed_zir::plan_module_rc(&zir2).expect("rc2"),
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    );
    let fid = zir.funcs.push(FuncDef {
        name: SymId(1),
        body,
        span: dummy_span(),
        exported: true,
    });
    zir.entry = Some(fid);
    sync_parallel_tables(&mut zir);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &zed_zir::plan_module_rc(&zir).expect("rc"), cfg)
        .expect("compile slow fallback");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wi = OwnedWord::int(3);
    let wj = OwnedWord::int(5);
    let out = jit
        .call_by_name_owned(SymId(1), &mut ctx, &[&wi, &wj])
        .expect("eval slow fallback");
    let _ = out;
}

#[test]
fn o15b_fast_borrowed_tuple_get_result_and_dangling_guards() {
    let mut zir = ZirModule::new();
    let body = new_reg(&mut zir, RegionKind::Function);
    let p0 = new_param(&mut zir, body, 0);
    let tg = add_node(&mut zir, body, NodeKind::Prim(PrimOp::TupleGet(0)), &[p0]);
    // Put a Gamma referencing an OOB RegionId(999) + a dangling NodeId(999) in body.
    let br_start = zir.region_pool.len() as u32;
    zir.region_pool.push(RegionId(999));
    let _ = add_node(
        &mut zir,
        body,
        NodeKind::Gamma {
            branches: IdSpan {
                start: br_start,
                len: 1,
            },
        },
        &[p0],
    );
    if let Some(r) = zir.regions.get_mut(body) {
        r.nodes.push(NodeId(999));
        r.results.push(tg);
    }
    let fid = zir.funcs.push(FuncDef {
        name: SymId(2),
        body,
        span: dummy_span(),
        exported: true,
    });
    zir.entry = Some(fid);
    // Construct a minimal rc_plan dropping `tg` once inside `body` so `tg` enters `candidates`
    // and then hits `candidates.contains_key(&r) => bad.insert(r)` + dangling RegionId/NodeId guards.
    let mut rc = zed_zir::ModuleRcPlan::default();
    rc.node_ops.insert(
        NodeId(0),
        zed_zir::NodeRcOps {
            input_modes: Vec::new(),
            pre: vec![zed_zir::RcOp::Dup(p0)],
            post: vec![zed_zir::RcOp::Drop(p0)],
        },
    );
    let rp = zed_zir::RegionRcPlan {
        region: body,
        node_order: vec![NodeId(0)],
        param_modes: Vec::new(),
        entry_ops: Vec::new(),
        exit_ops: vec![zed_zir::RcOp::Drop(tg)],
    };
    rc.regions.insert(body, rp);
    let borrowed = crate::ssa_o15b_fast::collect_borrowed_tuple_gets(&zir, body, &rc);
    assert!(borrowed.is_empty());
    // Also call with an empty rc_plan to cover `rc_plan.region(rid) => None -> continue`.
    let empty_rc = zed_zir::ModuleRcPlan::default();
    assert!(crate::ssa_o15b_fast::collect_borrowed_tuple_gets(&zir, body, &empty_rc).is_empty());
    // Also call on an OOB root RegionId(999) to cover `collect_body_regions` None -> continue.
    assert!(
        crate::ssa_o15b_fast::collect_borrowed_tuple_gets(&zir, RegionId(999), &empty_rc)
            .is_empty()
    );
}
