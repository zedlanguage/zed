//! Targeted unit tests closing `>= 96%` region, function, and line coverage on
//! `crates/zed-codegen/src/proof_opts.rs`.

#![forbid(unsafe_code)]

use super::*;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, DomainSummary, IdSpan, IntInterval, ModuleBuilder, NodeRcOps,
    ParamSpec, RegionKind, RegionRcPlan,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn i64_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn mk_simple_rc(m: &ZirModule, rids: &[RegionId], param_len: usize) -> ModuleRcPlan {
    let mut rc = ModuleRcPlan::default();
    for (idx, &rid) in rids.iter().enumerate() {
        let mut node_order = m
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        if idx == 0 {
            node_order.insert(0, NodeId(999));
        }
        let plen = if idx == 0 { param_len } else { 0 };
        rc.regions.insert(
            rid,
            RegionRcPlan {
                region: rid,
                node_order,
                param_modes: vec![OwnershipMode::Borrowed; plen],
                entry_ops: vec![],
                exit_ops: vec![],
            },
        );
    }
    rc
}

#[test]
fn select_val_repr_and_plan_accessors_cover_all_arms() -> TestRes {
    for (fact, expected) in [
        (None, ValRepr::BoxedWord),
        (Some(EdgeFact::typed(ZirType::Str)), ValRepr::BoxedWord),
        (Some(EdgeFact::typed(ZirType::Unit)), ValRepr::UnboxedUnit),
        (
            Some(EdgeFact::typed(ZirType::State(SymId(1)))),
            ValRepr::UnboxedUnit,
        ),
        (Some(EdgeFact::typed(ZirType::Bool)), ValRepr::UnboxedBool),
        (Some(EdgeFact::typed(ZirType::F32)), ValRepr::UnboxedF32),
        (Some(EdgeFact::typed(ZirType::F64)), ValRepr::UnboxedF64),
        (
            Some(EdgeFact::typed(ZirType::Atom(Some(SymId(3))))),
            ValRepr::UnboxedAtom,
        ),
        (
            Some(EdgeFact::typed(ZirType::Atom(None))),
            ValRepr::BoxedWord,
        ),
        (Some(i64_f(-5, 5)), ValRepr::UnboxedI64),
        (Some(EdgeFact::typed(ZirType::Int)), ValRepr::BoxedWord),
    ] {
        assert_eq!(select_val_repr(fact.as_ref()), expected);
    }

    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let (fid, root, ps) = b.begin_function(
        intr.intern("acc_fn"),
        &[ParamSpec::new(st_f.clone()), ParamSpec::new(i64_f(0, 10))],
        true,
        sp(),
    )?;
    let (c_nid, c_v) = b.emit_const(root, ConstVal::Int(Int::from(7)), i64_f(7, 7), sp())?;
    let (call_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap_out) = b.emit_apply(
        call_r,
        ApplyTarget::Direct(fid),
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_f),
        sp(),
    )?;
    b.set_region_results(call_r, &ap_out)?;
    b.set_region_results(root, &[c_v])?;
    let m = b.finish();

    let off = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    assert_eq!(off.repr(ps[0]), ValRepr::UnboxedUnit);
    assert_eq!(off.repr(ps[1]), ValRepr::BoxedWord);
    assert_eq!(off.repr(ap_out[0]), ValRepr::UnboxedUnit);
    assert_eq!(off.repr(ValueId(999)), ValRepr::BoxedWord);
    assert_eq!(off.node(c_nid), NodeOptInfo::default());
    assert_eq!(off.node(NodeId(999)), NodeOptInfo::default());
    assert!(!off.region_has_calls(root));
    assert!(off.region_has_calls(call_r));
    assert!(off.region_has_calls(RegionId(999)));
    Ok(())
}

#[test]
fn init_val_reprs_shallow_bounds_fit_and_overflow_guards() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let raw_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    });
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_, root, ps) = b.begin_function(
        intr.intern("bounds_fit"),
        &[ParamSpec::new(arr_f), ParamSpec::new(raw_int.clone())],
        true,
        sp(),
    )?;
    let (_, len_v) = b.emit_prim(root, PrimOp::ArrayLen, &[ps[0]], raw_int.clone(), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), raw_int.clone(), sp())?;
    let (_, cmax) = b.emit_const(
        root,
        ConstVal::Int(Int::from(i64::MAX)),
        raw_int.clone(),
        sp(),
    )?;
    let (_, cmin) = b.emit_const(
        root,
        ConstVal::Int(Int::from(i64::MIN)),
        raw_int.clone(),
        sp(),
    )?;
    let (_, hi_ovf) = b.emit_prim(root, PrimOp::Add, &[cmax, c1], raw_int.clone(), sp())?;
    let (_, lo_ovf) = b.emit_prim(root, PrimOp::Sub, &[cmin, c1], raw_int, sp())?;
    b.set_region_results(root, &[ps[1]])?;
    let m = b.finish();

    let on = analyze_module_opts(&m, &ModuleRcPlan::default(), true);
    assert_eq!(on.repr(len_v), ValRepr::UnboxedI64);
    assert_eq!(on.repr(c1), ValRepr::UnboxedI64);
    assert_eq!(on.repr(hi_ovf), ValRepr::BoxedWord);
    assert_eq!(on.repr(lo_ovf), ValRepr::BoxedWord);
    assert_eq!(on.repr(ps[1]), ValRepr::BoxedWord);
    Ok(())
}

#[test]
fn rc_free_node_predicate_guards() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let str_f = EdgeFact::typed(ZirType::Str);
    let int_f = i64_f(0, 10);
    let (_, root, ps) = b.begin_function(
        intr.intern("rc_free_fn"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp(),
    )?;
    let (_, v_add) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[0]], int_f, sp())?;
    let (_, v_str) = b.emit_const(root, ConstVal::Str("x".into()), str_f, sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let m = b.finish();

    assert!(is_rc_free_node(&m, None, &[v_add]));
    assert!(!is_rc_free_node(&m, None, &[v_str]));
    for nops in [
        NodeRcOps {
            pre: vec![RcOp::Dup(ps[1])],
            post: vec![],
            input_modes: vec![OwnershipMode::Borrowed],
        },
        NodeRcOps {
            pre: vec![],
            post: vec![RcOp::Drop(ps[1])],
            input_modes: vec![OwnershipMode::Borrowed],
        },
        NodeRcOps {
            pre: vec![],
            post: vec![],
            input_modes: vec![OwnershipMode::Owned],
        },
    ] {
        assert!(!is_rc_free_node(&m, Some(&nops), &[v_add]));
    }
    let clean = NodeRcOps {
        pre: vec![],
        post: vec![],
        input_modes: vec![OwnershipMode::Borrowed],
    };
    assert!(is_rc_free_node(&m, Some(&clean), &[v_add]));
    Ok(())
}

#[test]
fn pure_dce_eligible_predicate_guards() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let mut imp_f = i64_f(0, 10);
    imp_f.purity = Purity::Impure;
    let (fid, root, ps) = b.begin_function(
        intr.intern("dce_pred"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        true,
        sp(),
    )?;
    let (_, v_add) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[0]], int_f, sp())?;
    let (_, v_imp) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[0]], imp_f, sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let m = b.finish();

    let mut uses = vec![0u32; m.values.len()];
    let add_k = NodeKind::Prim(PrimOp::Add);
    let whs_k = NodeKind::Prim(PrimOp::WriteHoleSlot);
    let ap_k = NodeKind::Apply {
        target: ApplyTarget::Direct(fid),
    };
    assert!(!is_pure_dce_eligible(&m, add_k, &[], &uses));
    assert!(!is_pure_dce_eligible(&m, whs_k, &[v_add], &uses));
    assert!(!is_pure_dce_eligible(&m, ap_k, &[v_add], &uses));
    assert!(!is_pure_dce_eligible(&m, add_k, &[v_imp], &uses));
    assert!(is_pure_dce_eligible(&m, add_k, &[v_add], &uses));
    uses[v_add.index()] = 1;
    assert!(!is_pure_dce_eligible(&m, add_k, &[v_add], &uses));
    Ok(())
}

#[test]
fn analyze_region_lvn_const_fold_and_cascading_dce() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, root, ps) = b.begin_function(
        intr.intern("lvn_dce"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(i64_f(5, 5))],
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), i64_f(0, 0), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), i64_f(2, 2), sp())?;
    let (_, ct) = b.emit_const(root, ConstVal::Bool(true), bool_f.clone(), sp())?;
    let _ = b.emit_const(
        root,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        sp(),
    )?;
    let _ = b.emit_const(
        root,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp(),
    )?;
    let mut imp_c = int_f.clone();
    imp_c.purity = Purity::Impure;
    let (bad_c_nid, _) = b.emit_const(root, ConstVal::Int(Int::from(9)), int_f.clone(), sp())?;
    let _ = b.emit_const(root, ConstVal::Int(Int::from(9)), imp_c, sp())?;

    let (f_int_n, _) = b.emit_prim(root, PrimOp::Add, &[c0, c2], int_f.clone(), sp())?;
    let (f_bool_n, _) = b.emit_prim(root, PrimOp::Not, &[ct], bool_f, sp())?;
    let (lvn1_n, lvn1) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], int_f.clone(), sp())?;
    let (lvn2_n, _) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], int_f, sp())?;
    let (_, neg1) = b.emit_prim(root, PrimOp::Neg, &[ps[0]], i64_f(-10, 0), sp())?;
    let (neg2_n, neg2) = b.emit_prim(root, PrimOp::Neg, &[ps[0]], i64_f(-10, 0), sp())?;
    let (_, res) = b.emit_prim(root, PrimOp::Add, &[neg1, neg2], i64_f(-20, 0), sp())?;
    b.set_region_results(root, &[res])?;
    let mut m = b.finish();
    if let Some(nd) = m.nodes.get_mut(bad_c_nid) {
        nd.kind = NodeKind::Const(ConstId(999));
    }

    let rc = mk_simple_rc(&m, &[root], 2);
    let plan = analyze_module_opts(&m, &rc, true);
    assert_eq!(plan.node(f_int_n).const_fold, Some(ConstScalar::Int(2)));
    assert!(plan.node(f_int_n).is_dead);
    assert_eq!(
        plan.node(f_bool_n).const_fold,
        Some(ConstScalar::Bool(false))
    );
    assert!(plan.node(f_bool_n).is_dead);
    assert_eq!(plan.node(lvn2_n).cse_alias, Some(lvn1));
    assert!(plan.node(lvn2_n).is_dead && plan.node(lvn1_n).is_dead);
    assert_eq!(plan.node(neg2_n).cse_alias, Some(neg1));
    assert!(plan.stats.lvn_eliminated >= 2);
    assert!(plan.stats.dce_eliminated >= 4);
    Ok(())
}

#[test]
fn analyze_region_bce_reuse_and_special_prims() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let (_, root, ps) = b.begin_function(
        intr.intern("bce_reuse"),
        std::slice::from_ref(&ParamSpec::new(unk_f.clone())),
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), i64_f(0, 0), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), i64_f(2, 2), sp())?;
    let (arr_n, arr_v) = b.emit_prim(root, PrimOp::ArrayMake, &[c2], arr_f, sp())?;
    let _ = b.emit_prim(
        root,
        PrimOp::BytesMake,
        &[c0],
        EdgeFact::typed(ZirType::Bytes),
        sp(),
    )?;
    let (get_ok_n, get_ok) =
        b.emit_prim(root, PrimOp::ArrayGet, &[arr_v, c0], int_f.clone(), sp())?;
    let _ = b.emit_prim(root, PrimOp::ArrayGet, &[arr_v, c0], unk_f.clone(), sp())?;
    let _ = b.emit_prim(root, PrimOp::Add, &[ps[0], c2], unk_f, sp())?;
    for op in [
        PrimOp::RtCompile,
        PrimOp::GrammarParse,
        PrimOp::GrammarSerialize,
        PrimOp::GrammarParseRecover,
        PrimOp::StoreOp,
    ] {
        let _ = b.emit_node(
            root,
            NodeKind::Prim(op),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
    }
    let _ = b.emit_node(root, NodeKind::Prim(PrimOp::Add), &[c0, c2], &[], sp())?;
    b.set_region_results(root, &[get_ok])?;
    let m = b.finish();

    let mut rc = mk_simple_rc(&m, &[root], 1);
    rc.node_ops.insert(
        arr_n,
        NodeRcOps {
            pre: vec![
                RcOp::Dup(arr_v),
                RcOp::TryReuse {
                    from: arr_v,
                    target_node: get_ok_n,
                },
                RcOp::TryReuse {
                    from: arr_v,
                    target_node: arr_n,
                },
            ],
            post: vec![],
            input_modes: vec![OwnershipMode::Borrowed],
        },
    );
    let plan = analyze_module_opts(&m, &rc, true);
    assert_eq!(plan.node(arr_n).reuse_from, Some(arr_v));
    assert_eq!(plan.stats.reuse_sites, 1);
    assert!(plan.node(get_ok_n).elide_bounds);
    Ok(())
}

#[test]
fn analyze_region_gamma_static_and_dynamic_arms() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let (_, root, ps) = b.begin_function(
        intr.intern("gam_arms"),
        &[ParamSpec::new(bool_f.clone()), ParamSpec::new(unk_f)],
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), i64_f(0, 0), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), i64_f(2, 2), sp())?;
    let (_, ct) = b.emit_const(root, ConstVal::Bool(true), bool_f, sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[c0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[c2])?;
    let (g_st_n, g_st) = b.emit_gamma(
        root,
        ct,
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (_, g_dy) = b.emit_gamma(
        root,
        ps[0],
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let _ = b.emit_gamma(
        root,
        ps[1],
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let bad_g = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    let _ = b.emit_node(root, bad_g, &[], std::slice::from_ref(&int_f), sp())?;
    let (unplanned_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(unplanned_r, &[c0])?;
    let (_, res) = b.emit_prim(root, PrimOp::Add, &[g_st[0], g_dy[0]], i64_f(0, 20), sp())?;
    b.set_region_results(root, &[res])?;
    let m = b.finish();

    let rc = mk_simple_rc(&m, &[root, gb0, gb1], 2);
    let plan = analyze_module_opts(&m, &rc, true);
    assert_eq!(plan.node(g_st_n).static_gamma_branch, Some(1));
    assert!(plan.stats.eliminated_branches >= 1);
    Ok(())
}

#[test]
fn stack_empty_array_skips_promotion_when_reuse_from_is_present() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, root, _) = b.begin_function(intr.intern("reuse_empty_arr"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, a0) = b.emit_prim(root, PrimOp::ArrayMake, &[], arr_f.clone(), sp())?;
    let (_, l0) = b.emit_prim(root, PrimOp::ArrayLen, &[a0], i64_f(0, 10), sp())?;
    let (a1_n, a1) = b.emit_prim(root, PrimOp::ArrayMake, &[], arr_f.clone(), sp())?;
    let (_, l1) = b.emit_prim(root, PrimOp::ArrayLen, &[a1], i64_f(0, 10), sp())?;
    let (a2_n, a2) = b.emit_prim(root, PrimOp::ArrayMake, &[], arr_f, sp())?;
    let (_, l2) = b.emit_prim(root, PrimOp::ArrayLen, &[a2], i64_f(0, 10), sp())?;
    let (_, s01) = b.emit_prim(root, PrimOp::Add, &[l0, l1], i64_f(0, 20), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[s01, l2], i64_f(0, 30), sp())?;
    b.set_region_results(root, &[sum])?;
    let m = b.finish();

    let rc = zed_zir::plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    assert_eq!(opt.node(a1_n).reuse_from, Some(a0));
    assert_eq!(opt.node(a2_n).reuse_from, Some(a1));

    let jit = crate::JitModule::compile(&m, &rc, crate::JitConfig::default())?;
    let mut ctx = zed_rt::RtContext::new(64);
    let out = jit.call_entry(&mut ctx)?;
    assert_eq!(out.as_int(), Some(0));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
