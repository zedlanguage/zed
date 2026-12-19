//! Unit and coverage tests for [`crate::assoc_tre`] and [`crate::assoc_tre_lower`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, Purity,
    RegionKind, ZirModule, ZirType,
};

use crate::assoc_tre::{
    AssocTreConfig, DEFAULT_MAX_ASSOC_TRE_NODES, assoc_tre_module, assoc_tre_module_validated,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn has_theta(module: &ZirModule, fid: FuncId) -> bool {
    let Some(fdef) = module.funcs.get(fid) else {
        return false;
    };
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { .. } => return true,
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    false
}

fn count_self_applies(module: &ZirModule, fid: FuncId) -> usize {
    let Some(fdef) = module.funcs.get(fid) else {
        return 0;
    };
    let mut count = 0usize;
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(t),
                } if t == fid => count += 1,
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    count
}

struct LinearRecSpec {
    ty: ZirType,
    comb_op: PrimOp,
    base_const: ConstVal,
    step_delta: ConstVal,
    rec_on_lhs: bool,
    swap_branches: bool,
    use_load_param: bool,
    add_helper_fn: bool,
}

fn int_add_spec() -> LinearRecSpec {
    LinearRecSpec {
        ty: ZirType::Int,
        comb_op: PrimOp::Add,
        base_const: ConstVal::Int(Int::zero()),
        step_delta: ConstVal::Int(Int::one()),
        rec_on_lhs: false,
        swap_branches: false,
        use_load_param: false,
        add_helper_fn: false,
    }
}

fn build_linear_rec_module(spec: &LinearRecSpec) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let ty = spec.ty.clone();
    let fact = EdgeFact::typed(ty);

    let (fid, body, params) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(fact.clone())],
        true,
        sp(),
    )?;

    let n_val = if spec.use_load_param {
        b.emit_load_param(body, 0, fact.clone(), sp())?.1
    } else {
        params[0]
    };
    let (_, zero) = b.emit_const(body, spec.base_const.clone(), fact.clone(), sp())?;
    let (_, pred) = b.emit_prim(
        body,
        PrimOp::Le,
        &[n_val, zero],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;

    let (base_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bv) = b.emit_const(base_br, spec.base_const.clone(), fact.clone(), sp())?;
    b.set_region_results(base_br, &[bv])?;

    let (rec_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, delta) = b.emit_const(rec_br, spec.step_delta.clone(), fact.clone(), sp())?;
    let (_, next_n) = b.emit_prim(rec_br, PrimOp::Sub, &[n_val, delta], fact.clone(), sp())?;
    let (_, call_outs) = b.emit_apply(
        rec_br,
        ApplyTarget::Direct(fid),
        &[next_n],
        std::slice::from_ref(&fact),
        sp(),
    )?;
    let comb_ins = if spec.rec_on_lhs {
        [call_outs[0], n_val]
    } else {
        [n_val, call_outs[0]]
    };
    let (_, comb) = b.emit_prim(rec_br, spec.comb_op, &comb_ins, fact.clone(), sp())?;
    b.set_region_results(rec_br, &[comb])?;

    let branches = if spec.swap_branches {
        [rec_br, base_br]
    } else {
        [base_br, rec_br]
    };
    let (_, gouts) = b.emit_gamma(
        body,
        pred,
        &[],
        &branches,
        std::slice::from_ref(&fact),
        sp(),
    )?;
    b.emit_return(body, &gouts, sp())?;
    b.set_region_results(body, &gouts)?;

    if spec.add_helper_fn {
        let (_, hbody, hparams) = b.begin_function(
            interner.intern("helper"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            false,
            sp(),
        )?;
        b.set_region_results(hbody, &hparams)?;
    }

    let mut m = b.finish();
    m.entry = Some(fid);
    Ok((m, fid))
}

#[test]
fn lowers_all_five_int_monoids_and_rat_monoids() -> TestRes {
    let cases = [
        (
            ZirType::Int,
            PrimOp::Add,
            ConstVal::Int(Int::zero()),
            ConstVal::Int(Int::one()),
            true,
        ),
        (
            ZirType::Int,
            PrimOp::Mul,
            ConstVal::Int(Int::one()),
            ConstVal::Int(Int::one()),
            true,
        ),
        (
            ZirType::Int,
            PrimOp::BitAnd,
            ConstVal::Int(Int::from(-1)),
            ConstVal::Int(Int::one()),
            true,
        ),
        (
            ZirType::Int,
            PrimOp::BitOr,
            ConstVal::Int(Int::zero()),
            ConstVal::Int(Int::one()),
            true,
        ),
        (
            ZirType::Int,
            PrimOp::BitXor,
            ConstVal::Int(Int::zero()),
            ConstVal::Int(Int::one()),
            true,
        ),
        (
            ZirType::Int,
            PrimOp::Add,
            ConstVal::Int(Int::from(7)),
            ConstVal::Int(Int::one()),
            false,
        ),
        (
            ZirType::Rat,
            PrimOp::Add,
            ConstVal::Rat(Rat::zero()),
            ConstVal::Rat(Rat::one()),
            true,
        ),
        (
            ZirType::Rat,
            PrimOp::Mul,
            ConstVal::Rat(Rat::one()),
            ConstVal::Rat(Rat::one()),
            true,
        ),
    ];

    for (idx, (ty, op, base_c, delta, expect_id)) in cases.into_iter().enumerate() {
        let (m, fid) = build_linear_rec_module(&LinearRecSpec {
            ty,
            comb_op: op,
            base_const: base_c,
            step_delta: delta,
            rec_on_lhs: idx % 2 == 1,
            swap_branches: idx % 3 == 1,
            use_load_param: idx % 2 == 0,
            add_helper_fn: idx == 0,
        })?;

        let res_spec = assoc_tre_module(&m, &AssocTreConfig::default())?;
        assert_eq!(res_spec.stats.funcs_lowered, 1);
        assert_eq!(res_spec.stats.base_specialized, 1);
        assert_eq!(res_spec.stats.identity_elided, usize::from(expect_id));
        assert!(has_theta(&res_spec.module, fid));
        assert_eq!(count_self_applies(&res_spec.module, fid), 0);

        let cfg_classic = AssocTreConfig {
            max_func_nodes: DEFAULT_MAX_ASSOC_TRE_NODES,
            specialize_base_level: false,
        };
        let res_classic = assoc_tre_module_validated(&m, &cfg_classic)?;
        assert_eq!(res_classic.stats.funcs_lowered, 1);
        assert_eq!(res_classic.stats.base_specialized, 0);
        assert!(has_theta(&res_classic.module, fid));
        assert_eq!(count_self_applies(&res_classic.module, fid), 0);
    }
    Ok(())
}

#[test]
fn rejects_non_associative_f64_and_non_monoid_sub() -> TestRes {
    let (m_f64, fid_f64) = build_linear_rec_module(&LinearRecSpec {
        ty: ZirType::F64,
        comb_op: PrimOp::Add,
        base_const: ConstVal::F64(CanonF64::new(0.0)),
        step_delta: ConstVal::F64(CanonF64::new(1.0)),
        rec_on_lhs: false,
        swap_branches: false,
        use_load_param: false,
        add_helper_fn: false,
    })?;
    let r_f64 = assoc_tre_module(&m_f64, &AssocTreConfig::release())?;
    assert_eq!(r_f64.stats.funcs_lowered, 0);
    assert!(!has_theta(&r_f64.module, fid_f64));

    let (m_sub, fid_sub) = build_linear_rec_module(&LinearRecSpec {
        ty: ZirType::Int,
        comb_op: PrimOp::Sub,
        base_const: ConstVal::Int(Int::zero()),
        step_delta: ConstVal::Int(Int::one()),
        rec_on_lhs: false,
        swap_branches: false,
        use_load_param: false,
        add_helper_fn: false,
    })?;
    let r_sub = assoc_tre_module(&m_sub, &AssocTreConfig::release())?;
    assert_eq!(r_sub.stats.funcs_lowered, 0);
    assert!(!has_theta(&r_sub.module, fid_sub));
    Ok(())
}

#[test]
fn guards_protected_funcs_blocking_tables_and_node_budget() -> TestRes {
    let (mut m, fid) = build_linear_rec_module(&int_add_spec())?;

    let tight = AssocTreConfig {
        max_func_nodes: 2,
        specialize_base_level: true,
    };
    assert_eq!(assoc_tre_module(&m, &tight)?.stats.funcs_lowered, 0);

    m.cryptosafe_funcs.push(fid);
    assert_eq!(
        assoc_tre_module(&m, &AssocTreConfig::release())?
            .stats
            .funcs_lowered,
        0
    );
    m.cryptosafe_funcs.pop();

    m.ad_sites.push(zed_zir::ZirAdSite {
        func: fid,
        primal_func: fid,
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    assert_eq!(
        assoc_tre_module_validated(&m, &AssocTreConfig::release())?
            .stats
            .funcs_lowered,
        0
    );
    Ok(())
}

#[test]
fn rejects_multi_use_rec_val_impure_and_tree_recursion() -> TestRes {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("dup"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp())?;
    let (_, pred) = b.emit_prim(
        body,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::one()), int_f.clone(), sp())?;
    b.set_region_results(b0, &[c0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::one()), int_f.clone(), sp())?;
    let (_, n1) = b.emit_prim(b1, PrimOp::Sub, &[params[0], c1], int_f.clone(), sp())?;
    let (_, r) = b.emit_apply(
        b1,
        ApplyTarget::Direct(fid),
        &[n1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (_, dbl) = b.emit_prim(b1, PrimOp::Add, &[r[0], r[0]], int_f.clone(), sp())?;
    b.set_region_results(b1, &[dbl])?;
    let (_, go) = b.emit_gamma(
        body,
        pred,
        &[],
        &[b0, b1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(body, &go)?;
    let m_dup = b.finish();
    assert_eq!(
        assoc_tre_module(&m_dup, &AssocTreConfig::release())?
            .stats
            .funcs_lowered,
        0
    );

    let mut b2 = ModuleBuilder::new();
    let mut imp = EdgeFact::typed(ZirType::Int);
    imp.purity = Purity::Impure;
    let (_, body2, p2) =
        b2.begin_function(interner.intern("imp"), &[ParamSpec::new(imp)], true, sp())?;
    b2.set_region_results(body2, &p2)?;
    let m_imp = b2.finish();
    assert_eq!(
        assoc_tre_module(&m_imp, &AssocTreConfig::release())?
            .stats
            .funcs_lowered,
        0
    );

    let mut b3 = ModuleBuilder::new();
    let (fid3, body3, p3) = b3.begin_function(
        interner.intern("fib"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, z3) = b3.emit_const(body3, ConstVal::Int(Int::one()), int_f.clone(), sp())?;
    let (_, pred3) = b3.emit_prim(
        body3,
        PrimOp::Le,
        &[p3[0], z3],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (tb0, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
    b3.set_region_results(tb0, &[p3[0]])?;
    let (tb1, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k1) = b3.emit_const(tb1, ConstVal::Int(Int::one()), int_f.clone(), sp())?;
    let (_, k2) = b3.emit_const(tb1, ConstVal::Int(Int::from(2)), int_f.clone(), sp())?;
    let (_, a1) = b3.emit_prim(tb1, PrimOp::Sub, &[p3[0], k1], int_f.clone(), sp())?;
    let (_, a2) = b3.emit_prim(tb1, PrimOp::Sub, &[p3[0], k2], int_f.clone(), sp())?;
    let (_, r1) = b3.emit_apply(
        tb1,
        ApplyTarget::Direct(fid3),
        &[a1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (_, r2) = b3.emit_apply(
        tb1,
        ApplyTarget::Direct(fid3),
        &[a2],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (_, sum) = b3.emit_prim(tb1, PrimOp::Add, &[r1[0], r2[0]], int_f.clone(), sp())?;
    b3.set_region_results(tb1, &[sum])?;
    let (_, go3) = b3.emit_gamma(
        body3,
        pred3,
        &[],
        &[tb0, tb1],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b3.set_region_results(body3, &go3)?;
    let m_fib = b3.finish();
    assert_eq!(
        assoc_tre_module(&m_fib, &AssocTreConfig::release())?
            .stats
            .funcs_lowered,
        0
    );
    Ok(())
}

#[path = "assoc_tre_cov_guards_tests.rs"]
mod assoc_tre_cov_guards_tests;
