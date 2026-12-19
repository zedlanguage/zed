//! Targeted coverage tests closing >= 95% R/F/L on `assoc_tre.rs` and `assoc_tre_lower.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, IntrinsicId, IntrinsicTag, ModuleBuilder, NodeId,
    NodeKind, ParamSpec, PrimOp, Purity, RegionId, RegionKind, ValueId, ZirFfiPrim,
    ZirForeignImport, ZirLinalgOp, ZirLinalgTag, ZirModule, ZirType,
};

use crate::assoc_tre::{
    AssocTreConfig, AssocTrePlan, assoc_tre_module, assoc_tre_module_validated,
};
use crate::assoc_tre_lower::lower_module;
use crate::fold_plan::{FoldCarrier, MonoidOp, classify_monoid};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_valid_sum_rec() -> Result<(ZirModule, FuncId, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let _ = params[0];
    let (_, lp) = b.emit_node(
        body,
        NodeKind::LoadParam { index: 0 },
        &[],
        &[int_fact()],
        sp(),
    )?;
    let n = lp[0];
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_fact(), sp())?;
    let (_, cond) = b.emit_prim(body, PrimOp::Le, &[n, zero], bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b.emit_const(b0, ConstVal::Int(Int::zero()), int_fact(), sp())?;
    b.set_region_results(b0, &[z0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let n1 = n;
    let (_, one) = b.emit_const(b1, ConstVal::Int(Int::one()), int_fact(), sp())?;
    let (_, step) = b.emit_prim(b1, PrimOp::Sub, &[n1, one], int_fact(), sp())?;
    let (_, rec) = b.emit_apply(b1, ApplyTarget::Direct(fid), &[step], &[int_fact()], sp())?;
    let (_, comb) = b.emit_prim(b1, PrimOp::Add, &[n1, rec[0]], int_fact(), sp())?;
    b.set_region_results(b1, &[comb])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
    b.emit_return(body, &[go[0]], sp())?;
    b.set_region_results(body, &[go[0]])?;
    b.set_entry(fid);
    Ok((b.finish(), fid, interner))
}

#[test]
fn assoc_tre_covers_return_load_param_default_cfg_and_protected_tables() -> TestRes {
    let (mut m, fid, mut interner) = build_valid_sum_rec()?;
    let cfg = AssocTreConfig::default();
    let res = assoc_tre_module(&m, &cfg)?;
    assert_eq!(res.stats.funcs_lowered, 1);
    assert_eq!(res.stats.identity_elided, 1);

    // IntrinsicTag protection
    m.intrinsics.push(IntrinsicTag {
        func: fid,
        id: IntrinsicId::BitPopcount,
    });
    assert_eq!(assoc_tre_module(&m, &cfg)?.stats.funcs_lowered, 0);
    m.intrinsics.clear();

    // ZirForeignImport protection
    m.foreign_imports.push(ZirForeignImport {
        func: fid,
        library: "m".into(),
        symbol: "f".into(),
        isolated: false,
        commutes_all: false,
        params: Vec::new(),
        param_consumes: Vec::new(),
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    assert_eq!(assoc_tre_module(&m, &cfg)?.stats.funcs_lowered, 0);
    m.foreign_imports.clear();

    // ZirLinalgTag protection
    let sym = interner.intern("err");
    m.linalg_tags.push(ZirLinalgTag {
        func: fid,
        op: ZirLinalgOp::Dot { k: None },
        layout: None,
        dim_mismatch_atom: sym,
        singular_atom: sym,
    });
    assert_eq!(assoc_tre_module(&m, &cfg)?.stats.funcs_lowered, 0);
    Ok(())
}

#[test]
fn assoc_tre_covers_invalid_module_and_lowerer_error_paths() -> TestRes {
    let (mut m, fid, _) = build_valid_sum_rec()?;
    // Invalid entry triggers validate_module(module)? error in assoc_tre_module.
    m.entry = Some(FuncId(99));
    assert!(assoc_tre_module(&m, &AssocTreConfig::release()).is_err());

    // Lowerer error propagation: bad FuncId and bad RegionId in AssocTrePlan.
    let (valid_m, _, _) = build_valid_sum_rec()?;
    let spec = classify_monoid(MonoidOp::Add, FoldCarrier::Int)?;
    let real_gamma = valid_m
        .funcs
        .get(fid)
        .and_then(|f| valid_m.regions.get(f.body))
        .and_then(|r| {
            r.nodes.iter().copied().find(|&nid| {
                matches!(
                    valid_m.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Gamma { .. })
                )
            })
        })
        .ok_or("missing gamma")?;
    let bad_plan = AssocTrePlan {
        func_id: fid,
        gamma_nid: real_gamma,
        gamma_branches: [RegionId(999), RegionId(999)],
        base_bi: 0,
        self_call_nid: NodeId(0),
        comb_nid: NodeId(0),
        term_val: ValueId(0),
        base_res: ValueId(0),
        prim_op: PrimOp::Add,
        spec,
        ret_ty: ZirType::Int,
        param_tys: vec![ZirType::Int],
        base_is_identity: true,
    };
    assert!(lower_module(&valid_m, &[bad_plan], &AssocTreConfig::release()).is_err());

    // Out-of-bounds body region in funcs triggers early-return err in lower_module.
    let mut bad_body_m = valid_m.clone();
    if let Some(fdef) = bad_body_m.funcs.get_mut(fid) {
        fdef.body = RegionId(999);
    }
    assert!(lower_module(&bad_body_m, &[], &AssocTreConfig::release()).is_err());
    Ok(())
}

#[test]
fn assoc_tre_covers_structural_rejections_zero_params_bool_prefix_and_gammas() -> TestRes {
    let mut interner = Interner::new();
    let cfg = AssocTreConfig::release();

    // 1. Zero-parameter function
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(interner.intern("z"), &[], true, sp())?;
    let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), int_fact(), sp())?;
    b.set_region_results(body, &[z])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 2. Non-monoid return carrier (Unit)
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("u"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unit))],
        true,
        sp(),
    )?;
    b.set_region_results(body, &[params[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 3. Straight-line non-Gamma body returning Int
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("s"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_fact(), sp())?;
    let (_, out) = b.emit_prim(body, PrimOp::Add, &[params[0], one], int_fact(), sp())?;
    b.set_region_results(body, &[out])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 4. 3-way Gamma (brs.len() != 2)
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("g3"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r0, &[params[0]])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r1, &[params[0]])?;
    let (r2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r2, &[params[0]])?;
    let (_, go) = b.emit_gamma(body, params[0], &[], &[r0, r1, r2], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(
        assoc_tre_module_validated(&b.finish(), &cfg)?
            .stats
            .funcs_lowered,
        0
    );

    // 5. Gamma output != ret_val
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("gneq"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r0, &[params[0]])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r1, &[params[0]])?;
    let _ = b.emit_gamma(body, cond, &[], &[r0, r1], &[int_fact()], sp())?;
    b.set_region_results(body, &[params[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 6. Self-call in prefix before Gamma
    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("pre"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let _ = b.emit_apply(
        body,
        ApplyTarget::Direct(fid),
        &[params[0]],
        &[int_fact()],
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r0, &[params[0]])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r1, &[params[0]])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[r0, r1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);
    Ok(())
}

#[test]
fn assoc_tre_covers_rec_combiner_nested_gamma_uses_and_base_identity_cases() -> TestRes {
    let mut interner = Interner::new();
    let cfg = AssocTreConfig::release();

    // 1. Self-call hidden inside nested Gamma (hits nested Gamma walk + find_top_level None)
    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("nest"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[params[0]])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ib0, &[params[0]])?;
    let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rec) = b.emit_apply(
        ib1,
        ApplyTarget::Direct(fid),
        &[params[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(ib1, &[rec[0]])?;
    let (_, igo) = b.emit_gamma(b1, cond, &[], &[ib0, ib1], &[int_fact()], sp())?;
    b.set_region_results(b1, &[igo[0]])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 2. rec_res is RegionParam (non-NodeOutput)
    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("rp"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[params[0]])?;
    let (b1, b1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let _ = b.emit_apply(b1, ApplyTarget::Direct(fid), &[b1p[0]], &[int_fact()], sp())?;
    b.set_region_results(b1, &[b1p[0]])?;
    let (_, go) = b.emit_gamma(body, cond, &[params[0]], &[b0, b1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(
        assoc_tre_module_validated(&b.finish(), &cfg)?
            .stats
            .funcs_lowered,
        0
    );

    // 3. comb_nid is non-Prim (Const)
    let mut b = ModuleBuilder::new();
    let (fid, body, params) = b.begin_function(
        interner.intern("np"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[params[0]])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_apply(
        b1,
        ApplyTarget::Direct(fid),
        &[params[0]],
        &[int_fact()],
        sp(),
    )?;
    let (_, c) = b.emit_const(b1, ConstVal::Int(Int::one()), int_fact(), sp())?;
    b.set_region_results(b1, &[c])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 4. Unsupported monoid op (PrimOp::And) + rec_val used in nested Gamma (> 1 use)
    for extra_use in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, body, params) = b.begin_function(
            interner.intern("um"),
            &[ParamSpec::new(int_fact())],
            true,
            sp(),
        )?;
        let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b0, &[params[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rec) = b.emit_apply(
            b1,
            ApplyTarget::Direct(fid),
            &[params[0]],
            &[int_fact()],
            sp(),
        )?;
        let op = if extra_use {
            let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, d) = b.emit_prim(ib0, PrimOp::Add, &[rec[0], params[0]], int_fact(), sp())?;
            b.set_region_results(ib0, &[d])?;
            let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(ib1, &[params[0]])?;
            let _ = b.emit_gamma(b1, cond, &[], &[ib0, ib1], &[int_fact()], sp())?;
            PrimOp::Add
        } else {
            PrimOp::And
        };
        let (_, comb) = b.emit_prim(b1, op, &[params[0], rec[0]], int_fact(), sp())?;
        b.set_region_results(b1, &[comb])?;
        let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
        b.set_region_results(body, &[go[0]])?;
        assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);
    }

    // 5. Impure node in branch & unsupported call to other function & base_res RegionParam / Prim
    let mut b = ModuleBuilder::new();
    let (other, ob, op) = b.begin_function(
        interner.intern("other"),
        &[ParamSpec::new(int_fact())],
        false,
        sp(),
    )?;
    b.set_region_results(ob, &[op[0]])?;
    let (fid, body, params) = b.begin_function(
        interner.intern("call_other"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ocall) = b.emit_apply(
        b0,
        ApplyTarget::Direct(other),
        &[params[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(b0, &[ocall[0]])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rec) = b.emit_apply(
        b1,
        ApplyTarget::Direct(fid),
        &[params[0]],
        &[int_fact()],
        sp(),
    )?;
    let (_, comb) = b.emit_prim(b1, PrimOp::Add, &[params[0], rec[0]], int_fact(), sp())?;
    b.set_region_results(b1, &[comb])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(assoc_tre_module(&b.finish(), &cfg)?.stats.funcs_lowered, 0);

    // 6. Impure node in branch 1 (also exercises b1 = None)
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        interner.intern("imp"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, cond) = b.emit_const(body, ConstVal::Bool(true), bool_fact(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[params[0]])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut imp_fact = int_fact();
    imp_fact.purity = Purity::Impure;
    let (_, iv) = b.emit_const(b1, ConstVal::Int(Int::one()), imp_fact, sp())?;
    b.set_region_results(b1, &[iv])?;
    let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
    b.set_region_results(body, &[go[0]])?;
    assert_eq!(
        assoc_tre_module_validated(&b.finish(), &cfg)?
            .stats
            .funcs_lowered,
        0
    );

    // 7. base_res is RegionParam (L489) and base_res is Prim (L492) — both valid lowerings!
    for base_is_prim in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, body, params) = b.begin_function(
            interner.intern("base_non_const"),
            &[ParamSpec::new(int_fact())],
            true,
            sp(),
        )?;
        let n = params[0];
        let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), int_fact(), sp())?;
        let (_, cond) = b.emit_prim(body, PrimOp::Le, &[n, z], bool_fact(), sp())?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let bv = if base_is_prim {
            let (_, one) = b.emit_const(b0, ConstVal::Int(Int::one()), int_fact(), sp())?;
            b.emit_prim(b0, PrimOp::Add, &[n, one], int_fact(), sp())?.1
        } else {
            n
        };
        b.set_region_results(b0, &[bv])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, one) = b.emit_const(b1, ConstVal::Int(Int::one()), int_fact(), sp())?;
        let (_, step) = b.emit_prim(b1, PrimOp::Sub, &[n, one], int_fact(), sp())?;
        let (_, rec) = b.emit_apply(b1, ApplyTarget::Direct(fid), &[step], &[int_fact()], sp())?;
        let (_, comb) = b.emit_prim(b1, PrimOp::Add, &[n, rec[0]], int_fact(), sp())?;
        b.set_region_results(b1, &[comb])?;
        let (_, go) = b.emit_gamma(body, cond, &[], &[b0, b1], &[int_fact()], sp())?;
        b.set_region_results(body, &[go[0]])?;
        let res = assoc_tre_module(&b.finish(), &cfg)?;
        assert_eq!(res.stats.funcs_lowered, 1);
        assert_eq!(res.stats.identity_elided, 0);
    }
    Ok(())
}
