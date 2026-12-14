//! Fail-closed type, purity, totality (`P0-1`), exact bottom-up `EdgeFact`
//! emission (`P0-2`), and exhaustive operator/refusal tests for
//! `zed_opt::egraph::zir_bridge` (`R7-02a/egraph-scale`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::egraph::zir_bridge::{
    TAG_IEEE_FADD, TAG_IEEE_FDIV, TAG_IEEE_FMUL, TAG_IEEE_FSUB, ZirBridgeError, ZirConvergeConfig,
    converge_zir_func, emit_extracted_to_zir_module, lower_zir_func_to_egraph,
    splice_extracted_funcs_into_module,
};
use zed_opt::egraph::{
    EAcOp, EBinOp, EGraph, EGraphLimits, EGraphRewriteRule, EPatBuilder, EUnaryOp, ExtractedDag,
    ExtractedId, ExtractedNode, RewriteSafety, RuleGuard,
};
use zed_span::Span;
use zed_verify::Grade;
use zed_verify::egraph_verify::{VerifyPolicy, verify_egraph_cert};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec,
    PrimOp, Purity, RegionId, ValueId, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_zir_fn(
    interner: &mut Interner,
    name: &str,
    param_facts: &[EdgeFact],
    build: impl FnOnce(&mut ModuleBuilder, RegionId, &[ValueId]) -> Result<ValueId, Box<dyn Error>>,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = param_facts.iter().cloned().map(ParamSpec::new).collect();
    let (fid, body, params) = b.begin_function(interner.intern(name), &specs, false, sp)?;
    b.set_entry(fid);
    let out = build(&mut b, body, &params)?;
    b.set_region_results(body, &[out])?;
    Ok((b.finish(), fid))
}

#[test]
fn bridge_exhaustive_ops_constants_and_bottom_up_edge_fact_types() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();

    // 1. All total Int ops + statically proven total partial Int ops (const RHS) + Bool ops.
    let (all_ops_m, all_ops_f) = make_zir_fn(
        &mut interner,
        "all_ops",
        &[int_f.clone(), int_f.clone(), bool_f.clone(), bool_f.clone()],
        |b, r, p| {
            let c1 = b
                .emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), sp)?
                .1;
            let c2 = b
                .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
                .1;
            let c3 = b
                .emit_const(r, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?
                .1;
            let v_sub = b
                .emit_prim(r, PrimOp::Sub, &[p[0], p[1]], int_f.clone(), sp)?
                .1;
            let v_neg = b.emit_prim(r, PrimOp::Neg, &[v_sub], int_f.clone(), sp)?.1;
            let v_band = b
                .emit_prim(r, PrimOp::BitAnd, &[v_neg, p[1]], int_f.clone(), sp)?
                .1;
            let v_bxor = b
                .emit_prim(r, PrimOp::BitXor, &[v_band, p[0]], int_f.clone(), sp)?
                .1;
            let v_abs = b.emit_prim(r, PrimOp::Abs, &[v_bxor], int_f.clone(), sp)?.1;
            let v_bnot = b
                .emit_prim(r, PrimOp::BitNot, &[v_abs], int_f.clone(), sp)?
                .1;
            let v_div = b
                .emit_prim(r, PrimOp::Div, &[v_bnot, c2], int_f.clone(), sp)?
                .1;
            let v_mod = b
                .emit_prim(r, PrimOp::Mod, &[v_div, c3], int_f.clone(), sp)?
                .1;
            let v_pow = b
                .emit_prim(r, PrimOp::Pow, &[v_mod, c2], int_f.clone(), sp)?
                .1;
            let v_shl = b
                .emit_prim(r, PrimOp::Shl, &[v_pow, c1], int_f.clone(), sp)?
                .1;
            let v_shr = b
                .emit_prim(r, PrimOp::Shr, &[v_shl, c1], int_f.clone(), sp)?
                .1;
            let v_eq = b
                .emit_prim(r, PrimOp::Eq, &[v_shr, p[0]], bool_f.clone(), sp)?
                .1;
            let v_ne = b
                .emit_prim(r, PrimOp::Ne, &[v_shr, p[1]], bool_f.clone(), sp)?
                .1;
            let v_lt = b
                .emit_prim(r, PrimOp::Lt, &[p[0], p[1]], bool_f.clone(), sp)?
                .1;
            let v_le = b
                .emit_prim(r, PrimOp::Le, &[p[0], p[1]], bool_f.clone(), sp)?
                .1;
            let v_gt = b
                .emit_prim(r, PrimOp::Gt, &[p[0], p[1]], bool_f.clone(), sp)?
                .1;
            let v_ge = b
                .emit_prim(r, PrimOp::Ge, &[p[0], p[1]], bool_f.clone(), sp)?
                .1;
            let v_beq = b
                .emit_prim(r, PrimOp::Eq, &[p[2], p[3]], bool_f.clone(), sp)?
                .1;
            let v_bne = b
                .emit_prim(r, PrimOp::Ne, &[p[2], p[3]], bool_f.clone(), sp)?
                .1;
            let v_not = b.emit_prim(r, PrimOp::Not, &[v_bne], bool_f.clone(), sp)?.1;
            let o1 = b
                .emit_prim(r, PrimOp::Or, &[v_eq, v_ne], bool_f.clone(), sp)?
                .1;
            let o2 = b
                .emit_prim(r, PrimOp::Or, &[v_lt, v_le], bool_f.clone(), sp)?
                .1;
            let o3 = b
                .emit_prim(r, PrimOp::Or, &[v_gt, v_ge], bool_f.clone(), sp)?
                .1;
            let o4 = b
                .emit_prim(r, PrimOp::Or, &[v_beq, v_not], bool_f.clone(), sp)?
                .1;
            let o5 = b.emit_prim(r, PrimOp::Or, &[o1, o2], bool_f.clone(), sp)?.1;
            let o6 = b.emit_prim(r, PrimOp::Or, &[o3, o4], bool_f.clone(), sp)?.1;
            Ok(b.emit_prim(r, PrimOp::Or, &[o5, o6], bool_f.clone(), sp)?.1)
        },
    )?;
    let r_ops = converge_zir_func(&all_ops_m, all_ops_f, &cfg, &interner)?;
    validate_module(&r_ops.canonical_module)?;
    assert_eq!(
        verify_egraph_cert(&r_ops.cert, &policy)?.grade,
        Grade::Proved
    );

    // 2. P0-2 regression: exact bottom-up EdgeFact.ty derivation on Int->Bool, F32, F64, Rat consts.
    let (cmp_m, cmp_f) = make_zir_fn(
        &mut interner,
        "int_to_bool",
        &[int_f.clone(), int_f.clone()],
        |b, r, p| {
            let s = b
                .emit_prim(r, PrimOp::Add, &[p[0], p[1]], int_f.clone(), sp)?
                .1;
            let k = b
                .emit_const(r, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?
                .1;
            Ok(b.emit_prim(r, PrimOp::Lt, &[s, k], bool_f.clone(), sp)?.1)
        },
    )?;
    let r_cmp = converge_zir_func(&cmp_m, cmp_f, &cfg, &interner)?;
    validate_module(&r_cmp.canonical_module)?;
    let cmp_entry = r_cmp.canonical_module.entry.ok_or("entry")?;
    let cmp_body_id = r_cmp
        .canonical_module
        .funcs
        .get(cmp_entry)
        .ok_or("fn")?
        .body;
    let cmp_body = r_cmp
        .canonical_module
        .regions
        .get(cmp_body_id)
        .ok_or("reg")?;
    let mut saw_int_add = false;
    let mut saw_bool_lt = false;
    for &nid in &cmp_body.nodes {
        let out_v = r_cmp.canonical_module.node_outputs(nid).ok_or("outs")?[0];
        let ty = &r_cmp.canonical_module.edge_facts[out_v.0 as usize].ty;
        match r_cmp.canonical_module.nodes.get(nid).ok_or("nd")?.kind {
            NodeKind::Prim(PrimOp::Add) => {
                assert_eq!(*ty, ZirType::Int);
                saw_int_add = true;
            }
            NodeKind::Prim(PrimOp::Lt) => {
                assert_eq!(*ty, ZirType::Bool);
                saw_bool_lt = true;
            }
            _ => {}
        }
    }
    assert!(saw_int_add && saw_bool_lt);

    // Homogeneous F32 IEEE ops preserve ZirType::F32 on every emitted EdgeFact!
    let (f32_m, f32_f) = make_zir_fn(
        &mut interner,
        "f32_ops",
        &[f32_f.clone(), f32_f.clone()],
        |b, r, p| {
            let c = b
                .emit_const(r, ConstVal::F32(CanonF32::new(1.25)), f32_f.clone(), sp)?
                .1;
            let s = b
                .emit_prim(r, PrimOp::Add, &[p[0], p[1]], f32_f.clone(), sp)?
                .1;
            let d = b.emit_prim(r, PrimOp::Sub, &[s, c], f32_f.clone(), sp)?.1;
            let m = b
                .emit_prim(r, PrimOp::Mul, &[d, p[0]], f32_f.clone(), sp)?
                .1;
            let q = b
                .emit_prim(r, PrimOp::Div, &[m, p[1]], f32_f.clone(), sp)?
                .1;
            let n = b.emit_prim(r, PrimOp::Neg, &[q], f32_f.clone(), sp)?.1;
            Ok(b.emit_prim(r, PrimOp::Abs, &[n], f32_f.clone(), sp)?.1)
        },
    )?;
    let r_f32 = converge_zir_func(&f32_m, f32_f, &cfg, &interner)?;
    validate_module(&r_f32.canonical_module)?;
    assert!(
        r_f32
            .canonical_module
            .edge_facts
            .iter()
            .all(|f| f.ty == ZirType::F32)
    );

    // Homogeneous F64 IEEE op & standalone Rat constant both round-trip cleanly.
    let (f64_m, f64_f) = make_zir_fn(
        &mut interner,
        "f64_ops",
        std::slice::from_ref(&f64_f),
        |b, r, p| {
            let c = b
                .emit_const(r, ConstVal::F64(CanonF64::new(2.5)), f64_f.clone(), sp)?
                .1;
            Ok(b.emit_prim(r, PrimOp::Add, &[p[0], c], f64_f.clone(), sp)?
                .1)
        },
    )?;
    let r_f64 = converge_zir_func(&f64_m, f64_f, &cfg, &interner)?;
    validate_module(&r_f64.canonical_module)?;
    assert!(
        r_f64
            .canonical_module
            .edge_facts
            .iter()
            .all(|f| f.ty == ZirType::F64)
    );

    let rat_val = Rat::new(Int::from(3), Int::from(4))?;
    let (rat_m, rat_f) = make_zir_fn(&mut interner, "rat_const", &[], |b, r, _| {
        Ok(b.emit_const(
            r,
            ConstVal::Rat(rat_val.clone()),
            EdgeFact::typed(ZirType::Rat),
            sp,
        )?
        .1)
    })?;
    let r_rat = converge_zir_func(&rat_m, rat_f, &cfg, &interner)?;
    validate_module(&r_rat.canonical_module)?;
    assert_eq!(r_rat.canonical_module.edge_facts[0].ty, ZirType::Rat);

    // Safe constant-RHS partial integer ops (`x / 2` and `(x + 0) / 2`) converge cleanly!
    let (div_a, fda) = make_zir_fn(
        &mut interner,
        "div_a",
        std::slice::from_ref(&int_f),
        |b, r, p| {
            let z = b
                .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            let two = b
                .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
                .1;
            let xz = b
                .emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
                .1;
            Ok(b.emit_prim(r, PrimOp::Div, &[xz, two], int_f.clone(), sp)?
                .1)
        },
    )?;
    let (div_b, fdb) = make_zir_fn(
        &mut interner,
        "div_b",
        std::slice::from_ref(&int_f),
        |b, r, p| {
            let two = b
                .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
                .1;
            Ok(
                b.emit_prim(r, PrimOp::Div, &[p[0], two], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let rda = converge_zir_func(&div_a, fda, &cfg, &interner)?;
    let rdb = converge_zir_func(&div_b, fdb, &cfg, &interner)?;
    assert_eq!(rda.canonical_digest, rdb.canonical_digest);
    assert_eq!(verify_egraph_cert(&rda.cert, &policy)?.grade, Grade::Proved);
    Ok(())
}

#[test]
fn bridge_p0_1_type_purity_totality_and_p0_2_emit_fail_closed_regressions() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let union_atom_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
    let mut impure_int_f = EdgeFact::typed(ZirType::Int);
    impure_int_f.purity = Purity::Impure;
    let cfg = ZirConvergeConfig::default();

    // P0-1a: Reject Unknown, Union([Int, Atom]), Impure, Str const, mismatched const type.
    let (unk_m, unk_f_id) = make_zir_fn(
        &mut interner,
        "unk",
        std::slice::from_ref(&unk_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Sub, &[p[0], p[0]], unk_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (ua_m, ua_f_id) = make_zir_fn(
        &mut interner,
        "union_atom",
        std::slice::from_ref(&union_atom_f),
        |b, r, p| {
            let z = b
                .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            Ok(
                b.emit_prim(r, PrimOp::Mul, &[p[0], z], union_atom_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (imp_m, imp_f_id) = make_zir_fn(
        &mut interner,
        "impure",
        std::slice::from_ref(&impure_int_f),
        |b, r, p| Ok(b.emit_prim(r, PrimOp::Neg, &[p[0]], int_f.clone(), sp)?.1),
    )?;
    let (str_m, str_f_id) = make_zir_fn(&mut interner, "str_c", &[], |b, r, _| {
        Ok(b.emit_const(
            r,
            ConstVal::Str("hi".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?
        .1)
    })?;
    let (bad_const_m, bad_const_f) = make_zir_fn(&mut interner, "bad_c", &[], |b, r, _| {
        Ok(b.emit_const(r, ConstVal::Bool(true), int_f.clone(), sp)?.1)
    })?;

    // P0-1b: Reject Rat prim ops (`x - x`, `x + x`) so Int rules never corrupt Rat!
    let (rat_sub_m, rat_sub_f) = make_zir_fn(
        &mut interner,
        "rat_sub",
        std::slice::from_ref(&rat_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Sub, &[p[0], p[0]], rat_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (rat_add_m, rat_add_f) = make_zir_fn(
        &mut interner,
        "rat_add",
        std::slice::from_ref(&rat_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Add, &[p[0], p[0]], rat_f.clone(), sp)?
                    .1,
            )
        },
    )?;

    // P0-1c: Reject heterogeneous operands & unsupported ops across F64/F32/Bool/Int.
    let (mix_fl_m, mix_fl_f) = make_zir_fn(
        &mut interner,
        "mix_fl",
        &[f64_f.clone(), f32_f.clone()],
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Add, &[p[0], p[1]], f64_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (bad_fl_m, bad_fl_f) = make_zir_fn(
        &mut interner,
        "bad_fl",
        std::slice::from_ref(&f64_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::BitAnd, &[p[0], p[0]], f64_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (mix_b_m, mix_b_f) = make_zir_fn(
        &mut interner,
        "mix_b",
        &[bool_f.clone(), int_f.clone()],
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::And, &[p[0], p[1]], bool_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (bad_b_m, bad_b_f) = make_zir_fn(
        &mut interner,
        "bad_b",
        std::slice::from_ref(&bool_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Add, &[p[0], p[0]], bool_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (mix_i_m, mix_i_f) = make_zir_fn(
        &mut interner,
        "mix_i",
        &[int_f.clone(), bool_f.clone()],
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Add, &[p[0], p[1]], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let (arr_m, arr_f) = make_zir_fn(
        &mut interner,
        "arr_i",
        std::slice::from_ref(&int_f),
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::ArrayMake, &[p[0]], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;

    for (m, f) in [
        (&unk_m, unk_f_id),
        (&ua_m, ua_f_id),
        (&imp_m, imp_f_id),
        (&str_m, str_f_id),
        (&bad_const_m, bad_const_f),
        (&rat_sub_m, rat_sub_f),
        (&rat_add_m, rat_add_f),
        (&mix_fl_m, mix_fl_f),
        (&bad_fl_m, bad_fl_f),
        (&mix_b_m, mix_b_f),
        (&bad_b_m, bad_b_f),
        (&mix_i_m, mix_i_f),
        (&arr_m, arr_f),
    ] {
        assert!(matches!(
            converge_zir_func(m, f, &cfg, &interner),
            Err(ZirBridgeError::UnsupportedNode { .. })
        ));
    }

    // P0-1d: Reject variable-RHS & out-of-range partial integer ops (Div/Mod/Pow/Shl/Shr).
    for op in [
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::Pow,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        let (vm, vf) = make_zir_fn(
            &mut interner,
            "var_part",
            &[int_f.clone(), int_f.clone()],
            |b, r, p| Ok(b.emit_prim(r, op, &[p[0], p[1]], int_f.clone(), sp)?.1),
        )?;
        assert!(matches!(
            converge_zir_func(&vm, vf, &cfg, &interner),
            Err(ZirBridgeError::UnsupportedNode { .. })
        ));
    }
    for (op, rhs_v) in [
        (PrimOp::Div, 0i64),
        (PrimOp::Mod, 0),
        (PrimOp::Shr, -1),
        (PrimOp::Shl, -1),
        (PrimOp::Shl, 65),
        (PrimOp::Pow, -1),
        (PrimOp::Pow, 65),
    ] {
        let (cm, cf) = make_zir_fn(
            &mut interner,
            "bad_part",
            std::slice::from_ref(&int_f),
            |b, r, p| {
                let k = b
                    .emit_const(r, ConstVal::Int(Int::from(rhs_v)), int_f.clone(), sp)?
                    .1;
                Ok(b.emit_prim(r, op, &[p[0], k], int_f.clone(), sp)?.1)
            },
        )?;
        assert!(matches!(
            converge_zir_func(&cm, cf, &cfg, &interner),
            Err(ZirBridgeError::UnsupportedNode { .. })
        ));
    }

    // Non-pure Apply node + empty results + invalid FuncId + corrupt ZIR + tight limits.
    let mut app_b = ModuleBuilder::new();
    let (af1, ar1, ap1) = app_b.begin_function(
        interner.intern("app_f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, app_outs) = app_b.emit_apply(
        ar1,
        ApplyTarget::Direct(af1),
        &[ap1[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    app_b.set_region_results(ar1, &[app_outs[0]])?;
    let app_m = app_b.finish();
    assert!(matches!(
        converge_zir_func(&app_m, af1, &cfg, &interner),
        Err(ZirBridgeError::UnsupportedNode { .. })
    ));

    let (base_m, base_f) = make_zir_fn(
        &mut interner,
        "base",
        &[int_f.clone(), int_f.clone()],
        |b, r, p| {
            Ok(
                b.emit_prim(r, PrimOp::Add, &[p[0], p[1]], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let mut empty_b = ModuleBuilder::new();
    let (ef, er, _) = empty_b.begin_function(interner.intern("empty"), &[], false, sp)?;
    empty_b.set_region_results(er, &[])?;
    let empty_m = empty_b.finish();
    for (bm, bf_id) in [(&base_m, FuncId(999)), (&empty_m, ef)] {
        assert!(matches!(
            converge_zir_func(bm, bf_id, &cfg, &interner),
            Err(ZirBridgeError::InvalidFunction { .. })
        ));
    }
    let mut tmp_eg = EGraph::new();
    assert!(matches!(
        lower_zir_func_to_egraph(&base_m, FuncId(999), &mut tmp_eg, &[]),
        Err(ZirBridgeError::InvalidFunction { .. })
    ));

    let mut m_body = base_m.clone();
    m_body.funcs.get_mut(base_f).ok_or("fn")?.body = RegionId(999);
    assert!(matches!(
        converge_zir_func(&m_body, base_f, &cfg, &interner),
        Err(ZirBridgeError::InvalidFunction { .. })
    ));
    let body_r = base_m.funcs.get(base_f).ok_or("fn")?.body;
    let n0 = base_m.regions.get(body_r).ok_or("reg")?.nodes[0];
    let mut m_node = base_m.clone();
    m_node
        .regions
        .get_mut(body_r)
        .ok_or("reg")?
        .nodes
        .push(NodeId(999));
    let mut m_outs = base_m.clone();
    m_outs.nodes.get_mut(n0).ok_or("nd")?.outputs.len = 0;
    let mut m_const = base_m.clone();
    m_const.nodes.get_mut(n0).ok_or("nd")?.kind = NodeKind::Const(ConstId(999));
    let mut m_in = base_m.clone();
    m_in.value_pool[0] = ValueId(999);
    let mut m_nofact = base_m.clone();
    m_nofact.edge_facts.clear();
    for bad_m in [&m_node, &m_outs, &m_const, &m_in, &m_nofact] {
        assert!(matches!(
            converge_zir_func(bad_m, base_f, &cfg, &interner),
            Err(ZirBridgeError::UnsupportedNode { .. })
        ));
    }

    // P0-2 emit_extracted_to_zir_module type-mismatch & malformed-DAG refusals.
    let fn_sym = interner.intern("ex");
    let mk_ext = |nodes, root| ExtractedDag {
        nodes,
        source_classes: vec![],
        root: ExtractedId(root),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    let (v0, v1, id0, id1, id9) = (
        ExtractedNode::Var(0),
        ExtractedNode::Var(1),
        ExtractedId(0),
        ExtractedId(1),
        ExtractedId(9),
    );
    let int2 = [ZirType::Int, ZirType::Int];
    let f64_f32 = [ZirType::F64, ZirType::F32];
    for (dag, ptys, rty) in [
        (
            mk_ext(vec![ExtractedNode::Var(9)], 0),
            int2.as_slice(),
            ZirType::Int,
        ),
        (mk_ext(vec![v0.clone()], 5), int2.as_slice(), ZirType::Int),
        (mk_ext(vec![v0.clone()], 0), int2.as_slice(), ZirType::F64),
        (
            mk_ext(
                vec![v0.clone(), ExtractedNode::Unary(EUnaryOp::Wipe, id0)],
                1,
            ),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(
                vec![v0.clone(), ExtractedNode::Unary(EUnaryOp::Not, id0)],
                1,
            ),
            int2.as_slice(),
            ZirType::Bool,
        ),
        (
            mk_ext(
                vec![v0.clone(), ExtractedNode::AcMulti(EAcOp::Min, vec![id0])],
                1,
            ),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(vec![ExtractedNode::AcMulti(EAcOp::Add, vec![])], 0),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(
                vec![
                    v0.clone(),
                    ExtractedNode::AcMulti(EAcOp::And, vec![id0, id0]),
                ],
                1,
            ),
            int2.as_slice(),
            ZirType::Bool,
        ),
        (
            mk_ext(
                vec![ExtractedNode::Op {
                    tag: 0x9999,
                    args: vec![],
                }],
                0,
            ),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(
                vec![
                    v0.clone(),
                    v1.clone(),
                    ExtractedNode::Op {
                        tag: TAG_IEEE_FADD,
                        args: vec![id0, id1],
                    },
                ],
                2,
            ),
            f64_f32.as_slice(),
            ZirType::F64,
        ),
        (
            mk_ext(
                vec![
                    v0.clone(),
                    v1.clone(),
                    ExtractedNode::Op {
                        tag: TAG_IEEE_FADD,
                        args: vec![id0, id1],
                    },
                ],
                2,
            ),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(vec![ExtractedNode::Unary(EUnaryOp::Neg, id9)], 0),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(vec![ExtractedNode::AcMulti(EAcOp::Add, vec![id9])], 0),
            int2.as_slice(),
            ZirType::Int,
        ),
        (
            mk_ext(
                vec![
                    v0,
                    ExtractedNode::CtSelect {
                        cond: id0,
                        then_val: id0,
                        else_val: id0,
                    },
                ],
                1,
            ),
            int2.as_slice(),
            ZirType::Int,
        ),
    ] {
        assert!(matches!(
            emit_extracted_to_zir_module(&dag, fn_sym, ptys, &rty, &interner),
            Err(ZirBridgeError::Reconstruct { .. })
        ));
    }

    // Tight limits covering EGraph / Ematch / Saturation / Extract / CertEmit error paths.
    let mut c_eg = cfg.clone();
    c_eg.limits.max_nodes = 1;
    c_eg.limits.max_classes = 1;
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_eg, &interner),
        Err(ZirBridgeError::EGraph(_))
    ));
    c_eg.limits = EGraphLimits {
        max_ac_arity: 1,
        ..EGraphLimits::default()
    };
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_eg, &interner),
        Err(ZirBridgeError::EGraph(_))
    ));
    c_eg.limits.max_nodes = 0;
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_eg, &interner),
        Err(ZirBridgeError::EGraph(_))
    ));
    let mut c_sc = cfg.clone();
    c_sc.scheduler.max_iterations = 0;
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_sc, &interner),
        Err(ZirBridgeError::Ematch(_))
    ));
    let mut c_ex = cfg.clone();
    c_ex.extract.max_nodes = 0;
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_ex, &interner),
        Err(ZirBridgeError::Extract(_))
    ));
    let (mut clb, mut crb) = (EPatBuilder::new(), EPatBuilder::new());
    let (cx, rx) = (clb.var(0), crb.var(0));
    let rxx = crb.ac_multi(EAcOp::Add, vec![rx, rx]);
    let mut c_sat = cfg.clone();
    c_sat.scheduler.check_acyclicity = true;
    c_sat.extra_rules.push(EGraphRewriteRule::new(
        777,
        "cyc_expand",
        clb.finish(cx)?,
        crb.finish(rxx)?,
        RewriteSafety::SecretSafe,
        RuleGuard::NonFloatClass,
        None,
    )?);
    assert!(matches!(
        converge_zir_func(&base_m, base_f, &c_sat, &interner),
        Err(ZirBridgeError::Saturation(_))
    ));
    let (step_m, step_f) = make_zir_fn(
        &mut interner,
        "step1",
        std::slice::from_ref(&int_f),
        |b, r, p| {
            let z = b
                .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            Ok(b.emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
                .1)
        },
    )?;
    let mut c_cert = cfg.clone();
    c_cert.cert.max_steps = 0;
    assert!(matches!(
        converge_zir_func(&step_m, step_f, &c_cert, &interner),
        Err(ZirBridgeError::CertEmit(_))
    ));
    assert_eq!(
        (TAG_IEEE_FADD, TAG_IEEE_FSUB, TAG_IEEE_FMUL, TAG_IEEE_FDIV),
        (0x1001, 0x1002, 0x1003, 0x1004)
    );
    Ok(())
}

#[test]
fn bridge_r2_rat_ac_arity_limit_and_splice_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let cfg = ZirConvergeConfig::default();

    // 1. Rat convergence hits `ZirType::Rat => CertSort::Rat` in zir_bridge.rs.
    let (rat_m, rat_f_id) = make_zir_fn(
        &mut interner,
        "rat_id",
        std::slice::from_ref(&rat_f),
        |_, _, p| Ok(p[0]),
    )?;
    let rat_conv = converge_zir_func(&rat_m, rat_f_id, &cfg, &interner)?;
    assert_eq!(
        verify_egraph_cert(&rat_conv.cert, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );
    let mut preset_cfg = cfg.clone();
    preset_cfg.cert.var_sorts = vec![(0, zed_verify::egraph_verify::CertSort::Rat)];
    let rat_preset = converge_zir_func(&rat_m, rat_f_id, &preset_cfg, &interner)?;
    assert_eq!(
        verify_egraph_cert(&rat_preset.cert, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );

    // 2. 3-leaf Add chain with `max_ac_arity = 2` hits AcArityLimitExceeded in lower.rs.
    let (ac_m, ac_f_id) = make_zir_fn(
        &mut interner,
        "ac3",
        &[int_f.clone(), int_f.clone(), int_f.clone()],
        |b, r, p| {
            let s01 = b
                .emit_prim(r, PrimOp::Add, &[p[0], p[1]], int_f.clone(), sp)?
                .1;
            Ok(
                b.emit_prim(r, PrimOp::Add, &[s01, p[2]], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let mut tight = cfg.clone();
    tight.limits = EGraphLimits {
        max_ac_arity: 2,
        ..EGraphLimits::default()
    };
    assert!(matches!(
        converge_zir_func(&ac_m, ac_f_id, &tight, &interner),
        Err(ZirBridgeError::EGraph(_))
    ));

    // 3. `splice_extracted_funcs_into_module` empty slice and invalid FuncId edges.
    let cloned = splice_extracted_funcs_into_module(&ac_m, &[], &interner)?;
    assert_eq!(cloned.nodes.len(), ac_m.nodes.len());
    assert!(matches!(
        splice_extracted_funcs_into_module(&ac_m, &[(FuncId(99), &rat_conv.extracted)], &interner),
        Err(ZirBridgeError::InvalidFunction { func: FuncId(99) })
    ));

    // 4. `converge_zir_func` propagates reconstruction errors from `emit_extracted_to_zir_module`.
    let (sub_m, sub_fid) = make_zir_fn(
        &mut interner,
        "sub_reconstruct_err",
        &[int_f.clone(), int_f.clone()],
        |b, body, p| {
            Ok(
                b.emit_prim(body, PrimOp::Sub, &[p[0], p[1]], int_f.clone(), sp)?
                    .1,
            )
        },
    )?;
    let mut lb = EPatBuilder::new();
    let la = lb.var(0);
    let lbv = lb.var(1);
    let lroot = lb.binary(EBinOp::Sub, la, lbv);
    let lhs = lb.finish(lroot)?;
    let mut rb = EPatBuilder::new();
    let rroot = rb.op(99_999, vec![]);
    let rhs = rb.finish(rroot)?;
    let bad_op_rule = EGraphRewriteRule::new(
        9_001,
        "test_unsupported_custom_op",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        RuleGuard::Always,
        None,
    )?;
    let mut bad_emit_cfg = ZirConvergeConfig::default();
    bad_emit_cfg.extra_rules.push(bad_op_rule);
    assert!(matches!(
        converge_zir_func(&sub_m, sub_fid, &bad_emit_cfg, &interner),
        Err(ZirBridgeError::Reconstruct { .. })
    ));
    Ok(())
}

#[test]
fn subdag_extraction_lowering_and_splicing_cover_edge_and_error_paths() -> TestRes {
    use zed_opt::egraph::zir_bridge::{
        PureSubdag, SubdagConfig, collect_nested_regions, extract_pure_subdags_in_region,
        lower_pure_subdag_to_egraph, splice_extracted_subdags_into_module,
    };

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let ff = EdgeFact::typed(ZirType::F64);
    let fr = EdgeFact::typed(ZirType::Rat);
    let (fid, r, ps) = b.begin_function(
        it.intern("sd_cov"),
        &[
            ParamSpec::new(fi.clone()),
            ParamSpec::new(fb.clone()),
            ParamSpec::new(ff.clone()),
            ParamSpec::new(fr.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2i64)), fi.clone(), sp)?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1i64)), fi.clone(), sp)?;
    let (_, d1) = b.emit_prim(r, PrimOp::Div, &[ps[0], c2], fi.clone(), sp)?;
    let (_, m1) = b.emit_prim(r, PrimOp::Mod, &[d1, c2], fi.clone(), sp)?;
    let (_, s1) = b.emit_prim(r, PrimOp::Shr, &[m1, c1], fi.clone(), sp)?;
    let (_, l1) = b.emit_prim(r, PrimOp::Shl, &[s1, c1], fi.clone(), sp)?;
    let (_, p1) = b.emit_prim(r, PrimOp::Pow, &[l1, c2], fi.clone(), sp)?;
    let (_, eq) = b.emit_prim(r, PrimOp::Eq, &[p1, ps[0]], fb.clone(), sp)?;
    let (_, nb) = b.emit_prim(r, PrimOp::Not, &[eq], fb.clone(), sp)?;
    let (_, _be) = b.emit_prim(r, PrimOp::Eq, &[nb, ps[1]], fb.clone(), sp)?;
    let (_, fa) = b.emit_prim(r, PrimOp::Add, &[ps[2], ps[2]], ff.clone(), sp)?;
    let (_, _fn1) = b.emit_prim(r, PrimOp::Neg, &[fa], ff.clone(), sp)?;
    let (_, _ra) = b.emit_prim(r, PrimOp::Add, &[ps[3], ps[3]], fr.clone(), sp)?;
    // Right-associated AC tree a + (b + c) + mismatched input types + unsupported op
    let (_, ac_r) = b.emit_prim(r, PrimOp::Add, &[ps[0], c1], fi.clone(), sp)?;
    let (_, _ac_outer) = b.emit_prim(r, PrimOp::Add, &[ps[0], ac_r], fi.clone(), sp)?;
    let (_, _mix_t) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], fi.clone(), sp)?;
    let (bad_nid, _) = b.emit_load_param(r, 0, fi.clone(), sp)?;
    b.set_region_results(r, &[p1])?;
    let m = b.finish();

    let cfg = SubdagConfig::default();
    assert!(collect_nested_regions(&m, r, 0).is_empty());
    assert_eq!(
        collect_nested_regions(&m, RegionId(99_999), 4),
        vec![RegionId(99_999)]
    );
    assert_eq!(
        collect_nested_regions(&m, r, cfg.max_regions_per_func),
        vec![r]
    );
    assert!(extract_pure_subdags_in_region(&m, RegionId(99_999), cfg).is_empty());
    assert!(
        extract_pure_subdags_in_region(
            &m,
            r,
            SubdagConfig {
                max_subdags_per_region: 0,
                ..cfg
            }
        )
        .is_empty()
    );
    let sds = extract_pure_subdags_in_region(&m, r, cfg);
    assert!(!sds.is_empty());
    for sd in &sds {
        let mut eg_i = EGraph::with_capacity(64, EGraphLimits::default())?;
        let _ = lower_pure_subdag_to_egraph(&m, sd, &mut eg_i, true)?;
    }
    let same = splice_extracted_subdags_into_module(&m, &[], &it)?;
    assert_eq!(same.nodes.len(), m.nodes.len());

    let mut missing_node = sds[0].clone();
    missing_node.node_ids.push(NodeId(99_999));
    let mut eg2 = EGraph::with_capacity(32, EGraphLimits::default())?;
    assert!(matches!(
        lower_pure_subdag_to_egraph(&m, &missing_node, &mut eg2, false),
        Err(ZirBridgeError::UnsupportedNode { .. })
    ));

    let non_pure = PureSubdag {
        region: r,
        root_node: bad_nid,
        root_value: p1,
        root_type: ZirType::Int,
        node_ids: vec![bad_nid],
        prim_op_count: 1,
        var_values: vec![],
        var_types: vec![],
    };
    let mut eg3 = EGraph::with_capacity(32, EGraphLimits::default())?;
    assert!(matches!(
        lower_pure_subdag_to_egraph(&m, &non_pure, &mut eg3, false),
        Err(ZirBridgeError::UnsupportedNode { .. })
    ));

    let missing_root = PureSubdag {
        region: r,
        root_node: sds[0].root_node,
        root_value: ValueId(99_999),
        root_type: ZirType::Int,
        node_ids: vec![],
        prim_op_count: 0,
        var_values: vec![],
        var_types: vec![],
    };
    let mut eg4 = EGraph::with_capacity(32, EGraphLimits::default())?;
    assert!(matches!(
        lower_pure_subdag_to_egraph(&m, &missing_root, &mut eg4, false),
        Err(ZirBridgeError::UnsupportedNode { .. })
    ));

    // Cover max_subdag_nodes cap, nested Theta/Gamma region cap, and missing splice region.
    let _ = extract_pure_subdags_in_region(
        &m,
        r,
        SubdagConfig {
            max_subdag_nodes: 1,
            ..cfg
        },
    );
    let mut b_nest = ModuleBuilder::new();
    let (_, rn, pn) =
        b_nest.begin_function(it.intern("nest"), &[ParamSpec::new(fb.clone())], true, sp)?;
    let (gb0, _) = b_nest.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, c0) = b_nest.emit_const(gb0, ConstVal::Int(Int::from(0i64)), fi.clone(), sp)?;
    b_nest.set_region_results(gb0, &[c0])?;
    let (gb1, _) = b_nest.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, c1n) = b_nest.emit_const(gb1, ConstVal::Int(Int::from(1i64)), fi.clone(), sp)?;
    b_nest.set_region_results(gb1, &[c1n])?;
    let (_, gout) =
        b_nest.emit_gamma(rn, pn[0], &[], &[gb0, gb1], std::slice::from_ref(&fi), sp)?;
    let (tb, tps) = b_nest.create_region(
        zed_zir::RegionKind::ThetaBody,
        &[ParamSpec::new(fi.clone())],
    )?;
    let (_, cf) = b_nest.emit_const(tb, ConstVal::Bool(false), fb, sp)?;
    b_nest.set_region_results(tb, &[cf, tps[0]])?;
    let (_, tout) = b_nest.emit_theta(rn, tb, &[gout[0]], &[fi], sp)?;
    b_nest.set_region_results(rn, &[tout[0]])?;
    let mn = b_nest.finish();
    assert_eq!(collect_nested_regions(&mn, rn, 1).len(), 1);
    assert_eq!(collect_nested_regions(&mn, rn, 8).len(), 4);

    let dummy_dag = ExtractedDag {
        nodes: vec![ExtractedNode::ConstInt(Int::zero())],
        source_classes: vec![zed_opt::EClassId(0)],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    let bad_rep = zed_opt::egraph::zir_bridge::SubdagReplacement {
        region: RegionId(99_999),
        root_node: sds[0].root_node,
        root_value: sds[0].root_value,
        root_type: ZirType::Int,
        var_values: vec![],
        var_types: vec![],
        extracted: &dummy_dag,
        span: sp,
    };
    let _ = splice_extracted_subdags_into_module(&m, &[bad_rep], &it);
    assert!(splice_extracted_subdags_into_module(&m, &[], &it).is_ok());

    // Cover right-nested AC tree (`a + (b + c)`), missing node, non-pure node, and missing root in subdag_lower
    let mut br = ModuleBuilder::new();
    let (_, rr, pr) = br.begin_function(
        it.intern("r_ac"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (lp_n, lp_v) = br.emit_load_param(rr, 0, EdgeFact::typed(ZirType::Int), sp)?;
    let (_, bc) = br.emit_prim(
        rr,
        PrimOp::Add,
        &[pr[1], pr[2]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, abc) = br.emit_prim(
        rr,
        PrimOp::Add,
        &[lp_v, bc],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    br.set_region_results(rr, &[abc])?;
    let mr = br.finish();
    let rsds = extract_pure_subdags_in_region(&mr, rr, SubdagConfig::default());
    let mut eg_r = EGraph::new();
    let _ = lower_pure_subdag_to_egraph(&mr, &rsds[0], &mut eg_r, true)?;
    // Cover non-AC PrimOp (`Sub`) lowering in `lower_pure_subdag_to_egraph`
    let mut bsub = ModuleBuilder::new();
    let (_, rsub, psub) = bsub.begin_function(
        it.intern("sub_dag"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (_, sv1) = bsub.emit_prim(
        rsub,
        PrimOp::Sub,
        &[psub[0], psub[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sv2) = bsub.emit_prim(
        rsub,
        PrimOp::Sub,
        &[sv1, psub[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    bsub.set_region_results(rsub, &[sv2])?;
    let msub = bsub.finish();
    let ssds = extract_pure_subdags_in_region(&msub, rsub, SubdagConfig::default());
    let mut eg_s = EGraph::new();
    let _ = lower_pure_subdag_to_egraph(&msub, &ssds[0], &mut eg_s, false)?;
    let mut bad_miss = rsds[0].clone();
    bad_miss.node_ids = vec![NodeId(99_999)];
    assert!(lower_pure_subdag_to_egraph(&mr, &bad_miss, &mut eg_r, false).is_err());
    let mut bad_kind = rsds[0].clone();
    bad_kind.node_ids = vec![lp_n];
    assert!(lower_pure_subdag_to_egraph(&mr, &bad_kind, &mut eg_r, false).is_err());
    let mut bad_root = rsds[0].clone();
    bad_root.node_ids.clear();
    bad_root.root_value = ValueId(99_999);
    assert!(lower_pure_subdag_to_egraph(&mr, &bad_root, &mut eg_r, false).is_err());

    // Exercise remaining error `?` branches in `subdag_lower.rs` (limits, non-scalar, bad const/prim, splice).
    let mut bad_var = rsds[0].clone();
    bad_var.var_values = vec![ValueId(99_999)];
    assert!(lower_pure_subdag_to_egraph(&mr, &bad_var, &mut EGraph::new(), false).is_err());
    let mut lim = zed_opt::EGraphLimits {
        max_nodes: 1,
        ..zed_opt::EGraphLimits::default()
    };
    let mut eg_lim1 = EGraph::with_capacity(4, lim)?;
    assert!(lower_pure_subdag_to_egraph(&mr, &rsds[0], &mut eg_lim1, false).is_err());
    lim.max_nodes = 3;
    let mut eg_lim3 = EGraph::with_capacity(4, lim)?;
    assert!(lower_pure_subdag_to_egraph(&mr, &rsds[0], &mut eg_lim3, false).is_err());
    lim.max_nodes = 2;
    let mut eg_lim2 = EGraph::with_capacity(4, lim)?;
    assert!(lower_pure_subdag_to_egraph(&msub, &ssds[0], &mut eg_lim2, false).is_err());
    let lim_ac = zed_opt::EGraphLimits {
        max_ac_arity: 2,
        ..zed_opt::EGraphLimits::default()
    };
    let mut eg_ac = EGraph::with_capacity(8, lim_ac)?;
    assert!(lower_pure_subdag_to_egraph(&mr, &rsds[0], &mut eg_ac, false).is_err());
    let mut bbad = ModuleBuilder::new();
    let (_, rbad, pbad) = bbad.begin_function(
        it.intern("bad_sd"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp,
    )?;
    let (n_str_ty, _) = bbad.emit_const(
        rbad,
        ConstVal::Str("s".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (n_bad_c, _) = bbad.emit_const(
        rbad,
        ConstVal::Str("c".to_owned()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (n_bad_p, _) = bbad.emit_prim(
        rbad,
        PrimOp::ArrayMake,
        &[pbad[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    bbad.set_region_results(rbad, &[pbad[0]])?;
    let mbad = bbad.finish();
    for nid in [n_str_ty, n_bad_c, n_bad_p] {
        let mut sd_b = ssds[0].clone();
        sd_b.var_values = vec![pbad[0]];
        sd_b.var_types = vec![ZirType::Int];
        sd_b.node_ids = vec![nid];
        assert!(lower_pure_subdag_to_egraph(&mbad, &sd_b, &mut EGraph::new(), false).is_err());
    }
    let oob_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Var(99)],
        source_classes: vec![zed_opt::EClassId(0)],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    let oob_rep = zed_opt::egraph::zir_bridge::SubdagReplacement {
        region: rr,
        root_node: rsds[0].root_node,
        root_value: rsds[0].root_value,
        root_type: ZirType::Int,
        var_values: vec![],
        var_types: vec![],
        extracted: &oob_dag,
        span: sp,
    };
    assert!(splice_extracted_subdags_into_module(&mr, &[oob_rep], &it).is_err());
    Ok(())
}
