//! Structural ZIR unit tests for reverse-mode VJP (`zed-zir::ad_vjp`):
//! scalar arithmetic (`F64`/`F32`/`Rat`), `Pow`, non-smooth kinks (`Abs`/`Min`/`Max`),
//! all 9 `JvpMathOp`s, tuples, records, all 7 persistent array ops, purity/port
//! refusals, scoped `vjp_function`, and `VjpResult` `O(1)` lookup APIs.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpError, JvpKinkPolicy, JvpMathCatalog, JvpMathOp,
    ModuleBuilder, NodeKind, ParamSpec, PortOp, PrimOp, Purity, VjpConfig, VjpError, VjpTapePolicy,
    ZirModule, ZirType, gradient_function, validate_module, vjp_function, vjp_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_interner() -> (Interner, SymId) {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    (interner, nd)
}

fn build_math_module(
    interner: &mut Interner,
    carrier: ZirType,
) -> Result<(ZirModule, JvpMathCatalog, [FuncId; 9]), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut cat = JvpMathCatalog::new();
    let ops = [
        JvpMathOp::Sin,
        JvpMathOp::Cos,
        JvpMathOp::Tan,
        JvpMathOp::Exp,
        JvpMathOp::Log,
        JvpMathOp::Sqrt,
        JvpMathOp::Fma,
        JvpMathOp::Min,
        JvpMathOp::Max,
    ];
    let mut fids = [FuncId(0); 9];
    for (i, op) in ops.into_iter().enumerate() {
        let sym = interner.intern(op.canonical_name());
        let specs: Vec<ParamSpec> = (0..op.arity())
            .map(|_| ParamSpec::typed(None, carrier.clone()))
            .collect();
        let (fid, body, params) = mb.begin_function(sym, &specs, false, sp)?;
        mb.set_region_results(body, &[params[0]])?;
        cat.register(op, fid);
        fids[i] = fid;
    }
    Ok((mb.finish(), cat, fids))
}

#[test]
fn scalar_arith_f64_f32_rat_and_strict_vs_reals() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    for (name, ty, c2) in [
        ("poly_f64", ZirType::F64, ConstVal::F64(CanonF64::new(2.0))),
        ("poly_f32", ZirType::F32, ConstVal::F32(CanonF32::new(2.0))),
        (
            "poly_rat",
            ZirType::Rat,
            ConstVal::Rat(Rat::from_int(Int::from(2))),
        ),
    ] {
        let mut mb = ModuleBuilder::new();
        let sym = interner.intern(name);
        let (fid, b, p) = mb.begin_function(
            sym,
            &[
                ParamSpec::typed(None, ty.clone()),
                ParamSpec::typed(None, ty.clone()),
            ],
            true,
            sp,
        )?;
        let (_, lp0) = mb.emit_load_param(b, 0, EdgeFact::typed(ty.clone()), sp)?;
        let (_, k2) = mb.emit_const(b, c2, EdgeFact::typed(ty.clone()), sp)?;
        let (_, prod) = mb.emit_prim(
            b,
            PrimOp::Mul,
            &[lp0, p[1]],
            EdgeFact::typed(ty.clone()),
            sp,
        )?;
        let (_, sum) =
            mb.emit_prim(b, PrimOp::Add, &[prod, k2], EdgeFact::typed(ty.clone()), sp)?;
        let (_, diff) = mb.emit_prim(
            b,
            PrimOp::Sub,
            &[sum, p[0]],
            EdgeFact::typed(ty.clone()),
            sp,
        )?;
        let (_, neg) = mb.emit_prim(b, PrimOp::Neg, &[diff], EdgeFact::typed(ty.clone()), sp)?;
        let (_, quot) =
            mb.emit_prim(b, PrimOp::Div, &[neg, k2], EdgeFact::typed(ty.clone()), sp)?;
        mb.emit_return(b, &[quot], sp)?;
        mb.set_region_results(b, &[quot])?;
        mb.set_entry(fid);
        let m = mb.finish();

        let res_strict = vjp_module(&m, &VjpConfig::strict_ieee(nd))?;
        validate_module(&res_strict.module)?;
        assert_eq!(res_strict.stats.funcs_transformed, 1);
        assert!(res_strict.stats.fanout_accumulations >= 1);
        assert!(res_strict.vjp_func_of(fid).is_some());
        assert!(res_strict.primal_of(p[0]).is_some());
        assert_eq!(res_strict.cotangent_type_of(p[0]), Some(&ty));

        let res_reals = vjp_module(&m, &VjpConfig::reals(nd).with_tape_budget_bytes(4096))?;
        validate_module(&res_reals.module)?;
        assert!(res_reals.stats.nodes_emitted > 0);
    }
    Ok(())
}

#[test]
fn pow_const_int_const_float_general_and_rejections() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    // Const int exponents 0, 1, 2, 3 plus const float 2.5 plus general a^b with log.
    let mut mb = ModuleBuilder::new();
    let log_sym = interner.intern("log");
    let (log_fid, lb, lp) =
        mb.begin_function(log_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    mb.set_region_results(lb, &[lp[0]])?;

    let f_sym = interner.intern("pow_mix");
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, i0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        b,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i2) = mb.emit_const(
        b,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i3) = mb.emit_const(
        b,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cf) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(2.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p0) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p1) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], i1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p2) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], i2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p3) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], i3],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, pf) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], cf],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, pg) = mb.emit_prim(
        b,
        PrimOp::Pow,
        &[p[0], p[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s1) = mb.emit_prim(b, PrimOp::Add, &[p0, p1], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, s2) = mb.emit_prim(b, PrimOp::Add, &[s1, p2], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, s3) = mb.emit_prim(b, PrimOp::Add, &[s2, p3], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, s4) = mb.emit_prim(b, PrimOp::Add, &[s3, pf], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, s5) = mb.emit_prim(b, PrimOp::Add, &[s4, pg], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(b, &[s5])?;
    mb.set_entry(fid);
    let m = mb.finish();

    // Missing log callee fails closed.
    assert!(matches!(
        vjp_function(&m, fid, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::MissingMathCallee {
            op: JvpMathOp::Log,
            ..
        })
    ));

    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Log, log_fid);
    let res_s = vjp_function(&m, fid, &VjpConfig::strict_ieee(nd).with_math(cat.clone()))?;
    validate_module(&res_s.module)?;
    let res_r = vjp_function(&m, fid, &VjpConfig::reals(nd).with_math(cat))?;
    validate_module(&res_r.module)?;
    assert!(res_r.stats.zero_cotangents_elided >= 1);

    // Const float/rat exponent decrement on F32 and Rat.
    for (nm, ty, cv) in [
        ("pf32", ZirType::F32, ConstVal::F32(CanonF32::new(3.5))),
        (
            "prat",
            ZirType::Rat,
            ConstVal::Rat(Rat::from_int(Int::from(3))),
        ),
    ] {
        let mut bm = ModuleBuilder::new();
        let sym = interner.intern(nm);
        let (f, body, ps) =
            bm.begin_function(sym, &[ParamSpec::typed(None, ty.clone())], true, sp)?;
        let (_, e) = bm.emit_const(body, cv, EdgeFact::typed(ty.clone()), sp)?;
        let (_, y) = bm.emit_prim(body, PrimOp::Pow, &[ps[0], e], EdgeFact::typed(ty), sp)?;
        bm.set_region_results(body, &[y])?;
        bm.set_entry(f);
        let r = vjp_module(&bm.finish(), &VjpConfig::strict_ieee(nd))?;
        validate_module(&r.module)?;
    }

    // Runtime Int exponent rejected fail-closed.
    let mut bad_mb = ModuleBuilder::new();
    let bad_sym = interner.intern("pow_rt_int");
    let (bf, bb, bp) = bad_mb.begin_function(
        bad_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, y) = bad_mb.emit_prim(
        bb,
        PrimOp::Pow,
        &[bp[0], bp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    bad_mb.set_region_results(bb, &[y])?;
    bad_mb.set_entry(bf);
    assert!(matches!(
        vjp_module(&bad_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::UnsupportedPrimOp {
            op: PrimOp::Pow,
            ..
        })
    ));

    // Discrete operand in continuous Add rejected fail-closed.
    let mut disc_mb = ModuleBuilder::new();
    let d_sym = interner.intern("disc_add");
    let (df, db, dp) = disc_mb.begin_function(
        d_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Unit),
        ],
        true,
        sp,
    )?;
    let (_, dy) = disc_mb.emit_prim(
        db,
        PrimOp::Add,
        &[dp[0], dp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    disc_mb.set_region_results(db, &[dy])?;
    disc_mb.set_entry(df);
    assert!(matches!(
        vjp_module(&disc_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::MalformedOperand { .. })
    ));
    Ok(())
}

#[test]
fn kinks_abs_min_max_all_math_ops_and_policies() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let (base_m, cat, fids) = build_math_module(&mut interner, ZirType::F64)?;

    // Standalone math wrappers (all 9 ops) transform cleanly.
    let wrap_res = vjp_module(&base_m, &VjpConfig::strict_ieee(nd).with_math(cat.clone()))?;
    validate_module(&wrap_res.module)?;
    assert_eq!(wrap_res.stats.funcs_transformed, 9);
    assert_eq!(wrap_res.stats.kinks_guarded, 2);

    // Caller invoking all 9 math ops + Abs under both NotDifferentiableAtom and ZeroSubgradient.
    let mut mb = ModuleBuilder::new();
    let mut cat2 = JvpMathCatalog::new();
    let ops = [
        JvpMathOp::Sin,
        JvpMathOp::Cos,
        JvpMathOp::Tan,
        JvpMathOp::Exp,
        JvpMathOp::Log,
        JvpMathOp::Sqrt,
        JvpMathOp::Fma,
        JvpMathOp::Min,
        JvpMathOp::Max,
    ];
    let mut cfids = Vec::new();
    for op in ops {
        let sym = interner.intern(op.canonical_name());
        let specs: Vec<ParamSpec> = (0..op.arity())
            .map(|_| ParamSpec::typed(None, ZirType::F64))
            .collect();
        let (f, b, p) = mb.begin_function(sym, &specs, false, sp)?;
        mb.set_region_results(b, &[p[0]])?;
        cat2.register(op, f);
        cfids.push(f);
    }
    let caller_sym = interner.intern("all_math");
    let (cf, cb, cp) = mb.begin_function(
        caller_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, a0) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[0]),
        &[cp[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a1) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[1]),
        &[a0[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a2) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[2]),
        &[a1[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a3) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[3]),
        &[a2[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a4) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[4]),
        &[a3[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a5) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[5]),
        &[a4[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a6) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[6]),
        &[a5[0], cp[1], cp[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a7) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[7]),
        &[a6[0], cp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, a8) = mb.emit_apply(
        cb,
        ApplyTarget::Direct(cfids[8]),
        &[a7[0], cp[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, ab) = mb.emit_prim(cb, PrimOp::Abs, &[a8[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(cb, &[ab])?;
    mb.set_entry(cf);
    let mod_all = mb.finish();

    let r_nd = vjp_function(
        &mod_all,
        cf,
        &VjpConfig::strict_ieee(nd).with_math(cat2.clone()),
    )?;
    validate_module(&r_nd.module)?;
    assert_eq!(r_nd.stats.kinks_guarded, 3);
    assert!(matches!(
        r_nd.cotangent_type_of(cp[0]),
        Some(ZirType::Union(_))
    ));

    let r_zero = vjp_function(
        &mod_all,
        cf,
        &VjpConfig::strict_ieee(nd)
            .with_math(cat2)
            .with_kink_policy(JvpKinkPolicy::ZeroSubgradient),
    )?;
    validate_module(&r_zero.module)?;
    assert_eq!(r_zero.cotangent_type_of(cp[0]), Some(&ZirType::F64));

    // Exact Rat Abs + Min/Max kinks (non-float kink branch).
    let (rat_m, rat_cat, rat_fids) = build_math_module(&mut interner, ZirType::Rat)?;
    let r_rat = vjp_function(
        &rat_m,
        rat_fids[7],
        &VjpConfig::strict_ieee(nd).with_math(rat_cat),
    )?;
    validate_module(&r_rat.module)?;
    let mut abs_rat_mb = ModuleBuilder::new();
    let ar_sym = interner.intern("abs_rat");
    let (arf, arb, arp) =
        abs_rat_mb.begin_function(ar_sym, &[ParamSpec::typed(None, ZirType::Rat)], true, sp)?;
    let (_, ary) = abs_rat_mb.emit_prim(
        arb,
        PrimOp::Abs,
        &[arp[0]],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    abs_rat_mb.set_region_results(arb, &[ary])?;
    abs_rat_mb.set_entry(arf);
    let r_ar = gradient_function(&abs_rat_mb.finish(), arf, &VjpConfig::strict_ieee(nd))?;
    validate_module(&r_ar.module)?;
    let _ = fids;
    Ok(())
}

#[test]
fn tuples_records_and_all_seven_array_ops_with_nested_fanout() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let mut mb = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let mat_ty = ZirType::Array(Box::new(arr_ty.clone()));
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::Int, arr_ty.clone()]);
    let rec_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::Int)]);
    let sym = interner.intern("agg_all");
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, mat_ty.clone()),
            ParamSpec::typed(None, arr_ty.clone()), // unused array param -> zero-array materialization!
        ],
        true,
        sp,
    )?;
    let (_, i0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        b,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, kx) = mb.emit_const(
        b,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        b,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;

    let (_, a_mk) = mb.emit_prim(
        b,
        PrimOp::ArrayMake,
        &[p[0], p[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_set) = mb.emit_prim(
        b,
        PrimOp::ArraySet,
        &[p[1], i0, p[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_push) = mb.emit_prim(
        b,
        PrimOp::ArrayPush,
        &[a_set, p[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let pop_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);
    let (_, a_pop) = mb.emit_prim(b, PrimOp::ArrayPop, &[a_push], EdgeFact::typed(pop_ty), sp)?;
    let (_, pop_arr) = mb.emit_prim(
        b,
        PrimOp::TupleGet(0),
        &[a_pop],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, pop_el) = mb.emit_prim(
        b,
        PrimOp::TupleGet(1),
        &[a_pop],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, a_cat) = mb.emit_prim(
        b,
        PrimOp::ArrayConcat,
        &[pop_arr, a_mk],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_sl) = mb.emit_prim(
        b,
        PrimOp::ArraySlice,
        &[a_cat, i0, i1],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_get) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[a_sl, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    // 2D nested array fan-out: mat[0][0] + mat[1][0]
    let (_, row0) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[p[2], i0],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, row1) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[p[2], i1],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, m00) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[row0, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, m10) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[row1, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, m_sum) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[m00, m10],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    let (_, tup) = mb.emit_prim(
        b,
        PrimOp::TupleMake,
        &[a_get, i1, row0],
        EdgeFact::typed(tup_ty),
        sp,
    )?;
    let (_, t0) = mb.emit_prim(
        b,
        PrimOp::TupleGet(0),
        &[tup],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, t2) = mb.emit_prim(
        b,
        PrimOp::TupleGet(2),
        &[tup],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, t2_0) = mb.emit_prim(
        b,
        PrimOp::ArrayGet,
        &[t2, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    let (_, rec) = mb.emit_prim(
        b,
        PrimOp::RecordMake,
        &[kx, pop_el, ky, i1],
        EdgeFact::typed(rec_ty.clone()),
        sp,
    )?;
    let (_, rec2) = mb.emit_prim(
        b,
        PrimOp::RecordWith(fx),
        &[rec, t0],
        EdgeFact::typed(rec_ty),
        sp,
    )?;
    let (_, rx) = mb.emit_prim(
        b,
        PrimOp::RecordGet(fx),
        &[rec2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s1) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[rx, m_sum],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s2) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[s1, t2_0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b, &[s2])?;
    mb.set_entry(fid);

    let m = mb.finish();
    let res = vjp_module(&m, &VjpConfig::strict_ieee(nd))?;
    validate_module(&res.module)?;
    assert!(res.stats.fanout_accumulations >= 2);
    let grad_res = gradient_function(&m, fid, &VjpConfig::reals(nd))?;
    validate_module(&grad_res.module)?;
    // Verify unused array param generated an ArrayLen + zero-array Gamma/Theta.
    assert!(
        grad_res
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ArrayLen)))
    );
    Ok(())
}

#[test]
fn purity_port_state_refusals_and_rooted_scoping() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let io = interner.intern("io");
    let read_sym = interner.intern("read");

    // 1. PortCall + State rejection on impure function, while rooted vjp_function on pure sibling SUCCEEDS.
    let mut mb = ModuleBuilder::new();
    let pure_sym = interner.intern("pure_fn");
    let (pf, pb, pp) =
        mb.begin_function(pure_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, sq) = mb.emit_prim(
        pb,
        PrimOp::Mul,
        &[pp[0], pp[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(pb, &[sq])?;

    let imp_sym = interner.intern("impure_fn");
    let (imf, imb, imp) = mb.begin_function(
        imp_sym,
        &[ParamSpec::typed(None, ZirType::State(io))],
        false,
        sp,
    )?;
    let (_, pouts) = mb.emit_port_call(
        imb,
        io,
        PortOp::Read,
        &[imp[0]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(io)),
        ],
        sp,
    )?;
    mb.set_region_results(imb, &[pouts[0], pouts[1]])?;

    // Unreachable kinky function should not pollute pure_fn's cotangent types.
    let kink_sym = interner.intern("unreach_abs");
    let (_kf, kb, kp) =
        mb.begin_function(kink_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    let (_, ka) = mb.emit_prim(kb, PrimOp::Abs, &[kp[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(kb, &[ka])?;
    mb.set_entry(pf);
    let m = mb.finish();

    // Whole-module VJP fails closed on State/PortCall.
    assert!(matches!(
        vjp_module(&m, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::StateTokenNotDifferentiable { .. } | VjpError::ImpurePortCall { .. })
    ));
    // Rooted vjp_function on pure_fn succeeds AND stays unboxed F64!
    let scoped = vjp_function(&m, pf, &VjpConfig::strict_ieee(nd))?;
    validate_module(&scoped.module)?;
    assert_eq!(scoped.cotangent_type_of(pp[0]), Some(&ZirType::F64));

    // Unknown root func error.
    assert!(matches!(
        vjp_function(&m, FuncId(99), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::UnknownRootFunc {
            func: FuncId(99),
            ..
        })
    ));
    assert!(matches!(
        gradient_function(&m, FuncId(99), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::UnknownRootFunc {
            func: FuncId(99),
            ..
        })
    ));

    // Non-pure node output rejected fail-closed.
    let mut np_mb = ModuleBuilder::new();
    let (nf, nb, np) =
        np_mb.begin_function(read_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let mut fact = EdgeFact::typed(ZirType::F64);
    fact.purity = Purity::Impure;
    let (_, nv) = np_mb.emit_prim(nb, PrimOp::Neg, &[np[0]], fact, sp)?;
    np_mb.set_region_results(nb, &[nv])?;
    np_mb.set_entry(nf);
    assert!(matches!(
        vjp_module(&np_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::ImpureNode {
            purity: Purity::Impure,
            ..
        })
    ));

    // Unsupported PrimOp rejected fail-closed.
    let mut u_mb = ModuleBuilder::new();
    let u_sym = interner.intern("unsup");
    let (uf, ub, up) = u_mb.begin_function(
        u_sym,
        &[
            ParamSpec::typed(None, ZirType::Str),
            ParamSpec::typed(None, ZirType::Str),
        ],
        true,
        sp,
    )?;
    let (_, uv) = u_mb.emit_prim(
        ub,
        PrimOp::SeqConcat,
        &[up[0], up[1]],
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    u_mb.set_region_results(ub, &[uv])?;
    u_mb.set_entry(uf);
    assert!(matches!(
        vjp_module(&u_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::UnsupportedPrimOp {
            op: PrimOp::SeqConcat,
            ..
        })
    ));

    // Verify From<JvpError> conversions.
    let conv_err: VjpError = JvpError::UnknownRootFunc {
        func: imf,
        count: 1,
    }
    .into();
    assert!(matches!(conv_err, VjpError::UnknownRootFunc { .. }));
    let _ = VjpTapePolicy::default();
    Ok(())
}

#[test]
fn malformed_record_make_and_zero_checkpoint_budget_errors() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    // Odd RecordMake inputs rejected.
    let mut mb = ModuleBuilder::new();
    let s = interner.intern("bad_rec");
    let (f, b, p) = mb.begin_function(s, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, r) = mb.emit_prim(
        b,
        PrimOp::RecordMake,
        &[p[0]],
        EdgeFact::typed(ZirType::Record(vec![])),
        sp,
    )?;
    mb.set_region_results(b, &[r])?;
    mb.set_entry(f);
    assert!(matches!(
        vjp_module(&mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(
            VjpError::InvalidZir(zed_zir::ZirError::ArityMismatch { .. })
                | VjpError::MalformedOperand { .. }
        )
    ));

    // Non-atom RecordMake key rejected.
    let mut mb2 = ModuleBuilder::new();
    let s2 = interner.intern("bad_rec_key");
    let (f2, b2, p2) = mb2.begin_function(
        s2,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, r2) = mb2.emit_prim(
        b2,
        PrimOp::RecordMake,
        &[p2[0], p2[1]],
        EdgeFact::typed(ZirType::Record(vec![(s2, ZirType::F64)])),
        sp,
    )?;
    mb2.set_region_results(b2, &[r2])?;
    mb2.set_entry(f2);
    assert!(matches!(
        vjp_module(&mb2.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::MalformedOperand { .. })
    ));

    // Zero checkpoint budget rejected.
    let mut ok_mb = ModuleBuilder::new();
    let s3 = interner.intern("ok");
    let (f3, b3, p3) =
        ok_mb.begin_function(s3, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    ok_mb.set_region_results(b3, &[p3[0]])?;
    ok_mb.set_entry(f3);
    let bad_cfg = VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
        max_slots: 0,
        step_hint: None,
    });
    assert!(matches!(
        vjp_module(&ok_mb.finish(), &bad_cfg),
        Err(VjpError::InvalidCheckpointBudget { max_slots: 0 })
    ));
    Ok(())
}
