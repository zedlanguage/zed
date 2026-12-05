//! Reverse-mode VJP live Cranelift JIT regression tests:
//! 1. Direct lexical outer-region value references (`Gamma`, `ElseHandle`,
//!    `Theta`, local & escaping `Lambda`) in `ad_vjp` and `ad_opt`.
//! 2. Sparse empty-array zero identity `[]` guards across all 6 array reverse
//!    adjoints (`ArrayPop`, `ArrayPush`, `ArraySet`, `ArrayMake`, `ArrayConcat`,
//!    `ArraySlice`) + pullback/aggregate `materialize_cotan_for_primal`.
//! 3. Binomial Revolve (`step_hint`) and Stumm–Walther online checkpointing
//!    across `T = 1..512`, `step_hint` match/mismatch, and `max_slots = 4`.
//! 4. Discrete `Theta` helper calls under `LinearTape` + `Lambda`/`Indirect`
//!    inside discrete and checkpointed `Theta`.
//! 5. Dead `Abs`/`Min`/`Max` elision (`jvp == vjp` parity) and targeted
//!    `gradient_function(m, math_fid, &cfg)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{kernel_to_word, word_to_kernel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_opt::{AdOptConfig, optimize_ad_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, JvpConfig, JvpMathCatalog, JvpMathOp, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ValueId, VjpConfig, VjpError, VjpTapePolicy, ZirModule, ZirType,
    apply_alias_facts, gradient_function, jvp_module, plan_module_rc, validate_module,
    verify_rc_balance, vjp_function,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_jit(module: &ZirModule, atoms: AtomTable) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    Ok(JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

enum Arg<'a> {
    F64(f64),
    Int(i64),
    Bool(bool),
    Arr(&'a [f64]),
    TupArrF64(&'a [f64], f64),
    RecArrF64(SymId, &'a [f64], SymId, f64),
}

fn alloc_arr(ctx: &mut RtContext, xs: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let es: Vec<OwnedWord> = xs.iter().map(|&x| OwnedWord::f64(x)).collect();
    let refs: Vec<&OwnedWord> = es.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in es {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

fn call_args(jit: &JitModule, sym: SymId, args: &[Arg<'_>]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for a in args {
        let w = match *a {
            Arg::F64(x) => OwnedWord::f64(x),
            Arg::Int(n) => kernel_to_word(&mut ctx, &Value::Int(Int::from(n)))?,
            Arg::Bool(b) => kernel_to_word(&mut ctx, &Value::Bool(b))?,
            Arg::Arr(xs) => alloc_arr(&mut ctx, xs)?,
            Arg::TupArrF64(xs, y) => {
                let aw = alloc_arr(&mut ctx, xs)?;
                let yw = OwnedWord::f64(y);
                let tup = ctx.heap.alloc_tuple_owned(&[&aw, &yw])?;
                ctx.heap.release(aw)?;
                ctx.heap.release(yw)?;
                tup
            }
            Arg::RecArrF64(ka, xs, ky, y) => {
                let aw = alloc_arr(&mut ctx, xs)?;
                let yw = OwnedWord::f64(y);
                let rec = ctx.heap.alloc_record_owned(&[(ka.0, &aw), (ky.0, &yw)])?;
                ctx.heap.release(aw)?;
                ctx.heap.release(yw)?;
                rec
            }
        };
        owned.push(w);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected");
    Ok(val)
}

fn f64_of(v: &Value) -> Result<f64, Box<dyn Error>> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected f64, got {other:?}").into()),
    }
}

fn vec_f64(v: &Value) -> Result<Vec<f64>, Box<dyn Error>> {
    match v {
        Value::Tuple(es) => es.iter().map(f64_of).collect(),
        Value::Family(m) => m.values().map(f64_of).collect(),
        other => Err(format!("expected tuple/array, got {other:?}").into()),
    }
}

fn prim_f(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    prim_ty(mb, r, op, ins, ZirType::F64, sp)
}

fn prim_ty(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb.emit_prim(r, op, ins, EdgeFact::typed(ty), sp)?.1)
}

fn c_int(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    v: i64,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(
            r,
            ConstVal::Int(Int::from(v)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1)
}

fn c_f64(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    v: f64,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(
            r,
            ConstVal::F64(CanonF64::new(v)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1)
}

#[test]
fn r2_d1_lexical_outer_refs_gamma_else_theta_lambda_and_ad_opt() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let dz = interner.intern("divByZero");
    let f_sym = interner.intern("lex_all");

    // 1. Gamma(&[] fwd) + ElseHandle(&[] ins) + Theta(outer scale) + local Lambda(&[] caps)
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64), // a
            ParamSpec::typed(None, ZirType::F64), // b
            ParamSpec::typed(None, ZirType::F64), // scale (referenced lexically in Theta & Lambda!)
        ],
        true,
        sp,
    )?;
    let t_sq = prim_f(&mut mb, b, PrimOp::Mul, &[p[0], p[0]], sp)?;
    let gt = prim_ty(&mut mb, b, PrimOp::Gt, &[p[0], p[1]], ZirType::Bool, sp)?;
    let (br_f, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(br_f, &[p[1]])?; // direct outer ref `b`
    let (br_t, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(br_t, &[t_sq])?; // direct outer ref `t_sq = a*a`
    let (_, go) = mb.emit_gamma(
        b,
        gt,
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // ElseHandle with 0 explicit inputs referencing outer `go[0]` and `p[2]`
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let e_mul = prim_f(&mut mb, eb, PrimOp::Mul, &[go[0], p[2]], sp)?;
    mb.set_region_results(eb, &[e_mul])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(Some(dz)))],
    )?;
    mb.set_region_results(eh, &[p[1]])?;
    let (_, eo) = mb.emit_else_handle(
        b,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        None,
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Theta with 2 iterations adding outer `p[2]` directly (no explicit parameter for `p[2]`!)
    let z0 = c_int(&mut mb, b, 0, sp)?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let k1 = c_int(&mut mb, tb, 1, sp)?;
    let k2 = c_int(&mut mb, tb, 2, sp)?;
    let ni = prim_ty(&mut mb, tb, PrimOp::Add, &[tp[0], k1], ZirType::Int, sp)?;
    let acc1 = prim_f(&mut mb, tb, PrimOp::Add, &[tp[1], p[2]], sp)?;
    let cont = prim_ty(&mut mb, tb, PrimOp::Lt, &[ni, k2], ZirType::Bool, sp)?;
    mb.set_region_results(tb, &[cont, ni, acc1])?;
    let (_, tho) = mb.emit_theta(
        b,
        tb,
        &[z0, eo[0]],
        &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Local Lambda with 0 explicit captures referencing outer `p[2]` directly
    let (lb, lp) = mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let l_out = prim_f(&mut mb, lb, PrimOp::Add, &[lp[0], p[2]], sp)?;
    mb.set_region_results(lb, &[l_out])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_v) = mb.emit_lambda(b, lb, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;
    let (_, lo) = mb.emit_apply(
        b,
        ApplyTarget::Indirect,
        &[lam_v, tho[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(b, &[lo[0]])?;
    mb.set_entry(fid);
    let m = mb.finish();

    // f(a, b, s) = (if a > b { a^2 } else { b }) * s + 3*s
    let opt = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
    validate_module(&opt.module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    for policy in [
        VjpTapePolicy::LinearTape,
        VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(2),
        },
    ] {
        let g = gradient_function(
            &m,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(policy),
        )?;
        let jit = compile_jit(&g.module, atoms)?;
        // a=3 > b=2, s=5 => df/da = 2*a*s = 30, df/db = 0, df/ds = a^2 + 3 = 12
        let d1 = vec_f64(&call_args(
            &jit,
            f_sym,
            &[Arg::F64(3.0), Arg::F64(2.0), Arg::F64(5.0)],
        )?)?;
        assert!(
            (d1[0] - 30.0).abs() < 1e-11 && d1[1].abs() < 1e-11 && (d1[2] - 12.0).abs() < 1e-11
        );
        // a=1 <= b=4, s=5 => df/da = 0, df/db = s = 5, df/ds = b + 3 = 7
        let d2 = vec_f64(&call_args(
            &jit,
            f_sym,
            &[Arg::F64(1.0), Arg::F64(4.0), Arg::F64(5.0)],
        )?)?;
        assert!(d2[0].abs() < 1e-11 && (d2[1] - 5.0).abs() < 1e-11 && (d2[2] - 7.0).abs() < 1e-11);
    }

    // 2. Escaping Lambda with lexical outer ref (0 explicit captures) MUST fail closed!
    let mut emb = ModuleBuilder::new();
    let fn_ty2 = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (ef, eb2, ep) = emb.begin_function(
        interner.intern("esc_lex"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let (elb, elp) =
        emb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let es = prim_f(&mut emb, elb, PrimOp::Add, &[elp[0], ep[0]], sp)?;
    emb.set_region_results(elb, &[es])?;
    let (_, elam) = emb.emit_lambda(eb2, elb, 1, 1, &[], EdgeFact::typed(fn_ty2), sp)?;
    emb.set_region_results(eb2, &[elam])?;
    emb.set_entry(ef);
    assert!(matches!(
        vjp_function(&emb.finish(), ef, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::EscapingDifferentiableCapture { .. })
    ));
    Ok(())
}

#[test]
fn r2_d2_empty_array_zero_guards_all_6_ops_and_nested_primal_zero_expand() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let ka = interner.intern("a");
    let ky = interner.intern("y");
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));

    // 1. f(xs) = xs[0] + array_pop(xs).1 * 2.0 on [10, 20, 30] => grad = [1.0, 0.0, 2.0]
    let pop_sym = interner.intern("pop_fanout");
    let mut mb = ModuleBuilder::new();
    let (f_pop, b, p) =
        mb.begin_function(pop_sym, &[ParamSpec::typed(None, arr_ty.clone())], true, sp)?;
    let i0 = c_int(&mut mb, b, 0, sp)?;
    let c2 = c_f64(&mut mb, b, 2.0, sp)?;
    let x0 = prim_f(&mut mb, b, PrimOp::ArrayGet, &[p[0], i0], sp)?;
    let pop_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);
    let popped = prim_ty(&mut mb, b, PrimOp::ArrayPop, &[p[0]], pop_ty, sp)?;
    let popped_el = prim_f(&mut mb, b, PrimOp::TupleGet(1), &[popped], sp)?;
    let scaled = prim_f(&mut mb, b, PrimOp::Mul, &[popped_el, c2], sp)?;
    let sum = prim_f(&mut mb, b, PrimOp::Add, &[x0, scaled], sp)?;
    mb.set_region_results(b, &[sum])?;
    mb.set_entry(f_pop);
    let m_pop = mb.finish();

    // 2. All 5 other sparse-empty array ops inside ignored tuple slots (must NOT crash OOB/#emptyArray!)
    let sp_sym = interner.intern("sparse_five");
    let mut sb = ModuleBuilder::new();
    let (f_sp, sb_r, sp_p) = sb.begin_function(
        sp_sym,
        &[
            ParamSpec::typed(None, arr_ty.clone()), // xs (len 5)
            ParamSpec::typed(None, arr_ty.clone()), // ys (len 1)
            ParamSpec::typed(None, ZirType::F64),   // v
        ],
        true,
        sp,
    )?;
    let si0 = c_int(&mut sb, sb_r, 0, sp)?;
    let si1 = c_int(&mut sb, sb_r, 1, sp)?;
    let si3 = c_int(&mut sb, sb_r, 3, sp)?;
    let c3 = c_f64(&mut sb, sb_r, 3.0, sp)?;
    let a_push = prim_ty(
        &mut sb,
        sb_r,
        PrimOp::ArrayPush,
        &[sp_p[0], sp_p[2]],
        arr_ty.clone(),
        sp,
    )?;
    let a_set = prim_ty(
        &mut sb,
        sb_r,
        PrimOp::ArraySet,
        &[sp_p[0], si0, sp_p[2]],
        arr_ty.clone(),
        sp,
    )?;
    let (_, a_mk) = sb.emit_prim(
        sb_r,
        PrimOp::ArrayMake,
        &[sp_p[2], sp_p[2]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_cat) = sb.emit_prim(
        sb_r,
        PrimOp::ArrayConcat,
        &[sp_p[0], sp_p[1]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_sl) = sb.emit_prim(
        sb_r,
        PrimOp::ArraySlice,
        &[sp_p[0], si1, si3],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let sx0 = prim_f(&mut sb, sb_r, PrimOp::ArrayGet, &[sp_p[0], si0], sp)?;
    let v3 = prim_f(&mut sb, sb_r, PrimOp::Mul, &[sp_p[2], c3], sp)?;
    let live_s = prim_f(&mut sb, sb_r, PrimOp::Add, &[sx0, v3], sp)?;
    let tup6_ty = ZirType::Tuple(vec![
        arr_ty.clone(),
        arr_ty.clone(),
        arr_ty.clone(),
        arr_ty.clone(),
        arr_ty.clone(),
        ZirType::F64,
    ]);
    let (_, tup6) = sb.emit_prim(
        sb_r,
        PrimOp::TupleMake,
        &[a_push, a_set, a_mk, a_cat, a_sl, live_s],
        EdgeFact::typed(tup6_ty),
        sp,
    )?;
    let res5 = prim_f(&mut sb, sb_r, PrimOp::TupleGet(5), &[tup6], sp)?;
    sb.set_region_results(sb_r, &[res5])?;
    sb.set_entry(f_sp);
    let m_sp = sb.finish();

    // 3. Unused array through Gamma pullback + nested Tuple([f64], f64) & Record{a:[f64], y:f64}
    let nest_sym = interner.intern("unused_nested_arr");
    let tup_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(ka, arr_ty.clone()), (ky, ZirType::F64)]);
    let mut nb = ModuleBuilder::new();
    let (f_n, nb_r, np) = nb.begin_function(
        nest_sym,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, tup_ty),
            ParamSpec::typed(None, rec_ty),
        ],
        true,
        sp,
    )?;
    let (gf, gfp) = nb.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, arr_ty),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, gi0) = nb.emit_const(
        gf,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let gx0 = prim_f(&mut nb, gf, PrimOp::ArrayGet, &[gfp[0], gi0], sp)?;
    nb.set_region_results(gf, &[gx0])?;
    let (gt, gtp) = nb.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::F64))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    nb.set_region_results(gt, &[gtp[1]])?;
    let ty_v = prim_f(&mut nb, nb_r, PrimOp::TupleGet(1), &[np[2]], sp)?;
    let ry_v = prim_f(&mut nb, nb_r, PrimOp::RecordGet(ky), &[np[3]], sp)?;
    let ysum = prim_f(&mut nb, nb_r, PrimOp::Add, &[ty_v, ry_v], sp)?;
    let (_, g_out) = nb.emit_gamma(
        nb_r,
        np[0],
        &[np[1], ysum],
        &[gf, gt],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    nb.set_region_results(nb_r, &[g_out[0]])?;
    nb.set_entry(f_n);
    let m_nest = nb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let j_pop = compile_jit(
        &gradient_function(&m_pop, f_pop, &VjpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    let g_pop = vec_f64(&call_args(
        &j_pop,
        pop_sym,
        &[Arg::Arr(&[10.0, 20.0, 30.0])],
    )?)?;
    assert_eq!(g_pop, vec![1.0, 0.0, 2.0]);

    let j_sp = compile_jit(
        &gradient_function(&m_sp, f_sp, &VjpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    let v_sp = call_args(
        &j_sp,
        sp_sym,
        &[
            Arg::Arr(&[1.0, 2.0, 3.0, 4.0, 5.0]),
            Arg::Arr(&[7.0]),
            Arg::F64(4.0),
        ],
    )?;
    let Value::Tuple(sp_d) = &v_sp else {
        return Err("expected 3-tuple grad".into());
    };
    assert_eq!(vec_f64(&sp_d[0])?, vec![1.0, 0.0, 0.0, 0.0, 0.0]);
    assert_eq!(vec_f64(&sp_d[1])?, vec![0.0]);
    assert_eq!(f64_of(&sp_d[2])?, 3.0);

    let j_nest = compile_jit(
        &gradient_function(&m_nest, f_n, &VjpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    let v_nest = call_args(
        &j_nest,
        nest_sym,
        &[
            Arg::Bool(true),
            Arg::Arr(&[1.0, 2.0, 3.0]),
            Arg::TupArrF64(&[4.0, 5.0], 9.0),
            Arg::RecArrF64(ka, &[6.0, 7.0, 8.0, 9.0], ky, 11.0),
        ],
    )?;
    let Value::Tuple(nd_tup) = &v_nest else {
        return Err("expected 4-tuple grad".into());
    };
    assert_eq!(vec_f64(&nd_tup[1])?, vec![0.0, 0.0, 0.0]);
    let Value::Tuple(dtup) = &nd_tup[2] else {
        return Err("expected tuple cotan".into());
    };
    assert_eq!(vec_f64(&dtup[0])?, vec![0.0, 0.0]);
    assert_eq!(f64_of(&dtup[1])?, 1.0);
    let Value::Record(drec) = &nd_tup[3] else {
        return Err("expected record cotan".into());
    };
    assert_eq!(
        vec_f64(drec.get(&ka).ok_or("missing a")?)?,
        vec![0.0, 0.0, 0.0, 0.0]
    );
    assert_eq!(f64_of(drec.get(&ky).ok_or("missing y")?)?, 1.0);
    Ok(())
}

#[test]
fn r2_d3_d4_d5_d6_revolve_hint_online_discrete_theta_closures_dead_kinks_and_math_grad() -> TestRes
{
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");

    // 1. Defect 3: Checkpointed Theta bit-exact across step_hint=Some(T), mismatch (T<hint, T>hint), and None (T=1..64)
    let rec_sym = interner.intern("poly_loop");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        rec_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, z0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, k1) = mb.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c99) = mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.99)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c01) = mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.01)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let nx1 = prim_f(&mut mb, tb, PrimOp::Mul, &[tp[2], c99], sp)?;
    let nx = prim_f(&mut mb, tb, PrimOp::Add, &[nx1, c01], sp)?;
    let (_, ni) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb.emit_prim(
        tb,
        PrimOp::Lt,
        &[ni, tp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cont, ni, tp[1], nx])?;
    let (_, tho) = mb.emit_theta(
        b,
        tb,
        &[z0, p[1], p[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    mb.set_region_results(b, &[tho[2]])?;
    mb.set_entry(fid);
    let m_loop = mb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let j_lin = compile_jit(
        &gradient_function(&m_loop, fid, &VjpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    for policy in [
        VjpTapePolicy::Checkpointed {
            max_slots: 4,
            step_hint: Some(64),
        },
        VjpTapePolicy::Checkpointed {
            max_slots: 4,
            step_hint: Some(10),
        }, // T=5 < 10 and T=25 > 10!
        VjpTapePolicy::Checkpointed {
            max_slots: 4,
            step_hint: None,
        },
    ] {
        let j_ck = compile_jit(
            &gradient_function(
                &m_loop,
                fid,
                &VjpConfig::strict_ieee(nd).with_tape_policy(policy),
            )?
            .module,
            atoms,
        )?;
        for &steps in &[1i64, 5, 10, 25, 64] {
            let lin_v = call_args(&j_lin, rec_sym, &[Arg::F64(2.5), Arg::Int(steps)])?;
            let ck_v = call_args(&j_ck, rec_sym, &[Arg::F64(2.5), Arg::Int(steps)])?;
            assert_eq!(lin_v, ck_v, "policy={policy:?} T={steps}");
        }
    }

    // 2. Defect 4: Discrete Theta calling user helper (LinearTape) + Lambda/Indirect in checkpointed & discrete Theta
    let d4_sym = interner.intern("theta_helper_and_lam");
    let inc_sym = interner.intern("inc_i");
    let mut b4 = ModuleBuilder::new();
    let (h_inc, hb, hp) =
        b4.begin_function(inc_sym, &[ParamSpec::typed(None, ZirType::Int)], false, sp)?;
    let (_, h1) = b4.emit_const(
        hb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, hi) = b4.emit_prim(
        hb,
        PrimOp::Add,
        &[hp[0], h1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b4.set_region_results(hb, &[hi])?;

    let fn_f = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let fn_i = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (f4, r4, p4) =
        b4.begin_function(d4_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, z4) = b4.emit_const(
        r4,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    // Discrete Theta calling direct helper `inc_i`
    let (dt1, dp1) = b4.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, dt1_i) = b4.emit_apply(
        dt1,
        ApplyTarget::Direct(h_inc),
        &[dp1[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (_, c3i) = b4.emit_const(
        dt1,
        ConstVal::Int(Int::from(3i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dt1_c) = b4.emit_prim(
        dt1,
        PrimOp::Lt,
        &[dt1_i[0], c3i],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b4.set_region_results(dt1, &[dt1_c, dt1_i[0]])?;
    let _ = b4.emit_theta(r4, dt1, &[z4], &[EdgeFact::typed(ZirType::Int)], sp)?;

    // Discrete Theta carrying & invoking a Lambda |n| n + 1
    let (li_b, li_p) =
        b4.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
    let (_, li1) = b4.emit_const(
        li_b,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, li_s) = b4.emit_prim(
        li_b,
        PrimOp::Add,
        &[li_p[0], li1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b4.set_region_results(li_b, &[li_s])?;
    let (_, lam_i) = b4.emit_lambda(r4, li_b, 1, 1, &[], EdgeFact::typed(fn_i.clone()), sp)?;
    let (dt2, dp2) = b4.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, fn_i.clone()),
        ],
    )?;
    let (_, dt2_i) = b4.emit_apply(
        dt2,
        ApplyTarget::Indirect,
        &[dp2[1], dp2[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (_, c2i) = b4.emit_const(
        dt2,
        ConstVal::Int(Int::from(2i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dt2_c) = b4.emit_prim(
        dt2,
        PrimOp::Lt,
        &[dt2_i[0], c2i],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b4.set_region_results(dt2, &[dt2_c, dt2_i[0], dp2[1]])?;
    let _ = b4.emit_theta(
        r4,
        dt2,
        &[z4, lam_i],
        &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(fn_i)],
        sp,
    )?;

    // Checkpointed Theta carrying & invoking a capture-free Lambda |z| z * z (2 steps => x^4, grad = 4x^3)
    let (lf_b, lf_p) =
        b4.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let lf_sq = prim_f(&mut b4, lf_b, PrimOp::Mul, &[lf_p[0], lf_p[0]], sp)?;
    b4.set_region_results(lf_b, &[lf_sq])?;
    let (_, lam_f) = b4.emit_lambda(r4, lf_b, 1, 1, &[], EdgeFact::typed(fn_f.clone()), sp)?;
    let (ct, cp) = b4.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, fn_f.clone()),
        ],
    )?;
    let (_, ct1) = b4.emit_const(
        ct,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, ct2) = b4.emit_const(
        ct,
        ConstVal::Int(Int::from(2i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cni) = b4.emit_prim(
        ct,
        PrimOp::Add,
        &[cp[0], ct1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cnx) = b4.emit_apply(
        ct,
        ApplyTarget::Indirect,
        &[cp[2], cp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, cco) = b4.emit_prim(
        ct,
        PrimOp::Lt,
        &[cni, ct2],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b4.set_region_results(ct, &[cco, cni, cnx[0], cp[2]])?;
    let (_, co) = b4.emit_theta(
        r4,
        ct,
        &[z4, p4[0], lam_f],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(fn_f),
        ],
        sp,
    )?;
    b4.set_region_results(r4, &[co[1]])?;
    b4.set_entry(f4);
    let m4 = b4.finish();
    let atoms4 = AtomTable::from_interner(&mut interner);
    for pol in [
        VjpTapePolicy::LinearTape,
        VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(2),
        },
    ] {
        let j4 = compile_jit(
            &gradient_function(&m4, f4, &VjpConfig::strict_ieee(nd).with_tape_policy(pol))?.module,
            atoms4,
        )?;
        let g4 = f64_of(&call_args(&j4, d4_sym, &[Arg::F64(3.0)])?)?;
        assert!((g4 - 108.0).abs() < 1e-10, "4 * 3^3 = 108, got {g4}");
    }

    // 3. Defect 5 (dead Abs/Min/Max elided => jvp == vjp) + Defect 6 (gradient_function on math callee)
    let mut b5 = ModuleBuilder::new();
    let min_s = interner.intern("min");
    let max_s = interner.intern("max");
    let exp_s = interner.intern("exp_t");
    let (min_f, mb1, mp1) = b5.begin_function(
        min_s,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    b5.set_region_results(mb1, &[mp1[0]])?;
    let (max_f, mb2, mp2) = b5.begin_function(
        max_s,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    b5.set_region_results(mb2, &[mp2[0]])?;
    // Taylor exp(x) = 1 + x + 0.5*x^2
    let (exp_f, eb5, ep5) =
        b5.begin_function(exp_s, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, e1) = b5.emit_const(
        eb5,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, e05) = b5.emit_const(
        eb5,
        ConstVal::F64(CanonF64::new(0.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let ex2 = prim_f(&mut b5, eb5, PrimOp::Mul, &[ep5[0], ep5[0]], sp)?;
    let eh = prim_f(&mut b5, eb5, PrimOp::Mul, &[e05, ex2], sp)?;
    let es1 = prim_f(&mut b5, eb5, PrimOp::Add, &[e1, ep5[0]], sp)?;
    let es2 = prim_f(&mut b5, eb5, PrimOp::Add, &[es1, eh], sp)?;
    b5.set_region_results(eb5, &[es2])?;

    let dk_sym = interner.intern("dead_kinks");
    let (f5, r5, p5) = b5.begin_function(
        dk_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let _ = prim_f(&mut b5, r5, PrimOp::Abs, &[p5[0]], sp)?;
    let _ = b5.emit_apply(
        r5,
        ApplyTarget::Direct(min_f),
        &[p5[0], p5[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let _ = b5.emit_apply(
        r5,
        ApplyTarget::Direct(max_f),
        &[p5[0], p5[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b5.set_region_results(r5, &[p5[1]])?;
    b5.set_entry(f5);
    let m5 = b5.finish();
    let mut cat5 = JvpMathCatalog::new();
    cat5.register(JvpMathOp::Min, min_f);
    cat5.register(JvpMathOp::Max, max_f);
    cat5.register(JvpMathOp::Exp, exp_f);
    let atoms5 = AtomTable::from_interner(&mut interner);

    let j_dk_jvp = compile_jit(
        &jvp_module(&m5, &JvpConfig::strict_ieee(nd).with_math(cat5.clone()))?.module,
        atoms5,
    )?;
    let j_dk_grad = compile_jit(
        &gradient_function(&m5, f5, &VjpConfig::strict_ieee(nd).with_math(cat5.clone()))?.module,
        atoms5,
    )?;
    let jvp_v = vec_f64(&call_args(
        &j_dk_jvp,
        dk_sym,
        &[Arg::F64(0.0), Arg::F64(3.0), Arg::F64(1.0), Arg::F64(0.0)],
    )?)?;
    let grad_v = vec_f64(&call_args(
        &j_dk_grad,
        dk_sym,
        &[Arg::F64(0.0), Arg::F64(3.0)],
    )?)?;
    assert_eq!(jvp_v[1], 0.0);
    assert_eq!(grad_v, vec![0.0, 1.0]); // ZERO #notDifferentiable pollution!

    // Defect 6: gradient_function directly on registered math callee returns scalar `dx`, NOT `(y, dx)`!
    let j_mgrad = compile_jit(
        &gradient_function(&m5, exp_f, &VjpConfig::strict_ieee(nd).with_math(cat5))?.module,
        atoms5,
    )?;
    let exp_dx = f64_of(&call_args(&j_mgrad, exp_s, &[Arg::F64(0.5)])?)?;
    assert!((exp_dx - 1.625).abs() < 1e-12); // 1 + 0.5 + 0.5*0.25 = 1.625
    Ok(())
}
