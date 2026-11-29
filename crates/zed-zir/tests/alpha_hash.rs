//! α-invariance tests: binder renaming, independent-def reordering, and interner shifting.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, alpha_hash_func, alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_pair_module(
    interner: &mut Interner,
    swap_funcs: bool,
    swap_consts: bool,
    rename_binders: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let n_add = interner.intern(if rename_binders {
        "alpha_fn"
    } else {
        "add_one"
    });
    let n_main = interner.intern(if rename_binders { "beta_fn" } else { "main" });
    let p_a = interner.intern(if rename_binders { "u" } else { "x" });
    let p_b = interner.intern(if rename_binders { "v" } else { "y" });
    let int_f = EdgeFact::typed(ZirType::Int);

    let (r_add, pa) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::named(p_a, int_f.clone())],
    )?;
    let (_, v_one) = b.emit_const(r_add, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, v_inc) = b.emit_prim(r_add, PrimOp::Add, &[pa[0], v_one], int_f.clone(), span)?;
    b.set_region_results(r_add, &[v_inc])?;

    let (r_main, pm) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::named(p_b, int_f.clone())],
    )?;

    let (fid_add, fid_main) = if swap_funcs {
        let fm = b.add_function(n_main, r_main, true, span)?;
        let fa = b.add_function(n_add, r_add, false, span)?;
        (fa, fm)
    } else {
        let fa = b.add_function(n_add, r_add, false, span)?;
        let fm = b.add_function(n_main, r_main, true, span)?;
        (fa, fm)
    };
    b.set_entry(fid_main);

    let (v10, v20) = if swap_consts {
        let (_, b20) = b.emit_const(r_main, ConstVal::Int(Int::from(20)), int_f.clone(), span)?;
        let (_, a10) = b.emit_const(r_main, ConstVal::Int(Int::from(10)), int_f.clone(), span)?;
        (a10, b20)
    } else {
        let (_, a10) = b.emit_const(r_main, ConstVal::Int(Int::from(10)), int_f.clone(), span)?;
        let (_, b20) = b.emit_const(r_main, ConstVal::Int(Int::from(20)), int_f.clone(), span)?;
        (a10, b20)
    };
    let bf = EdgeFact::typed(ZirType::Bool);
    if swap_consts {
        let _ = b.emit_const(r_main, ConstVal::Bool(false), bf.clone(), span)?;
        let _ = b.emit_const(r_main, ConstVal::Bool(true), bf, span)?;
    } else {
        let _ = b.emit_const(r_main, ConstVal::Bool(true), bf.clone(), span)?;
        let _ = b.emit_const(r_main, ConstVal::Bool(false), bf, span)?;
    }

    let (_, sum) = b.emit_prim(r_main, PrimOp::Add, &[v10, v20], int_f.clone(), span)?;
    let (_, called) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(fid_add),
        &[pm[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, total) = b.emit_prim(r_main, PrimOp::Mul, &[sum, called[0]], int_f, span)?;
    b.set_region_results(r_main, &[total])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn alpha_hash_invariant_under_renaming_reordering_and_interner_shift() -> TestRes {
    let mut i1 = Interner::new();
    let m1 = build_pair_module(&mut i1, false, false, false)?;

    let mut i2 = Interner::new();
    for k in 0..17 {
        let _ = i2.intern(&format!("noise_{k}"));
    }
    let m2 = build_pair_module(&mut i2, true, true, true)?;

    let h1 = alpha_hash_module(&m1, &i1)?;
    let h2 = alpha_hash_module(&m2, &i2)?;
    assert_eq!(h1, h2);
    assert_eq!(
        alpha_hash_func(&m1, FuncId(1), &i1)?,
        alpha_hash_func(&m2, FuncId(0), &i2)?
    );
    let body1 = m1.funcs.get(FuncId(1)).ok_or("f1")?.body;
    let body2 = m2.funcs.get(FuncId(0)).ok_or("f0")?.body;
    assert_eq!(
        alpha_hash_region(&m1, body1, &i1)?,
        alpha_hash_region(&m2, body2, &i2)?
    );

    let mut m_perm = m1.clone();
    m_perm
        .regions
        .get_mut(body1)
        .ok_or("body1")?
        .nodes
        .reverse();
    validate_module(&m_perm)?;
    assert_eq!(alpha_hash_module(&m_perm, &i1)?, h1);
    Ok(())
}

fn build_else_module(
    interner: &mut Interner,
    swap_arms: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let a_div = interner.intern("divByZero");
    let a_oob = interner.intern("outOfBounds");
    let f_name = interner.intern(if swap_arms { "g" } else { "f" });
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) =
        b.begin_function(f_name, &[ParamSpec::typed(None, ZirType::Int)], true, span)?;
    b.set_entry(fid);
    let (r_body, pb) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(r_body, &[pb[0]])?;

    let h_params = [
        ParamSpec::typed(None, ZirType::Atom(None)),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (r_h1, _) = b.create_region(RegionKind::ElseHandler, &h_params)?;
    let (_, c1) = b.emit_const(r_h1, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(r_h1, &[c1])?;

    let (r_h2, _) = b.create_region(RegionKind::ElseHandler, &h_params)?;
    let (_, c2) = b.emit_const(r_h2, ConstVal::Int(Int::from(2)), int_f.clone(), span)?;
    b.set_region_results(r_h2, &[c2])?;

    let arms = if swap_arms {
        [
            ElseArm {
                atom: a_oob,
                handler: r_h2,
            },
            ElseArm {
                atom: a_div,
                handler: r_h1,
            },
        ]
    } else {
        [
            ElseArm {
                atom: a_div,
                handler: r_h1,
            },
            ElseArm {
                atom: a_oob,
                handler: r_h2,
            },
        ]
    };
    let (_, outs) = b.emit_else_handle(r0, r_body, &arms, None, &[p0[0]], &[int_f], span)?;
    b.set_region_results(r0, &[outs[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn alpha_hash_invariant_for_else_arms() -> TestRes {
    let mut interner = Interner::new();
    let e1 = build_else_module(&mut interner, false)?;
    let e2 = build_else_module(&mut interner, true)?;
    assert_eq!(
        alpha_hash_module(&e1, &interner)?,
        alpha_hash_module(&e2, &interner)?
    );
    Ok(())
}
