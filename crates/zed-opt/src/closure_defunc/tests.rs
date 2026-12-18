//! Targeted unit tests for `closure_defunc`: monomorphic private helper
//! specialization, multi-capture scalar unboxing, `Gamma` tagged-switch
//! forwarding across `Theta`/`Gamma`/`ElseHandle`/`Lambda`, multi-closure
//! `Gamma` outputs, `LoadParam` factory captures, and safety guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

use super::{ClosureDefuncConfig, defunctionalize_known_closures};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_fn_int_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn f_fn_f64_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    })
}

fn count_indirect_and_lambdas(m: &ZirModule) -> (usize, usize) {
    let mut indirect = 0usize;
    let mut lambdas = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        if matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect
            }
        ) {
            indirect += 1;
        }
        if matches!(n.kind, NodeKind::Lambda { .. }) {
            lambdas += 1;
        }
    }
    (indirect, lambdas)
}

#[test]
fn monomorphic_private_helper_fold_with_int_f64_captures_eliminates_lambda() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let k = it.intern("k");
    let scale = it.intern("scale");
    let f_sym = it.intern("f");
    let n_sym = it.intern("n");

    // Private helper: fold_loop(n: int, f: (f64) -> f64) -> f64
    let (f_helper, r_helper, p_helper) = b.begin_function(
        it.intern("fold_loop"),
        &[
            ParamSpec {
                name: Some(n_sym),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(f_sym),
                fact: f_fn_f64_f64(),
            },
        ],
        false,
        sp(),
    )?;
    let (_, z_i) = b.emit_const(r_helper, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, z_f) = b.emit_const(
        r_helper,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        f_f64(),
        sp(),
    )?;
    let (r_theta, p_theta) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_f64(),
            },
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_fn_f64_f64(),
            },
        ],
    )?;
    let (_, one_i) = b.emit_const(r_theta, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(r_theta, PrimOp::Add, &[p_theta[0], one_i], f_int(), sp())?;
    let (_, call_out) = b.emit_apply(
        r_theta,
        ApplyTarget::Indirect,
        &[p_theta[3], p_theta[1]],
        &[f_f64()],
        sp(),
    )?;
    let (_, cond) = b.emit_prim(r_theta, PrimOp::Lt, &[next_i, p_theta[2]], f_bool(), sp())?;
    b.set_region_results(
        r_theta,
        &[cond, next_i, call_out[0], p_theta[2], p_theta[3]],
    )?;
    let (_, theta_out) = b.emit_theta(
        r_helper,
        r_theta,
        &[z_i, z_f, p_helper[0], p_helper[1]],
        &[f_int(), f_f64(), f_int(), f_fn_f64_f64()],
        sp(),
    )?;
    b.set_region_results(r_helper, &[theta_out[1]])?;

    // Exported caller: run(n: int, k: int, scale: f64) -> f64
    let (f_main, r_main, p_main) = b.begin_function(
        it.intern("run"),
        &[
            ParamSpec {
                name: Some(n_sym),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(k),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(scale),
                fact: f_f64(),
            },
        ],
        true,
        sp(),
    )?;
    b.set_entry(f_main);
    let (r_lam, p_lam) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec {
                name: Some(x),
                fact: f_f64(),
            },
            ParamSpec {
                name: Some(k),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(scale),
                fact: f_f64(),
            },
        ],
    )?;
    let (_, kf) = b.emit_prim(r_lam, PrimOp::CastToF64, &[p_lam[1]], f_f64(), sp())?;
    let (_, scaled) = b.emit_prim(r_lam, PrimOp::Add, &[p_lam[0], p_lam[2]], f_f64(), sp())?;
    let (_, res_lam) = b.emit_prim(r_lam, PrimOp::Add, &[scaled, kf], f_f64(), sp())?;
    b.set_region_results(r_lam, &[res_lam])?;
    let (_, lam_val) = b.emit_lambda(
        r_main,
        r_lam,
        1,
        1,
        &[p_main[1], p_main[2]],
        f_fn_f64_f64(),
        sp(),
    )?;
    let (_, call_h) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_helper),
        &[p_main[0], lam_val],
        &[f_f64()],
        sp(),
    )?;
    b.set_region_results(r_main, &call_h)?;

    let mut m = b.finish();
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.direct_calls_devirtualized, 1);
    assert!(res.stats.lambdas_eliminated >= 1);
    assert!(res.cert.is_some());
    assert_eq!(count_indirect_and_lambdas(&m), (0, 0));
    Ok(())
}

#[test]
fn gamma_switch_forwarded_into_theta_and_else_handle_devirtualizes() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let cond_sym = it.intern("flag");
    let a_sym = it.intern("a");
    let n_sym = it.intern("n");
    let x_sym = it.intern("x");

    let (f_main, r_main, p_main) = b.begin_function(
        it.intern("main"),
        &[
            ParamSpec {
                name: Some(cond_sym),
                fact: f_bool(),
            },
            ParamSpec {
                name: Some(a_sym),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(n_sym),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    b.set_entry(f_main);

    // Branch 0: x -> x + a
    let (b0, pb0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    let (l0, pl0) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec {
                name: Some(x_sym),
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_int(),
            },
        ],
    )?;
    let (_, sum0) = b.emit_prim(l0, PrimOp::Add, &[pl0[0], pl0[1]], f_int(), sp())?;
    b.set_region_results(l0, &[sum0])?;
    let (_, lv0) = b.emit_lambda(b0, l0, 1, 1, &[pb0[0]], f_fn_int_int(), sp())?;
    b.set_region_results(b0, &[lv0])?;

    // Branch 1: x -> x - a
    let (b1, pb1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    let (l1, pl1) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec {
                name: Some(x_sym),
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_int(),
            },
        ],
    )?;
    let (_, sub1) = b.emit_prim(l1, PrimOp::Sub, &[pl1[0], pl1[1]], f_int(), sp())?;
    b.set_region_results(l1, &[sub1])?;
    let (_, lv1) = b.emit_lambda(b1, l1, 1, 1, &[pb1[0]], f_fn_int_int(), sp())?;
    b.set_region_results(b1, &[lv1])?;

    let (_, g_fn) = b.emit_gamma(
        r_main,
        p_main[0],
        &[p_main[1]],
        &[b0, b1],
        &[f_fn_int_int()],
        sp(),
    )?;

    // Forward the Switch closure into a Theta loop and invoke inside ElseHandle!
    let (_, z0) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (r_th, p_th) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_fn_int_int(),
            },
        ],
    )?;
    let (r_ebody, p_ebody) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_fn_int_int(),
            },
        ],
    )?;
    let (_, call_in) = b.emit_apply(
        r_ebody,
        ApplyTarget::Indirect,
        &[p_ebody[1], p_ebody[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_ebody, &call_in)?;
    let (r_ehand, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_int(),
            },
            ParamSpec {
                name: None,
                fact: f_fn_int_int(),
            },
        ],
    )?;
    let (_, fallback) = b.emit_const(r_ehand, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(r_ehand, &[fallback])?;
    let (_, eh_out) = b.emit_else_handle(
        r_th,
        r_ebody,
        &[ElseArm {
            atom: it.intern("err"),
            handler: r_ehand,
        }],
        None,
        &[p_th[0], p_th[2]],
        &[f_int()],
        sp(),
    )?;
    let (_, one) = b.emit_const(r_th, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(r_th, PrimOp::Add, &[eh_out[0], one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(r_th, PrimOp::Lt, &[next_i, p_th[1]], f_bool(), sp())?;
    b.set_region_results(r_th, &[cond, next_i, p_th[1], p_th[2]])?;
    let (_, th_out) = b.emit_theta(
        r_main,
        r_th,
        &[z0, p_main[2], g_fn[0]],
        &[f_int(), f_int(), f_fn_int_int()],
        sp(),
    )?;
    // Also call the loop-invariant Theta output closure after the loop!
    let (_, post_call) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[th_out[2], th_out[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_main, &post_call)?;

    let mut m = b.finish();
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.switch_calls_devirtualized, 2);
    assert_eq!(count_indirect_and_lambdas(&m), (0, 0));
    Ok(())
}
