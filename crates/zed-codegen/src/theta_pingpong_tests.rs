//! Comprehensive unit tests for outer-`Theta` Perceus ping-pong buffer reuse
//! (`ssa_theta_pingpong.rs`, `ssa_theta_pingpong_plan.rs`, `ssa_theta_pingpong_alias.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirType, plan_module_rc,
};

use crate::{
    AtomTable, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_module_codegen,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(1000));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn box_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_f(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

fn unit_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}

fn pspecs(facts: &[EdgeFact]) -> Vec<ParamSpec> {
    facts.iter().cloned().map(ParamSpec::new).collect()
}

fn inspect_clifs(b: ModuleBuilder, enable_proof_opts: bool) -> Result<Vec<String>, Box<dyn Error>> {
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        None,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts,
        },
    )?;
    Ok(clifs.into_iter().map(|f| f.clif).collect())
}

#[derive(Clone, Copy, Default)]
struct CaseOpts {
    f64_elems: bool,
    boxed_seed: bool,
    empty_seed: bool,
    inclusive: bool,
    gamma_wrap: bool,
    gamma_flip_order: bool,
    record_wrap: bool,
    bound_param: bool,
    outer_param_bound: bool,
    reverse_add: bool,
    else_read: bool,
    read_len: bool,
    pass_prev_to_inner_theta: bool,
    cryptosafe: bool,
}

fn build_pingpong_fn(
    b: &mut ModuleBuilder,
    intern: &mut Interner,
    name: &str,
    o: CaseOpts,
) -> TestRes {
    let sp = Span::synthetic();
    let elem_ty = if o.f64_elems {
        ZirType::F64
    } else {
        ZirType::Int
    };
    let elem_f = if o.f64_elems {
        if o.boxed_seed {
            EdgeFact::unknown()
        } else {
            f64_f()
        }
    } else if o.boxed_seed {
        box_i64_f()
    } else {
        i64_f()
    };
    let a_f = arr_f(elem_ty.clone());
    let (fid, fr, fp) = b.begin_function(
        intern.intern(name),
        &pspecs(&[i64_f(), i64_f(), a_f.clone()]),
        true,
        sp,
    )?;
    if o.cryptosafe {
        b.record_cryptosafe(fid);
    }
    let (rows, n, init_row) = (fp[0], fp[1], fp[2]);
    let (_, zero_o) = b.emit_const(fr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let outer_specs = if o.outer_param_bound {
        pspecs(&[i64_f(), a_f.clone(), i64_f()])
    } else {
        pspecs(&[i64_f(), a_f.clone()])
    };
    let (ob, op) = b.create_region(RegionKind::ThetaBody, &outer_specs)?;
    let (i_p, prev_p) = (op[0], op[1]);
    let eff_n = if o.outer_param_bound { op[2] } else { n };
    let seed_ins: Vec<ValueId> = if o.empty_seed {
        vec![]
    } else if o.f64_elems {
        vec![
            b.emit_const(ob, ConstVal::F64(CanonF64::new(1.5)), f64_f(), sp)?
                .1,
        ]
    } else if o.boxed_seed {
        vec![
            b.emit_const(ob, ConstVal::Int(Int::from(7)), box_i64_f(), sp)?
                .1,
        ]
    } else {
        vec![i_p]
    };
    let (_, seed) = b.emit_prim(ob, PrimOp::ArrayMake, &seed_ins, a_f.clone(), sp)?;
    if o.read_len {
        let _ = b.emit_prim(ob, PrimOp::ArrayLen, &[prev_p], i64_f(), sp)?;
    }
    let (_, j0) = b.emit_const(ob, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let build_inner = |b: &mut ModuleBuilder,
                       parent: RegionId,
                       j_in: ValueId,
                       seed_in: ValueId,
                       prev_in: ValueId,
                       bound_in: ValueId,
                       intern: &mut Interner|
     -> Result<ValueId, Box<dyn Error>> {
        let mut iparams = vec![i64_f(), a_f.clone()];
        let mut iins = vec![j_in, seed_in];
        if o.bound_param {
            iparams.push(i64_f());
            iins.push(bound_in);
        }
        if o.pass_prev_to_inner_theta {
            iparams.push(a_f.clone());
            iins.push(prev_in);
        }
        let (ib, ip) = b.create_region(RegionKind::ThetaBody, &pspecs(&iparams))?;
        let (j_p, out_p) = (ip[0], ip[1]);
        let bnd_v = if o.bound_param { ip[2] } else { bound_in };
        let read_arr = if o.pass_prev_to_inner_theta {
            *ip.last().ok_or("missing prev param")?
        } else {
            prev_in
        };
        let val = if o.else_read {
            let (eb, ep) =
                b.create_region(RegionKind::ElseBody, &pspecs(std::slice::from_ref(&a_f)))?;
            let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[ep[0], j_p], elem_f.clone(), sp)?;
            b.set_region_results(eb, &[g])?;
            let (hb, _) =
                b.create_region(RegionKind::ElseHandler, &pspecs(&[unit_f(), a_f.clone()]))?;
            let (_, fb) = if o.f64_elems {
                b.emit_const(hb, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?
            } else {
                b.emit_const(hb, ConstVal::Int(Int::from(0)), elem_f.clone(), sp)?
            };
            b.set_region_results(hb, &[fb])?;
            let (db, _) =
                b.create_region(RegionKind::ElseHandler, &pspecs(&[unit_f(), a_f.clone()]))?;
            let (_, fb2) = if o.f64_elems {
                b.emit_const(db, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?
            } else {
                b.emit_const(db, ConstVal::Int(Int::from(0)), elem_f.clone(), sp)?
            };
            b.set_region_results(db, &[fb2])?;
            let oob = intern.intern("outOfBounds");
            let (_, eh) = b.emit_else_handle(
                ib,
                eb,
                &[ElseArm {
                    atom: oob,
                    handler: hb,
                }],
                Some(db),
                &[read_arr],
                std::slice::from_ref(&elem_f),
                sp,
            )?;
            eh[0]
        } else {
            b.emit_prim(ib, PrimOp::ArrayGet, &[read_arr, j_p], elem_f.clone(), sp)?
                .1
        };
        let (_, pushed) = b.emit_prim(ib, PrimOp::ArrayPush, &[out_p, val], a_f.clone(), sp)?;
        let (_, one) = b.emit_const(ib, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
        let (_, j_next) = if o.reverse_add {
            b.emit_prim(ib, PrimOp::Add, &[one, j_p], i64_f(), sp)?
        } else {
            b.emit_prim(ib, PrimOp::Add, &[j_p, one], i64_f(), sp)?
        };
        let cmp_op = if o.inclusive { PrimOp::Le } else { PrimOp::Lt };
        let (_, j_cond) = b.emit_prim(ib, cmp_op, &[j_next, bnd_v], bool_f(), sp)?;
        let mut ires = vec![j_cond, j_next, pushed];
        if o.bound_param {
            ires.push(bnd_v);
        }
        if o.pass_prev_to_inner_theta {
            ires.push(read_arr);
        }
        b.set_region_results(ib, &ires)?;
        let (_, outs) = b.emit_theta(parent, ib, &iins, &iparams, sp)?;
        Ok(outs[1])
    };

    let step_out = if o.gamma_wrap {
        let (_, gcond) = b.emit_prim(ob, PrimOp::Lt, &[j0, eff_n], bool_f(), sp)?;
        let (eb, ep) = b.create_region(
            RegionKind::GammaBranch,
            &pspecs(&[a_f.clone(), a_f.clone()]),
        )?;
        b.set_region_results(eb, &[ep[0]])?;
        let (tb, tp) = b.create_region(
            RegionKind::GammaBranch,
            &pspecs(&[a_f.clone(), a_f.clone()]),
        )?;
        let inner_out = build_inner(b, tb, j0, tp[0], tp[1], eff_n, intern)?;
        b.set_region_results(tb, &[inner_out])?;
        let brs = if o.gamma_flip_order {
            [tb, eb]
        } else {
            [eb, tb]
        };
        let (_, gout) = b.emit_gamma(
            ob,
            gcond,
            &[seed, prev_p],
            &brs,
            std::slice::from_ref(&a_f),
            sp,
        )?;
        gout[0]
    } else {
        build_inner(b, ob, j0, seed, prev_p, eff_n, intern)?
    };

    let next_row = if o.record_wrap {
        let f_out = intern.intern("out");
        let (_, f_k) = b.emit_const(ob, ConstVal::Atom(f_out), unit_f(), sp)?;
        let rec_f = EdgeFact::typed(ZirType::Record(vec![(
            f_out,
            ZirType::Array(Box::new(elem_ty)),
        )]));
        let (_, rec) = b.emit_prim(ob, PrimOp::RecordMake, &[f_k, step_out], rec_f, sp)?;
        b.emit_prim(ob, PrimOp::RecordGet(f_out), &[rec], a_f.clone(), sp)?
            .1
    } else {
        step_out
    };
    let (_, one_o) = b.emit_const(ob, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, i_next) = b.emit_prim(ob, PrimOp::Add, &[i_p, one_o], i64_f(), sp)?;
    let (_, i_cond) = b.emit_prim(ob, PrimOp::Lt, &[i_next, rows], bool_f(), sp)?;
    let mut ores = vec![i_cond, i_next, next_row];
    let mut oins = vec![zero_o, init_row];
    let mut ofacts = vec![i64_f(), a_f.clone()];
    if o.outer_param_bound {
        ores.push(eff_n);
        oins.push(n);
        ofacts.push(i64_f());
    }
    b.set_region_results(ob, &ores)?;
    let (_, outer_outs) = b.emit_theta(fr, ob, &oins, &ofacts, sp)?;
    b.set_region_results(fr, &[outer_outs[1]])?;
    Ok(())
}

#[test]
fn pingpong_covers_direct_gamma_f64_boxed_else_inclusive_and_cryptosafe() -> TestRes {
    let mut intern = Interner::new();
    let mut b = ModuleBuilder::new();
    build_pingpong_fn(&mut b, &mut intern, "pp_direct_i64", CaseOpts::default())?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_empty_incl_rev",
        CaseOpts {
            empty_seed: true,
            inclusive: true,
            reverse_add: true,
            bound_param: true,
            outer_param_bound: true,
            read_len: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_gamma_rec_f64_else",
        CaseOpts {
            f64_elems: true,
            gamma_wrap: true,
            record_wrap: true,
            else_read: true,
            bound_param: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_gamma_flip_boxed",
        CaseOpts {
            boxed_seed: true,
            gamma_wrap: true,
            gamma_flip_order: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_f64_boxed",
        CaseOpts {
            f64_elems: true,
            boxed_seed: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_cryptosafe",
        CaseOpts {
            cryptosafe: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_inner_theta_prev",
        CaseOpts {
            pass_prev_to_inner_theta: true,
            ..CaseOpts::default()
        },
    )?;
    let clifs = inspect_clifs(b, true)?;
    assert_eq!(clifs.len(), 7);
    // Ping-pong emits two extra `(rc ^ 1) | (tag ^ want)` (`bor `) checks (reuse + recycle) on top
    // of inner `ssa_o15b_push` (at most 1 `bor ` when ping-pong is inactive).
    assert!(
        clifs[0].contains("+12  ;") && clifs[0].matches("bor ").count() >= 3,
        "direct i64 should ping-pong"
    );
    assert!(
        clifs[2].contains("+12  ;") && clifs[2].matches("bor ").count() >= 3,
        "gamma+rec f64 should ping-pong"
    );
    assert!(
        clifs[5].matches("bor ").count() <= 1,
        "@cryptosafe must skip ping-pong"
    );

    let mut b2 = ModuleBuilder::new();
    build_pingpong_fn(&mut b2, &mut intern, "pp_no_opt", CaseOpts::default())?;
    let clifs_off = inspect_clifs(b2, false)?;
    assert!(!clifs_off[0].contains("+12  ;"));
    assert!(
        clifs_off[0].matches("uload8").count() < clifs[0].matches("uload8").count(),
        "enable_proof_opts=false must omit ping-pong header checks"
    );
    Ok(())
}

#[test]
fn pingpong_runtime_jit_covers_reuse_grow_cow_and_empty_seed() -> TestRes {
    let mut intern = Interner::new();
    let mut b = ModuleBuilder::new();
    build_pingpong_fn(&mut b, &mut intern, "pp_direct", CaseOpts::default())?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_f64",
        CaseOpts {
            f64_elems: true,
            gamma_wrap: true,
            record_wrap: true,
            ..CaseOpts::default()
        },
    )?;
    build_pingpong_fn(
        &mut b,
        &mut intern,
        "pp_empty",
        CaseOpts {
            empty_seed: true,
            ..CaseOpts::default()
        },
    )?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let mut ctx = zed_rt::RtContext::new(4096);
    let items: Vec<zed_rt::OwnedWord> = (0..5).map(zed_rt::OwnedWord::int).collect();
    let refs: Vec<&zed_rt::OwnedWord> = items.iter().collect();
    let init_arr = ctx.heap.alloc_array_owned(&refs)?;
    let shared_hold = ctx.heap.retain_owned(&init_arr)?;
    let rows = zed_rt::OwnedWord::int(4);
    let n = zed_rt::OwnedWord::int(4);
    let out = jit.call_by_name_owned(
        intern.get("pp_direct").ok_or("missing sym")?,
        &mut ctx,
        &[&rows, &n, &init_arr],
    )?;
    ctx.heap.release(out).map_err(|e| e.error)?;
    ctx.heap.release(shared_hold).map_err(|e| e.error)?;
    ctx.heap.release(init_arr).map_err(|e| e.error)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let fitems: Vec<zed_rt::OwnedWord> = (0..5)
        .map(|k| zed_rt::OwnedWord::f64(k as f64 + 0.5))
        .collect();
    let frefs: Vec<&zed_rt::OwnedWord> = fitems.iter().collect();
    let finit = ctx.heap.alloc_array_owned(&frefs)?;
    let fout = jit.call_by_name_owned(
        intern.get("pp_f64").ok_or("missing sym")?,
        &mut ctx,
        &[&rows, &n, &finit],
    )?;
    ctx.heap.release(fout).map_err(|e| e.error)?;
    ctx.heap.release(finit).map_err(|e| e.error)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let small: Vec<zed_rt::OwnedWord> = (0..2).map(zed_rt::OwnedWord::int).collect();
    let srefs: Vec<&zed_rt::OwnedWord> = small.iter().collect();
    let sinit = ctx.heap.alloc_array_owned(&srefs)?;
    let eout = jit.call_by_name_owned(
        intern.get("pp_empty").ok_or("missing sym")?,
        &mut ctx,
        &[&rows, &n, &sinit],
    )?;
    ctx.heap.release(eout).map_err(|e| e.error)?;
    ctx.heap.release(sinit).map_err(|e| e.error)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn extract_compiled_debug_returns_none_before_compile() {
    let ctx = cranelift_codegen::Context::new();
    let res = crate::ssa_lower_ext::extract_compiled_debug(
        cranelift_module::FuncId::from_u32(0),
        "uncompiled".to_owned(),
        zed_span::Span::synthetic(),
        &[],
        &ctx,
    );
    assert!(res.is_none());
}

#[path = "theta_pingpong_bailout_tests.rs"]
mod bailouts;
