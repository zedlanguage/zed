//! Comprehensive unit, soundness, and certificate tamper-rejection tests for
//! `zed-opt::converge` (`converge.rs`, `cert.rs`, `analyze*.rs`, `emit.rs`, `0` `unsafe`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    CONVERGE_CERT_TAG, ConvergeCert, ConvergeConfig, ConvergeError, ConvergeKind, ConvergeStep,
    compute_converge_cert_digest, converge_module, verify_converge_cert,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

enum UpStyle {
    GuardedArrayArm,
    GuardedMapDefault,
    GuardedGammaSentinel,
    UnguardedArray,
}

fn add_up_helper(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    style: UpStyle,
) -> Result<FuncId, Box<dyn Error>> {
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(match style {
        UpStyle::GuardedMapDefault => ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
        _ => ZirType::Array(Box::new(ZirType::Int)),
    });
    let oob_sym = interner.intern("outOfBounds");
    let up_sym = interner.intern("up");
    let (fid, body, ps) = b.begin_function(
        up_sym,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let (par, v) = (ps[0], ps[1]);

    match style {
        UpStyle::UnguardedArray => {
            let get = b
                .emit_prim(body, PrimOp::ArrayGet, &[par, v], int_f, span)?
                .1;
            b.set_region_results(body, &[get])?;
        }
        UpStyle::GuardedArrayArm => {
            let (eb, ebp) = b.create_region(
                RegionKind::ElseBody,
                &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            )?;
            let get = b
                .emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], int_f.clone(), span)?
                .1;
            b.set_region_results(eb, &[get])?;
            let (eh, ehp) = b.create_region(
                RegionKind::ElseHandler,
                &[
                    ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
                    ParamSpec::new(arr_f),
                    ParamSpec::new(int_f.clone()),
                ],
            )?;
            b.set_region_results(eh, &[ehp[2]])?;
            let arm = ElseArm {
                atom: oob_sym,
                handler: eh,
            };
            let out = b
                .emit_else_handle(body, eb, &[arm], None, &[par, v], &[int_f], span)?
                .1[0];
            b.set_region_results(body, &[out])?;
        }
        UpStyle::GuardedMapDefault => {
            let (eb, ebp) = b.create_region(
                RegionKind::ElseBody,
                &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            )?;
            let get = b
                .emit_prim(eb, PrimOp::MapGet, &[ebp[0], ebp[1]], int_f.clone(), span)?
                .1;
            b.set_region_results(eb, &[get])?;
            let (dh, dhp) = b.create_region(
                RegionKind::ElseHandler,
                &[
                    ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
                    ParamSpec::new(arr_f),
                    ParamSpec::new(int_f.clone()),
                ],
            )?;
            b.set_region_results(dh, &[dhp[2]])?;
            let out = b
                .emit_else_handle(body, eb, &[], Some(dh), &[par, v], &[int_f], span)?
                .1[0];
            b.set_region_results(body, &[out])?;
        }
        UpStyle::GuardedGammaSentinel => {
            let neg1 = b
                .emit_const(body, ConstVal::Int(Int::from(-1)), int_f.clone(), span)?
                .1;
            let is_neg = b.emit_prim(body, PrimOp::Lt, &[v, neg1], bool_f, span)?.1;
            let (b0, b0p) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            )?;
            let (eb, ebp) = b.create_region(
                RegionKind::ElseBody,
                &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            )?;
            let get = b
                .emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], int_f.clone(), span)?
                .1;
            b.set_region_results(eb, &[get])?;
            let (eh, ehp) = b.create_region(
                RegionKind::ElseHandler,
                &[
                    ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
                    ParamSpec::new(arr_f.clone()),
                    ParamSpec::new(int_f.clone()),
                ],
            )?;
            b.set_region_results(eh, &[ehp[2]])?;
            let arm = ElseArm {
                atom: oob_sym,
                handler: eh,
            };
            let eout = b
                .emit_else_handle(
                    b0,
                    eb,
                    &[arm],
                    None,
                    &[b0p[0], b0p[1]],
                    std::slice::from_ref(&int_f),
                    span,
                )?
                .1[0];
            b.set_region_results(b0, &[eout])?;
            let (b1, b1p) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
            )?;
            b.set_region_results(b1, &[b1p[1]])?;
            let gout = b
                .emit_gamma(body, is_neg, &[par, v], &[b0, b1], &[int_f], span)?
                .1[0];
            b.set_region_results(body, &[gout])?;
        }
    }
    Ok(fid)
}

fn build_indexed_form_b_module(
    interner: &mut Interner,
    up_style: UpStyle,
    use_ne: bool,
    seed_neg1: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let arr_f = EdgeFact::typed(match up_style {
        UpStyle::GuardedMapDefault => ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
        _ => ZirType::Array(Box::new(ZirType::Int)),
    });
    let len_op = match up_style {
        UpStyle::GuardedMapDefault => PrimOp::MapLen,
        _ => PrimOp::ArrayLen,
    };

    let mut b = ModuleBuilder::new();
    let up_fid = add_up_helper(&mut b, interner, up_style)?;
    let walk_sym = interner.intern("walk_idx_b");
    let nf_sym = interner.intern("notFound");
    let (walk_fid, body, ps) = b.begin_function(
        walk_sym,
        &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let (par, v) = (ps[0], ps[1]);

    let n = b.emit_prim(body, len_op, &[par], int_f.clone(), span)?.1;
    let c0 = b
        .emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
        .1;
    let enter = b
        .emit_prim(body, PrimOp::Le, &[c0, n], bool_f.clone(), span)?
        .1;
    let empty_map = b
        .emit_prim(body, PrimOp::MapMake, &[], map_f.clone(), span)?
        .1;
    let init_map = if seed_neg1 {
        let neg1 = b
            .emit_const(body, ConstVal::Int(Int::from(-1)), int_f.clone(), span)?
            .1;
        b.emit_prim(
            body,
            PrimOp::MapSet,
            &[empty_map, neg1, v],
            map_f.clone(),
            span,
        )?
        .1
    } else {
        empty_map
    };

    let (br_zero, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_zero, &[init_map])?;

    let (br_run, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tbody, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (pk, pmap) = (tps[0], tps[1]);
    let t_c0 = b
        .emit_const(tbody, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
        .1;
    let cmp_op = if use_ne { PrimOp::Ne } else { PrimOp::Eq };
    let pred_k0 = b
        .emit_prim(tbody, cmp_op, &[t_c0, pk], bool_f.clone(), span)?
        .1;

    let (base_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(base_br, &[v])?;

    let (step_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let s_c1 = b
        .emit_const(step_br, ConstVal::Int(Int::from(1)), int_f.clone(), span)?
        .1;
    let km1 = b
        .emit_prim(step_br, PrimOp::Sub, &[pk, s_c1], int_f.clone(), span)?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let prev_get = b
        .emit_prim(eb, PrimOp::MapGet, &[pmap, km1], int_f.clone(), span)?
        .1;
    b.set_region_results(eb, &[prev_get])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf_sym))))],
    )?;
    b.set_region_results(eh, &[v])?;
    let arm_nf = ElseArm {
        atom: nf_sym,
        handler: eh,
    };
    let prev_out = b
        .emit_else_handle(
            step_br,
            eb,
            &[arm_nf],
            None,
            &[],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    let up_out = b
        .emit_apply(
            step_br,
            ApplyTarget::Direct(up_fid),
            &[par, prev_out],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    b.set_region_results(step_br, &[up_out])?;

    let br_pair = if use_ne {
        [base_br, step_br]
    } else {
        [step_br, base_br]
    };
    let rhs_out = b
        .emit_gamma(
            tbody,
            pred_k0,
            &[],
            &br_pair,
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    let next_map = b
        .emit_prim(
            tbody,
            PrimOp::MapSet,
            &[pmap, pk, rhs_out],
            map_f.clone(),
            span,
        )?
        .1;
    let t_c1 = b
        .emit_const(tbody, ConstVal::Int(Int::from(1)), int_f.clone(), span)?
        .1;
    let next_k = b
        .emit_prim(tbody, PrimOp::Add, &[pk, t_c1], int_f.clone(), span)?
        .1;
    let cont = b
        .emit_prim(tbody, PrimOp::Le, &[next_k, n], bool_f, span)?
        .1;
    b.set_region_results(tbody, &[cont, next_k, next_map])?;

    let th_out = b
        .emit_theta(
            br_run,
            tbody,
            &[c0, init_map],
            &[int_f.clone(), map_f.clone()],
            span,
        )?
        .1[1];
    b.set_region_results(br_run, &[th_out])?;

    let g_out = b
        .emit_gamma(body, enter, &[], &[br_zero, br_run], &[map_f], span)?
        .1[0];
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let fin_get = b
        .emit_prim(eb2, PrimOp::MapGet, &[g_out, n], int_f.clone(), span)?
        .1;
    b.set_region_results(eb2, &[fin_get])?;
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    b.set_region_results(eh2, &[v])?;
    let fin_out = b
        .emit_else_handle(body, eb2, &[], Some(eh2), &[], &[int_f], span)?
        .1[0];
    b.set_region_results(body, &[fin_out])?;
    b.set_entry(walk_fid);
    Ok(b.finish())
}

#[test]
fn converge_handles_form_b_indexed_variants_and_rejects_unguarded_helper() -> TestResult {
    let mut interner = Interner::new();
    let cfg = ConvergeConfig::default();
    assert_eq!(cfg, ConvergeConfig::release());
    assert_eq!(CONVERGE_CERT_TAG, 0xC7);

    // 1. Form B with Eq + MapMake + GuardedArrayArm -> converges.
    let m1 = build_indexed_form_b_module(&mut interner, UpStyle::GuardedArrayArm, false, false)?;
    let r1 = converge_module(&m1, &interner, &cfg)?;
    assert_eq!(r1.stats.converged_funcs, 1);
    assert_eq!(r1.stats.from_bounded_indexed, 1);
    assert_eq!(r1.cert.steps[0].kind, ConvergeKind::BoundedAncestorIndexed);

    // 2. Form B with Ne + MapSet(-1, v) + GuardedMapDefault -> converges.
    let m2 = build_indexed_form_b_module(&mut interner, UpStyle::GuardedMapDefault, true, true)?;
    let r2 = converge_module(&m2, &interner, &cfg)?;
    assert_eq!(r2.stats.converged_funcs, 1);

    // 3. Form B with GuardedGammaSentinel -> converges.
    let m3 =
        build_indexed_form_b_module(&mut interner, UpStyle::GuardedGammaSentinel, false, true)?;
    let r3 = converge_module(&m3, &interner, &cfg)?;
    assert_eq!(r3.stats.converged_funcs, 1);

    // 4. Unguarded `ArrayGet` helper (unsafe on empty `par = []`) -> MUST NOT converge!
    let m_bad = build_indexed_form_b_module(&mut interner, UpStyle::UnguardedArray, false, false)?;
    let r_bad = converge_module(&m_bad, &interner, &cfg)?;
    assert_eq!(r_bad.stats.converged_funcs, 0);
    Ok(())
}

#[test]
fn converge_tail_rec_ne_repeated_step_and_loop_until_array_make_variants() -> TestResult {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    // 1. TailRec with `Ne`, swapped operands `v != up(par, v)`, and repeated `up(par, v)` in `rec_br`.
    let mut b = ModuleBuilder::new();
    let up_fid = add_up_helper(&mut b, &mut interner, UpStyle::GuardedArrayArm)?;
    let w_sym = interner.intern("walk_ne");
    let (w_fid, body, ps) = b.begin_function(
        w_sym,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let p1 = b
        .emit_apply(
            body,
            ApplyTarget::Direct(up_fid),
            &[ps[0], ps[1]],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    let pred_ne = b
        .emit_prim(body, PrimOp::Ne, &[ps[1], p1], bool_f.clone(), span)?
        .1;
    let (stop_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(stop_br, &[p1])?;
    let (rec_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let p2 = b
        .emit_apply(
            rec_br,
            ApplyTarget::Direct(up_fid),
            &[ps[0], ps[1]],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    let rec_out = b
        .emit_apply(
            rec_br,
            ApplyTarget::Direct(w_fid),
            &[ps[0], p2],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    b.set_region_results(rec_br, &[rec_out])?;
    let g_out = b
        .emit_gamma(
            body,
            pred_ne,
            &[],
            &[stop_br, rec_br],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    b.set_region_results(body, &[g_out])?;

    // 2. LoopUntil with `ArrayMake` inside Theta and direct `Ne` predicate + `RecordMake`/`RecordGet`.
    let l_sym = interner.intern("walk_loop_mk");
    let field_sym = interner.intern("cur");
    let (_l_fid, lbody, lps) = b.begin_function(
        l_sym,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let init_gs = b
        .emit_prim(lbody, PrimOp::ArrayMake, &[lps[1]], arr_f.clone(), span)?
        .1;
    let (tbody, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f.clone())])?;
    let c0 = b
        .emit_const(tbody, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
        .1;
    let old_cur = b
        .emit_prim(tbody, PrimOp::ArrayGet, &[tps[0], c0], int_f.clone(), span)?
        .1;
    let step_out = b
        .emit_apply(
            tbody,
            ApplyTarget::Direct(up_fid),
            &[lps[0], old_cur],
            std::slice::from_ref(&int_f),
            span,
        )?
        .1[0];
    let next_gs = b
        .emit_prim(tbody, PrimOp::ArrayMake, &[step_out], arr_f.clone(), span)?
        .1;
    let cont = b
        .emit_prim(tbody, PrimOp::Ne, &[old_cur, step_out], bool_f, span)?
        .1;
    b.set_region_results(tbody, &[cont, next_gs])?;
    let th_out = b.emit_theta(lbody, tbody, &[init_gs], &[arr_f], span)?.1[0];
    let lc0 = b
        .emit_const(lbody, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
        .1;
    let elem = b
        .emit_prim(lbody, PrimOp::ArrayGet, &[th_out, lc0], int_f.clone(), span)?
        .1;
    let ftag = b
        .emit_const(
            lbody,
            ConstVal::Atom(field_sym),
            EdgeFact::typed(ZirType::Atom(Some(field_sym))),
            span,
        )?
        .1;
    let rec = b
        .emit_prim(
            lbody,
            PrimOp::RecordMake,
            &[ftag, elem],
            EdgeFact::unknown(),
            span,
        )?
        .1;
    let fin = b
        .emit_prim(lbody, PrimOp::RecordGet(field_sym), &[rec], int_f, span)?
        .1;
    b.set_region_results(lbody, &[fin])?;
    b.set_entry(w_fid);

    let m = b.finish();
    let res = converge_module(&m, &interner, &ConvergeConfig::release())?;
    assert_eq!(res.stats.converged_funcs, 2);
    assert_eq!(res.stats.from_tail_rec, 1);
    assert_eq!(res.stats.from_loop_until, 1);

    // 3. Cert tamper rejections covering every `ConvergeError` path.
    let before = &m;
    let after = &res.module;
    let cert = &res.cert;

    let mut bad_init = cert.clone();
    bad_init.initial = Digest::from_bytes([1; 32]);
    let e_init = verify_converge_cert(before, after, &bad_init, &interner).unwrap_err();
    assert!(matches!(e_init, ConvergeError::CertMismatch { .. }));
    assert!(!e_init.to_string().is_empty() && e_init.source().is_none());

    let mut bad_fin = cert.clone();
    bad_fin.final_addr = Digest::from_bytes([2; 32]);
    let e_fin = verify_converge_cert(before, after, &bad_fin, &interner).unwrap_err();
    assert!(matches!(e_fin, ConvergeError::CertMismatch { .. }));

    let mut bad_dig = cert.clone();
    bad_dig.cert_digest = Digest::from_bytes([3; 32]);
    let e_dig = verify_converge_cert(before, after, &bad_dig, &interner).unwrap_err();
    assert!(matches!(e_dig, ConvergeError::CertMismatch { .. }));

    let mut empty_steps = cert.clone();
    empty_steps.steps.clear();
    empty_steps.cert_digest =
        compute_converge_cert_digest(empty_steps.initial, empty_steps.final_addr, &[]);
    assert!(matches!(
        verify_converge_cert(before, after, &empty_steps, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let mut bad_fstep = cert.clone();
    bad_fstep.steps = vec![ConvergeStep {
        func_index: 99,
        step_callee: 0,
        kind: ConvergeKind::TailRecFixpoint,
    }];
    bad_fstep.cert_digest =
        compute_converge_cert_digest(bad_fstep.initial, bad_fstep.final_addr, &bad_fstep.steps);
    assert!(matches!(
        verify_converge_cert(before, after, &bad_fstep, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let mut bad_cstep = cert.clone();
    bad_cstep.steps = vec![ConvergeStep {
        func_index: 1,
        step_callee: 99,
        kind: ConvergeKind::TailRecFixpoint,
    }];
    bad_cstep.cert_digest =
        compute_converge_cert_digest(bad_cstep.initial, bad_cstep.final_addr, &bad_cstep.steps);
    assert!(matches!(
        verify_converge_cert(before, after, &bad_cstep, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let mut after_entry = after.clone();
    after_entry.entry = Some(FuncId(0));
    let ae_hash = alpha_hash_module(&after_entry, &interner)?;
    let cert_entry = ConvergeCert {
        initial: cert.initial,
        final_addr: ae_hash,
        steps: cert.steps.clone(),
        cert_digest: compute_converge_cert_digest(cert.initial, ae_hash, &cert.steps),
    };
    assert!(matches!(
        verify_converge_cert(before, &after_entry, &cert_entry, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let mut b_small = ModuleBuilder::new();
    let _ = add_up_helper(&mut b_small, &mut interner, UpStyle::GuardedArrayArm)?;
    let mut small = b_small.finish();
    let mut before_no_entry = before.clone();
    before_no_entry.entry = None;
    small.entry = None;
    let bne_h = alpha_hash_module(&before_no_entry, &interner)?;
    let sm_h = alpha_hash_module(&small, &interner)?;
    let step0 = vec![ConvergeStep {
        func_index: 0,
        step_callee: 0,
        kind: ConvergeKind::TailRecFixpoint,
    }];
    let cert_fc = ConvergeCert {
        initial: bne_h,
        final_addr: sm_h,
        cert_digest: compute_converge_cert_digest(bne_h, sm_h, &step0),
        steps: step0,
    };
    assert!(matches!(
        verify_converge_cert(&before_no_entry, &small, &cert_fc, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let mut after_sig = after.clone();
    after_sig.funcs.get_mut(FuncId(1)).expect("func 1").exported = false;
    let as_hash = alpha_hash_module(&after_sig, &interner)?;
    let cert_sig = ConvergeCert {
        initial: cert.initial,
        final_addr: as_hash,
        steps: cert.steps.clone(),
        cert_digest: compute_converge_cert_digest(cert.initial, as_hash, &cert.steps),
    };
    assert!(matches!(
        verify_converge_cert(before, &after_sig, &cert_sig, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    let bad_zir = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    let e_zir = converge_module(&bad_zir, &interner, &ConvergeConfig::release()).unwrap_err();
    assert!(matches!(e_zir, ConvergeError::InvalidZir(_)));
    assert!(!e_zir.to_string().is_empty() && e_zir.source().is_some());
    assert!(verify_converge_cert(&bad_zir, after, cert, &interner).is_err());
    assert!(verify_converge_cert(before, &bad_zir, cert, &interner).is_err());

    // Cover `verify_after: false`, `optimize_r4_converged` invalid ZIR error, and
    // remaining `verify_steps_replay` rejection branches (self-callee, duplicate, unjustified,
    // wrong kind, forged body replay mismatch, and unchanged empty-steps ok).
    let no_ver = converge_module(
        before,
        &interner,
        &ConvergeConfig {
            opt_level: zed_opt::OptLevel::Release,
            verify_after: false,
        },
    )?;
    assert_eq!(no_ver.stats.converged_funcs, 2);
    assert!(
        zed_opt::optimize_r4_converged(
            &bad_zir,
            &interner,
            &zed_opt::PipelineOptConfig::release(),
            &zed_opt::RecFuseConfig::release(),
            &zed_opt::ReuseOptConfig::release(),
            &ConvergeConfig::release(),
        )
        .is_err()
    );

    let same_cert = ConvergeCert {
        initial: cert.initial,
        final_addr: cert.initial,
        steps: Vec::new(),
        cert_digest: compute_converge_cert_digest(cert.initial, cert.initial, &[]),
    };
    verify_converge_cert(before, before, &same_cert, &interner)?;

    for bad_steps in [
        vec![ConvergeStep {
            func_index: 1,
            step_callee: 1,
            kind: ConvergeKind::TailRecFixpoint,
        }],
        vec![cert.steps[0], cert.steps[0]],
        vec![ConvergeStep {
            func_index: 0,
            step_callee: 1,
            kind: ConvergeKind::TailRecFixpoint,
        }],
        vec![ConvergeStep {
            func_index: 1,
            step_callee: 0,
            kind: ConvergeKind::LoopUntilFixpoint,
        }],
    ] {
        let bc = ConvergeCert {
            initial: cert.initial,
            final_addr: cert.final_addr,
            cert_digest: compute_converge_cert_digest(cert.initial, cert.final_addr, &bad_steps),
            steps: bad_steps,
        };
        assert!(matches!(
            verify_converge_cert(before, after, &bc, &interner),
            Err(ConvergeError::CertMismatch { .. })
        ));
    }

    // Forged `after`: only rewrite 1 of the 2 matched functions -> replay digest mismatch!
    let single_step = vec![cert.steps[0]];
    let forged_cert = ConvergeCert {
        initial: cert.initial,
        final_addr: cert.final_addr,
        cert_digest: compute_converge_cert_digest(cert.initial, cert.final_addr, &single_step),
        steps: single_step,
    };
    assert!(matches!(
        verify_converge_cert(before, after, &forged_cert, &interner),
        Err(ConvergeError::CertMismatch { .. })
    ));

    // Cover safety/pattern rejection edges: `Div`, `LoadParam`, extra `Apply`, helper calling helper.
    let mut bn = ModuleBuilder::new();
    let up_n = add_up_helper(&mut bn, &mut interner, UpStyle::GuardedArrayArm)?;
    let (_, db, dp) = bn.begin_function(
        interner.intern("has_div"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        span,
    )?;
    let loaded = bn
        .emit_load_param(db, 0, EdgeFact::typed(ZirType::Int), span)?
        .1;
    let d1 = bn
        .emit_const(
            db,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    let q = bn
        .emit_prim(
            db,
            PrimOp::Div,
            &[loaded, d1],
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    bn.set_region_results(db, &[q])?;
    let (_, hb, hp) = bn.begin_function(
        interner.intern("calls_up"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        span,
    )?;
    let uo = bn
        .emit_apply(
            hb,
            ApplyTarget::Direct(up_n),
            &[hp[0], hp[1]],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )?
        .1[0];
    bn.set_region_results(hb, &[uo])?;
    let _ = dp;
    let mn = bn.finish();
    let rn = converge_module(&mn, &interner, &ConvergeConfig::release())?;
    assert_eq!(rn.stats.converged_funcs, 0);

    // Cover `peel_load_param` actually peeling a `NodeKind::LoadParam` inside a valid
    // tail-rec fixpoint function (verifying `LoadParam` transparency end-to-end).
    let mut blp = ModuleBuilder::new();
    let up_lp = add_up_helper(&mut blp, &mut interner, UpStyle::GuardedArrayArm)?;
    let (lp_fid, lpb, lpp) = blp.begin_function(
        interner.intern("tail_with_load_param"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        span,
    )?;
    let lp_v = blp
        .emit_load_param(lpb, 1, EdgeFact::typed(ZirType::Int), span)?
        .1;
    let next_lp = blp
        .emit_apply(
            lpb,
            ApplyTarget::Direct(up_lp),
            &[lpp[0], lp_v],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )?
        .1[0];
    let eq_lp = blp
        .emit_prim(
            lpb,
            PrimOp::Eq,
            &[next_lp, lp_v],
            EdgeFact::typed(ZirType::Bool),
            span,
        )?
        .1;
    let (br_rec, _) = blp.create_region(RegionKind::GammaBranch, &[])?;
    let rec_v = blp
        .emit_apply(
            br_rec,
            ApplyTarget::Direct(lp_fid),
            &[lpp[0], next_lp],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )?
        .1[0];
    blp.set_region_results(br_rec, &[rec_v])?;
    let (br_done, _) = blp.create_region(RegionKind::GammaBranch, &[])?;
    blp.set_region_results(br_done, &[lp_v])?;
    let g_out = blp
        .emit_gamma(
            lpb,
            eq_lp,
            &[],
            &[br_rec, br_done],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )?
        .1[0];
    blp.set_region_results(lpb, &[g_out])?;
    let mlp = blp.finish();
    let rlp = converge_module(&mlp, &interner, &ConvergeConfig::release())?;
    assert_eq!(rlp.stats.from_tail_rec, 1);

    // Cover non-fixpoint `loop` rejection (`is_fixpoint_continue_pred` false & non-Gamma loop).
    let mut bloop = ModuleBuilder::new();
    let up_bl = add_up_helper(&mut bloop, &mut interner, UpStyle::GuardedArrayArm)?;
    let (_, lb, lp) = bloop.begin_function(
        interner.intern("non_fixpoint_loop"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        span,
    )?;
    let init_arr = bloop
        .emit_prim(
            lb,
            PrimOp::ArrayMake,
            &[lp[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            span,
        )?
        .1;
    let (tb, tp) = bloop.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(
            ZirType::Int,
        ))))],
    )?;
    let z0 = bloop
        .emit_const(
            tb,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    let cur_el = bloop
        .emit_prim(
            tb,
            PrimOp::ArrayGet,
            &[tp[0], z0],
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    let nx_el = bloop
        .emit_apply(
            tb,
            ApplyTarget::Direct(up_bl),
            &[lp[0], cur_el],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )?
        .1[0];
    let nx_arr = bloop
        .emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[0], z0, nx_el],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            span,
        )?
        .1;
    let bad_cond = bloop
        .emit_prim(
            tb,
            PrimOp::Lt,
            &[nx_el, z0],
            EdgeFact::typed(ZirType::Bool),
            span,
        )?
        .1;
    bloop.set_region_results(tb, &[bad_cond, nx_arr])?;
    let th_out = bloop
        .emit_theta(
            lb,
            tb,
            &[init_arr],
            &[EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))],
            span,
        )?
        .1[0];
    let z0_out = bloop
        .emit_const(
            lb,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    let fin_v = bloop
        .emit_prim(
            lb,
            PrimOp::ArrayGet,
            &[th_out, z0_out],
            EdgeFact::typed(ZirType::Int),
            span,
        )?
        .1;
    bloop.set_region_results(lb, &[fin_v])?;
    let mloop = bloop.finish();
    let rloop = converge_module(&mloop, &interner, &ConvergeConfig::release())?;
    assert_eq!(rloop.stats.converged_funcs, 0);
    Ok(())
}
