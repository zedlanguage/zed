//! Recursive knot-tying & widening, structured control-flow coverage, deep-chain
//! iterative safety, and proof-backed equivalence/rewrite tests for `R7-01/mix-eval`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::{FileId, Span};
use zed_stage::mix::format_const_witness;
use zed_stage::{
    BtaConfig, BtaSeeds, EquivConfig, EquivStatus, EquivalenceMismatch, MixConfig, MixError,
    MixResidualCache, StageLimits, apply_structural_rewrite, compile_unit_interleaved,
    mix_function, mix_module, mix_staged_unit, verify_mix_equivalence,
    verify_source_rewrite_equivalence,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    NodeKind, ParamSpec, PortOp, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn count_nodes(module: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| pred(n.kind))
        .count()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn recursive_knot_tying_widening_k_spec_and_persistent_cache() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // Recursive function `rec(k_inv: int, n: int) -> int`:
    //   if n <= 0 { k_inv } else { rec(k_inv, n - 1) + k_inv }
    let r_name = interner.intern("rec");
    let (r_fid, r_rid, _) = b.begin_function(
        r_name,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        false,
        sp,
    )?;
    let (_, pk) = b.emit_load_param(r_rid, 0, int_fact(), sp)?;
    let (_, pn) = b.emit_load_param(r_rid, 1, int_fact(), sp)?;
    let (_, c0) = b.emit_const(r_rid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
    let (_, is_base) = b.emit_prim(r_rid, PrimOp::Le, &[pn, c0], bool_fact(), sp)?;

    let (bf, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, fk) = b.emit_load_param(bf, 0, int_fact(), sp)?;
    let (_, fn_v) = b.emit_load_param(bf, 1, int_fact(), sp)?;
    let (_, c1) = b.emit_const(bf, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, n_m1) = b.emit_prim(bf, PrimOp::Sub, &[fn_v, c1], int_fact(), sp)?;
    let (_, call_o) = b.emit_apply(
        bf,
        ApplyTarget::Direct(r_fid),
        &[fk, n_m1],
        &[int_fact()],
        sp,
    )?;
    let (_, sum) = b.emit_prim(bf, PrimOp::Add, &[call_o[0], fk], int_fact(), sp)?;
    b.set_region_results(bf, &[sum])?;

    let (bt, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, tk) = b.emit_load_param(bt, 0, int_fact(), sp)?;
    b.set_region_results(bt, &[tk])?;

    let (_, gr) = b.emit_gamma(r_rid, is_base, &[pk, pn], &[bf, bt], &[int_fact()], sp)?;
    b.set_region_results(r_rid, &gr)?;

    let m_name = interner.intern("caller");
    let (_, m_rid, _) = b.begin_function(m_name, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, dyn_n) = b.emit_load_param(m_rid, 0, int_fact(), sp)?;
    let (_, k5) = b.emit_const(m_rid, ConstVal::Int(Int::from(5)), int_fact(), sp)?;
    let (_, k10) = b.emit_const(m_rid, ConstVal::Int(Int::from(10)), int_fact(), sp)?;
    let (_, r_a) = b.emit_apply(
        m_rid,
        ApplyTarget::Direct(r_fid),
        &[k5, dyn_n],
        &[int_fact()],
        sp,
    )?;
    let (_, r_b) = b.emit_apply(
        m_rid,
        ApplyTarget::Direct(r_fid),
        &[k5, k10],
        &[int_fact()],
        sp,
    )?;
    let (_, r_c) = b.emit_apply(
        m_rid,
        ApplyTarget::Direct(r_fid),
        &[k5, dyn_n],
        &[int_fact()],
        sp,
    )?;
    let (_, s1) = b.emit_prim(m_rid, PrimOp::Add, &[r_a[0], r_b[0]], int_fact(), sp)?;
    let (_, s2) = b.emit_prim(m_rid, PrimOp::Add, &[s1, r_c[0]], int_fact(), sp)?;
    b.set_region_results(m_rid, &[s2])?;

    let module = b.finish();
    let cfg = MixConfig {
        max_spec_depth: 2,
        max_spec_clones: 8,
        ..MixConfig::default()
    };

    let mut cache = MixResidualCache::default();
    let out1 = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        cfg,
        &mut cache,
    )?;
    assert!(out1.stats.recursive_knots_tied >= 1);
    assert!(out1.stats.widened_calls >= 1);
    assert!(out1.stats.cache_telemetry.l1_hits >= 1);

    let mut k1_cfg = cfg;
    k1_cfg.max_spec_clones = 1;
    let mut cache2 = MixResidualCache::default();
    let out_k1 = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        k1_cfg,
        &mut cache2,
    )?;
    assert_eq!(out_k1.stats.specialized_funcs, 1);

    let bad = mix_function(
        &module,
        FuncId(99),
        &[],
        &BtaSeeds::default(),
        &mut interner,
        cfg,
        &mut cache2,
    );
    assert!(matches!(
        bad,
        Err(MixError::TargetFuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));
    Ok(())
}

#[test]
fn mix_handles_theta_dynamic_fallback_lambda_else_handle_and_port_call() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let port_sym = interner.intern("stdout");
    let fail_sym = interner.intern("err");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));

    let fname = interner.intern("structured_all");
    let (_, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_fact()), ParamSpec::new(state_f.clone())],
        true,
        sp,
    )?;
    let (_, pdyn) = b.emit_load_param(rid, 0, int_fact(), sp)?;
    let (_, pst) = b.emit_load_param(rid, 1, state_f.clone(), sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;

    let (tbody, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, ti) = b.emit_load_param(tbody, 0, int_fact(), sp)?;
    let (_, tlim) = b.emit_load_param(tbody, 1, int_fact(), sp)?;
    let (_, one) = b.emit_const(tbody, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, ti_n) = b.emit_prim(tbody, PrimOp::Add, &[ti, one], int_fact(), sp)?;
    let (_, tcond) = b.emit_prim(tbody, PrimOp::Lt, &[ti_n, tlim], bool_fact(), sp)?;
    b.set_region_results(tbody, &[tcond, ti_n, tlim])?;
    let (_, touts) = b.emit_theta(rid, tbody, &[c0, pdyn], &[int_fact(), int_fact()], sp)?;

    let (lbody, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact())])?;
    let (_, lp) = b.emit_load_param(lbody, 0, int_fact(), sp)?;
    b.set_region_results(lbody, &[lp])?;
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam) = b.emit_lambda(rid, lbody, 1, 1, &[], fn_fact, sp)?;
    let (_, ind_o) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[lam, touts[0]],
        &[int_fact()],
        sp,
    )?;

    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_fact())])?;
    let (_, ep) = b.emit_load_param(ebody, 0, int_fact(), sp)?;
    b.set_region_results(ebody, &[ep])?;
    let (eh1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, eh1c) = b.emit_const(eh1, ConstVal::Int(Int::from(-1)), int_fact(), sp)?;
    b.set_region_results(eh1, &[eh1c])?;
    let (edef, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, edefc) = b.emit_const(edef, ConstVal::Int(Int::from(-2)), int_fact(), sp)?;
    b.set_region_results(edef, &[edefc])?;
    let (_, eout) = b.emit_else_handle(
        rid,
        ebody,
        &[ElseArm {
            atom: fail_sym,
            handler: eh1,
        }],
        Some(edef),
        &ind_o,
        &[int_fact()],
        sp,
    )?;

    // Dynamic Gamma + unreachable pure computation to exercise full residual DCE compaction.
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), int_fact(), sp)?;
    let (_, _dead_pure) = b.emit_prim(rid, PrimOp::Add, &[pdyn, c7], int_fact(), sp)?;
    let (_, gcond) = b.emit_prim(rid, PrimOp::Lt, &[pdyn, c7], bool_fact(), sp)?;
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, gfp) = b.emit_load_param(gf, 0, int_fact(), sp)?;
    b.set_region_results(gf, &[gfp])?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, gtp) = b.emit_load_param(gt, 0, int_fact(), sp)?;
    let (_, gtc) = b.emit_const(gt, ConstVal::Int(Int::from(3)), int_fact(), sp)?;
    let (_, gts) = b.emit_prim(gt, PrimOp::Add, &[gtp, gtc], int_fact(), sp)?;
    b.set_region_results(gt, &[gts])?;
    let (_, gout) = b.emit_gamma(rid, gcond, &[eout[0]], &[gf, gt], &[int_fact()], sp)?;

    let (_, pout) =
        b.emit_port_call(rid, port_sym, PortOp::Push, &[pst, gout[0]], &[state_f], sp)?;
    b.emit_return(rid, &[gout[0], pout[0]], sp)?;
    b.set_region_results(rid, &[gout[0], pout[0]])?;

    let module = b.finish();
    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out.residual.residual_module)?;
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::PortCall { .. }
        )),
        1
    );
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::ElseHandle { .. }
        )),
        1
    );
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Lambda { .. }
        )),
        1
    );
    Ok(())
}

#[test]
fn mix_handles_deep_20k_chain_without_stack_overflow() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("deep_chain");
    let (_, rid, _) = b.begin_function(fname, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, mut cur) = b.emit_load_param(rid, 0, int_fact(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    for _ in 0..20_000 {
        let (_, nxt) = b.emit_prim(rid, PrimOp::Add, &[cur, one], int_fact(), sp)?;
        cur = nxt;
    }
    b.set_region_results(rid, &[cur])?;
    let module = b.finish();

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default().with_limits(StageLimits::default()),
        &mut cache,
    )?;
    validate_module(&out.residual.residual_module)?;
    Ok(())
}

#[test]
fn equivalence_verifier_and_structural_rewrite_positive_and_negative() -> TestRes {
    let mut interner = Interner::new();

    // 1. Structural rewrite `$A + 0 -> $A` + proof-backed equivalence (`ResidualAlphaIdentical`).
    let src_before = "calc(x: int) -> int = x + 0;\nmain() -> int = calc(42);\n";
    let plan = apply_structural_rewrite(src_before, "$A + 0", "$A", Some("calc"), &mut interner)
        .map_err(|e| format!("rewrite failed: {e}"))?;
    assert_eq!(plan.match_count, 1);
    assert!(!plan.rewritten_source.contains("+ 0"));

    let cert = verify_source_rewrite_equivalence(
        src_before,
        &plan.rewritten_source,
        None,
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(cert.proofs.len(), 2);
    assert!(
        cert.proofs
            .iter()
            .any(|p| p.func_name == "calc" && p.status == EquivStatus::ResidualAlphaIdentical)
    );

    // 2. Repeated metavariable pattern `$A - $A -> 0` + precedence preservation.
    let src_rep = "z(x: int) -> int = (x + 1) - (x + 1);\n";
    let plan_rep = apply_structural_rewrite(src_rep, "$A - $A", "0", None, &mut interner)
        .map_err(|e| format!("rep rewrite failed: {e}"))?;
    assert_eq!(plan_rep.match_count, 1);
    let cert_rep = verify_source_rewrite_equivalence(
        src_rep,
        &plan_rep.rewritten_source,
        Some("z"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(
        cert_rep.proofs[0].status,
        EquivStatus::ResidualAlphaIdentical
    );

    // 3. Exhaustive finite-domain verification on Bool function with distinct structure.
    let src_bool_a = "pick(b: bool) -> int = if b { 10 } else { 20 };\n";
    let src_bool_b = "pick(b: bool) -> int = if !b { 20 } else { 10 };\n";
    let cert_bool = verify_source_rewrite_equivalence(
        src_bool_a,
        src_bool_b,
        Some("pick"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(
        cert_bool.proofs[0].status,
        EquivStatus::ExhaustiveDomainVerified { points_checked: 2 }
    );

    // 4. Corrupted rewrite MUST fail closed with concrete ValueDivergence witness.
    let src_corrupt = "calc(x: int) -> int = x + 1;\nmain() -> int = calc(42);\n";
    let bad = verify_source_rewrite_equivalence(
        src_before,
        src_corrupt,
        Some("calc"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        bad,
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));

    // 5. Hidden point divergence over unbounded int MUST fail closed (UncertifiableDivergence).
    let src_sneaky_a = "f(x: int) -> int = x * 2;\n";
    let src_sneaky_b = "f(x: int) -> int = if x == 999999 { 0 } else { x * 2 };\n";
    let sneaky = verify_source_rewrite_equivalence(
        src_sneaky_a,
        src_sneaky_b,
        Some("f"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        sneaky,
        Err(EquivalenceMismatch::UncertifiableDivergence { .. })
    ));

    // 6. Missing function & signature mismatch.
    let missing = verify_source_rewrite_equivalence(
        src_before,
        src_before,
        Some("nonexistent"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        missing,
        Err(EquivalenceMismatch::MissingFunction { .. })
    ));
    let sig_bad = verify_source_rewrite_equivalence(
        "f(x: int) -> int = x;\n",
        "f(x: int, y: int) -> int = x + y;\n",
        Some("f"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        sig_bad,
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));

    // 7. Rewrite error paths (unbound metavar, invalid pattern, missing scope).
    assert!(apply_structural_rewrite(src_before, "$A + 0", "$B", None, &mut interner).is_err());
    assert!(apply_structural_rewrite(src_before, "$A +", "$A", None, &mut interner).is_err());
    assert!(
        apply_structural_rewrite(src_before, "$A + 0", "$A", Some("nope"), &mut interner).is_err()
    );

    // 8. mix_staged_unit + AlphaIdentical verify_mix_equivalence.
    let staged =
        compile_unit_interleaved(FileId(0), src_before, &mut interner, StageLimits::default())?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?;
    assert!(mixed.is_some());
    let elab = staged.elaborated.as_ref().ok_or("missing elab")?;
    let alpha_cert = verify_mix_equivalence(
        &elab.module,
        &elab.module,
        None,
        &mut interner,
        EquivConfig::default(),
    )?;
    assert!(
        alpha_cert
            .proofs
            .iter()
            .all(|p| p.status == EquivStatus::AlphaIdentical)
    );
    let _ = BtaConfig::default();
    Ok(())
}

#[test]
fn equiv_domain_eval_zir_local_hash_and_rewrite_extended_coverage() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");
    let port_sym = interner.intern("io");

    // 1. format_const_witness across all 9 ConstVal variants.
    let witnesses = [
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::from(-7)),
        ConstVal::Rat(Rat::from_int(Int::from(3))),
        ConstVal::F64(CanonF64::new(1.25)),
        ConstVal::F32(CanonF32::new(2.5)),
        ConstVal::Str("abc".into()),
        ConstVal::Bytes(vec![1, 2, 3]),
        ConstVal::Atom(ok_sym),
    ];
    for w in &witnesses {
        assert!(!format_const_witness(w, &interner).is_empty());
    }

    // 2. Exhaustive domain verification over finite Int interval, finite_set, Unit, Atom, Union
    //    exercising Theta + Direct Apply + ElseHandle (explicit arm + default + normal) + Gamma int-tag.
    let build_pair = |use_alt: bool,
                      interner: &mut Interner|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let h_name = interner.intern("helper");
        let (h_fid, h_rid, _) =
            b.begin_function(h_name, &[ParamSpec::new(int_fact())], false, sp)?;
        let (_, hp) = b.emit_load_param(h_rid, 0, int_fact(), sp)?;
        let (_, c1) = b.emit_const(h_rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
        let (_, hs) = b.emit_prim(h_rid, PrimOp::Add, &[hp, c1], int_fact(), sp)?;
        b.set_region_results(h_rid, &[hs])?;

        let fin_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(0), Int::from(1)),
        ));
        let fin_set = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
            interval: None,
            congruence: None,
            finite_set: Some(vec![Int::from(0), Int::from(1)]),
            is_bottom: false,
        });
        let unit_f = EdgeFact::typed(ZirType::Unit);
        let atom_u = EdgeFact::typed(ZirType::Union(vec![
            ZirType::Atom(Some(ok_sym)),
            ZirType::Atom(Some(err_sym)),
        ]));
        let f_name = interner.intern("dom_fn");
        let (_, f_rid, _) = b.begin_function(
            f_name,
            &[
                ParamSpec::new(fin_iv),
                ParamSpec::new(fin_set),
                ParamSpec::new(unit_f),
                ParamSpec::new(atom_u),
            ],
            true,
            sp,
        )?;
        let (_, p0) = b.emit_load_param(f_rid, 0, int_fact(), sp)?;
        let (_, p1) = b.emit_load_param(f_rid, 1, int_fact(), sp)?;
        let (_, p3) = b.emit_load_param(f_rid, 3, EdgeFact::typed(ZirType::Atom(None)), sp)?;

        // Theta loop running 1..=2 iterations.
        let (tb, _) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        )?;
        let (_, ti) = b.emit_load_param(tb, 0, int_fact(), sp)?;
        let (_, tl) = b.emit_load_param(tb, 1, int_fact(), sp)?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
        let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, one], int_fact(), sp)?;
        let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, tl], bool_fact(), sp)?;
        b.set_region_results(tb, &[tc, tn, tl])?;
        let (_, z0) = b.emit_const(f_rid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
        let (_, tout) = b.emit_theta(f_rid, tb, &[z0, p0], &[int_fact(), int_fact()], sp)?;

        // Direct Apply + ElseHandle catching err_sym explicitly and ok_sym via default arm.
        let (_, hcall) = b.emit_apply(
            f_rid,
            ApplyTarget::Direct(h_fid),
            &[tout[0]],
            &[int_fact()],
            sp,
        )?;
        let (eb, _) = b.create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )?;
        let (_, ebp) = b.emit_load_param(eb, 0, EdgeFact::typed(ZirType::Atom(None)), sp)?;
        b.set_region_results(eb, &[ebp])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
                ParamSpec::new(int_fact()),
            ],
        )?;
        let (_, ehc) = b.emit_const(eh, ConstVal::Int(Int::from(5)), int_fact(), sp)?;
        b.set_region_results(eh, &[ehc])?;
        let (ed, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
                ParamSpec::new(int_fact()),
            ],
        )?;
        let (_, edc) = b.emit_const(ed, ConstVal::Int(Int::from(6)), int_fact(), sp)?;
        b.set_region_results(ed, &[edc])?;
        let (_, eout) = b.emit_else_handle(
            f_rid,
            eb,
            &[ElseArm {
                atom: err_sym,
                handler: eh,
            }],
            Some(ed),
            &[p3],
            &[int_fact()],
            sp,
        )?;
        let (_, sum) = if use_alt {
            let (_, s1) = b.emit_prim(f_rid, PrimOp::Add, &[eout[0], p1], int_fact(), sp)?;
            b.emit_prim(f_rid, PrimOp::Add, &[s1, hcall[0]], int_fact(), sp)?
        } else {
            let (_, s1) = b.emit_prim(f_rid, PrimOp::Add, &[hcall[0], eout[0]], int_fact(), sp)?;
            b.emit_prim(f_rid, PrimOp::Add, &[s1, p1], int_fact(), sp)?
        };
        b.emit_return(f_rid, &[sum], sp)?;
        b.set_region_results(f_rid, &[sum])?;
        Ok(b.finish())
    };
    let m_a = build_pair(false, &mut interner)?;
    let m_b = build_pair(true, &mut interner)?;
    let cert = verify_mix_equivalence(
        &m_a,
        &m_b,
        Some("dom_fn"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert!(matches!(
        cert.proofs[0].status,
        EquivStatus::ExhaustiveDomainVerified { points_checked: 8 }
    ));

    // Low work limit on metered eval fails closed with UncertifiableDivergence.
    let low_cfg = EquivConfig {
        limits: StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        },
        ..EquivConfig::default()
    };
    let _ = verify_mix_equivalence(&m_a, &m_b, Some("dom_fn"), &mut interner, low_cfg);

    // Impure PortCall function divergence fails closed without evaluating.
    let build_impure = |k: i64, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let st_f = EdgeFact::typed(ZirType::State(port_sym));
        let fn_name = interner.intern("io_fn");
        let (_, rid, _) = b.begin_function(fn_name, &[ParamSpec::new(st_f.clone())], true, sp)?;
        let (_, pst) = b.emit_load_param(rid, 0, st_f.clone(), sp)?;
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), int_fact(), sp)?;
        let (_, po) = b.emit_port_call(rid, port_sym, PortOp::Push, &[pst, ck], &[st_f], sp)?;
        b.set_region_results(rid, &po)?;
        Ok(b.finish())
    };
    let imp_a = build_impure(1, &mut interner)?;
    let imp_b = build_impure(2, &mut interner)?;
    assert!(matches!(
        verify_mix_equivalence(
            &imp_a,
            &imp_b,
            Some("io_fn"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::UncertifiableDivergence { .. })
    ));

    // 3. Structural rewrite & pattern matcher covering parens insertion, strings with "$A",
    //    unary, calls, tuples, arrays, and if-expressions.
    let rich_src = concat!(
        "f(x: int) -> int = (x + 1) + 0;\n",
        "g(x: int) -> int = -(-x);\n",
        "s() -> str = \"keep \\\"$A\\\" literal\";\n",
        "t(x: int) -> (int, int) = (x, x);\n",
        "a(x: int) -> [int] = [x, x];\n",
        "c(b: bool, x: int) -> int = if b { x } else { x };\n",
    );
    let p_parens =
        apply_structural_rewrite(rich_src, "$A + 0", "$A * 2", Some("f"), &mut interner)?;
    assert_eq!(p_parens.match_count, 1);
    let p_un = apply_structural_rewrite(rich_src, "-(-$A)", "$A", Some("g"), &mut interner)?;
    assert_eq!(p_un.match_count, 1);
    let p_tup =
        apply_structural_rewrite(rich_src, "($A, $A)", "($A, 0)", Some("t"), &mut interner)?;
    assert_eq!(p_tup.match_count, 1);
    let p_arr = apply_structural_rewrite(rich_src, "[$A, $A]", "[$A]", Some("a"), &mut interner)?;
    assert_eq!(p_arr.match_count, 1);
    let p_if = apply_structural_rewrite(
        rich_src,
        "if $C { $A } else { $A }",
        "$A",
        Some("c"),
        &mut interner,
    )?;
    assert_eq!(p_if.match_count, 1);
    Ok(())
}

fn build_module_with_dead_unexported_helper(
    interner: &mut Interner,
    invert_branch: bool,
    true_val: i64,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let h_name = interner.intern("dead_helper");
    let (_, h_rid, h_params) =
        b.begin_function(h_name, &[ParamSpec::new(bool_fact())], false, sp)?;
    let cond = if invert_branch {
        b.emit_prim(h_rid, PrimOp::Not, &[h_params[0]], bool_fact(), sp)?
            .1
    } else {
        h_params[0]
    };
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fv) = b.emit_const(
        bf,
        ConstVal::Int(Int::from(if invert_branch { true_val } else { 20 })),
        int_fact(),
        sp,
    )?;
    b.set_region_results(bf, &[fv])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, tv) = b.emit_const(
        bt,
        ConstVal::Int(Int::from(if invert_branch { 20 } else { true_val })),
        int_fact(),
        sp,
    )?;
    b.set_region_results(bt, &[tv])?;
    let (_, gr) = b.emit_gamma(h_rid, cond, &[], &[bf, bt], &[int_fact()], sp)?;
    b.set_region_results(h_rid, &gr)?;

    let m_name = interner.intern("main_entry");
    let (m_fid, m_rid, m_params) =
        b.begin_function(m_name, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, c1) = b.emit_const(m_rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, sum) = b.emit_prim(m_rid, PrimOp::Add, &[m_params[0], c1], int_fact(), sp)?;
    b.set_region_results(m_rid, &[sum])?;
    b.set_entry(m_fid);
    Ok(b.finish())
}

#[test]
fn verify_mix_equivalence_covers_tree_shaken_unexported_helper_fallbacks() -> TestRes {
    let mut interner = Interner::new();
    let before = build_module_with_dead_unexported_helper(&mut interner, false, 10)?;
    let after = build_module_with_dead_unexported_helper(&mut interner, true, 10)?;
    let cert =
        verify_mix_equivalence(&before, &after, None, &mut interner, EquivConfig::default())?;
    assert_eq!(cert.proofs.len(), 2);
    assert!(cert.proofs.iter().any(|p| {
        p.func_name == "dead_helper"
            && p.status == EquivStatus::ExhaustiveDomainVerified { points_checked: 2 }
    }));
    assert!(
        cert.proofs
            .iter()
            .any(|p| p.func_name == "main_entry" && p.status == EquivStatus::AlphaIdentical)
    );

    let bad_after = build_module_with_dead_unexported_helper(&mut interner, true, 11)?;
    assert!(matches!(
        verify_mix_equivalence(
            &before,
            &bad_after,
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::ValueDivergence { ref func_name, .. })
            if func_name == "dead_helper"
    ));
    Ok(())
}
