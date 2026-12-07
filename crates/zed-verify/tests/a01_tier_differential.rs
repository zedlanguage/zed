#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `P01 / P0-2`:
//! verifies that deferred-digest replay runs full `validate_module` +
//! `alpha_hash_module` at `finish()` (rejecting tampered final state with
//! `AfterHashMismatch`), hands off cleanly inside `verify_combined_cert`, and
//! matches `replay_law_trace` across Tier-1 and deferred fixtures.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, LawReplayContext, LawReplayError, RewriteStep,
    StepJustification, VerifyCert, replay_law_cert, replay_law_trace, verify_combined_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, RegionKind, ZirModule,
    ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_direct_call_mod(
    interner: &mut Interner,
    dead_vals: &[i64],
) -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (id_f, id_r, id_p) = b.begin_function(
        interner.intern("id"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    b.set_region_results(id_r, &[id_p[0]])?;
    let (fid, root, ps) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, call_out) = b.emit_apply(
        root,
        ApplyTarget::Direct(id_f),
        &[ps[0]],
        std::slice::from_ref(&f_int()),
        sp(),
    )?;
    let mut dead_ids = Vec::with_capacity(dead_vals.len());
    for &k in dead_vals {
        let (nid, _) = b.emit_const(root, ConstVal::Int(Int::from(k)), f_int(), sp())?;
        dead_ids.push(nid.0);
    }
    b.set_region_results(root, &call_out)?;
    Ok((b.finish(), dead_ids))
}

fn build_parbool_mod(
    interner: &mut Interner,
    dead_vals: &[i64],
) -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("pb_diff"), &[], true, sp())?;
    b.set_entry(fid);
    let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pv) = b.emit_par_bool(root, ParBoolOp::And, false, &[], &[b0, b1], f_bool(), sp())?;
    let mut dead_ids = Vec::with_capacity(dead_vals.len());
    for &k in dead_vals {
        let (nid, _) = b.emit_const(root, ConstVal::Int(Int::from(k)), f_int(), sp())?;
        dead_ids.push(nid.0);
    }
    b.set_region_results(root, &[pv])?;
    let (_, t0) = b.emit_const(b0, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(b0, &[t0])?;
    let (_, t1) = b.emit_const(b1, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(b1, &[t1])?;
    Ok((b.finish(), dead_ids))
}

fn build_prune_cert(
    states: &[ZirModule],
    matched_per_step: &[u32],
    interner: &Interner,
) -> Result<VerifyCert, Box<dyn Error>> {
    let mut hashes = Vec::with_capacity(states.len());
    for m in states {
        hashes.push(alpha_hash_module(m, interner)?);
    }
    let mut steps = Vec::with_capacity(matched_per_step.len());
    for (i, &id) in matched_per_step.iter().enumerate() {
        steps.push(RewriteStep {
            before: hashes[i],
            after: hashes[i + 1],
            matched: vec![id],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        });
    }
    Ok(VerifyCert {
        initial: hashes[0],
        final_addr: hashes[hashes.len() - 1],
        steps,
    })
}

#[test]
fn deferred_tier_final_check_rejects_tampered_last_step_matched_node() -> TestRes {
    let mut interner = Interner::new();
    // 4 dead constants [2, 3, 4, 7]; valid cert prunes 4, then 3, then 2 (leaving 7).
    let (m0, d0) = build_direct_call_mod(&mut interner, &[2, 3, 4, 7])?;
    let (m1, _) = build_direct_call_mod(&mut interner, &[2, 3, 7])?;
    let (m2, _) = build_direct_call_mod(&mut interner, &[2, 7])?;
    let (m3, _) = build_direct_call_mod(&mut interner, &[7])?;
    let states = [m0, m1, m2, m3];
    // Raw IDs of [2, 3, 4, 7] are [1, 2, 3, 4]. Prune 4 (id 3), 3 (id 2), 2 (id 1).
    let cert = build_prune_cert(&states, &[d0[2], d0[1], d0[0]], &interner)?;
    let ctx = LawReplayContext::default();
    let cctx = CombinedReplayContext::default();
    let trace_refs: Vec<&ZirModule> = states[1..].iter().collect();

    assert_eq!(
        replay_law_cert(&states[0], &states[3], &cert, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&states[0], &trace_refs, &cert, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(&states[0], &states[3], &cert, &interner, &cctx)?.grade,
        Grade::Proved
    );

    // Tamper step 2 to prune `7` (compact id 2 after 4 & 3 removed) instead of `2` (id 1):
    // every step is locally valid, so only `finish()` catches the final hash mismatch.
    let mut tampered = cert;
    tampered.steps[2].matched = vec![d0[3] - 2];
    assert_eq!(
        replay_law_cert(&states[0], &states[3], &tampered, &interner, &ctx),
        Err(LawReplayError::AfterHashMismatch { step: 3 })
    );
    assert!(verify_combined_cert(&states[0], &states[3], &tampered, &interner, &cctx).is_err());
    Ok(())
}

#[test]
fn deferred_tier_parbool_matches_trace_replay_on_ok_and_err() -> TestRes {
    let mut interner = Interner::new();
    let (m0, d0) = build_parbool_mod(&mut interner, &[10, 20])?;
    let (m1, _) = build_parbool_mod(&mut interner, &[10])?;
    let (m2, _) = build_parbool_mod(&mut interner, &[])?;
    let states = [m0, m1, m2];
    // Root nodes are emitted before branch nodes, so raw IDs match compact BFS IDs on every step.
    let cert = build_prune_cert(&states, &[d0[1], d0[0]], &interner)?;
    let ctx = LawReplayContext::default();
    let trace_refs: Vec<&ZirModule> = states[1..].iter().collect();

    assert_eq!(
        replay_law_cert(&states[0], &states[2], &cert, &interner, &ctx),
        replay_law_trace(&states[0], &trace_refs, &cert, &interner, &ctx)
    );
    assert_eq!(
        replay_law_cert(&states[0], &states[2], &cert, &interner, &ctx)?,
        Grade::Proved
    );

    // SideConditionFailed parity on live `ParBool` node (raw id d0[0] - 1).
    let mut bad_cert = cert;
    bad_cert.steps[0].matched = vec![d0[0] - 1];
    assert_eq!(
        replay_law_cert(&states[0], &states[2], &bad_cert, &interner, &ctx).is_err(),
        replay_law_trace(&states[0], &trace_refs, &bad_cert, &interner, &ctx).is_err()
    );
    Ok(())
}

#[test]
fn deferred_tier_port_commutation_exercises_non_simple_emitted_node_refresh() -> TestRes {
    use zed_verify::PortCommutePolicy;
    use zed_zir::{PortOp, Purity};
    let mut interner = Interner::new();
    let port = interner.intern("kv");
    let st_f = EdgeFact::typed(ZirType::State(port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_f.clone()
    };
    let build_pair = |int: &mut Interner,
                      k_first: i64,
                      k_second: i64|
     -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) =
            b.begin_function(int.intern("id_i"), &[ParamSpec::new(f_int())], false, sp())?;
        b.set_region_results(hr, &[hp[0]])?;
        let (fid, root, ps) = b.begin_function(
            int.intern("port_def"),
            &[ParamSpec::new(st_f.clone()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, _) = b.emit_apply(
            root,
            ApplyTarget::Direct(hf),
            &[ps[1]],
            std::slice::from_ref(&f_int()),
            sp(),
        )?;
        let (_, ka) = b.emit_const(root, ConstVal::Int(Int::from(k_first)), f_int(), sp())?;
        let (_, kb) = b.emit_const(root, ConstVal::Int(Int::from(k_second)), f_int(), sp())?;
        let (p1, o1) = b.emit_port_call(
            root,
            port,
            PortOp::Push,
            &[ps[0], ka],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        let (p2, o2) = b.emit_port_call(
            root,
            port,
            PortOp::Push,
            &[o1[0], kb],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        b.set_region_results(root, &[o2[0]])?;
        Ok((b.finish(), vec![p1.0, p2.0]))
    };
    let (before, mut matched) = build_pair(&mut interner, 20, 10)?;
    matched.sort_unstable();
    let (after, _) = build_pair(&mut interner, 10, 20)?;
    let bh = alpha_hash_module(&before, &interner)?;
    let ah = alpha_hash_module(&after, &interner)?;
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![RewriteStep {
            before: bh,
            after: ah,
            matched,
            justification: StepJustification::Law {
                law: AlgebraLawId::PortCommutationBarrier,
                side: None,
            },
        }],
    };
    let mut ctx = LawReplayContext::default();
    ctx.port_commutativity.insert(port, PortCommutePolicy::All);
    assert_eq!(
        replay_law_cert(&before, &after, &cert, &interner, &ctx)?,
        Grade::Proved
    );
    Ok(())
}

fn build_gamma_map_mod(
    interner: &mut Interner,
    include_gamma: bool,
    include_get: bool,
) -> Result<(ZirModule, u32, u32), Box<dyn Error>> {
    use zed_zir::PrimOp;
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (id_f, id_r, id_p) = b.begin_function(
        interner.intern("id"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    b.set_region_results(id_r, &[id_p[0]])?;
    let (fid, root, ps) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, call_out) = b.emit_apply(
        root,
        ApplyTarget::Direct(id_f),
        &[ps[1]],
        std::slice::from_ref(&f_int()),
        sp(),
    )?;
    let (mut gamma_id, mut get_id) = (0u32, 0u32);
    if include_gamma {
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (gn, _) = b.emit_gamma(
            root,
            ps[0],
            &[],
            &[b0, b1],
            std::slice::from_ref(&f_int()),
            sp(),
        )?;
        gamma_id = gn.0;
        let (_, k0) = b.emit_const(b0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v0) = b.emit_const(b0, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (_, k1) = b.emit_const(b0, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, v1) = b.emit_const(b0, ConstVal::Int(Int::from(8)), f_int(), sp())?;
        let (_, mv) = b.emit_prim(b0, PrimOp::MapMake, &[k0, v0, k1, v1], f_map, sp())?;
        let b0_res = if include_get {
            let (mg, lv) = b.emit_prim(b0, PrimOp::MapGet, &[mv, k0], f_int(), sp())?;
            get_id = mg.0;
            lv
        } else {
            v0
        };
        b.set_region_results(b0, &[b0_res])?;
        let (_, r1) = b.emit_const(b1, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        b.set_region_results(b1, &[r1])?;
    }
    b.set_region_results(root, &call_out)?;
    Ok((b.finish(), gamma_id, get_id))
}

#[test]
fn deferred_tier_child_gamma_purity_propagation_matches_trace() -> TestRes {
    let mut interner = Interner::new();
    let (m0, gamma_id, get_id) = build_gamma_map_mod(&mut interner, true, true)?;
    let (m1, _, _) = build_gamma_map_mod(&mut interner, true, false)?;
    let (m2, _, _) = build_gamma_map_mod(&mut interner, false, false)?;
    let (h0, h1, h2) = (
        alpha_hash_module(&m0, &interner)?,
        alpha_hash_module(&m1, &interner)?,
        alpha_hash_module(&m2, &interner)?,
    );
    let cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![
            RewriteStep {
                before: h0,
                after: h1,
                matched: vec![get_id],
                justification: StepJustification::Law {
                    law: AlgebraLawId::LookupThroughFam,
                    side: None,
                },
            },
            RewriteStep {
                before: h1,
                after: h2,
                matched: vec![gamma_id],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            },
        ],
    };
    let ctx = LawReplayContext::default();
    let cert_res = replay_law_cert(&m0, &m2, &cert, &interner, &ctx);
    let trace_res = replay_law_trace(&m0, &[&m1, &m2], &cert, &interner, &ctx);
    assert_eq!(cert_res, trace_res);
    assert_eq!(cert_res?, Grade::Proved);
    Ok(())
}
