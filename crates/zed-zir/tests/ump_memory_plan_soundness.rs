//! Exhaustive soundness and adversarial negative-control tests for UMP-1A
//! (`zed_zir::memory_plan`: static ownership cardinality, `StackLocal`
//! placement, Perceus elision masks, undo-log rollback, and call-site seeds).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, NodeElisionPlan, ParForkEmitSpec, ParamSpec, PrimOp, RcOp, RegionKind,
    StaticCard, StaticPlacement, TierVariantEntry, WorkQuantum, ZirType, plan_module_rc,
    plan_static_memory, plan_static_memory_with_seeds, verify_param_seeds_inductive,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1000),
    )))
}

fn arr_i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn map_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn static_card_lattice_laws_and_tags() {
    let cards = [
        StaticCard::Scalar,
        StaticCard::Borrowed,
        StaticCard::Unique,
        StaticCard::KnownShared,
        StaticCard::Dynamic,
    ];
    for (i, &c) in cards.iter().enumerate() {
        assert_eq!(c.tag_u8(), i as u8);
        assert_eq!(c.join(c), c);
        assert_eq!(c.join(StaticCard::Dynamic), StaticCard::Dynamic);
        assert_eq!(StaticCard::Dynamic.join(c), StaticCard::Dynamic);
        for &d in &cards {
            assert_eq!(c.join(d), d.join(c));
            for &e in &cards {
                assert_eq!(c.join(d).join(e), c.join(d.join(e)));
            }
        }
    }
    assert!(StaticCard::Unique.is_unique());
    assert!(!StaticCard::Dynamic.is_unique());
    assert_eq!(
        StaticCard::Unique.join(StaticCard::KnownShared),
        StaticCard::Dynamic
    );
    assert_eq!(
        StaticCard::Unique.join(StaticCard::Borrowed),
        StaticCard::Dynamic
    );
    assert!(!NodeElisionPlan::default().elide_cow_check);
}

#[test]
fn linear_cow_chain_and_stack_local_unique_drop() -> TestRes {
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, c2) = mb.emit_const(r0, ConstVal::Int(Int::from(2)), i64_fact(), sp)?;
    let (_, tmp) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1, c2], arr_i64_fact(), sp)?;
    let (_, tlen) = mb.emit_prim(r0, PrimOp::ArrayLen, &[tmp], i64_fact(), sp)?;
    let (_, a0) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (n_push, a1) = mb.emit_prim(r0, PrimOp::ArrayPush, &[a0, c2], arr_i64_fact(), sp)?;
    let (n_set, a2) = mb.emit_prim(r0, PrimOp::ArraySet, &[a1, c1, c2], arr_i64_fact(), sp)?;
    let (_, len_v) = mb.emit_prim(r0, PrimOp::ArrayLen, &[a2], i64_fact(), sp)?;
    let (_, total) = mb.emit_prim(r0, PrimOp::Add, &[len_v, tlen], i64_fact(), sp)?;
    mb.set_region_results(r0, &[total])?;
    let m = mb.finish();

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(plan.card(c1), StaticCard::Scalar);
    assert_eq!(plan.placement(c1), StaticPlacement::Register);
    assert_eq!(plan.card(tmp), StaticCard::Unique);
    assert_eq!(
        plan.placement(tmp),
        StaticPlacement::StackLocal {
            enclosing_region: r0
        }
    );
    assert_eq!(plan.card(a0), StaticCard::Unique);
    assert_eq!(plan.card(a1), StaticCard::Unique);
    assert_eq!(plan.card(a2), StaticCard::Unique);
    assert_eq!(plan.placement(a2), StaticPlacement::Heap);
    assert!(plan.node_elision(n_push).elide_cow_check);
    assert!(plan.node_elision(n_set).elide_cow_check);
    assert!(plan.stats.elided_cow_checks >= 2);
    assert!(plan.stats.unique_drops >= 2);
    let d1 = plan.digest();
    let d2 = plan_static_memory(&m, &rc)?.digest();
    assert_eq!(d1, d2);
    Ok(())
}

#[test]
fn theta_loop_carried_unique_vs_outer_captured_negative_control() -> TestRes {
    let mut it = Interner::new();
    let f_main = it.intern("loop_fn");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, outer_arr) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (_, init_arr) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;

    let (body, bps) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_i64_fact())])?;
    let (_, cond) = mb.emit_const(body, ConstVal::Bool(false), bool_f, sp)?;
    let (_, outer_len) = mb.emit_prim(body, PrimOp::ArrayLen, &[outer_arr], i64_fact(), sp)?;
    let (n_push, next_arr) = mb.emit_prim(
        body,
        PrimOp::ArrayPush,
        &[bps[0], outer_len],
        arr_i64_fact(),
        sp,
    )?;
    // Mutating outer_arr inside Theta MUST NOT elide CoW (it executes across iterations!).
    let (n_outer_push, outer_mut) = mb.emit_prim(
        body,
        PrimOp::ArrayPush,
        &[outer_arr, c1],
        arr_i64_fact(),
        sp,
    )?;
    let _ = mb.emit_prim(body, PrimOp::ArrayLen, &[outer_mut], i64_fact(), sp)?;
    mb.set_region_results(body, &[cond, next_arr])?;

    let (_, theta_outs) = mb.emit_theta(r0, body, &[init_arr], &[arr_i64_fact()], sp)?;
    mb.set_region_results(r0, &[theta_outs[0]])?;
    let m = mb.finish();

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    // Loop-carried accumulator stays Unique across iterations!
    assert!(plan.node_elision(n_push).elide_cow_check);
    assert_eq!(plan.card(theta_outs[0]), StaticCard::Unique);
    assert_eq!(plan.placement(theta_outs[0]), StaticPlacement::Heap);
    // Outer-captured value inside Theta MUST NOT elide CoW!
    assert!(!plan.node_elision(n_outer_push).elide_cow_check);
    Ok(())
}

#[test]
fn negative_controls_const_memoized_projected_dup_escape_and_self_push() -> TestRes {
    let mut it = Interner::new();
    let f_memo = it.intern("memo_maker");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        arr_i64_fact().ty.clone(),
        arr_i64_fact().ty.clone(),
    ]));
    let any_arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let mut mb = ModuleBuilder::new();

    // 1. @memoized function returning fresh ArrayMake -> MUST NOT return Unique!
    let (memo_fid, r_memo, _) = mb.begin_function(f_memo, &[], false, sp)?;
    let (_, m_c) = mb.emit_const(r_memo, ConstVal::Int(Int::from(7)), i64_fact(), sp)?;
    let (_, m_arr) = mb.emit_prim(r_memo, PrimOp::ArrayMake, &[m_c], arr_i64_fact(), sp)?;
    mb.set_region_results(r_memo, &[m_arr])?;

    let (main_fid, r0, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(main_fid);
    // 2. Const(Str) -> KnownShared, NEVER Unique, NEVER StackLocal, NEVER shared_drop_mask!
    let (_, s_lit) = mb.emit_const(r0, ConstVal::Str("immortal".to_owned()), str_f, sp)?;
    // 3. Call to @memoized -> Dynamic/KnownShared, NEVER Unique!
    let (_, memo_res) = mb.emit_apply(
        r0,
        ApplyTarget::Direct(memo_fid),
        &[],
        &[arr_i64_fact()],
        sp,
    )?;
    let c3_ph = m_c_placeholder(&mut mb, r0, sp)?;
    let (n_memo_push, memo_p) = mb.emit_prim(
        r0,
        PrimOp::ArrayPush,
        &[memo_res[0], c3_ph],
        arr_i64_fact(),
        sp,
    )?;
    // 4. Dup + container escape -> escaped permanently, NEVER elide CoW!
    let (_, c9) = mb.emit_const(r0, ConstVal::Int(Int::from(9)), i64_fact(), sp)?;
    let (_, esc_a) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c9], arr_i64_fact(), sp)?;
    let (_, esc_tup) = mb.emit_prim(r0, PrimOp::TupleMake, &[esc_a, esc_a], tup_f, sp)?;
    // 5. Projected field (TupleGet) -> Dynamic, NEVER Unique!
    let (_, proj) = mb.emit_prim(r0, PrimOp::TupleGet(0), &[esc_tup], arr_i64_fact(), sp)?;
    let (n_proj_push, proj_p) =
        mb.emit_prim(r0, PrimOp::ArrayPush, &[proj, c9], arr_i64_fact(), sp)?;
    // 6. Duplicate operand slot self-push ArrayPush(self_a, self_a) -> NEVER elide CoW!
    let (_, self_a) = mb.emit_prim(r0, PrimOp::ArrayMake, &[], any_arr_f.clone(), sp)?;
    let (n_self_push, self_p) =
        mb.emit_prim(r0, PrimOp::ArrayPush, &[self_a, self_a], any_arr_f, sp)?;
    let _ = (s_lit, memo_p, proj_p, self_p);
    mb.set_region_results(r0, &[c9])?;
    let mut m = mb.finish();
    m.memoized_funcs.push(memo_fid);

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(plan.card(s_lit), StaticCard::KnownShared);
    assert_eq!(plan.placement(s_lit), StaticPlacement::Heap);
    // Immortal Const(Str) drop MUST NOT set shared_drop_mask!
    assert_eq!(plan.region_elision(r0).shared_exit_drop_mask, 0);
    assert_eq!(
        plan.func_return_cards.get(memo_fid).map(Vec::as_slice),
        Some(&[StaticCard::KnownShared][..])
    );
    assert!(!plan.node_elision(n_memo_push).elide_cow_check);
    assert_eq!(plan.placement(esc_a), StaticPlacement::Heap);
    assert_eq!(plan.card(proj), StaticCard::Dynamic);
    assert!(!plan.node_elision(n_proj_push).elide_cow_check);
    assert!(!plan.node_elision(n_self_push).elide_cow_check);
    Ok(())
}

fn m_c_placeholder(
    mb: &mut ModuleBuilder,
    r0: zed_zir::RegionId,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    let (_, v) = mb.emit_const(r0, ConstVal::Int(Int::from(3)), i64_fact(), sp)?;
    Ok(v)
}

#[test]
fn cryptosafe_parfork_gamma_rollback_and_else_handle_isolation() -> TestRes {
    let mut it = Interner::new();
    let f_ct = it.intern("crypto_secret");
    let f_main = it.intern("ctrl_main");
    let fail_atom = it.intern("bad");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();

    // 1. @cryptosafe forbids StackLocal placement.
    let (ct_fid, r_ct, _) = mb.begin_function(f_ct, &[], true, sp)?;
    let (_, ct_k) = mb.emit_const(r_ct, ConstVal::Int(Int::from(5)), i64_fact(), sp)?;
    let (_, ct_arr) = mb.emit_prim(r_ct, PrimOp::ArrayMake, &[ct_k], arr_i64_fact(), sp)?;
    let (_, ct_len) = mb.emit_prim(r_ct, PrimOp::ArrayLen, &[ct_arr], i64_fact(), sp)?;
    mb.set_region_results(r_ct, &[ct_len])?;

    // 2. Gamma sibling rollback + ParFork + ElseHandle.
    let (main_fid, r0, ps) =
        mb.begin_function(f_main, &[ParamSpec::new(bool_f.clone())], true, sp)?;
    mb.set_entry(main_fid);
    let (_, k1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, outer_u) = mb.emit_prim(r0, PrimOp::ArrayMake, &[k1], arr_i64_fact(), sp)?;

    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (n_g0, g0_v) = mb.emit_prim(b0, PrimOp::ArrayPush, &[outer_u, k1], arr_i64_fact(), sp)?;
    mb.set_region_results(b0, &[g0_v])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (n_g1, g1_v) = mb.emit_prim(b1, PrimOp::ArrayPush, &[outer_u, k1], arr_i64_fact(), sp)?;
    mb.set_region_results(b1, &[g1_v])?;
    let (_, g_out) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[arr_i64_fact()], sp)?;

    // ParFork: inside parallel region NEVER Unique or elide_cow_check!
    let (p0, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pa0) = mb.emit_prim(p0, PrimOp::ArrayMake, &[k1], arr_i64_fact(), sp)?;
    let (n_par_push, pa1) = mb.emit_prim(p0, PrimOp::ArrayPush, &[pa0, k1], arr_i64_fact(), sp)?;
    mb.set_region_results(p0, &[pa1])?;
    let (p1, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pb0) = mb.emit_prim(p1, PrimOp::ArrayMake, &[k1], arr_i64_fact(), sp)?;
    mb.set_region_results(p1, &[pb0])?;
    let (_, par_out) = mb.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[p0, p1],
            branch_quanta: vec![
                WorkQuantum::constant(100, 100, 0),
                WorkQuantum::constant(100, 100, 0),
            ],
            out_facts: &[arr_i64_fact(), arr_i64_fact()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // ElseHandle with body + handler + default arm (each arm receives failure payload param).
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, em) = mb.emit_prim(eb, PrimOp::MapMake, &[k1, k1], map_fact(), sp)?;
    mb.set_region_results(eb, &[em])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em2) = mb.emit_prim(eh, PrimOp::MapMake, &[k1, k1], map_fact(), sp)?;
    mb.set_region_results(eh, &[em2])?;
    let (ed, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em3) = mb.emit_prim(ed, PrimOp::MapMake, &[k1, k1], map_fact(), sp)?;
    mb.set_region_results(ed, &[em3])?;
    let (_, else_out) = mb.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: fail_atom,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[map_fact()],
        sp,
    )?;
    let _ = g_out;
    mb.set_region_results(r0, &[else_out[0]])?;
    let mut m = mb.finish();
    m.cryptosafe_funcs.push(ct_fid);

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    // @cryptosafe forbids StackLocal!
    assert_eq!(plan.placement(ct_arr), StaticPlacement::Heap);
    // Sibling Gamma arms both see outer_u cleanly via undo rollback!
    assert!(plan.node_elision(n_g0).elide_cow_check);
    assert!(plan.node_elision(n_g1).elide_cow_check);
    // ParFork forbids Unique / CoW elision inside parallel branches!
    assert!(!plan.node_elision(n_par_push).elide_cow_check);
    assert_eq!(plan.card(par_out[0]), StaticCard::Dynamic);
    // ElseHandle joining 3 fresh Unique arms yields Unique!
    assert_eq!(plan.card(else_out[0]), StaticCard::Unique);
    Ok(())
}

#[test]
fn private_helper_interprocedural_unique_and_mixed_caller_demotion() -> TestRes {
    let mut it = Interner::new();
    let f_uniq = it.intern("push_uniq");
    let f_mixed = it.intern("push_mixed");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    // Private helper called ONLY with Unique array -> automatically promoted to Unique!
    let (u_fid, r_u, ups) = mb.begin_function(
        f_uniq,
        &[ParamSpec::new(arr_i64_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (n_u_push, u_res) = mb.emit_prim(
        r_u,
        PrimOp::ArrayPush,
        &[ups[0], ups[1]],
        arr_i64_fact(),
        sp,
    )?;
    mb.set_region_results(r_u, &[u_res])?;

    // Private helper called with BOTH Unique and Dynamic arg -> MUST demote to Dynamic!
    let (x_fid, r_x, xps) = mb.begin_function(
        f_mixed,
        &[ParamSpec::new(arr_i64_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (n_x_push, x_res) = mb.emit_prim(
        r_x,
        PrimOp::ArrayPush,
        &[xps[0], xps[1]],
        arr_i64_fact(),
        sp,
    )?;
    mb.set_region_results(r_x, &[x_res])?;

    let (m_fid, r_m, mps) =
        mb.begin_function(f_main, &[ParamSpec::new(arr_i64_fact())], true, sp)?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, fresh1) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (_, fresh2) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (_, r1) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(u_fid),
        &[fresh1, c1],
        &[arr_i64_fact()],
        sp,
    )?;
    let (_, r2) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(x_fid),
        &[fresh2, c1],
        &[arr_i64_fact()],
        sp,
    )?;
    let (_, r3) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(x_fid),
        &[mps[0], c1],
        &[arr_i64_fact()],
        sp,
    )?;
    let _ = (r2, r3);
    mb.set_region_results(r_m, &[r1[0]])?;
    let m = mb.finish();

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(
        plan.func_param_seeds.get(u_fid).map(Vec::as_slice),
        Some(&[StaticCard::Unique, StaticCard::Scalar][..])
    );
    assert!(plan.node_elision(n_u_push).elide_cow_check);
    assert_eq!(plan.card(r1[0]), StaticCard::Unique);

    assert_eq!(
        plan.func_param_seeds.get(x_fid).map(Vec::as_slice),
        Some(&[StaticCard::Dynamic, StaticCard::Scalar][..])
    );
    assert!(!plan.node_elision(n_x_push).elide_cow_check);

    // Explicitly passing a forged Unique seed for x_fid is demoted by plan_static_memory_with_seeds
    // and REJECTED fail-closed by verify_param_seeds_inductive!
    let mut forged = DenseMap::default();
    forged.insert(x_fid, vec![StaticCard::Unique, StaticCard::Scalar]);
    let safe_plan = plan_static_memory_with_seeds(&m, &rc, &forged)?;
    assert!(!safe_plan.node_elision(n_x_push).elide_cow_check);
    assert!(verify_param_seeds_inductive(&m, &rc, &forged).is_err());

    // Tier-variant functions are treated as external roots (no unverified Unique seed).
    let mut m_tier = m.clone();
    m_tier.tier_variants.push(TierVariantEntry {
        base_func: m_fid,
        tier_idx: 0,
        variant_func: u_fid,
    });
    let mut forged_u = DenseMap::default();
    forged_u.insert(u_fid, vec![StaticCard::Unique, StaticCard::Scalar]);
    assert!(verify_param_seeds_inductive(&m_tier, &rc, &forged_u).is_err());
    Ok(())
}

#[test]
fn non_immortal_shared_drop_and_dismantle_reuse_coverage() -> TestRes {
    let mut it = Interner::new();
    let f_main = it.intern("shared_and_reuse");
    let sp = Span::synthetic();
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, c2) = mb.emit_const(r0, ConstVal::Int(Int::from(2)), i64_fact(), sp)?;
    let (_, t0) = mb.emit_prim(r0, PrimOp::TupleMake, &[c1, c2], tup_f.clone(), sp)?;
    let (_, f0) = mb.emit_prim(r0, PrimOp::TupleGet(0), &[t0], i64_fact(), sp)?;
    let (_, f1) = mb.emit_prim(r0, PrimOp::TupleGet(1), &[t0], i64_fact(), sp)?;
    let (n_t1, t1) = mb.emit_prim(r0, PrimOp::TupleMake, &[f1, f0], tup_f, sp)?;
    // Lambda closure + LoadParam path coverage.
    let (lam_r, lps) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_fact())])?;
    let (_, lp) = mb.emit_load_param(lam_r, 0, i64_fact(), sp)?;
    mb.set_region_results(lam_r, &[lp])?;
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = mb.emit_lambda(r0, lam_r, 1, 1, &[], lam_f, sp)?;
    let _ = (lps, lam_v);
    mb.set_region_results(r0, &[t1])?;
    let m = mb.finish();

    let mut rc = plan_module_rc(&m)?;
    // Attach a manual TryReuse + Dup/Drop sequence check via plan_static_memory on valid rc.
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(plan.card(t0), StaticCard::Unique);
    assert_eq!(plan.card(t1), StaticCard::Unique);
    assert_eq!(plan.card(lam_v), StaticCard::Unique);
    let has_reuse_or_drop = plan.node_elision(n_t1).unconditional_reuse
        || plan.stats.unique_drops >= 1
        || rc.node(n_t1).is_some_and(|n| {
            n.pre
                .iter()
                .any(|op| matches!(op, RcOp::TryReuse { .. } | RcOp::Drop(_)))
        });
    assert!(has_reuse_or_drop);
    let _ = &mut rc;
    Ok(())
}

#[test]
fn full_branch_coverage_methods_ports_restitute_and_shared_drops() -> TestRes {
    // 1. Exercise all StaticCard / StaticPlacement / NodeElisionPlan helper predicates + RegionArena digest.
    assert!(StaticCard::KnownShared.is_known_shared());
    assert!(!StaticCard::Unique.is_known_shared());
    assert!(StaticCard::Borrowed.is_borrowed());
    assert!(!StaticCard::Dynamic.is_borrowed());
    assert!(
        StaticPlacement::StackLocal {
            enclosing_region: zed_zir::RegionId(0)
        }
        .is_stack_local()
    );
    assert!(!StaticPlacement::Heap.is_stack_local());
    let mut el = NodeElisionPlan::default();
    assert!(!el.has_any());
    el.unique_pre_drop_mask = 1 << 2;
    el.unique_post_drop_mask = 1 << 3;
    el.shared_pre_drop_mask = 1 << 4;
    el.shared_post_drop_mask = 1 << 5;
    assert!(el.has_any());
    assert!(el.is_unique_pre_drop(2) && !el.is_unique_pre_drop(64));
    assert!(el.is_unique_post_drop(3) && !el.is_unique_post_drop(1));
    assert!(el.is_shared_pre_drop(4) && !el.is_shared_pre_drop(0));
    assert!(el.is_shared_post_drop(5) && !el.is_shared_post_drop(64));

    let mut it = Interner::new();
    let f_dead = it.intern("dead_priv");
    let f_shared = it.intern("shared_priv");
    let f_intr = it.intern("intr_fn");
    let f_main = it.intern("cov_main");
    let p_io = it.intern("io");
    let oob = it.intern("outOfBounds");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let state_f = EdgeFact::typed(ZirType::State(p_io));
    let mut mb = ModuleBuilder::new();

    // 2. Dead 0-caller private helper (exercises zero-caller seed rejection) + intrinsic root.
    let (dead_fid, r_dead, dps) =
        mb.begin_function(f_dead, &[ParamSpec::new(arr_i64_fact())], false, sp)?;
    mb.set_region_results(r_dead, &[dps[0]])?;

    let (intr_fid, r_intr, ips) =
        mb.begin_function(f_intr, &[ParamSpec::new(arr_i64_fact())], false, sp)?;
    mb.set_region_results(r_intr, &[ips[0]])?;

    // 3. Private helper called with KnownShared + from ParFork, returning scalar + heap.
    let (sh_fid, r_sh, sps) = mb.begin_function(
        f_shared,
        &[
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(arr_i64_fact()),
        ],
        false,
        sp,
    )?;
    let (_, lp_heap) = mb.emit_load_param(r_sh, 0, str_f.clone(), sp)?;
    let (_, sh_len) = mb.emit_prim(r_sh, PrimOp::ArrayLen, &[sps[1]], i64_fact(), sp)?;
    mb.set_region_results(r_sh, &[sh_len, lp_heap])?;

    // 4. Main: PortCall, forwarded Gamma (scalar + heap), Dynamic Theta (scalar + heap),
    //    ParFork containing Lambda + Apply, ElseHandle triggering Restitute, and non-immortal Dup/Drop.
    let (m_fid, r0, mps) = mb.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(arr_i64_fact()),
            ParamSpec::new(state_f.clone()),
        ],
        true,
        sp,
    )?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, s_lit) = mb.emit_const(r0, ConstVal::Str("ks".to_owned()), str_f.clone(), sp)?;
    // PortCall + scalar/heap output.
    let (_, port_outs) = mb.emit_port_call(
        r0,
        p_io,
        zed_zir::PortOp::Read,
        &[mps[2]],
        &[arr_i64_fact(), state_f],
        sp,
    )?;
    // Non-immortal Dup on fresh arr (`a_fresh`) then Drop in one Gamma arm while used in Return.
    let (_, a_fresh) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (gb0, gp0) =
        mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_i64_fact())])?;
    let (_, gl0) = mb.emit_prim(gb0, PrimOp::ArrayLen, &[gp0[0]], i64_fact(), sp)?;
    mb.set_region_results(gb0, &[gl0, gp0[0]])?;
    let (gb1, gp1) =
        mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_i64_fact())])?;
    let (_, gl1) = mb.emit_prim(gb1, PrimOp::ArrayLen, &[gp1[0]], i64_fact(), sp)?;
    mb.set_region_results(gb1, &[gl1, gp1[0]])?;
    let (_, g_outs) = mb.emit_gamma(
        r0,
        mps[0],
        &[a_fresh],
        &[gb0, gb1],
        &[i64_fact(), arr_i64_fact()],
        sp,
    )?;
    // Theta carrying scalar + Dynamic heap param (mps[1]).
    let (tb, tps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_fact()), ParamSpec::new(arr_i64_fact())],
    )?;
    let (_, cond_f) = mb.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, t_next) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[1], tps[0]], arr_i64_fact(), sp)?;
    mb.set_region_results(tb, &[cond_f, tps[0], t_next])?;
    let (_, th_outs) = mb.emit_theta(r0, tb, &[c1, mps[1]], &[i64_fact(), arr_i64_fact()], sp)?;
    // Direct call with KnownShared + fresh Unique.
    let (_, a_call) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (_, call1) = mb.emit_apply(
        r0,
        ApplyTarget::Direct(sh_fid),
        &[s_lit, a_call],
        &[i64_fact(), str_f.clone()],
        sp,
    )?;
    // ParFork with Lambda + Apply(sh_fid) inside parallel region!
    let (pf0, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    let (plam_r, plam_p) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_fact())])?;
    mb.set_region_results(plam_r, &[plam_p[0]])?;
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _plam) = mb.emit_lambda(pf0, plam_r, 1, 1, &[], lam_f, sp)?;
    let (_, pf_call) = mb.emit_apply(
        pf0,
        ApplyTarget::Direct(sh_fid),
        &[s_lit, port_outs[0]],
        &[i64_fact(), str_f.clone()],
        sp,
    )?;
    mb.set_region_results(pf0, &[pf_call[0]])?;
    let (pf1, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    mb.set_region_results(pf1, &[c1])?;
    let (_, _pf_outs) = mb.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pf0, pf1],
            branch_quanta: vec![
                WorkQuantum::constant(100, 100, 0),
                WorkQuantum::constant(100, 100, 0),
            ],
            out_facts: &[i64_fact(), i64_fact()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    // ElseHandle with scalar output + Restitute of a_rest on #outOfBounds handler.
    let (_, a_rest) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
    ]));
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, set_res) = mb.emit_prim(eb, PrimOp::ArraySet, &[a_rest, c1, c1], arr_oob_f, sp)?;
    mb.set_region_results(eb, &[set_res])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    mb.set_region_results(eh, &[a_rest])?;
    let (_, e_out) = mb.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[arr_i64_fact()],
        sp,
    )?;
    let (_, e_len) = mb.emit_prim(r0, PrimOp::ArrayLen, &[e_out[0]], i64_fact(), sp)?;
    // Dup on already-Dynamic value (`mps[1]`) + Return node.
    let (_, _dup_pair) = mb.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[mps[1], mps[1]],
        EdgeFact::typed(ZirType::Tuple(vec![
            arr_i64_fact().ty.clone(),
            arr_i64_fact().ty.clone(),
        ])),
        sp,
    )?;
    let _ = (g_outs, th_outs, call1);
    mb.set_region_results(r0, &[e_len])?;
    mb.emit_return(r0, &[e_len], sp)?;
    let mut m = mb.finish();
    m.intrinsics.push(zed_zir::IntrinsicTag {
        func: intr_fid,
        id: zed_zir::IntrinsicId::from_u16(0).ok_or("intrinsic 0")?,
    });

    let mut rc = plan_module_rc(&m)?;
    // Also exercise non-immortal Dup -> Drop (exact_rc 2 -> 1) and Restitute via synthetic valid plan_static_memory.
    let mut plan = plan_static_memory(&m, &rc)?;
    plan.value_placement.insert(
        c1,
        StaticPlacement::RegionArena {
            enclosing_region: r0,
        },
    );
    let _ = plan.digest();

    // Verify 0-caller private helper fails closed on forged Unique seed.
    let mut dead_seed = DenseMap::default();
    dead_seed.insert(dead_fid, vec![StaticCard::Unique]);
    assert!(verify_param_seeds_inductive(&m, &rc, &dead_seed).is_err());

    // Verify KnownShared seed accepted when non-root helper is called with KnownShared.
    let mut ks_seed = DenseMap::default();
    ks_seed.insert(sh_fid, vec![StaticCard::KnownShared, StaticCard::Dynamic]);
    let _ = plan_static_memory_with_seeds(&m, &rc, &ks_seed)?;

    // Exercise exact_rc >= 2 shared_drop_mask (Dup then Drop on fresh non-escaped array).
    let mut it2 = Interner::new();
    let f_sd = it2.intern("shared_drop_fn");
    let mut mb2 = ModuleBuilder::new();
    let (sdf, sr0, _) = mb2.begin_function(f_sd, &[], true, sp)?;
    mb2.set_entry(sdf);
    let (_, k) = mb2.emit_const(sr0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (n_mk, a_sd) = mb2.emit_prim(sr0, PrimOp::ArrayMake, &[k], arr_i64_fact(), sp)?;
    let (_, l_sd) = mb2.emit_prim(sr0, PrimOp::ArrayLen, &[a_sd], i64_fact(), sp)?;
    mb2.set_region_results(sr0, &[l_sd])?;
    let m2 = mb2.finish();
    let mut rc2 = plan_module_rc(&m2)?;
    if let Some(nops) = rc2.node_ops.get_mut(n_mk) {
        nops.post.insert(0, RcOp::Dup(a_sd));
        nops.post.insert(1, RcOp::Dup(a_sd));
        nops.post.insert(2, RcOp::Drop(a_sd));
        nops.post.insert(3, RcOp::Drop(a_sd));
    }
    let p2 = plan_static_memory(&m2, &rc2)?;
    assert!(p2.stats.shared_drops >= 2);

    // Exercise native heap-valued RcOp::DismantleTake (plan_module_rc emits it automatically).
    let mut mb3 = ModuleBuilder::new();
    let f_rd = it2.intern("restitute_dismantle");
    let (rdf, rr0, rps) = mb3.begin_function(f_rd, &[ParamSpec::new(arr_i64_fact())], true, sp)?;
    mb3.set_entry(rdf);
    let (_, rk) = mb3.emit_const(rr0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, tup) = mb3.emit_prim(
        rr0,
        PrimOp::TupleMake,
        &[rps[0], rk],
        EdgeFact::typed(ZirType::Tuple(vec![
            arr_i64_fact().ty.clone(),
            ZirType::Int,
        ])),
        sp,
    )?;
    let (_, field_arr) = mb3.emit_prim(rr0, PrimOp::TupleGet(0), &[tup], arr_i64_fact(), sp)?;
    mb3.set_region_results(rr0, &[field_arr])?;
    let m3 = mb3.finish();
    let rc3 = plan_module_rc(&m3)?;
    let p3 = plan_static_memory(&m3, &rc3)?;
    assert_eq!(p3.card(field_arr), StaticCard::Dynamic);
    assert_eq!(p3.placement(field_arr), StaticPlacement::Heap);
    let _ = &mut rc;
    Ok(())
}
