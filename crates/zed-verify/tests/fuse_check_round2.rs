#![forbid(unsafe_code)]
//! Round 2 adversarial & TCB regression suite verifying all Round 1 audit fixes:
//! 1. Forged `fusion.fused` pointing to an unrelated `Theta` over a different outer
//!    variable (`ys` vs `xs`) swapped onto the exact numeric `NodeId` (`audit_hash.rs`).
//! 2. Horizontal `VecMerger` over a shared container carrying stale `AliasClass::Unique`
//!    rejected with `ForgedUniqueAlias` (and accepted when downgraded to `Shared`).
//! 3. Outer failure-atom lambdas invoked via `Discard` and `SeqSort` inside a loop body
//!    rejected (`guards.rs::is_pure_total_lambda_val`).
//! 4. Uninvolved functions with `ValueKeyPath`s (root, derived, `DynamicKey`) verified
//!    inline in `O(V + E)` and rejected on any keypath tampering (`audit_iso.rs`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, Grade, RewriteStep,
    StepJustification, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ValueKeyPath, ZirModule, ZirRemapOp, ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut prods: Vec<u32>,
    mut cons: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    prods.sort_unstable();
    cons.sort_unstable();
    let mut matched = prods.clone();
    matched.extend_from_slice(&cons);
    matched.sort_unstable();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers: prods,
            consumers: cons,
            fused,
        }),
    })
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, pu) = b.emit_prim(
        tb,
        PrimOp::ArrayPush,
        &[tp[1], x],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, pu])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
    Ok((gn, go[0]))
}

fn emit_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    init_v: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init_v])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, go[0]))
}

#[test]
fn rejects_forged_fused_theta_over_different_outer_variable_even_at_exact_node_id() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // `before`: main(xs, ys) fuses `Map(xs) -> Sum` into `Theta_x` alongside untouched `Theta_y(ys)`.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_arr(ZirType::Int)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (p1, mx) = emit_map(&mut b, rid, ps[0])?;
    let (c1, sx) = emit_sum(&mut b, rid, mx, z)?;
    let (_, sy) = emit_sum(&mut b, rid, ps[1], z)?;
    let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[sx, sy], f_int(), sp())?;
    b.set_region_results(rid, &[tot])?;
    let before = b.finish();

    // Build `after` in exact BFS order with `Theta_y` placed FIRST (landing on the EXACT numeric
    // `NodeId` of `replayed.fused_thetas[0]`!) and `Theta_x` placed SECOND, while keeping
    // `alpha_hash_module(&after) == alpha_hash_module(&replayed.module)`!
    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(
        f,
        &[
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_arr(ZirType::Int)),
        ],
        true,
        sp(),
    )?;
    a.set_entry(fid);
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    // First loop in `after`: untouched `Theta_y` over `ps[1]` (`ys`)
    let (_, ly) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
    let (_, zy) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hy) = a.emit_prim(rid, PrimOp::Lt, &[zy, ly], f_bool(), sp())?;
    let (eby, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (lby, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (_, goy) = a.emit_gamma(rid, hy, &[], &[eby, lby], &[f_int()], sp())?;
    // Second loop in `after`: genuine fused `Theta_x` over `ps[0]` (`xs`)
    let (_, lx) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, zx) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hx) = a.emit_prim(rid, PrimOp::Lt, &[zx, lx], f_bool(), sp())?;
    let (ebx, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (lbx, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gox) = a.emit_gamma(rid, hx, &[], &[ebx, lbx], &[f_int()], sp())?;
    let (_, tot) = a.emit_prim(rid, PrimOp::Add, &[gox[0], goy[0]], f_int(), sp())?;
    a.set_region_results(rid, &[tot])?;
    // BFS level 1: `eby`, `lby`, `ebx`, `lbx` -> `tn_y` gets the EXACT NodeId `replayed.fused_thetas[0]`!
    a.set_region_results(eby, &[z])?;
    let (tby, tpy) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (tn_y, toy) = a.emit_theta(lby, tby, &[zy, z], &[f_int(), f_int()], sp())?;
    a.set_region_results(lby, &[toy[1]])?;
    a.set_region_results(ebx, &[z])?;
    let (tbx, tpx) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (tn_x, tox) = a.emit_theta(lbx, tbx, &[zx, z], &[f_int(), f_int()], sp())?;
    a.set_region_results(lbx, &[tox[1]])?;
    // BFS level 2: `tby` (uses `ps[1]`), `tbx` (uses `ps[0]`)
    for (tb, tp, arr, len) in [(tby, tpy, ps[1], ly), (tbx, tpx, ps[0], lx)] {
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[arr, tp[0]], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[co, ni, na])?;
    }
    let after = a.finish();

    // Forged `fusion.fused = tn_y` (different outer var `ys` vs `xs` at exact `same_id`!) MUST fail!
    let st_forged = step_for(
        &before,
        &after,
        &interner,
        BuilderKind::Merger,
        vec![p1.0],
        vec![c1.0],
        tn_y.0,
    )?;
    assert!(matches!(
        verify_fusion_step(&before, &after, &st_forged, &interner, &ctx),
        Err(FuseCheckError::InvalidFusedNode { .. })
    ));

    // Genuine `fusion.fused = tn_x` (renumbered fused Theta over `xs`) MUST verify cleanly!
    let st_real = step_for(
        &before,
        &after,
        &interner,
        BuilderKind::Merger,
        vec![p1.0],
        vec![c1.0],
        tn_x.0,
    )?;
    assert_eq!(
        verify_fusion_step(&before, &after, &st_real, &interner, &ctx)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn rejects_horizontal_stale_unique_alias_on_shared_container_and_accepts_downgraded() -> TestResult
{
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    let mut f_arr_stale_unique = f_arr(ZirType::Int);
    f_arr_stale_unique.alias = AliasClass::Unique;

    // `before`: horizontal `Sum` + `VecMerger` over a SHARED parameter `ps[1]` (`AliasClass::Shared`)
    // whose output carries a stale `AliasClass::Unique` (`preserves_unique_reuse() == false`!).
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr(ZirType::Int)),
            ParamSpec::new(f_arr(ZirType::Int)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (l1, s1) = emit_sum(&mut b, rid, ps[0], z)?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[ps[1]])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_stale_unique.clone()),
        ],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(
        tb,
        PrimOp::ArraySet,
        &[tp[1], tp[0], x],
        f_arr_stale_unique.clone(),
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[co, ni, na])?;
    let (_, to) = b.emit_theta(
        lb,
        tb,
        &[z, ps[1]],
        &[f_int(), f_arr_stale_unique.clone()],
        sp(),
    )?;
    b.set_region_results(lb, &[to[1]])?;
    let (l2, go2) = b.emit_gamma(
        rid,
        has,
        &[],
        &[eb, lb],
        &[f_arr_stale_unique.clone()],
        sp(),
    )?;
    b.set_region_results(rid, &[s1, go2[0]])?;
    let before = b.finish();

    let build_horiz_after =
        |keep_stale_unique: bool| -> Result<(ZirModule, NodeId), Box<dyn Error>> {
            let mut a = ModuleBuilder::new();
            let (fid, rid, ps) = a.begin_function(
                f,
                &[
                    ParamSpec::new(f_arr(ZirType::Int)),
                    ParamSpec::new(f_arr(ZirType::Int)),
                ],
                true,
                sp(),
            )?;
            a.set_entry(fid);
            let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, z2) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z2, len], f_bool(), sp())?;
            let slot_f = if keep_stale_unique {
                f_arr_stale_unique.clone()
            } else {
                let mut s = f_arr(ZirType::Int);
                s.alias = AliasClass::Shared;
                s
            };
            let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            a.set_region_results(eb, &[z, ps[1]])?;
            let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = a.create_region(
                RegionKind::ThetaBody,
                &[
                    ParamSpec::new(f_int()),
                    ParamSpec::new(f_int()),
                    ParamSpec::new(slot_f.clone()),
                ],
            )?;
            let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let (_, ns) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
            let (_, na) = a.emit_prim(
                tb,
                PrimOp::ArraySet,
                &[tp[2], tp[0], x],
                f_arr_stale_unique.clone(),
                sp(),
            )?;
            let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            a.set_region_results(tb, &[co, ni, ns, na])?;
            let (tn, to) = a.emit_theta(
                lb,
                tb,
                &[z2, z, ps[1]],
                &[f_int(), f_int(), slot_f.clone()],
                sp(),
            )?;
            a.set_region_results(lb, &[to[1], to[2]])?;
            let (_, go) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int(), slot_f], sp())?;
            a.set_region_results(rid, &[go[0], go[1]])?;
            Ok((a.finish(), tn))
        };

    // Keeping stale `AliasClass::Unique` on shared container slot MUST fail with `ForgedUniqueAlias`!
    let (a_forged, tn_forged) = build_horiz_after(true)?;
    let st_forged = step_for(
        &before,
        &a_forged,
        &interner,
        BuilderKind::VecMerger,
        vec![l1.0],
        vec![l2.0],
        tn_forged.0,
    )?;
    assert!(matches!(
        verify_fusion_step(&before, &a_forged, &st_forged, &interner, &ctx),
        Err(FuseCheckError::ForgedUniqueAlias { .. })
    ));

    // Properly downgrading slot-1 to `AliasClass::Shared` MUST verify cleanly!
    let (a_ok, tn_ok) = build_horiz_after(false)?;
    let st_ok = step_for(
        &before,
        &a_ok,
        &interner,
        BuilderKind::VecMerger,
        vec![l1.0],
        vec![l2.0],
        tn_ok.0,
    )?;
    let rep = verify_fusion_step(&before, &a_ok, &st_ok, &interner, &ctx)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert!(!rep.unique_alias_preserved);
    Ok(())
}

#[test]
fn rejects_outer_failure_atom_lambda_inside_discard_and_seq_sort_in_loop_body() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let boom = interner.intern("boom");
    let ctx = FuseCheckContext::strict();

    for use_seq_sort in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        // Outer lambda defined OUTSIDE `theta_body` returning failure atom `#boom`!
        let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, atom_v) = b.emit_const(
            lr,
            ConstVal::Atom(boom),
            EdgeFact::typed(ZirType::Atom(Some(boom))),
            sp(),
        )?;
        b.set_region_results(lr, &[atom_v])?;
        let (_, bad_lam) = b.emit_lambda(
            rid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Atom(Some(boom))],
            }),
            sp(),
        )?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, local_arr) = b.emit_prim(tb, PrimOp::ArrayMake, &[x], f_arr(ZirType::Int), sp())?;
        let mut remap_node = None;
        if use_seq_sort {
            let (_, asc) = b.emit_const(tb, ConstVal::Bool(true), f_bool(), sp())?;
            let _ = b.emit_prim(
                tb,
                PrimOp::SeqSort,
                &[local_arr, asc, bad_lam],
                f_arr(ZirType::Int),
                sp(),
            )?;
        } else {
            let (dn, _) = b.emit_prim(
                tb,
                PrimOp::Discard,
                &[local_arr, bad_lam],
                f_arr(ZirType::Int),
                sp(),
            )?;
            remap_node = Some(dn);
        }
        let (_, pu) = b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], x],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[co, ni, pu])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (p1, mv) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
        let (c1, sv) = emit_sum(&mut b, rid, mv[0], z)?;
        b.set_region_results(rid, &[sv])?;
        let mut m = b.finish();
        if let Some(dn) = remap_node {
            m.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &ctx),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn audits_uninvolved_keypaths_inline_and_rejects_tampering() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let u = interner.intern("helper_with_kp");
    let ctx = FuseCheckContext::strict();

    type PairOut = (ZirModule, ZirModule, NodeId, NodeId, NodeId);
    let build_pair = |tamper_mode: u8| -> Result<PairOut, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (p1, m1) = emit_map(&mut b, rid, ps[0])?;
        let (c1, s1) = emit_sum(&mut b, rid, m1, z)?;
        b.set_region_results(rid, &[s1])?;
        let (_, ur, ups) = b.begin_function(
            u,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        let (_, uz) = b.emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, us) = b.emit_prim(ur, PrimOp::Add, &[ups[0], ups[1]], f_int(), sp())?;
        b.set_region_results(ur, &[us])?;
        let mut before = b.finish();
        before.keypaths.push(ValueKeyPath::root(
            ups[0],
            KeyPath::from_steps(vec![KeyStep::Rank(0)]),
            OriginDescriptor::synthetic(),
        ));
        before.keypaths.push(ValueKeyPath::derived(
            us,
            ups[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(1), KeyStep::DynamicKey(uz)]),
            OriginDescriptor::synthetic(),
        ));

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) =
            a.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        a.set_entry(fid);
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z2) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z2, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[z])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[co, ni, na])?;
        let (tn, to) = a.emit_theta(lb, tb, &[z2, z], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb, &[to[1]])?;
        let (_, go) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        a.set_region_results(rid, &[go[0]])?;
        let (_, ur, ups) = a.begin_function(
            u,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        let (_, uz) = a.emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, us) = a.emit_prim(ur, PrimOp::Add, &[ups[0], ups[1]], f_int(), sp())?;
        a.set_region_results(ur, &[us])?;
        let mut after = a.finish();
        if tamper_mode != 1 {
            after.keypaths.push(ValueKeyPath::root(
                ups[0],
                KeyPath::from_steps(vec![KeyStep::Rank(0)]),
                OriginDescriptor::synthetic(),
            ));
        }
        match tamper_mode {
            0 => after.keypaths.push(ValueKeyPath::derived(
                us,
                ups[0],
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::Rank(1), KeyStep::DynamicKey(uz)]),
                OriginDescriptor::synthetic(),
            )),
            2 => after.keypaths.push(ValueKeyPath::derived(
                us,
                ups[1], // tampered source!
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::Rank(1), KeyStep::DynamicKey(uz)]),
                OriginDescriptor::synthetic(),
            )),
            3 => after.keypaths.push(ValueKeyPath::derived(
                us,
                ups[0],
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::Rank(1), KeyStep::DynamicKey(ups[1])]), // tampered DynamicKey!
                OriginDescriptor::synthetic(),
            )),
            4 => after.keypaths.push(ValueKeyPath::root(
                us, // missing source (None vs Some)!
                KeyPath::from_steps(vec![KeyStep::Rank(1), KeyStep::DynamicKey(uz)]),
                OriginDescriptor::synthetic(),
            )),
            _ => {}
        }
        Ok((before, after, p1, c1, tn))
    };

    // Identical root + derived + DynamicKey keypaths verify inline in `O(V + E)`!
    let (b0, a0, p1, c1, tn) = build_pair(0)?;
    let st0 = step_for(
        &b0,
        &a0,
        &interner,
        BuilderKind::Merger,
        vec![p1.0],
        vec![c1.0],
        tn.0,
    )?;
    assert_eq!(
        verify_fusion_step(&b0, &a0, &st0, &interner, &ctx)?.grade,
        Grade::Proved
    );

    // Every keypath tampering mode (missing param kp, wrong source, wrong DynamicKey, None vs Some source) rejected!
    for mode in 1..=4u8 {
        let (bm, am, p1, c1, tn) = build_pair(mode)?;
        let stm = step_for(
            &bm,
            &am,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&bm, &am, &stm, &interner, &ctx),
            Err(FuseCheckError::UninvolvedTampering { .. })
        ));
    }
    Ok(())
}
