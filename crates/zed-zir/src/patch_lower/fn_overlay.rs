//! Lazy callable `NodeKind::Lambda` overlay lowering for `PatchTargetKind::FunctionOverride`
//! (`design/03-04 §4.5`), constructing eager `#set`/tombstone overrides without
//! forcing `base_fn` and evaluating untouched or deferred keys lazily via
//! `ApplyTarget::Indirect`.

use zed_intern::Interner;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::error::ZirError;
use crate::facts::{CostHint, EdgeFact, ZirType};
use crate::ir::{
    ApplyTarget, ConstVal, FuncDef, FuncId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, arena_push,
};
use crate::patch::{PatchEditKind, PatchEditSpec, PatchPlan};
use crate::theta_lower::{atom_fact, pure_bool_fact, pure_int_fact};

use super::fn_emit::FnEmitter;
use super::fn_folds::fold_fn_edits;
use super::{LowerAtoms, elem_val_fact, pure_fact};

struct OverlayFacts {
    key_f: EdgeFact,
    val_f: EdgeFact,
    opt_pair_f: EdgeFact,
    fn_f: EdgeFact,
    eager_map_f: EdgeFact,
    def_idx_f: EdgeFact,
}

impl OverlayFacts {
    fn for_plan(plan: &PatchPlan, atoms: &LowerAtoms) -> Self {
        let val_f = elem_val_fact(plan, atoms);
        let opt_pair_ty = ZirType::Tuple(vec![ZirType::Bool, val_f.ty.clone()]);
        let fn_ty = ZirType::Function {
            params: vec![plan.key_ty.clone()],
            results: vec![opt_pair_ty.clone()],
        };
        Self {
            key_f: pure_fact(plan.key_ty.clone(), CostHint::Constant(1)),
            val_f,
            opt_pair_f: pure_fact(opt_pair_ty.clone(), CostHint::Constant(1)),
            fn_f: pure_fact(fn_ty, CostHint::Constant(1)),
            eager_map_f: pure_fact(
                ZirType::Map(Box::new(plan.key_ty.clone()), Box::new(opt_pair_ty)),
                CostHint::Linear,
            ),
            def_idx_f: pure_fact(
                ZirType::Map(Box::new(plan.key_ty.clone()), Box::new(ZirType::Int)),
                CostHint::Linear,
            ),
        }
    }
}

pub(super) fn build_fn_patch_driver(
    module: &mut ZirModule,
    plan: &PatchPlan,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> Result<FuncId, ZirError> {
    let fn_name = interner.intern("__zed_patch_driver");
    let target_sym = interner.intern("target");
    let facts = OverlayFacts::for_plan(plan, atoms);
    let sp = plan.span;
    let mut em = FnEmitter::new(module);
    let (body, pvals) = em.create_region(
        RegionKind::Function,
        &[ParamSpec::named(target_sym, facts.fn_f.clone())],
    );
    let fid_res = arena_push(
        &mut em.m.funcs,
        FuncDef {
            name: fn_name,
            body,
            exported: true,
            span: sp,
        },
        "funcs",
    );
    let fid = em.record(fid_res, FuncId(0));
    let (eager_map, def_idx_map, deferred_groups) =
        populate_override_maps(&mut em, body, plan, &facts, atoms, interner);

    let lam_body = build_overlay_lambda(&mut em, &deferred_groups, &facts, atoms, interner, sp);
    let lam_val = em.emit_node(
        body,
        NodeKind::Lambda {
            body: lam_body,
            param_count: 1,
            result_count: 1,
        },
        &[pvals[0], eager_map, def_idx_map],
        std::slice::from_ref(&facts.fn_f),
        sp,
    )[0];
    em.set_results(body, &[lam_val]);
    if let Some(err) = em.err {
        return Err(err);
    }
    Ok(fid)
}

fn populate_override_maps<'p>(
    em: &mut FnEmitter<'_>,
    body: RegionId,
    plan: &'p PatchPlan,
    facts: &OverlayFacts,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> (ValueId, ValueId, Vec<&'p [PatchEditSpec]>) {
    let sp = plan.span;
    let mut eager_map = em.emit_prim(body, PrimOp::MapMake, &[], facts.eager_map_f.clone(), sp);
    let mut def_idx_map = em.emit_prim(body, PrimOp::MapMake, &[], facts.def_idx_f.clone(), sp);
    let mut deferred_groups: Vec<&'p [PatchEditSpec]> = Vec::new();
    let mut i = 0usize;
    while i < plan.edits.len() {
        let key = plan.edits[i].key;
        let start = i;
        while i < plan.edits.len() && plan.edits[i].key == key {
            i += 1;
        }
        let group = &plan.edits[start..i];
        let key_v = em.emit_int(body, key, sp);
        if let Some(last_set) = group.iter().rposition(|e| e.kind == PatchEditKind::Set) {
            let init_f = em.emit_const(body, ConstVal::Bool(false), pure_bool_fact(), sp);
            let init_m = em.emit_const(
                body,
                ConstVal::Atom(atoms.missing),
                atom_fact(atoms.missing),
                sp,
            );
            let (fp, fv) = fold_fn_edits(
                em,
                body,
                init_f,
                init_m,
                &group[last_set..],
                &facts.val_f,
                atoms,
                interner,
                sp,
            );
            let pair = em.emit_prim(
                body,
                PrimOp::TupleMake,
                &[fp, fv],
                facts.opt_pair_f.clone(),
                sp,
            );
            eager_map = em.emit_prim(
                body,
                PrimOp::MapSet,
                &[eager_map, key_v, pair],
                facts.eager_map_f.clone(),
                sp,
            );
        } else {
            let g_idx = i64::try_from(deferred_groups.len()).unwrap_or(0);
            let idx_v = em.emit_int(body, g_idx, sp);
            def_idx_map = em.emit_prim(
                body,
                PrimOp::MapSet,
                &[def_idx_map, key_v, idx_v],
                facts.def_idx_f.clone(),
                sp,
            );
            deferred_groups.push(group);
        }
    }
    (eager_map, def_idx_map, deferred_groups)
}

fn build_overlay_lambda(
    em: &mut FnEmitter<'_>,
    deferred_groups: &[&[PatchEditSpec]],
    facts: &OverlayFacts,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> RegionId {
    let specs = [
        ParamSpec::new(facts.key_f.clone()),
        ParamSpec::new(facts.fn_f.clone()),
        ParamSpec::new(facts.eager_map_f.clone()),
        ParamSpec::new(facts.def_idx_f.clone()),
    ];
    let (lam_reg, lp) = em.create_region(RegionKind::Lambda, &specs);
    let in_eager = em.emit_prim(
        lam_reg,
        PrimOp::MapContains,
        &[lp[2], lp[0]],
        pure_bool_fact(),
        sp,
    );

    let (br_miss, pm) = em.create_region(RegionKind::GammaBranch, &specs);
    let miss_out = emit_overlay_miss_branch(
        em,
        br_miss,
        &pm,
        deferred_groups,
        facts,
        atoms,
        interner,
        sp,
    );
    em.set_results(br_miss, &[miss_out]);

    let (br_hit, ph) = em.create_region(RegionKind::GammaBranch, &specs);
    let hit_pair = em.emit_prim(
        br_hit,
        PrimOp::MapGet,
        &[ph[2], ph[0]],
        facts.opt_pair_f.clone(),
        sp,
    );
    em.set_results(br_hit, &[hit_pair]);

    let out = em.emit_gamma(
        lam_reg,
        in_eager,
        &lp,
        &[br_miss, br_hit],
        std::slice::from_ref(&facts.opt_pair_f),
        sp,
    )[0];
    em.set_results(lam_reg, &[out]);
    lam_reg
}

#[expect(
    clippy::too_many_arguments,
    reason = "miss branch calls base_fn via Indirect Apply and dispatches O(log D) deferred edits"
)]
fn emit_overlay_miss_branch(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    pm: &[ValueId],
    deferred_groups: &[&[PatchEditSpec]],
    facts: &OverlayFacts,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> ValueId {
    let base_pair = em.emit_node(
        reg,
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        },
        &[pm[1], pm[0]],
        std::slice::from_ref(&facts.opt_pair_f),
        sp,
    )[0];
    if deferred_groups.is_empty() {
        return base_pair;
    }
    let in_def = em.emit_prim(
        reg,
        PrimOp::MapContains,
        &[pm[3], pm[0]],
        pure_bool_fact(),
        sp,
    );
    let d_specs = [
        ParamSpec::new(facts.key_f.clone()),
        ParamSpec::new(facts.def_idx_f.clone()),
        ParamSpec::new(facts.opt_pair_f.clone()),
    ];
    let (br_untouched, pu) = em.create_region(RegionKind::GammaBranch, &d_specs);
    em.set_results(br_untouched, &[pu[2]]);

    let (br_def, pd) = em.create_region(RegionKind::GammaBranch, &d_specs);
    let out_pair =
        emit_deferred_branch_body(em, br_def, &pd, deferred_groups, facts, atoms, interner, sp);
    em.set_results(br_def, &[out_pair]);

    em.emit_gamma(
        reg,
        in_def,
        &[pm[0], pm[3], base_pair],
        &[br_untouched, br_def],
        std::slice::from_ref(&facts.opt_pair_f),
        sp,
    )[0]
}

#[expect(
    clippy::too_many_arguments,
    reason = "deferred branch unpacks base (Bool, val) and dispatches O(log D) edit tree"
)]
fn emit_deferred_branch_body(
    em: &mut FnEmitter<'_>,
    br_def: RegionId,
    pd: &[ValueId],
    deferred_groups: &[&[PatchEditSpec]],
    facts: &OverlayFacts,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> ValueId {
    let g_idx = em.emit_prim(br_def, PrimOp::MapGet, &[pd[1], pd[0]], pure_int_fact(), sp);
    let b_pres = em.emit_prim(br_def, PrimOp::TupleGet(0), &[pd[2]], pure_bool_fact(), sp);
    let b_val = em.emit_prim(
        br_def,
        PrimOp::TupleGet(1),
        &[pd[2]],
        facts.val_f.clone(),
        sp,
    );
    let (fp, fv) = emit_deferred_tree(
        em,
        br_def,
        (g_idx, b_pres, b_val),
        0,
        deferred_groups,
        &facts.val_f,
        atoms,
        interner,
        sp,
    );
    em.emit_prim(
        br_def,
        PrimOp::TupleMake,
        &[fp, fv],
        facts.opt_pair_f.clone(),
        sp,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "balanced binary decision tree over dense deferred-group indices 0..D"
)]
fn emit_deferred_tree(
    em: &mut FnEmitter<'_>,
    reg: RegionId,
    state: (ValueId, ValueId, ValueId),
    base_idx: usize,
    groups: &[&[PatchEditSpec]],
    val_f: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    sp: Span,
) -> (ValueId, ValueId) {
    let (g_idx, pres, val) = state;
    if groups.len() <= 1 {
        return fold_fn_edits(em, reg, pres, val, groups[0], val_f, atoms, interner, sp);
    }
    let mid = groups.len() / 2;
    let split = base_idx + mid;
    let mid_v = em.emit_int(reg, i64::try_from(split).unwrap_or(0), sp);
    let go_left = em.emit_prim(reg, PrimOp::Lt, &[g_idx, mid_v], pure_bool_fact(), sp);
    let specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_bool_fact()),
        ParamSpec::new(val_f.clone()),
    ];
    let out_facts = [pure_bool_fact(), val_f.clone()];
    let (br_hi, phi) = em.create_region(RegionKind::GammaBranch, &specs);
    let (r_p, r_v) = emit_deferred_tree(
        em,
        br_hi,
        (phi[0], phi[1], phi[2]),
        split,
        &groups[mid..],
        val_f,
        atoms,
        interner,
        sp,
    );
    em.set_results(br_hi, &[r_p, r_v]);

    let (br_lo, plo) = em.create_region(RegionKind::GammaBranch, &specs);
    let (l_p, l_v) = emit_deferred_tree(
        em,
        br_lo,
        (plo[0], plo[1], plo[2]),
        base_idx,
        &groups[..mid],
        val_f,
        atoms,
        interner,
        sp,
    );
    em.set_results(br_lo, &[l_p, l_v]);

    let outs = em.emit_gamma(
        reg,
        go_left,
        &[g_idx, pres, val],
        &[br_hi, br_lo],
        &out_facts,
        sp,
    );
    (outs[0], outs[1])
}
