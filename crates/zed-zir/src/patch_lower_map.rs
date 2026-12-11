//! Sticky-atom-preserving `O(E)` RVSDG lowering for static `Map` `patch` plans
//! (`design/03-04 §4.5`) backing [`crate::patch_lower`].
//! (`FunctionOverride` plans are lowered in [`crate::patch_lower::fn_overlay`].)

use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::{PatchEditKind, PatchPlan, PatchUpdateOp};
use crate::patch_lower::{LowerAtoms, elem_val_fact, emit_update_op};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

pub(crate) fn lower_map_patch(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    mut cur: ValueId,
    plan: &PatchPlan,
    coll_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> ValueId {
    let val_fact = elem_val_fact(plan, atoms);
    let span = plan.span;
    for edit in &plan.edits {
        let key_v = a.emit_int(body, edit.key, span);
        cur = match edit.kind {
            PatchEditKind::Set => {
                let val_v = a.emit_int(body, edit.value.unwrap_or(0), span);
                a.emit_prim(
                    body,
                    PrimOp::MapSet,
                    &[cur, key_v, val_v],
                    coll_fact.clone(),
                    span,
                )
            }
            PatchEditKind::Insert => {
                let val_v = a.emit_int(body, edit.value.unwrap_or(0), span);
                emit_map_insert_sticky(
                    a,
                    body,
                    cur,
                    key_v,
                    val_v,
                    coll_fact,
                    &val_fact,
                    atoms.exists,
                    span,
                )
            }
            PatchEditKind::Delete => emit_map_delete_sticky(
                a,
                body,
                cur,
                key_v,
                coll_fact,
                &val_fact,
                atoms.missing,
                span,
            ),
            PatchEditKind::Update => {
                let op = edit.update_op.unwrap_or(PatchUpdateOp::Identity);
                emit_map_update_sticky(
                    a, body, cur, key_v, op, coll_fact, &val_fact, atoms, interner, span,
                )
            }
        };
    }
    cur
}

/// Wraps a `Map` operation on an existing key in an `IsAnyAtom` guard:
/// normal values run `br_val`, while pre-existing sticky failure atoms pass
/// through unchanged.
#[expect(
    clippy::too_many_arguments,
    reason = "sticky guard helper threads appender, region, map, key, old_val, facts, normal branch, and span"
)]
fn guard_map_sticky(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    map_v: ValueId,
    key_v: ValueId,
    old_v: ValueId,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    br_val: RegionId,
    span: Span,
) -> ValueId {
    let is_atom = a.emit_prim(reg, PrimOp::IsAnyAtom, &[old_v], pure_bool_fact(), span);
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_sticky, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_sticky, &[ps[0]]);
    a.emit_gamma(
        reg,
        is_atom,
        &[map_v, key_v, old_v],
        &[br_val, br_sticky],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(map_v)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky map insert helper threads appender, region, map, key, value, facts, exists atom, and span"
)]
fn emit_map_insert_sticky(
    a: &mut ZirAppender<'_>,
    parent: RegionId,
    cur: ValueId,
    key_v: ValueId,
    val_v: ValueId,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    exists_atom: SymId,
    span: Span,
) -> ValueId {
    let has = a.emit_prim(
        parent,
        PrimOp::MapContains,
        &[cur, key_v],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &specs);
    let ok = a.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[pa[0], pa[1], pa[2]],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_abs, &[ok]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let old_v = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pp[0], pp[1]],
        val_fact.clone(),
        span,
    );
    let in_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_val, pv) = a.create_region(RegionKind::GammaBranch, &in_specs);
    let ex_v = a.emit_const(
        br_val,
        ConstVal::Atom(exists_atom),
        atom_fact(exists_atom),
        span,
    );
    let fail = a.emit_prim(
        br_val,
        PrimOp::MapSet,
        &[pv[0], pv[1], ex_v],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_val, &[fail]);
    let pres_out = guard_map_sticky(
        a, br_pres, pp[0], pp[1], old_v, coll_fact, val_fact, br_val, span,
    );
    a.set_region_results(br_pres, &[pres_out]);

    a.emit_gamma(
        parent,
        has,
        &[cur, key_v, val_v],
        &[br_abs, br_pres],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(cur)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky map delete helper threads appender, region, map, key, facts, missing atom, and span"
)]
fn emit_map_delete_sticky(
    a: &mut ZirAppender<'_>,
    parent: RegionId,
    cur: ValueId,
    key_v: ValueId,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    missing_atom: SymId,
    span: Span,
) -> ValueId {
    let has = a.emit_prim(
        parent,
        PrimOp::MapContains,
        &[cur, key_v],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &specs);
    let miss = a.emit_const(
        br_abs,
        ConstVal::Atom(missing_atom),
        atom_fact(missing_atom),
        span,
    );
    let fail = a.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[pa[0], pa[1], miss],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_abs, &[fail]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let old_v = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pp[0], pp[1]],
        val_fact.clone(),
        span,
    );
    let in_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_val, pv) = a.create_region(RegionKind::GammaBranch, &in_specs);
    let rem = a.emit_prim(
        br_val,
        PrimOp::MapRemove,
        &[pv[0], pv[1]],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_val, &[rem]);
    let pres_out = guard_map_sticky(
        a, br_pres, pp[0], pp[1], old_v, coll_fact, val_fact, br_val, span,
    );
    a.set_region_results(br_pres, &[pres_out]);

    a.emit_gamma(
        parent,
        has,
        &[cur, key_v],
        &[br_abs, br_pres],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(cur)
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky map update helper threads appender, region, map, key, op, facts, atoms, interner, and span"
)]
fn emit_map_update_sticky(
    a: &mut ZirAppender<'_>,
    parent: RegionId,
    cur: ValueId,
    key_v: ValueId,
    op: PatchUpdateOp,
    coll_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> ValueId {
    let has = a.emit_prim(
        parent,
        PrimOp::MapContains,
        &[cur, key_v],
        pure_bool_fact(),
        span,
    );
    let specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &specs);
    let miss = a.emit_const(
        br_abs,
        ConstVal::Atom(atoms.missing),
        atom_fact(atoms.missing),
        span,
    );
    let fail = a.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[pa[0], pa[1], miss],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_abs, &[fail]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let old_v = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pp[0], pp[1]],
        val_fact.clone(),
        span,
    );
    let in_specs = [
        ParamSpec::new(coll_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(val_fact.clone()),
    ];
    let (br_val, pv) = a.create_region(RegionKind::GammaBranch, &in_specs);
    let nv = emit_update_op(a, br_val, pv[2], op, val_fact, atoms, interner, span);
    let upd = a.emit_prim(
        br_val,
        PrimOp::MapSet,
        &[pv[0], pv[1], nv],
        coll_fact.clone(),
        span,
    );
    a.set_region_results(br_val, &[upd]);
    let pres_out = guard_map_sticky(
        a, br_pres, pp[0], pp[1], old_v, coll_fact, val_fact, br_val, span,
    );
    a.set_region_results(br_pres, &[pres_out]);

    a.emit_gamma(
        parent,
        has,
        &[cur, key_v],
        &[br_abs, br_pres],
        std::slice::from_ref(coll_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(cur)
}
