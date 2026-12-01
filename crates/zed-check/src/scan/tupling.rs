//! Automatic multi-accumulator tupling (`AssociativeCombiner::Tupled`) for
//! tuple and record scan accumulators, delegating coupled multi-slot recurrences
//! to [`crate::scan::matrix`] (`R3-02b2`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BinOp, BindTarget, Expr, ExprId, Stmt};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanCombineSlot, ScanIdentity, ScanMonoidOp,
    ScanScalarCarrier, canonical_monoid_identity, is_exact_associative_monoid,
    is_valid_monoid_pair,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::scan::ast_util::{
    AccRef, LocalSubst, extract_extremum_pair, is_acc_ref, literal_int, push_expr_children_full,
    resolve_alias, unwrap_trivial_block,
};
use crate::scan::carrier::{finite_state_cardinality, scalar_carrier_of_type};
use crate::scan::matrix::{classify_vector_expr_semiring, synthesize_coupled_matrix};
use crate::scan::synth::ScanRefusalReason;

/// Schema for one top-level accumulator slot in a tuple or record state.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SlotSchema {
    pub(crate) index: u32,
    pub(crate) field: Option<SymId>,
    pub(crate) ty: TypeId,
    pub(crate) carrier: Option<ScanScalarCarrier>,
}

/// Output of multi-accumulator tupling or coupled matrix synthesis.
#[derive(Clone, Debug)]
pub(crate) struct TupledSynthesis {
    pub(crate) combiner: AssociativeCombiner,
    pub(crate) identity: ScanIdentity,
    pub(crate) exact_assoc: bool,
    pub(crate) commutative: bool,
    pub(crate) idempotent: bool,
    pub(crate) rationale: String,
}

/// Maps local destructured bindings (`a, b = st;`) and pure locals to slots/exprs,
/// keyed by resolved [`DefId`] so shadowed binders never corrupt outer bindings.
#[derive(Clone, Debug, Default)]
pub(crate) struct SlotAliases {
    pub(crate) by_def: FastHashMap<DefId, u32>,
    pub(crate) expr_subst: LocalSubst,
}

impl SlotAliases {
    fn slot_of_ident(&self, inputs: &CheckInputs<'_>, eid: ExprId) -> Option<u32> {
        if let Some(Resolution::Single(def)) = inputs.resolved.expr_resolution(eid) {
            return self.by_def.get(def).copied();
        }
        None
    }
}

/// Extracts a multi-slot schema (`>= 2` slots) from a tuple or structural record type.
#[must_use]
pub(crate) fn extract_multi_slot_schema(
    arena: &TypeArena,
    acc_ty: TypeId,
) -> Option<Vec<SlotSchema>> {
    match arena.get(acc_ty) {
        Some(TypeNode::Tuple(elems)) if elems.len() >= 2 => Some(
            elems
                .iter()
                .enumerate()
                .map(|(i, &ty)| SlotSchema {
                    index: i as u32,
                    field: None,
                    ty,
                    carrier: scalar_carrier_of_type(arena, ty),
                })
                .collect(),
        ),
        Some(TypeNode::Record(rec)) if rec.fields.len() >= 2 => Some(
            rec.fields
                .iter()
                .enumerate()
                .map(|(i, f)| SlotSchema {
                    index: i as u32,
                    field: Some(f.name),
                    ty: f.ty,
                    carrier: scalar_carrier_of_type(arena, f.ty),
                })
                .collect(),
        ),
        _ => None,
    }
}

/// Synthesizes either an independent `Tupled` product monoid or a coupled
/// `MatrixAffine` combiner, rejecting non-linear cross-slot coupling soundly.
pub(crate) fn synthesize_tupled_or_matrix(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    body: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
) -> Result<TupledSynthesis, ScanRefusalReason> {
    let mut aliases = SlotAliases::default();
    let tail = collect_slot_aliases(env, inputs, body, acc, slots, &mut aliases);
    let slot_exprs = extract_slot_result_exprs(inputs, tail, acc, slots)?;

    let mut cross_deps = false;
    for (i, &expr_opt) in slot_exprs.iter().enumerate() {
        if let Some(eid) = expr_opt {
            let deps = collect_slot_deps(inputs, eid, acc, slots, &aliases);
            if deps.iter().any(|&d| d != i as u32) {
                cross_deps = true;
                break;
            }
        }
    }

    if !cross_deps {
        synthesize_independent_tupled(&env.arena, inputs, acc, slots, &slot_exprs, &aliases)
    } else {
        synthesize_coupled_matrix(inputs, acc, slots, &slot_exprs, &aliases)
    }
}

fn collect_slot_aliases(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    aliases: &mut SlotAliases,
) -> ExprId {
    let mut cur = root;
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = inputs.ast.expr(cur)
    {
        for &sid in stmts {
            let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            if let Some(Stmt::Bind { targets, value, .. }) = inputs.ast.stmt(sid) {
                if targets.len() == slots.len() && is_acc_ref(inputs, *value, acc) {
                    for (i, tgt) in targets.iter().enumerate() {
                        if let BindTarget::Name(sym) = *tgt
                            && let Some(def) = env.binder_def(sym, span)
                            && Some(def) != acc.def
                        {
                            aliases.by_def.insert(def, i as u32);
                            aliases.expr_subst.by_def.remove(&def);
                        }
                    }
                } else if let [BindTarget::Name(sym)] = targets.as_slice()
                    && let Some(def) = env.binder_def(*sym, span)
                    && Some(def) != acc.def
                {
                    if let Some(slot_idx) = slot_ref_of_expr(inputs, *value, acc, slots, aliases) {
                        aliases.by_def.insert(def, slot_idx);
                        aliases.expr_subst.by_def.remove(&def);
                    } else {
                        aliases.by_def.remove(&def);
                        aliases.expr_subst.by_def.insert(def, *value);
                    }
                }
            }
        }
        cur = *t;
    }
    cur
}

fn extract_slot_result_exprs(
    inputs: &CheckInputs<'_>,
    tail: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
) -> Result<Vec<Option<ExprId>>, ScanRefusalReason> {
    let e = unwrap_trivial_block(inputs.ast, tail);
    match inputs.ast.expr(e) {
        Some(Expr::Tuple(elems)) if elems.len() == slots.len() => {
            Ok(elems.iter().copied().map(Some).collect())
        }
        Some(Expr::Record(fields)) => {
            let mut out = vec![None; slots.len()];
            for rf in fields {
                if let Some(pos) = slots.iter().position(|s| s.field == Some(rf.name)) {
                    out[pos] = rf.value;
                }
            }
            if out.iter().all(Option::is_some) {
                Ok(out)
            } else {
                Err(ScanRefusalReason::OpaqueAccTransform)
            }
        }
        Some(Expr::With { base, updates }) if is_acc_ref(inputs, *base, acc) => {
            let mut out = vec![None; slots.len()];
            for upd in updates {
                if upd.path.len() != 1 {
                    return Err(ScanRefusalReason::OpaqueAccTransform);
                }
                let Some(pos) = slots.iter().position(|s| s.field == Some(upd.path[0])) else {
                    return Err(ScanRefusalReason::OpaqueAccTransform);
                };
                out[pos] = Some(upd.value);
            }
            Ok(out)
        }
        _ => Err(ScanRefusalReason::OpaqueAccTransform),
    }
}

pub(crate) fn slot_ref_of_expr(
    inputs: &CheckInputs<'_>,
    raw: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    aliases: &SlotAliases,
) -> Option<u32> {
    let e = unwrap_trivial_block(inputs.ast, raw);
    if let Some(idx) = aliases.slot_of_ident(inputs, e) {
        return Some(idx);
    }
    match inputs.ast.expr(e) {
        Some(Expr::Index { receiver, index }) if is_acc_ref(inputs, *receiver, acc) => {
            let n = literal_int(inputs, *index)?;
            slots
                .iter()
                .find(|s| n == Int::from(s.index))
                .map(|s| s.index)
        }
        Some(Expr::Field { receiver, field }) if is_acc_ref(inputs, *receiver, acc) => slots
            .iter()
            .find(|s| s.field == Some(*field))
            .map(|s| s.index),
        _ => None,
    }
}

pub(crate) fn collect_slot_deps(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    aliases: &SlotAliases,
) -> FastHashSet<u32> {
    let mut deps = FastHashSet::default();
    let mut visited: FastHashSet<ExprId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        if let Some(slot_idx) = slot_ref_of_expr(inputs, eid, acc, slots, aliases) {
            deps.insert(slot_idx);
            continue;
        }
        if is_acc_ref(inputs, eid, acc) {
            deps.extend(slots.iter().map(|s| s.index));
            continue;
        }
        if let Some(bound) = aliases.expr_subst.lookup(inputs, eid) {
            stack.push(bound);
            continue;
        }
        if let Some(expr) = inputs.ast.expr(eid) {
            push_expr_children_full(inputs.ast, expr, &mut stack);
        }
    }
    deps
}

fn synthesize_independent_tupled(
    arena: &TypeArena,
    inputs: &CheckInputs<'_>,
    acc: AccRef,
    slots: &[SlotSchema],
    slot_exprs: &[Option<ExprId>],
    aliases: &SlotAliases,
) -> Result<TupledSynthesis, ScanRefusalReason> {
    let mut out_slots = Vec::with_capacity(slots.len());
    let mut out_ids = Vec::with_capacity(slots.len());
    let (mut all_assoc, mut all_comm, mut all_idemp) = (true, true, true);

    for (i, schema) in slots.iter().enumerate() {
        let Some(carrier) = schema.carrier else {
            let states = finite_state_cardinality(arena, schema.ty)
                .ok_or(ScanRefusalReason::UnsupportedCarrier)?;
            let id = ScanIdentity::FsmIdentity { states };
            out_ids.push(id.clone());
            out_slots.push(ScanCombineSlot {
                slot_index: schema.index,
                carrier: ScanScalarCarrier::Int,
                combiner: AtomicCombiner::FiniteStateMap { states },
                identity: id,
                depends_on_slots: Vec::new(),
            });
            all_comm = false;
            all_idemp = false;
            continue;
        };
        let (comb, id, assoc, comm, idemp) = match slot_exprs[i] {
            None => unchanged_slot_combiner(carrier)?,
            Some(eid) => {
                classify_single_slot(arena, inputs, eid, acc, slots, (schema, carrier), aliases)?
            }
        };
        all_assoc &= assoc;
        all_comm &= comm;
        all_idemp &= idemp;
        out_ids.push(id.clone());
        out_slots.push(ScanCombineSlot {
            slot_index: schema.index,
            carrier,
            combiner: comb,
            identity: id,
            depends_on_slots: Vec::new(),
        });
    }

    Ok(TupledSynthesis {
        combiner: AssociativeCombiner::Tupled(out_slots),
        identity: ScanIdentity::Tuple(out_ids),
        exact_assoc: all_assoc,
        commutative: all_comm,
        idempotent: all_idemp,
        rationale: format!(
            "synthesized independent {}-slot tupled product monoid",
            slots.len()
        ),
    })
}

fn unchanged_slot_combiner(
    carrier: ScanScalarCarrier,
) -> Result<(AtomicCombiner, ScanIdentity, bool, bool, bool), ScanRefusalReason> {
    let op = match carrier {
        ScanScalarCarrier::Int | ScanScalarCarrier::Rat => ScanMonoidOp::Add,
        ScanScalarCarrier::Bool => ScanMonoidOp::Or,
        ScanScalarCarrier::Str | ScanScalarCarrier::Bytes | ScanScalarCarrier::Array => {
            ScanMonoidOp::Concat
        }
        ScanScalarCarrier::F64 | ScanScalarCarrier::F32 => {
            return Err(ScanRefusalReason::FloatNonAssociative);
        }
    };
    Ok((
        AtomicCombiner::DirectMonoid { op, carrier },
        canonical_monoid_identity(op, carrier),
        true,
        op != ScanMonoidOp::Concat,
        op == ScanMonoidOp::Or,
    ))
}

fn classify_single_slot(
    arena: &TypeArena,
    inputs: &CheckInputs<'_>,
    raw: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    (schema, carrier): (&SlotSchema, ScanScalarCarrier),
    aliases: &SlotAliases,
) -> Result<(AtomicCombiner, ScanIdentity, bool, bool, bool), ScanRefusalReason> {
    let eid = resolve_alias(inputs, raw, &aliases.expr_subst);
    if let Some(op) =
        detect_slot_direct_monoid(inputs, eid, acc, slots, schema.index, carrier, aliases)
    {
        return Ok((
            AtomicCombiner::DirectMonoid { op, carrier },
            canonical_monoid_identity(op, carrier),
            is_exact_associative_monoid(op, carrier),
            op != ScanMonoidOp::Concat,
            matches!(
                op,
                ScanMonoidOp::Min
                    | ScanMonoidOp::Max
                    | ScanMonoidOp::And
                    | ScanMonoidOp::Or
                    | ScanMonoidOp::BitAnd
                    | ScanMonoidOp::BitOr
            ),
        ));
    }
    if !carrier.is_exact() {
        return Err(ScanRefusalReason::FloatNonAssociative);
    }
    let vec_err = match classify_vector_expr_semiring(inputs, eid, acc, slots, carrier, aliases) {
        Ok(Some(sr)) => {
            return Ok((
                AtomicCombiner::AffineLinear {
                    semiring: sr,
                    carrier,
                },
                ScanIdentity::AffineIdentity(sr),
                true,
                false,
                false,
            ));
        }
        Ok(None) => ScanRefusalReason::OpaqueAccTransform,
        Err(reason) => reason,
    };
    if let Some(states) = finite_state_cardinality(arena, schema.ty) {
        return Ok((
            AtomicCombiner::FiniteStateMap { states },
            ScanIdentity::FsmIdentity { states },
            true,
            false,
            false,
        ));
    }
    Err(vec_err)
}

fn detect_slot_direct_monoid(
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    slot_idx: u32,
    carrier: ScanScalarCarrier,
    aliases: &SlotAliases,
) -> Option<ScanMonoidOp> {
    if let Some(Expr::Binary { op, lhs, rhs }) = inputs.ast.expr(eid) {
        let l_self = slot_ref_of_expr(inputs, *lhs, acc, slots, aliases) == Some(slot_idx);
        let r_self = slot_ref_of_expr(inputs, *rhs, acc, slots, aliases) == Some(slot_idx);
        let l_pure = collect_slot_deps(inputs, *lhs, acc, slots, aliases).is_empty();
        let r_pure = collect_slot_deps(inputs, *rhs, acc, slots, aliases).is_empty();
        if *op == BinOp::Sub
            && l_self
            && r_pure
            && matches!(carrier, ScanScalarCarrier::Int | ScanScalarCarrier::Rat)
        {
            return Some(ScanMonoidOp::Add);
        }
        let mop = match op {
            BinOp::Add => ScanMonoidOp::Add,
            BinOp::Mul => ScanMonoidOp::Mul,
            BinOp::And => ScanMonoidOp::And,
            BinOp::Or => ScanMonoidOp::Or,
            BinOp::Concat => ScanMonoidOp::Concat,
            _ => return None,
        };
        if is_valid_monoid_pair(mop, carrier)
            && ((l_self && r_pure) || (r_self && l_pure && mop != ScanMonoidOp::Concat))
        {
            return Some(mop);
        }
    }
    if let Some((mop, a0, a1)) =
        extract_extremum_pair(inputs, eid, &aliases.expr_subst, carrier.is_exact())
        && is_valid_monoid_pair(mop, carrier)
    {
        let s0 = slot_ref_of_expr(inputs, a0, acc, slots, aliases) == Some(slot_idx);
        let s1 = slot_ref_of_expr(inputs, a1, acc, slots, aliases) == Some(slot_idx);
        let p0 = collect_slot_deps(inputs, a0, acc, slots, aliases).is_empty();
        let p1 = collect_slot_deps(inputs, a1, acc, slots, aliases).is_empty();
        if (s0 && p1) || (s1 && p0) {
            return Some(mop);
        }
    }
    None
}
