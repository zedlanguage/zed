//! Iterative AST pattern lowering to [`zed_types::PatArena`], range bound
//! validation, and known-struct field validation (`R2-02` `exhaust`).

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId, RangeKind};
use zed_types::{
    PatArena, PatIdx, PatNode, TypeId, project_atom_payload, project_record_field,
    project_tuple_elem,
};

use crate::atom_fields::{
    AtomFieldSlotPlan, build_atom_slot_pat_payload, pat_has_named_atom_fields,
    project_atom_field_ty,
};
use crate::diag::{E_DUPLICATE_FIELD, E_INVALID_RANGE, E_UNKNOWN_FIELD};
use crate::elab::lower_ty::parse_rat_lit;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::lit::{parse_float_pat_type, parse_int_lexeme};
use crate::narrow::lower_is_test_type;
use crate::repairs::suggest_field_typo_repairs;
use crate::ty_lower::lower_struct_by_def;

/// Output of lowering one `match` arm's AST pattern into [`PatArena`].
pub(crate) struct LoweredArmPat {
    pub(crate) root: PatIdx,
    pub(crate) ast_to_pat: FastHashMap<PatId, PatIdx>,
}

enum LowerPatStep {
    Enter(PatId, TypeId),
    PushWild,
    FinishAtom {
        pid: PatId,
        name: SymId,
        pos_len: usize,
        field_names: Vec<SymId>,
        slot_plan: Option<AtomFieldSlotPlan>,
    },
    FinishTuple {
        pid: PatId,
        len: usize,
    },
    FinishRecord {
        pid: PatId,
        struct_ty: Option<TypeId>,
        names: Vec<SymId>,
    },
    FinishOr {
        pid: PatId,
        len: usize,
    },
}

/// Iteratively lowers an AST pattern `root_pid` into `pat_arena` in `O(|pat|)`
/// time, validating range bounds and known struct fields along the way.
pub(crate) fn lower_ast_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &mut PatArena,
    root_pid: PatId,
    root_ty: TypeId,
) -> LoweredArmPat {
    let mut ast_to_pat = FastHashMap::default();
    let eff_ty = if pat_has_named_atom_fields(inputs.ast, root_pid) {
        root_ty
    } else {
        env.arena.any
    };
    let mut work = vec![LowerPatStep::Enter(root_pid, eff_ty)];
    let mut vals: Vec<PatIdx> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            LowerPatStep::Enter(pid, cur_ty) => {
                enter_lower_pat(
                    env,
                    inputs,
                    pat_arena,
                    (pid, cur_ty),
                    &mut ast_to_pat,
                    &mut work,
                    &mut vals,
                );
            }
            LowerPatStep::PushWild => {
                vals.push(pat_arena.alloc(PatNode::Wild));
            }
            LowerPatStep::FinishAtom {
                pid,
                name,
                pos_len,
                field_names,
                slot_plan,
            } => {
                finish_atom_step(
                    pat_arena,
                    (pid, name),
                    (pos_len, field_names, slot_plan),
                    &mut ast_to_pat,
                    &mut vals,
                );
            }
            LowerPatStep::FinishTuple { pid, len } => {
                let start = vals.len().saturating_sub(len);
                let elems: Vec<PatIdx> = vals.drain(start..).collect();
                let idx = pat_arena.alloc(PatNode::Tuple(elems));
                ast_to_pat.insert(pid, idx);
                vals.push(idx);
            }
            LowerPatStep::FinishRecord {
                pid,
                struct_ty,
                names,
            } => {
                let start = vals.len().saturating_sub(names.len());
                let field_pats: Vec<PatIdx> = vals.drain(start..).collect();
                let fields: Vec<(SymId, PatIdx)> = names.into_iter().zip(field_pats).collect();
                let idx = pat_arena.alloc(PatNode::Record { struct_ty, fields });
                ast_to_pat.insert(pid, idx);
                vals.push(idx);
            }
            LowerPatStep::FinishOr { pid, len } => {
                let start = vals.len().saturating_sub(len);
                let alts: Vec<PatIdx> = vals.drain(start..).collect();
                let idx = pat_arena.alloc(PatNode::Or(alts));
                ast_to_pat.insert(pid, idx);
                vals.push(idx);
            }
        }
    }
    let root = match vals.pop() {
        Some(r) => r,
        None => pat_arena.alloc(PatNode::Wild),
    };
    LoweredArmPat { root, ast_to_pat }
}

fn finish_atom_step(
    pat_arena: &mut PatArena,
    (pid, name): (PatId, SymId),
    (pos_len, field_names, slot_plan): (usize, Vec<SymId>, Option<AtomFieldSlotPlan>),
    ast_to_pat: &mut FastHashMap<PatId, PatIdx>,
    vals: &mut Vec<PatIdx>,
) {
    let total = pos_len + field_names.len();
    let start = vals.len().saturating_sub(total);
    let subs: Vec<PatIdx> = vals.drain(start..).collect();
    let payload = if let Some(plan) = slot_plan {
        build_atom_slot_pat_payload(pat_arena, subs, plan)
    } else if pos_len == 1 && field_names.is_empty() {
        subs.first().copied()
    } else if !field_names.is_empty() {
        let fields: Vec<(SymId, PatIdx)> = field_names.into_iter().zip(subs).collect();
        Some(pat_arena.alloc(PatNode::Record {
            struct_ty: None,
            fields,
        }))
    } else {
        Some(pat_arena.alloc(PatNode::Tuple(subs)))
    };
    let idx = pat_arena.alloc(PatNode::Atom { name, payload });
    ast_to_pat.insert(pid, idx);
    vals.push(idx);
}

fn enter_lower_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &mut PatArena,
    (pid, cur_ty): (PatId, TypeId),
    ast_to_pat: &mut FastHashMap<PatId, PatIdx>,
    work: &mut Vec<LowerPatStep>,
    vals: &mut Vec<PatIdx>,
) {
    let Some(pat) = inputs.ast.pat(pid) else {
        vals.push(pat_arena.alloc(PatNode::Wild));
        return;
    };
    let span = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
    let leaf = match pat {
        Pat::Wild | Pat::Name(_) | Pat::Error => Some(PatNode::Wild),
        Pat::Bool(b) => Some(PatNode::Exact(env.arena.bool_lit(*b))),
        Pat::Int { neg, text } => {
            let ty = inputs
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg))
                .map_or(env.arena.int_ty, |v| env.arena.int_singleton(v));
            Some(PatNode::Exact(ty))
        }
        Pat::Float { neg, text } => {
            let ty = inputs
                .interner
                .resolve(*text)
                .and_then(|s| parse_float_pat_type(&mut env.arena, s, *neg))
                .unwrap_or(env.arena.f64_ty);
            Some(PatNode::Exact(ty))
        }
        Pat::Rat { neg, text } => {
            let raw = inputs.interner.resolve(*text).unwrap_or("0r");
            let base = match parse_rat_lit(raw) {
                Some(r) => r,
                None => Rat::from_int(Int::zero()),
            };
            let val = if *neg { base.neg() } else { base };
            Some(PatNode::RatLit(val))
        }
        Pat::String(sym) => Some(PatNode::StrLit(*sym)),
        Pat::Range { low, kind, high } => {
            Some(lower_range_pat(env, inputs, *low, *kind, *high, span))
        }
        Pat::Is { ty, .. } => {
            let lowered =
                lower_is_test_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.pat_is_types.insert(pid, lowered);
            Some(PatNode::Exact(lowered))
        }
        Pat::List { .. } => Some(PatNode::Opaque(env.arena.any)),
        _ => None,
    };
    if let Some(node) = leaf {
        let idx = pat_arena.alloc(node);
        ast_to_pat.insert(pid, idx);
        vals.push(idx);
        return;
    }
    enter_compound_pat(
        env,
        inputs,
        pat_arena,
        (pid, cur_ty),
        pat,
        ast_to_pat,
        work,
        vals,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative pattern lowering helper sharing arenas, worklist, and result stack"
)]
fn enter_compound_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &mut PatArena,
    (pid, cur_ty): (PatId, TypeId),
    pat: &Pat,
    ast_to_pat: &mut FastHashMap<PatId, PatIdx>,
    work: &mut Vec<LowerPatStep>,
    vals: &mut Vec<PatIdx>,
) {
    match pat {
        Pat::Atom {
            name,
            fields,
            positional,
        } => enter_atom_pat(
            env,
            inputs,
            pat_arena,
            (pid, *name, cur_ty),
            (fields, positional),
            ast_to_pat,
            work,
            vals,
        ),
        Pat::Tuple(items) => {
            work.push(LowerPatStep::FinishTuple {
                pid,
                len: items.len(),
            });
            for (i, &sub) in items.iter().enumerate().rev() {
                let ety = if cur_ty != env.arena.any {
                    project_tuple_elem(&mut env.arena, cur_ty, items.len(), i)
                } else {
                    env.arena.any
                };
                work.push(LowerPatStep::Enter(sub, ety));
            }
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            let struct_ty = match pat {
                Pat::Ctor { path, .. } => resolve_ctor_pat_struct(env, inputs, pid, path, fields),
                _ => {
                    check_dup_pat_fields(env, inputs.interner, fields);
                    None
                }
            };
            let names = fields.iter().map(|f| f.name).collect();
            work.push(LowerPatStep::FinishRecord {
                pid,
                struct_ty,
                names,
            });
            let rec_ty = struct_ty.unwrap_or(cur_ty);
            for f in fields.iter().rev() {
                let fty = if f.pat.is_some() && rec_ty != env.arena.any {
                    project_record_field(&mut env.arena, rec_ty, f.name)
                } else {
                    env.arena.any
                };
                push_field_pat_lower(f, fty, work);
            }
        }
        Pat::Or(alts) => {
            work.push(LowerPatStep::FinishOr {
                pid,
                len: alts.len(),
            });
            for &alt in alts.iter().rev() {
                work.push(LowerPatStep::Enter(alt, cur_ty));
            }
        }
        _ => {}
    }
}

fn push_field_pat_lower(field: &PatField, fty: TypeId, work: &mut Vec<LowerPatStep>) {
    if let Some(sub) = field.pat {
        work.push(LowerPatStep::Enter(sub, fty));
    } else {
        work.push(LowerPatStep::PushWild);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom pattern lowering helper sharing env, arena, mapping, worklist, and result stack"
)]
fn enter_atom_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &mut PatArena,
    (pid, name, cur_ty): (PatId, SymId, TypeId),
    (fields, positional): (&[PatField], &[PatId]),
    ast_to_pat: &mut FastHashMap<PatId, PatIdx>,
    work: &mut Vec<LowerPatStep>,
    vals: &mut Vec<PatIdx>,
) {
    if positional.is_empty() && fields.is_empty() {
        let idx = pat_arena.alloc(PatNode::Atom {
            name,
            payload: None,
        });
        ast_to_pat.insert(pid, idx);
        vals.push(idx);
        return;
    }
    let pay_ty = project_atom_payload(&mut env.arena, cur_ty, name);
    let slot_plan = if !fields.is_empty() && positional.is_empty() {
        check_dup_pat_fields(env, inputs.interner, fields);
        env.atom_fields
            .resolve_pat_slot_plan(&env.arena, pid, name, fields, pay_ty)
    } else {
        None
    };
    let field_names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
    work.push(LowerPatStep::FinishAtom {
        pid,
        name,
        pos_len: positional.len(),
        field_names,
        slot_plan: slot_plan.clone(),
    });
    for (idx, f) in fields.iter().enumerate().rev() {
        let fty = project_atom_field_ty(&mut env.arena, pay_ty, f.name, idx, slot_plan.as_ref());
        push_field_pat_lower(f, fty, work);
    }
    for (i, &p) in positional.iter().enumerate().rev() {
        let pty = if positional.len() == 1 {
            pay_ty
        } else {
            project_tuple_elem(&mut env.arena, pay_ty, positional.len(), i)
        };
        work.push(LowerPatStep::Enter(p, pty));
    }
}

fn lower_range_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    low: PatId,
    kind: RangeKind,
    high: Option<PatId>,
    span: Span,
) -> PatNode {
    let Some(lo_int) = extract_int_pat(inputs.ast, inputs.interner, low) else {
        env.push_diag(DiagDoc::error(
            E_INVALID_RANGE,
            span,
            "range pattern lower bound must be an integer literal",
        ));
        return PatNode::Opaque(env.arena.int_ty);
    };
    let hi_bound = match (kind, high) {
        (RangeKind::Open, _) => Bound::PosInf,
        (RangeKind::Through | RangeKind::Below, Some(h)) => {
            let Some(hi_int) = extract_int_pat(inputs.ast, inputs.interner, h) else {
                env.push_diag(DiagDoc::error(
                    E_INVALID_RANGE,
                    span,
                    "range pattern upper bound must be an integer literal",
                ));
                return PatNode::Opaque(env.arena.int_ty);
            };
            let hi_val = if matches!(kind, RangeKind::Below) {
                hi_int.sub(&Int::one())
            } else {
                hi_int
            };
            Bound::Finite(hi_val)
        }
        _ => Bound::PosInf,
    };
    let lo_bound = Bound::Finite(lo_int);
    if matches!((&hi_bound, &lo_bound), (Bound::Finite(hi), Bound::Finite(lo)) if hi < lo) {
        env.push_diag(DiagDoc::error(
            E_INVALID_RANGE,
            span,
            "inverted range pattern: upper bound is smaller than lower bound",
        ));
        return PatNode::Exact(env.arena.never);
    }
    PatNode::Exact(env.arena.int_interval(Interval::closed(lo_bound, hi_bound)))
}

fn extract_int_pat(ast: &AstArena, interner: &Interner, pid: PatId) -> Option<Int> {
    match ast.pat(pid)? {
        Pat::Int { neg, text } => interner
            .resolve(*text)
            .and_then(|s| parse_int_lexeme(s, *neg)),
        _ => None,
    }
}

fn resolve_ctor_pat_struct(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pid: PatId,
    path: &[SymId],
    fields: &[PatField],
) -> Option<TypeId> {
    check_dup_pat_fields(env, inputs.interner, fields);
    let def_id = match inputs.resolved.pat_resolution(pid) {
        Some(Resolution::Single(d)) => Some(*d),
        _ => path
            .first()
            .and_then(|sym| env.struct_by_name.get(sym).copied()),
    }?;
    if !env.struct_ast_decls.contains_key(&def_id) && !env.struct_defs.contains_key(&def_id) {
        return None;
    }
    let rec_ty = lower_struct_by_def(env, inputs.ast, inputs.resolved, inputs.interner, def_id)?;
    let Some(info) = env.struct_defs.get(&def_id).cloned() else {
        return Some(rec_ty);
    };
    let all_field_names: Vec<SymId> = info.fields.iter().map(|f| f.name).collect();
    let struct_name = inputs.interner.resolve(info.name).unwrap_or("?");
    for f in fields {
        if !info.field_index.contains_key(&f.name) {
            let fname = inputs.interner.resolve(f.name).unwrap_or("?");
            let mut doc = DiagDoc::error(
                E_UNKNOWN_FIELD,
                f.span,
                format!("unknown field `{fname}` in pattern for struct `{struct_name}`"),
            );
            doc.repairs = suggest_field_typo_repairs(
                inputs.interner,
                inputs.source,
                f.name,
                f.span,
                &all_field_names,
            );
            env.push_diag(doc);
        }
    }
    Some(rec_ty)
}

fn check_dup_pat_fields(env: &mut TypeEnv, interner: &Interner, fields: &[PatField]) {
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    for f in fields {
        if !seen.insert(f.name) {
            let fname = interner.resolve(f.name).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_DUPLICATE_FIELD,
                f.span,
                format!("duplicate field `{fname}` in pattern"),
            ));
        }
    }
}
