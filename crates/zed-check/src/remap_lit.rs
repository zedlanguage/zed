//! Exhaustive literal-display injectivity checking (`CheckedExhaustive` for `.inverse`),
//! `@injective` / `@unique` unit annotation collection, and affine bound propagation
//! helpers for [`crate::remap`].

use std::collections::BTreeMap;

use zed_domains::{
    Bound, CatalogEntry, CollisionCounterexample, Congruence, EdgeInvertibility, FacetProofGrade,
    FiniteSet, INJECTIVITY_CATALOG_VERSION, InjectivityWitness, IntDomain, Interval, WitnessDetail,
    WitnessVal,
};
use zed_hash::{Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, UnaryOp};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::lit::{eval_const_int, parse_int_lexeme, unescape_string_lit};
use crate::witness::{
    InjectivityCertificate, UniqueFieldInfo, collect_injective_annots, resolved_expr_def,
};

/// Canonical compile-time literal value used for `CheckedExhaustive` map inversion.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ConstLit {
    Unit,
    Bool(bool),
    Int(Int),
    Str(String),
    Atom(SymId),
    Tuple(Vec<ConstLit>),
}

impl ConstLit {
    pub(crate) fn to_witness_val(&self) -> WitnessVal {
        match self {
            Self::Unit => WitnessVal::Tuple(Vec::new()),
            Self::Bool(b) => WitnessVal::OpaqueIdx(u64::from(*b)),
            Self::Int(n) => WitnessVal::Int(n.clone()),
            Self::Str(s) => {
                let mut h = Hasher::new(Domain::Cert);
                h.write_bytes(s.as_bytes());
                let bytes = h.finish();
                let mut lo = [0u8; 8];
                lo.copy_from_slice(&bytes.as_bytes()[..8]);
                WitnessVal::OpaqueIdx(u64::from_le_bytes(lo))
            }
            Self::Atom(s) => WitnessVal::Tag {
                tag_id: s.0,
                payload: Box::new(WitnessVal::Tuple(Vec::new())),
            },
            Self::Tuple(xs) => WitnessVal::Tuple(xs.iter().map(Self::to_witness_val).collect()),
        }
    }

    pub(crate) fn exact_singleton_ty(&self, arena: &mut TypeArena) -> Option<TypeId> {
        match self {
            Self::Unit => Some(arena.unit),
            Self::Bool(b) => Some(if *b {
                arena.bool_true
            } else {
                arena.bool_false
            }),
            Self::Int(n) => Some(arena.int_singleton(n.clone())),
            Self::Str(_) => None,
            Self::Atom(s) => Some(arena.atom(*s)),
            Self::Tuple(xs) => {
                let mut tys = Vec::with_capacity(xs.len());
                for x in xs {
                    tys.push(x.exact_singleton_ty(arena)?);
                }
                Some(arena.tuple(tys))
            }
        }
    }
}

/// Outcome of inspecting a receiver expression for exhaustive `.inverse` verification.
#[derive(Clone, Debug)]
pub(crate) enum LiteralInverseCheck {
    /// Every entry in the literal `Map(...)` has a statically distinct literal value.
    ExhaustiveBijective {
        cert: InjectivityCertificate,
        exact_vals: Vec<ConstLit>,
    },
    /// Two entries with distinct literal keys share an identical literal value.
    LiteralCollision(CollisionCounterexample),
    /// Receiver is dynamic or contains non-literal values; runtime `#collision` bubbles.
    Dynamic,
}

/// Scans top-level declarations for `@injective`, `@bijective`, `@assume(#injective)`,
/// and struct `@unique(field[, #transactional])` annotations into `env.remaps`.
pub(crate) fn collect_unit_remap_annots(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    env.remaps.injective_fns = collect_injective_annots(ast, top_decls, resolved, interner);
    for &root in top_decls {
        collect_struct_unique_fields(env, ast, root, resolved, interner);
    }
}

fn collect_struct_unique_fields(
    env: &mut TypeEnv,
    ast: &AstArena,
    root: DeclId,
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut cur = root;
    let mut specs: Vec<(SymId, bool)> = Vec::new();
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        for a in annots {
            if interner.resolve(a.name) == Some("unique") {
                extract_unique_annot_args(env, ast, &a.args, interner, &mut specs);
            }
        }
        cur = *decl;
    }
    if specs.is_empty() {
        return;
    }
    let def_id = match resolved.decl_def(cur) {
        Some(d) => Some(d),
        None => resolved.decl_def(root),
    };
    let Some(struct_def) = def_id else {
        return;
    };
    let Some(record_ty) = env.struct_defs.get(&struct_def).map(|s| s.record_ty) else {
        return;
    };
    for (field, transactional) in specs {
        let grade = if transactional {
            FacetProofGrade::Obligated
        } else {
            FacetProofGrade::Assumed
        };
        env.remaps.unique_fields.insert(
            (record_ty, field),
            UniqueFieldInfo {
                field,
                grade,
                transactional,
            },
        );
    }
}

fn extract_unique_annot_args(
    env: &mut TypeEnv,
    ast: &AstArena,
    args: &[zed_syntax::ast::CallArg],
    interner: &Interner,
    out: &mut Vec<(SymId, bool)>,
) {
    let mut field_sym: Option<SymId> = None;
    let mut transactional = false;
    for arg in args {
        let Some(eid) = arg.value else {
            continue;
        };
        match ast.expr(eid) {
            Some(Expr::Name(sym)) if field_sym.is_none() => {
                field_sym = Some(*sym);
                env.resolved_builtin_spans.insert(arg.span);
                if let Some(sp) = ast.expr_span(eid) {
                    env.resolved_builtin_spans.insert(sp);
                }
            }
            Some(Expr::Atom(sym)) if interner.resolve(*sym) == Some("transactional") => {
                transactional = true;
            }
            _ => {}
        }
    }
    if let Some(field) = field_sym {
        out.push((field, transactional));
    }
}

/// Checks whether `recv_expr` is a literal `Map((k0, v0), ...)` display whose
/// values are exhaustively verifiable (`CheckedExhaustive`) for `.inverse`.
pub(crate) fn check_literal_map_inverse(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    recv_expr: ExprId,
) -> LiteralInverseCheck {
    let Some(Expr::Call { callee, args }) = ast.expr(recv_expr) else {
        return LiteralInverseCheck::Dynamic;
    };
    let Some(Expr::Name(sym)) = ast.expr(*callee) else {
        return LiteralInverseCheck::Dynamic;
    };
    if interner.resolve(*sym) != Some("Map") {
        return LiteralInverseCheck::Dynamic;
    }
    let is_user_def = resolved_expr_def(resolved, *callee).is_some_and(|d| {
        resolved
            .def(d)
            .is_some_and(|info| !matches!(info.kind, zed_resolve::DefKind::Prelude { .. }))
    });
    if is_user_def {
        return LiteralInverseCheck::Dynamic;
    }

    // Deduplicate source keys last-write-wins (matching runtime MapMake semantics).
    let mut entries: BTreeMap<ConstLit, ConstLit> = BTreeMap::new();
    for arg in args {
        let Some(eid) = arg.value else {
            return LiteralInverseCheck::Dynamic;
        };
        let Some(Expr::Tuple(items)) = ast.expr(eid) else {
            return LiteralInverseCheck::Dynamic;
        };
        if items.len() != 2 {
            return LiteralInverseCheck::Dynamic;
        }
        let Some(k) = eval_const_lit(ast, interner, items[0]) else {
            return LiteralInverseCheck::Dynamic;
        };
        let Some(v) = eval_const_lit(ast, interner, items[1]) else {
            return LiteralInverseCheck::Dynamic;
        };
        entries.insert(k, v);
    }

    let mut seen_vals: BTreeMap<ConstLit, ConstLit> = BTreeMap::new();
    for (k, v) in &entries {
        if let Some(prev_k) = seen_vals.get(v) {
            return LiteralInverseCheck::LiteralCollision(CollisionCounterexample {
                first_key: prev_k.to_witness_val(),
                second_key: k.to_witness_val(),
                shared_output: v.to_witness_val(),
                nearest_entry: CatalogEntry::VerifiedFacet,
                reason: "literal map `.inverse` found two distinct keys with identical values"
                    .to_string(),
            });
        }
        seen_vals.insert(v.clone(), k.clone());
    }

    let exact_vals: Vec<ConstLit> = seen_vals.into_keys().collect();
    let entry_count = u32::try_from(entries.len()).unwrap_or(u32::MAX);
    let witness = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::VerifiedFacet,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::VerifiedCall {
            target_id: entry_count,
            grade: FacetProofGrade::CheckedExhaustive,
        },
    };
    LiteralInverseCheck::ExhaustiveBijective {
        cert: InjectivityCertificate::from_witness(witness),
        exact_vals,
    }
}

/// Computes the exact finite guarantee union for a `CheckedExhaustive` literal `.inverse`,
/// returning `arena.never` when any entry value lacks an exact singleton type (e.g. `String`).
pub(crate) fn exact_literal_vals_guarantee(arena: &mut TypeArena, vals: &[ConstLit]) -> TypeId {
    if vals.is_empty() {
        return arena.never;
    }
    let mut members = Vec::with_capacity(vals.len());
    for lit in vals {
        let Some(ty) = lit.exact_singleton_ty(arena) else {
            return arena.never;
        };
        members.push(ty);
    }
    arena.union(members)
}

/// Evaluates a pure surface literal expression iteratively into a [`ConstLit`].
pub(crate) fn eval_const_lit(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> Option<ConstLit> {
    enum Step {
        Eval(ExprId),
        BuildTuple(usize),
    }
    let mut work = vec![Step::Eval(root)];
    let mut vals: Vec<ConstLit> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Eval(eid) => match ast.expr(eid)? {
                Expr::Int(sym) => {
                    let n = interner
                        .resolve(*sym)
                        .and_then(|s| parse_int_lexeme(s, false))?;
                    vals.push(ConstLit::Int(n));
                }
                Expr::Unary {
                    op: UnaryOp::Neg, ..
                } => {
                    let n = eval_const_int(ast, interner, eid)?;
                    vals.push(ConstLit::Int(n));
                }
                Expr::Bool(b) => vals.push(ConstLit::Bool(*b)),
                Expr::String(sym) => {
                    let raw = interner.resolve(*sym)?;
                    let decoded = unescape_string_lit(raw)?;
                    vals.push(ConstLit::Str(decoded));
                }
                Expr::Atom(sym) => vals.push(ConstLit::Atom(*sym)),
                Expr::Tuple(xs) if xs.is_empty() => vals.push(ConstLit::Unit),
                Expr::Tuple(xs) => {
                    work.push(Step::BuildTuple(xs.len()));
                    for &child in xs.iter().rev() {
                        work.push(Step::Eval(child));
                    }
                }
                _ => return None,
            },
            Step::BuildTuple(n) => {
                let start = vals.len().checked_sub(n)?;
                let elems: Vec<ConstLit> = vals.drain(start..).collect();
                vals.push(ConstLit::Tuple(elems));
            }
        }
    }
    vals.pop()
}

/// Propagates full integer domain guarantees (interval, congruence, and finite set)
/// through a strictly monotone integer affine key map `slope * k + offset`.
pub(crate) fn map_int_affine_guarantee(
    arena: &mut TypeArena,
    guarantee: TypeId,
    slope: &Int,
    offset: &Int,
) -> TypeId {
    if guarantee == arena.never || slope.is_zero() {
        return arena.never;
    }
    let Some(TypeNode::Int(dom)) = arena.get(guarantee).cloned() else {
        return arena.never;
    };
    let iv = dom
        .interval()
        .mul(&Interval::singleton(slope.clone()))
        .add(&Interval::singleton(offset.clone()));
    let cong = dom
        .congruence()
        .scale(slope)
        .add(&Congruence::singleton(offset.clone()));
    let finite = dom
        .finite_set()
        .map(|fs| FiniteSet::from_elements(fs.iter().map(|x| x.mul(slope).add(offset))));
    match IntDomain::reduce(iv, cong, finite) {
        Some(reduced) => arena.int_domain(reduced),
        None => arena.never,
    }
}

/// Checks if a receiver expression is a bare identifier referencing a known literal map
/// binding or directly a literal `Map(...)` expression (unused fallback kept empty).
pub(crate) fn synthesize_widening_cert(output_arity: usize) -> InjectivityCertificate {
    let witness = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::WideningResidue,
        invertibility: EdgeInvertibility::Backlinked,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Residue { output_arity },
    };
    InjectivityCertificate::from_witness(witness)
}

/// Synthesizes a trivial proof-grade identity [`InjectivityCertificate`].
pub(crate) fn synthesize_identity_cert() -> InjectivityCertificate {
    let witness = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::Identity,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Identity,
    };
    InjectivityCertificate::from_witness(witness)
}

/// Builds a two-point concrete collision pair for an unreduced non-singleton truncation.
pub(crate) fn build_truncate_collision(
    env: &TypeEnv,
    kept_ty: TypeId,
    dropped_ty: TypeId,
    span: Span,
    interner: &Interner,
    source: Option<&str>,
) -> zed_diag::DiagDoc {
    let kept_v = pick_sample_val(&env.arena, kept_ty, 0);
    let (d0, d1) = pick_two_distinct_vals(&env.arena, dropped_ty);
    let col = CollisionCounterexample {
        first_key: WitnessVal::Tuple(vec![kept_v.clone(), d0]),
        second_key: WitnessVal::Tuple(vec![kept_v.clone(), d1]),
        shared_output: kept_v,
        nearest_entry: CatalogEntry::WideningResidue,
        reason: "truncation drops an inner key level whose cardinality is not proved `<= 1` without an explicit `><` reduction".to_string(),
    };
    crate::witness::build_collision_diag(span, &col, interner, source)
}

fn pick_sample_val(arena: &TypeArena, ty: TypeId, idx: u64) -> WitnessVal {
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => {
            if let Some(fs) = dom.finite_set()
                && let Some(v) = fs.as_slice().get(idx as usize)
            {
                return WitnessVal::Int(v.clone());
            }
            let step = if dom.congruence().modulus.is_zero() {
                Int::one()
            } else {
                dom.congruence().modulus.clone()
            };
            let delta = step.mul(&Int::from(idx));
            match (dom.interval().lo(), dom.interval().hi()) {
                (Some(Bound::Finite(lo)), _) => WitnessVal::Int(lo.add(&delta)),
                (_, Some(Bound::Finite(hi))) => WitnessVal::Int(hi.sub(&delta)),
                _ => WitnessVal::Int(dom.congruence().residue.add(&delta)),
            }
        }
        _ => WitnessVal::OpaqueIdx(idx),
    }
}

fn pick_two_distinct_vals(arena: &TypeArena, ty: TypeId) -> (WitnessVal, WitnessVal) {
    (pick_sample_val(arena, ty, 0), pick_sample_val(arena, ty, 1))
}
