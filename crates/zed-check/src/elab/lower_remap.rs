//! Iterative RVSDG ZIR lowering for remap, grouping, filtering, inversion,
//! image, and connected-component operations carrying [`ZirInjectivityCert`]
//! and layout-abstract [`ValueKeyPath`] provenance (`R3-02a`).

use zed_domains::{
    CatalogEntry, EdgeInvertibility, FacetProofGrade, InjectivityWitness, WitnessDetail,
};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_zir::{
    EdgeFact, KeyPath, OriginDescriptor, ParamSpec, RegionKind, ReindexEmitSpec, ValueId,
    ValueKeyPath, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirProofGrade,
    ZirRemapOp, ZirType, ZirWitnessDetail,
};

use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::{ArgSource, ElabError};
use crate::remap::{RemapOpKind, RemapPlan, build_widen_certificate};
use crate::remap_lit::synthesize_identity_cert;
use crate::witness::{InjectivityCertificate, hash_witness_with_tables};

pub use crate::elab::lower_as_into::{ElaboratedAsInto, lower_as_into_to_zir_and_kernel};

/// Remap and keypath provenance lowering completion frame owned by this module.
pub(crate) enum RemapStep {
    Plan {
        plan: RemapPlan,
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    Keypath(crate::elab::lower_expr_keypath::KeypathZirStep),
    RemapExpr(crate::elab::lower_expr_remap::RemapExprZirStep),
}

/// Iteratively converts a checked [`InjectivityCertificate`] into a self-contained
/// [`ZirInjectivityCert`] for attachment to a ZIR remap node.
#[must_use]
pub fn lower_cert_to_zir(cert: &InjectivityCertificate) -> ZirInjectivityCert {
    lower_witness_iter(
        &cert.witness,
        Some(cert.digest),
        &cert.canonical_syms,
        &cert.canonical_targets,
    )
}

fn lower_witness_iter(
    root: &InjectivityWitness,
    root_digest: Option<zed_hash::Digest>,
    syms: &[(u32, String)],
    targets: &[(u32, String)],
) -> ZirInjectivityCert {
    enum Frame<'a> {
        Enter(&'a InjectivityWitness, Option<zed_hash::Digest>),
        Build(&'a InjectivityWitness, Option<zed_hash::Digest>, usize),
    }

    let mut stack = vec![Frame::Enter(root, root_digest)];
    let mut done: Vec<ZirInjectivityCert> = Vec::new();
    let mut root_out: Option<ZirInjectivityCert> = None;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(w, digest_opt) => {
                stack.push(Frame::Build(w, digest_opt, w.sub_witnesses.len()));
                for sub in w.sub_witnesses.iter().rev() {
                    stack.push(Frame::Enter(sub, None));
                }
            }
            Frame::Build(w, digest_opt, sub_count) => {
                let start = done.len().saturating_sub(sub_count);
                let sub_witnesses: Vec<ZirInjectivityCert> = done.drain(start..).collect();
                let digest =
                    digest_opt.unwrap_or_else(|| hash_witness_with_tables(w, syms, targets));
                let built = ZirInjectivityCert {
                    catalog_version: w.catalog_version,
                    entry: lower_catalog_entry(w.entry),
                    invertibility: lower_invertibility(w.invertibility),
                    requires_collision_atom: w.requires_collision_atom,
                    digest,
                    detail: lower_witness_detail(&w.detail, w.invertibility),
                    sub_witnesses,
                };
                if stack.is_empty() {
                    root_out = Some(built);
                } else {
                    done.push(built);
                }
            }
        }
    }

    match root_out {
        Some(cert) => cert,
        None => lower_cert_to_zir(&synthesize_identity_cert()),
    }
}

const fn lower_catalog_entry(entry: CatalogEntry) -> ZirCatalogEntry {
    match entry {
        CatalogEntry::Identity => ZirCatalogEntry::Identity,
        CatalogEntry::TuplePermute => ZirCatalogEntry::TuplePermute,
        CatalogEntry::ComponentProduct => ZirCatalogEntry::ComponentProduct,
        CatalogEntry::WideningResidue => ZirCatalogEntry::WideningResidue,
        CatalogEntry::StrictMonotone => ZirCatalogEntry::StrictMonotone,
        CatalogEntry::ContiguousMod => ZirCatalogEntry::ContiguousMod,
        CatalogEntry::EuclideanPackUnpack => ZirCatalogEntry::EuclideanPackUnpack,
        CatalogEntry::FullColumnRankAffine => ZirCatalogEntry::FullColumnRankAffine,
        CatalogEntry::VerifiedFacet => ZirCatalogEntry::VerifiedFacet,
        CatalogEntry::BitSwizzleAffine => ZirCatalogEntry::BitSwizzleAffine,
    }
}

const fn lower_invertibility(inv: EdgeInvertibility) -> ZirEdgeInvertibility {
    match inv {
        EdgeInvertibility::Bijective => ZirEdgeInvertibility::Bijective,
        EdgeInvertibility::Injective => ZirEdgeInvertibility::Injective,
        EdgeInvertibility::FinitelyInvertible => ZirEdgeInvertibility::FinitelyInvertible,
        EdgeInvertibility::Backlinked => ZirEdgeInvertibility::Backlinked,
    }
}

const fn lower_grade(g: FacetProofGrade) -> ZirProofGrade {
    match g {
        FacetProofGrade::Axiom => ZirProofGrade::Axiom,
        FacetProofGrade::CheckedExhaustive => ZirProofGrade::CheckedExhaustive,
        FacetProofGrade::Proved => ZirProofGrade::Proved,
        FacetProofGrade::Bounded => ZirProofGrade::Bounded,
        FacetProofGrade::Obligated => ZirProofGrade::Obligated,
        FacetProofGrade::Assumed => ZirProofGrade::Assumed,
        FacetProofGrade::Unknown => ZirProofGrade::Unknown,
    }
}

fn lower_witness_detail(detail: &WitnessDetail, inv: EdgeInvertibility) -> ZirWitnessDetail {
    match detail {
        WitnessDetail::Identity => ZirWitnessDetail::Identity,
        WitnessDetail::Tagged { tag_id } => ZirWitnessDetail::Tagged(SymId(*tag_id)),
        WitnessDetail::Permutation { order } => ZirWitnessDetail::Permutation(order.clone()),
        WitnessDetail::ComponentProduct { groups } => ZirWitnessDetail::ComponentProduct {
            groups: u32::try_from(*groups).unwrap_or(u32::MAX),
        },
        WitnessDetail::Residue { output_arity } => ZirWitnessDetail::Residue {
            output_arity: u32::try_from(*output_arity).unwrap_or(u32::MAX),
        },
        WitnessDetail::MonotoneIntAffine { slope, offset } => ZirWitnessDetail::MonotoneIntAffine {
            slope: slope.clone(),
            offset: offset.clone(),
        },
        WitnessDetail::MonotoneRatAffine { slope, offset } => ZirWitnessDetail::MonotoneRatAffine {
            slope: slope.clone(),
            offset: offset.clone(),
        },
        WitnessDetail::MonotonePower { exp } => ZirWitnessDetail::MonotonePower { exp: *exp },
        WitnessDetail::PiecewiseMonotone { branch_count } => ZirWitnessDetail::PiecewiseMonotone {
            branch_count: u32::try_from(*branch_count).unwrap_or(u32::MAX),
        },
        WitnessDetail::ContiguousMod { modulus } => ZirWitnessDetail::ContiguousMod {
            modulus: modulus.clone(),
        },
        WitnessDetail::EuclideanStride { stride } => ZirWitnessDetail::EuclideanStride {
            stride: stride.clone(),
        },
        WitnessDetail::EuclideanUnpack { divisor } => ZirWitnessDetail::EuclideanUnpack {
            divisor: divisor.clone(),
        },
        WitnessDetail::AffineRank { rank, rows } => ZirWitnessDetail::AffineRank {
            rank: u32::try_from(*rank).unwrap_or(u32::MAX),
            rows: u32::try_from(*rows).unwrap_or(u32::MAX),
        },
        WitnessDetail::VerifiedCall {
            target_id,
            grade: FacetProofGrade::CheckedExhaustive,
        } if inv == EdgeInvertibility::Bijective => ZirWitnessDetail::ExhaustiveLiteral {
            entry_count: *target_id,
        },
        WitnessDetail::VerifiedCall { target_id, grade } => ZirWitnessDetail::VerifiedCall {
            target_id: *target_id,
            grade: lower_grade(*grade),
        },
        WitnessDetail::UniqueField {
            field_id,
            grade,
            transactional,
        } => ZirWitnessDetail::UniqueField {
            field: SymId(*field_id),
            grade: lower_grade(*grade),
            transactional: *transactional,
        },
        WitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            inverse_masks,
            outer_affine,
        } => ZirWitnessDetail::BitSwizzle {
            width_bits: *width_bits,
            basis_masks: basis_masks.clone(),
            inverse_masks: inverse_masks.clone(),
            outer_affine: outer_affine.clone(),
        },
    }
}

/// Enqueues ZIR lowering for a checked [`RemapPlan`] expression.
pub(crate) fn enter_remap_op(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    plan: RemapPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if plan.op == RemapOpKind::Inverse
        && let Some(inv_plan) =
            crate::bimap::plan_bimap_inv(ctx.ast, ctx.interner, ctx.typed, eid, |b| {
                let zed_resolve::Resolution::Single(d) = ctx.resolved.expr_resolution(b)? else {
                    return None;
                };
                ctx.top_binds
                    .get(d)
                    .filter(|i| i.tuple_slot.is_none())
                    .map(|i| i.value_expr)
            })
    {
        return match inv_plan {
            crate::bimap::BiMapInvPlan::Identity(base) => {
                work.push(LowerStep::EnterExpr(base));
                Ok(())
            }
            crate::bimap::BiMapInvPlan::SwappedLit(pairs) => {
                work.push(LowerStep::Coll(
                    crate::elab::lower_expr_coll::CollStep::Map {
                        entries: vec![true; pairs.len()],
                        fact,
                        span,
                    },
                ));
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                for (k, v) in pairs.into_iter().rev() {
                    work.push(LowerStep::EvalArg(ArgSource::Expr(k)));
                    work.push(LowerStep::EvalArg(ArgSource::Expr(v)));
                }
                Ok(())
            }
            crate::bimap::BiMapInvPlan::Dynamic(base) => {
                work.push(LowerStep::Remap(Box::new(RemapStep::Plan {
                    plan,
                    count: 1,
                    fact,
                    span,
                })));
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                work.push(LowerStep::EvalArg(ArgSource::Expr(base)));
                Ok(())
            }
        };
    }
    let sources = collect_remap_sources(expr, span)?;
    work.push(LowerStep::Remap(Box::new(RemapStep::Plan {
        plan,
        count: sources.len(),
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

/// Collects operand expression sources for any remap call, method call, or field projection.
pub(crate) fn collect_remap_sources(expr: Expr, span: Span) -> Result<Vec<ArgSource>, ElabError> {
    match expr {
        Expr::Call { args, .. } => Ok(args_to_sources(&args)),
        Expr::MethodCall { receiver, args, .. } => {
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(receiver));
            out.extend(args_to_sources(&args));
            Ok(out)
        }
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
            Ok(vec![ArgSource::Expr(receiver)])
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported remap expression form",
            span,
        }),
    }
}

fn args_to_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: None,
                })
            }
        })
        .collect()
}

/// Executes a [`RemapStep`] completion frame inside [`crate::elab::lower_expr`].
pub(crate) fn run_remap_step(
    ctx: &mut ZirLowerer<'_>,
    step: RemapStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let (plan, count, fact, span) = match step {
        RemapStep::Plan {
            plan,
            count,
            fact,
            span,
        } => (plan, count, fact, span),
        RemapStep::Keypath(ks) => {
            return crate::elab::lower_expr_keypath::run_zir_keypath_step(ctx, ks, vals);
        }
        RemapStep::RemapExpr(rs) => {
            return crate::elab::lower_expr_remap::run_zir_remap_expr_step(ctx, rs, vals);
        }
    };
    let args = drain_vals(vals, count);
    let src = args.first().copied().unwrap_or(ValueId(0));
    let kp = ValueKeyPath::derived(
        ValueId(0),
        src,
        plan.lineage.clone(),
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    let out = match plan.op {
        RemapOpKind::Rekey {
            move_kind,
            value_only,
            ..
        } => emit_zir_rekey(ctx, &args, &plan, move_kind, value_only, kp, fact, span),
        RemapOpKind::Group { .. } => emit_zir_group(
            ctx,
            src,
            args.get(1).copied().unwrap_or(ValueId(0)),
            &plan,
            kp,
            fact,
            span,
        ),
        RemapOpKind::Discard { top_down, .. } => {
            let pred = args.get(1).copied().unwrap_or(ValueId(0));
            let r = ctx.builder.emit_discard(
                ctx.cur_region,
                src,
                pred,
                top_down,
                plan.empty_level_policy,
                Some(kp),
                fact,
                span,
            );
            ctx.try_zir(r, (zed_zir::NodeId(0), ValueId(0))).1
        }
        RemapOpKind::Inverse => emit_zir_unary(
            ctx,
            ZirRemapOp::Inverse,
            src,
            plan.cert.as_ref().map(lower_cert_to_zir),
            plan.may_collide,
            kp,
            fact,
            span,
        ),
        RemapOpKind::Image => {
            emit_zir_unary(ctx, ZirRemapOp::Image, src, None, false, kp, fact, span)
        }
        RemapOpKind::Classes { mode } => emit_zir_unary(
            ctx,
            ZirRemapOp::Classes(mode),
            src,
            None,
            false,
            kp,
            fact,
            span,
        ),
    };
    vals.push(out);
    Ok(())
}

fn emit_zir_group(
    ctx: &mut ZirLowerer<'_>,
    src: ValueId,
    key_fn: ValueId,
    plan: &RemapPlan,
    kp: ValueKeyPath,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let cert = match &plan.cert {
        Some(c) => lower_cert_to_zir(c),
        None => lower_cert_to_zir(&build_widen_certificate(2)),
    };
    let res = ctx
        .builder
        .emit_group(ctx.cur_region, src, key_fn, cert, Some(kp), fact, span);
    ctx.try_zir(res, (zed_zir::NodeId(0), ValueId(0))).1
}

#[expect(
    clippy::too_many_arguments,
    reason = "rekey ZIR emission threads ctx, values, plan, move kind, value_only, keypath, fact, span"
)]
fn emit_zir_rekey(
    ctx: &mut ZirLowerer<'_>,
    args: &[ValueId],
    plan: &RemapPlan,
    move_kind: zed_zir::RemapMoveKind,
    value_only: bool,
    kp: ValueKeyPath,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let src = args.first().copied().unwrap_or(ValueId(0));
    let (key_fn, val_fn) = if value_only {
        let key_fact = lower_type_to_edge_fact(&ctx.typed.arena, plan.source_key_ty);
        let id_fn = emit_identity_key_lambda(ctx, key_fact, span);
        (id_fn, args.get(1).copied())
    } else {
        let kf = args.get(1).copied().unwrap_or(ValueId(0));
        (kf, args.get(2).copied())
    };
    let cert = match &plan.cert {
        Some(c) => lower_cert_to_zir(c),
        None => lower_cert_to_zir(&synthesize_identity_cert()),
    };
    let spec = ReindexEmitSpec {
        move_kind,
        cert,
        lineage: plan.lineage.clone(),
        empty_level_policy: plan.empty_level_policy,
        may_collide: plan.may_collide,
        keypath: Some(kp),
    };
    let res = ctx
        .builder
        .emit_reindex(ctx.cur_region, src, key_fn, val_fn, spec, fact, span);
    ctx.try_zir(res, (zed_zir::NodeId(0), ValueId(0))).1
}

fn emit_identity_key_lambda(ctx: &mut ZirLowerer<'_>, key_fact: EdgeFact, span: Span) -> ValueId {
    let key_ty = key_fact.ty.clone();
    let (rid, params) = ctx.create_region(RegionKind::Lambda, &[ParamSpec::new(key_fact)]);
    let p0 = params.first().copied().unwrap_or(ValueId(0));
    ctx.set_region_results(rid, &[p0]);
    let fn_ty = ZirType::Function {
        params: vec![key_ty.clone()],
        results: vec![key_ty],
    };
    ctx.emit_lambda(ctx.cur_region, rid, 1, 1, &[], EdgeFact::typed(fn_ty), span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "unary remap ZIR emission mirrors ModuleBuilder::emit_unary_remap parameters"
)]
fn emit_zir_unary(
    ctx: &mut ZirLowerer<'_>,
    op: ZirRemapOp,
    input: ValueId,
    cert: Option<ZirInjectivityCert>,
    may_collide: bool,
    kp: ValueKeyPath,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let res = ctx.builder.emit_unary_remap(
        ctx.cur_region,
        op,
        input,
        cert,
        may_collide,
        Some(kp),
        fact,
        span,
    );
    ctx.try_zir(res, (zed_zir::NodeId(0), ValueId(0))).1
}
