//! Zero-allocation `ScalarRing1D` lowering: `K` scalar registers
//! (`r_d = f[i - d]`) carried through a single `Theta`, plus the post-construction
//! `f[hi]` read that reproduces the dense flat-array (`W5`) semantics exactly.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{
    ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ThetaRetentionSpec, ValueId,
    ZirType,
};

use super::indexed_dense_ops::bounded_int_fact;
use super::indexed_dense_read::DenseFamilyEntry;
use super::indexed_dense_scalar::ScalarRing1DPlan;
use super::indexed_dense_scan::{HiSpec, attach_family_theta_plan};
use crate::elab::ElabError;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::unpacked::int_const_fact;
use crate::gen_check::IndexedDefKey;

/// Lowers a planned `ScalarRing1D` family and registers its post-construction read.
///
/// Emits, in the current region: `hi`, the base values (source order), then
/// `Gamma(main_lo <= hi)` whose run branch holds `Theta(i, r_1..r_K)`; each step
/// evaluates the body with `f[i - d]` reads bound to `r_d` and shifts
/// `(r_1..r_K) <- (body, r_1..r_{K-1})`. The gamma's first output is `f[hi]`
/// whenever `hi >= main_lo - 1`.
pub(super) fn lower_scalar_ring_1d(
    ctx: &mut ZirLowerer<'_>,
    (plan_key, def_id, name, value, span): (IndexedDefKey, DefId, SymId, ExprId, Span),
    ring: &ScalarRing1DPlan,
) -> Result<(), ElabError> {
    let parent = ctx.cur_region;
    let hi_v = lower_scalar_hi(ctx, ring, span)?;
    let mut bases = Vec::with_capacity(ring.bases.len());
    for b in &ring.bases {
        bases.push((b.index, lower_expr_iter(ctx, b.value)?));
    }
    ctx.cur_region = parent;
    bases.sort_by_key(|&(c, _)| c);
    let mut init = Vec::with_capacity(ring.bases.len());
    for d in 1..=i64::from(ring.lag) {
        let at = ring.main_lo.checked_sub(d);
        let reg = bases
            .iter()
            .find(|&&(c, _)| Some(c) == at)
            .map(|&(_, v)| v)
            .ok_or_else(|| ElabError::UnsupportedExpr {
                kind: "scalar ring register without base clause",
                span,
            })?;
        init.push(reg);
    }
    let reg_fact = EdgeFact::typed(ring.elem_ty.clone());
    let last = emit_scalar_ring_gamma(ctx, ring, (def_id, value, span), (hi_v, &init, &reg_fact))?;
    ctx.cur_region = parent;
    ctx.dense_families.insert(
        def_id,
        DenseFamilyEntry::PostScalarRing1D {
            hi_spec: ring.hi_spec,
            hi_v,
            main_lo: ring.main_lo,
            last,
            bases,
        },
    );
    ctx.bind_local(def_id, Some(name), last);
    let exact_len = match ring.hi_spec {
        HiSpec::Const(c) => {
            u64::try_from(c.saturating_sub(ring.main_lo).saturating_add(1).max(0)).ok()
        }
        HiSpec::Def { .. } => None,
    };
    attach_family_theta_plan(
        ctx,
        plan_key,
        name,
        ring.elem_ty.clone(),
        ThetaRetentionSpec::FixedRing(ring.lag),
        ring.lag,
        exact_len,
        span,
    );
    Ok(())
}

/// Lowers the inclusive upper bound `hi` without assuming `hi >= lo`.
fn lower_scalar_hi(
    ctx: &mut ZirLowerer<'_>,
    ring: &ScalarRing1DPlan,
    span: Span,
) -> Result<ValueId, ElabError> {
    let reg = ctx.cur_region;
    if let HiSpec::Const(h) = ring.hi_spec {
        return Ok(ctx.emit_const(reg, ConstVal::Int(Int::from(h)), int_const_fact(h), span));
    }
    let raw = lower_expr_iter(ctx, ring.hi_expr)?;
    ctx.cur_region = reg;
    if !ring.hi_below {
        return Ok(raw);
    }
    let one = ctx.emit_const(reg, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let f = ring.hi_min.map_or_else(
        || EdgeFact::typed(ZirType::Int),
        |lo| bounded_int_fact(lo, ring.hi_max),
    );
    Ok(ctx.emit_prim(reg, PrimOp::Sub, &[raw, one], f, span))
}

fn emit_scalar_ring_gamma(
    ctx: &mut ZirLowerer<'_>,
    ring: &ScalarRing1DPlan,
    meta: (DefId, ExprId, Span),
    (hi_v, init, reg_fact): (ValueId, &[ValueId], &EdgeFact),
) -> Result<ValueId, ElabError> {
    let span = meta.2;
    let parent = ctx.cur_region;
    let i_fact = bounded_int_fact(ring.main_lo, ring.hi_max.saturating_add(1));
    let lo_v = ctx.emit_const(
        parent,
        ConstVal::Int(Int::from(ring.main_lo)),
        i_fact.clone(),
        span,
    );
    let enter = ctx.emit_prim(
        parent,
        PrimOp::Le,
        &[lo_v, hi_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let specs: Vec<ParamSpec> = init
        .iter()
        .map(|_| ParamSpec::new(reg_fact.clone()))
        .collect();
    let out_facts: Vec<EdgeFact> = init.iter().map(|_| reg_fact.clone()).collect();
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_zero, &pz);
    let (br_run, pr) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let touts = emit_scalar_ring_theta(
        ctx,
        ring,
        meta,
        (br_run, &pr, lo_v, hi_v),
        (&i_fact, reg_fact),
    )?;
    ctx.set_region_results(br_run, &touts);
    ctx.cur_region = parent;
    let g = ctx
        .builder
        .emit_gamma(parent, enter, init, &[br_zero, br_run], &out_facts, span);
    let gouts = ctx.try_zir(g, (zed_zir::NodeId(0), Vec::new())).1;
    Ok(gouts.first().copied().unwrap_or(ValueId(0)))
}

fn emit_scalar_ring_theta(
    ctx: &mut ZirLowerer<'_>,
    ring: &ScalarRing1DPlan,
    (def_id, value, span): (DefId, ExprId, Span),
    (br_run, pr, lo_v, hi_v): (RegionId, &[ValueId], ValueId, ValueId),
    (i_fact, reg_fact): (&EdgeFact, &EdgeFact),
) -> Result<Vec<ValueId>, ElabError> {
    let mut specs = vec![ParamSpec::named(ring.i_sym, i_fact.clone())];
    specs.extend(pr.iter().map(|_| ParamSpec::new(reg_fact.clone())));
    let (tbody, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    let (Some(&p_i), Some(regs)) = (tp.first(), tp.get(1..)) else {
        return Err(ElabError::UnsupportedExpr {
            kind: "scalar ring theta parameters",
            span,
        });
    };
    ctx.cur_region = tbody;
    let mark = ctx.mark_scope();
    if let Some(&i_def) = ctx.binder_defs.get(&(ring.i_sym, ring.i_span)) {
        ctx.bind_local(i_def, Some(ring.i_sym), p_i);
    }
    ctx.dense_families.insert(
        def_id,
        DenseFamilyEntry::RecScalarRing1D {
            i_sym: ring.i_sym,
            regs: regs.to_vec(),
        },
    );
    let rhs = lower_expr_iter(ctx, value);
    let _ = ctx.dense_families.remove(&def_id);
    ctx.rollback_scope(mark);
    ctx.cur_region = tbody;
    let rhs_v = rhs?;
    let one = ctx.emit_const(tbody, ConstVal::Int(Int::from(1)), int_const_fact(1), span);
    let next_i = ctx.emit_prim(tbody, PrimOp::Add, &[p_i, one], i_fact.clone(), span);
    let cont = ctx.emit_prim(
        tbody,
        PrimOp::Le,
        &[next_i, hi_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let mut results = Vec::with_capacity(tp.len().saturating_add(1));
    results.extend([cont, next_i, rhs_v]);
    results.extend(regs.iter().take(regs.len().saturating_sub(1)).copied());
    ctx.set_region_results(tbody, &results);
    let mut t_in = Vec::with_capacity(tp.len());
    t_in.push(lo_v);
    t_in.extend_from_slice(pr);
    let mut t_out = Vec::with_capacity(tp.len());
    t_out.push(i_fact.clone());
    t_out.extend(pr.iter().map(|_| reg_fact.clone()));
    let th = ctx.builder.emit_theta(br_run, tbody, &t_in, &t_out, span);
    let touts = ctx.try_zir(th, (zed_zir::NodeId(0), Vec::new())).1;
    Ok(touts.get(1..).map_or_else(|| pr.to_vec(), |s| s.to_vec()))
}

/// Emits the post-construction read `f[hi]` with dense-path semantics:
/// `hi >= main_lo - 1` yields the final register `last` (the loop ran and
/// produced `f[hi]`, or it did not run and `r_1` still holds base `f[main_lo - 1]`);
/// `hi == c` for a lower base index `c` yields that base value; otherwise
/// (`hi < lo`) `#notFound`, exactly like the dense bounds-checked `ArrayGet`.
pub(super) fn emit_scalar_ring_post_read(
    ctx: &mut ZirLowerer<'_>,
    (hi_v, main_lo, last): (ValueId, i64, ValueId),
    bases: &[(i64, ValueId)],
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let ring_lo = main_lo.saturating_sub(1);
    let tests = std::iter::once((PrimOp::Ge, ring_lo, last)).chain(
        bases
            .iter()
            .rev()
            .filter(|&&(c, _)| c < ring_lo)
            .map(|&(c, v)| (PrimOp::Eq, c, v)),
    );
    let mut levels: Vec<(RegionId, ValueId, RegionId, RegionId)> = Vec::new();
    let mut cur = ctx.cur_region;
    for (op, c, v) in tests {
        let c_v = ctx.emit_const(cur, ConstVal::Int(Int::from(c)), int_const_fact(c), span);
        let pred = ctx.emit_prim(cur, op, &[hi_v, c_v], bool_f.clone(), span);
        let (br_f, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (br_t, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(br_t, &[v]);
        levels.push((cur, pred, br_f, br_t));
        cur = br_f;
    }
    let nf = ctx.interner.get("notFound").unwrap_or(SymId(0));
    let mut inner = ctx.emit_const(
        cur,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        span,
    );
    for &(region, pred, br_f, br_t) in levels.iter().rev() {
        ctx.set_region_results(br_f, &[inner]);
        inner = ctx.emit_gamma(region, pred, &[], &[br_f, br_t], fact, span);
    }
    inner
}
