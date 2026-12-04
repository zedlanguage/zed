//! Sequential `initial` evaluation and negative-boundary `Map` synthesis for
//! [`super::gen_loop_step`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, TermId};
use zed_span::Span;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_gen_parse::{InitTargetKind, ParsedLoopBody};
use crate::gen_check::GenLoopPlan;

use super::gen_loop::{kint, klet, kprim, ktuple_get, kvar};

pub(super) fn eval_kloop_initials(
    ctx: &mut KernelLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
) -> Result<(Vec<SymId>, Vec<Option<SymId>>), ElabError> {
    let mut unkeyed: FastHashMap<SymId, SymId> = FastHashMap::default();
    let mut neg_inits: FastHashMap<(usize, i64), SymId> = FastHashMap::default();
    for spec in &parsed.init_specs {
        let mark = ctx.sym_undo.len();
        let rmark = ctx.gen_state.rebind_undo.len();
        let mut bound_let: Option<(SymId, TermId)> = None;
        if let Some((bsym, bspan, neg_step)) = spec.bound_var {
            let synth = ctx.fresh_sym();
            ctx.bind_scope(bsym, synth);
            if let Some(&bdef) = ctx.binder_defs.get(&(bsym, bspan)) {
                ctx.gen_state.rebind_def(bdef, synth);
            }
            bound_let = Some((synth, kint(neg_step, span, ctx)));
        }
        let mut vterm = ctx.lower_expr_iter(spec.value)?;
        ctx.gen_state.rollback_rebinds(rmark);
        ctx.rollback_scope(mark);
        if let Some((bs, bt)) = bound_let {
            vterm = klet(bs, bt, vterm, span, ctx);
        }
        let vs = ctx.fresh_sym();
        let_wraps.push((vs, vterm));
        record_kinit_target(
            ctx,
            &spec.kind,
            vs,
            span,
            let_wraps,
            &mut unkeyed,
            &mut neg_inits,
        );
    }
    let init_gv_syms = finalize_kinit_gv_syms(plan, span, &unkeyed, &neg_inits)?;
    let neg_map_syms = build_kneg_maps(ctx, parsed, &init_gv_syms, &neg_inits, span, let_wraps);
    Ok((init_gv_syms, neg_map_syms))
}

fn record_kinit_target(
    ctx: &mut KernelLowerer<'_>,
    kind: &InitTargetKind,
    vs: SymId,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
    unkeyed: &mut FastHashMap<SymId, SymId>,
    neg_inits: &mut FastHashMap<(usize, i64), SymId>,
) {
    match kind {
        InitTargetKind::UnkeyedNames(names) if names.len() == 1 => {
            unkeyed.insert(names[0], vs);
        }
        InitTargetKind::UnkeyedNames(names) => {
            for (i, &nm) in names.iter().enumerate() {
                let es = ctx.fresh_sym();
                let proj = ktuple_get(kvar(vs, span, ctx), i, span, ctx);
                let_wraps.push((es, proj));
                unkeyed.insert(nm, es);
            }
        }
        InitTargetKind::NegPoint { gv_idx, neg_step } => {
            neg_inits.insert((*gv_idx, *neg_step), vs);
        }
    }
}

fn finalize_kinit_gv_syms(
    plan: &GenLoopPlan,
    span: Span,
    unkeyed: &FastHashMap<SymId, SymId>,
    neg_inits: &FastHashMap<(usize, i64), SymId>,
) -> Result<Vec<SymId>, ElabError> {
    let mut init_gv_syms = Vec::with_capacity(plan.gen_vars.len());
    for (idx, gv) in plan.gen_vars.iter().enumerate() {
        let found = unkeyed
            .get(&gv.name)
            .copied()
            .or_else(|| neg_inits.get(&(idx, -1)).copied());
        let Some(s) = found else {
            return Err(ElabError::UnsupportedExpr {
                kind: "uninitialized generation variable",
                span,
            });
        };
        init_gv_syms.push(s);
    }
    Ok(init_gv_syms)
}

fn build_kneg_maps(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    init_gv_syms: &[SymId],
    neg_inits: &FastHashMap<(usize, i64), SymId>,
    span: Span,
    let_wraps: &mut Vec<(SymId, TermId)>,
) -> Vec<Option<SymId>> {
    let mut neg_map_syms = vec![None; init_gv_syms.len()];
    for (gv_idx, &nd) in parsed.neg_depths.iter().enumerate() {
        if nd > 0 {
            let mut m = kprim(Prim::MapMake, Vec::new(), span, ctx);
            let lo = -i64::from(nd);
            for g in lo..=-1 {
                let vs = neg_inits
                    .get(&(gv_idx, g))
                    .copied()
                    .unwrap_or(init_gv_syms[gv_idx]);
                m = kprim(
                    Prim::MapSet,
                    vec![m, kint(g, span, ctx), kvar(vs, span, ctx)],
                    span,
                    ctx,
                );
            }
            let ms = ctx.fresh_sym();
            let_wraps.push((ms, m));
            neg_map_syms[gv_idx] = Some(ms);
        }
    }
    neg_map_syms
}
