//! Top-level VJP/gradient function, forward-pullback helper, and primal math
//! clone pre-declaration for [`super::ctrl`].

#![forbid(unsafe_code)]

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::FuncId;

use super::cotan::cotan_type_for;
use super::ctrl::{RegionJob, VjpState};
use super::ctrl_flow::vjp_primal_zir_type;
use super::math::populate_math_vjp_wrapper;
use super::{JvpMathOp, VjpError};

/// Pre-declares verbatim primal clones for math catalog callees and any helpers
/// invoked from verbatim discrete or checkpointed `Theta` primal regions.
fn collect_primal_clone_entries(
    st: &VjpState<'_>,
    called_helpers: &[FuncId],
    need_helper_clones: bool,
) -> Vec<(FuncId, Option<JvpMathOp>)> {
    let mut entries: Vec<(FuncId, Option<JvpMathOp>)> = st
        .config
        .math
        .iter_funcs()
        .filter(|(_, op)| !matches!(op, JvpMathOp::Min | JvpMathOp::Max))
        .map(|(f, op)| (f, Some(op)))
        .collect();
    if need_helper_clones {
        for &fid in called_helpers {
            entries.push((fid, None));
        }
    }
    let mut seen: zed_hash::FastHashSet<FuncId> = entries.iter().map(|&(f, _)| f).collect();
    let mut queue: Vec<FuncId> = entries.iter().map(|&(f, _)| f).collect();
    let mut reg_stack: Vec<crate::ir::RegionId> = Vec::new();
    while let Some(fid) = queue.pop() {
        if let Some(fdef) = st.src.funcs.get(fid) {
            reg_stack.push(fdef.body);
        }
        while let Some(rid) = reg_stack.pop() {
            for &nid in st.src.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                let Some(kind) = st.src.nodes.get(nid).map(|n| n.kind) else {
                    continue;
                };
                if let crate::ir::NodeKind::Apply {
                    target: crate::ir::ApplyTarget::Direct(callee),
                } = kind
                {
                    if seen.insert(callee) {
                        entries.push((callee, None));
                        queue.push(callee);
                    }
                } else {
                    crate::ad_jvp::analyze::for_each_child_region(st.src, kind, |ch| {
                        reg_stack.push(ch);
                    });
                }
            }
        }
    }
    entries.sort_by_key(|(f, _)| *f);
    entries
}

pub(crate) fn predeclare_primal_clones(
    st: &mut VjpState<'_>,
    called_helpers: &[FuncId],
    need_helper_clones: bool,
) {
    let entries = collect_primal_clone_entries(st, called_helpers, need_helper_clones);
    for (orig_fid, math_op) in entries {
        if st.primal_func_map.contains_key(&orig_fid) {
            continue;
        }
        let Some((fdef, body)) = st
            .src
            .funcs
            .get(orig_fid)
            .copied()
            .and_then(|f| st.src.regions.get(f.body).map(|r| (f, r)))
        else {
            continue;
        };
        let specs: Vec<ParamSpec> = body
            .params
            .iter()
            .map(|&pv| {
                ParamSpec::new(
                    st.src
                        .edge_fact(pv)
                        .cloned()
                        .unwrap_or_else(EdgeFact::unknown),
                )
            })
            .collect();
        let name = st.fresh_helper_sym();
        let (clone_fid, clone_body, clone_params) =
            st.builder.begin_function(name, &specs, false, fdef.span);
        st.primal_func_map.insert(orig_fid, clone_fid);
        if let Some(op) = math_op {
            st.math_primal_clones.insert(op, clone_fid);
        }
        st.worklist.push(RegionJob::Verbatim {
            orig_rid: fdef.body,
            dst_rid: clone_body,
            dst_params: clone_params,
            parent_map: zed_hash::FastHashMap::default(),
        });
    }
}

/// Pre-declares `(x...) -> [y..., pb]` forward+pullback helpers for directly called user functions.
pub(crate) fn predeclare_fwd_pb_helpers(st: &mut VjpState<'_>, called_helpers: &[FuncId]) {
    let nd = st.config.not_diff_atom();
    for &orig_fid in called_helpers {
        let Some((fdef, orig_body)) = st
            .src
            .funcs
            .get(orig_fid)
            .copied()
            .and_then(|f| st.src.regions.get(f.body).map(|r| (f, r)))
        else {
            continue;
        };
        let in_orig_tys: Vec<ZirType> = orig_body.params.iter().map(|&v| st.orig_ty(v)).collect();
        let out_orig_tys: Vec<ZirType> = orig_body.results.iter().map(|&v| st.orig_ty(v)).collect();
        let specs: Vec<ParamSpec> = in_orig_tys
            .iter()
            .map(|t| ParamSpec::typed(None, vjp_primal_zir_type(t, st.slice_has_kinks, nd)))
            .collect();
        let helper_sym = st.fresh_helper_sym();
        let (fid, dst_body, dst_params) = st
            .builder
            .begin_function(helper_sym, &specs, false, fdef.span);
        st.fwd_pb_func_map.insert(orig_fid, fid);
        st.worklist.push(RegionJob::FwdWithPullback {
            orig_rid: fdef.body,
            dst_rid: dst_body,
            dst_params,
            param_offset: 0,
            pack_result_tuple: true,
            pb_in_tys: in_orig_tys,
            pb_out_tys: out_orig_tys,
        });
    }
}

/// Pre-declares top-level VJP or gradient functions for all functions in `target_funcs`.
pub(crate) fn predeclare_top_funcs(
    st: &mut VjpState<'_>,
    root: Option<FuncId>,
    target_funcs: &[FuncId],
    is_gradient: bool,
) -> Result<(), VjpError> {
    let nd = st.config.not_diff_atom();
    let grad_target = if is_gradient {
        root.or(st.src.entry)
    } else {
        None
    };
    for &orig_fid in target_funcs {
        let Some((fdef, orig_body)) = st
            .src
            .funcs
            .get(orig_fid)
            .copied()
            .and_then(|f| st.src.regions.get(f.body).map(|r| (f, r)))
        else {
            continue;
        };
        let emit_grad = is_gradient
            && match grad_target {
                Some(g) => g == orig_fid,
                None => st.config.math.lookup_func(orig_fid).is_none(),
            };
        let mut specs: Vec<ParamSpec> = orig_body
            .params
            .iter()
            .map(|&pv| {
                let mut fact = st
                    .src
                    .edge_fact(pv)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown);
                fact.ty = vjp_primal_zir_type(&fact.ty, st.slice_has_kinks, nd);
                ParamSpec {
                    name: st.src.values.get(pv).and_then(|d| d.name),
                    fact,
                }
            })
            .collect();
        if !emit_grad {
            for &rv in &orig_body.results {
                let cty = cotan_type_for(&st.orig_ty(rv), st.slice_has_kinks, nd);
                specs.push(ParamSpec::typed(None, cty));
            }
        }
        let (vjp_fid, vjp_body, vjp_params) =
            st.builder
                .begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        st.func_map.insert(orig_fid, vjp_fid);
        st.stats.funcs_transformed += 1;

        if let Some(math_op) = st.config.math.lookup_func(orig_fid) {
            populate_math_vjp_wrapper(
                st,
                orig_fid,
                math_op,
                vjp_body,
                &vjp_params,
                emit_grad,
                fdef.span,
            )?;
        } else {
            st.worklist.push(RegionJob::FlatTop {
                orig_rid: fdef.body,
                dst_rid: vjp_body,
                dst_params: vjp_params,
                is_gradient: emit_grad,
            });
        }
    }
    Ok(())
}
