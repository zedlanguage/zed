//! Structural RVSDG body-isomorphism verifier backing [`crate::rc_spec_check`].
//!
//! Verifies both:
//! - Specialized clone bodies (`spec_func` vs. `before.funcs[base_func]`), permitting
//!   only optional self-recursive `Direct(base_func) -> Direct(spec_func)` remapping, and
//! - Whole-module preservation of all original functions `0..before.funcs.len()`,
//!   permitting only certified `(base_func -> spec_func)` direct call rewires outside
//!   parallel regions.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::rc_spec_check::RcSpecCertError;

/// Allowed direct-call rewrite policy during [`check_region_iso`].
pub(crate) enum IsoMode<'a> {
    /// Comparing `before.funcs[base_func]` against newly materialized `after.funcs[spec_func]`.
    Clone {
        base_func: FuncId,
        spec_func: FuncId,
        self_recursive_remapped: bool,
    },
    /// Comparing original `before.funcs[func]` against `after.funcs[func]`.
    Original {
        func: FuncId,
        allowed_rewires: &'a FastHashSet<(FuncId, FuncId)>,
    },
}

impl IsoMode<'_> {
    const fn pair(&self) -> (FuncId, FuncId) {
        match *self {
            Self::Clone {
                base_func,
                spec_func,
                ..
            } => (base_func, spec_func),
            Self::Original { func, .. } => (func, func),
        }
    }

    fn err(&self, reason: &'static str) -> RcSpecCertError {
        let (base_func, spec_func) = self.pair();
        RcSpecCertError::CloneBodyMismatch {
            base_func,
            spec_func,
            reason,
        }
    }

    fn allows_apply(&self, tb: ApplyTarget, ta: ApplyTarget, in_par: bool) -> bool {
        if tb == ta {
            return true;
        }
        if in_par {
            return false;
        }
        match (self, tb, ta) {
            (
                Self::Clone {
                    base_func,
                    spec_func,
                    self_recursive_remapped: true,
                },
                ApplyTarget::Direct(b),
                ApplyTarget::Direct(a),
            ) => b == *base_func && a == *spec_func,
            (
                Self::Original {
                    allowed_rewires, ..
                },
                ApplyTarget::Direct(b),
                ApplyTarget::Direct(a),
            ) => allowed_rewires.contains(&(b, a)),
            _ => false,
        }
    }
}

pub(crate) fn check_region_iso(
    before: &ZirModule,
    after: &ZirModule,
    r_b: RegionId,
    r_a: RegionId,
    mode: &IsoMode<'_>,
    in_par: bool,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), RcSpecCertError> {
    let (Some(rb), Some(ra)) = (before.regions.get(r_b), after.regions.get(r_a)) else {
        return Err(mode.err("missing region handle during isomorphism check"));
    };
    if rb.kind != ra.kind || rb.params.len() != ra.params.len() || rb.nodes.len() != ra.nodes.len()
    {
        return Err(mode.err("region kind, param count, or node count mismatch"));
    }
    for (&pb, &pa) in rb.params.iter().zip(ra.params.iter()) {
        vmap.insert(pb, pa);
    }
    for (&nb, &na) in rb.nodes.iter().zip(ra.nodes.iter()) {
        check_node_iso(before, after, nb, na, mode, in_par, vmap)?;
    }
    if rb.results.len() != ra.results.len()
        || rb
            .results
            .iter()
            .zip(ra.results.iter())
            .any(|(&xb, &xa)| vmap.get(&xb).copied() != Some(xa))
    {
        return Err(mode.err("region result wiring mismatch"));
    }
    Ok(())
}

fn check_node_iso(
    before: &ZirModule,
    after: &ZirModule,
    nb: NodeId,
    na: NodeId,
    mode: &IsoMode<'_>,
    in_par: bool,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), RcSpecCertError> {
    let (Some(node_b), Some(node_a)) = (before.nodes.get(nb), after.nodes.get(na)) else {
        return Err(mode.err("missing node handle during isomorphism check"));
    };
    let ins_b = before.node_inputs(nb).unwrap_or(&[]);
    let ins_a = after.node_inputs(na).unwrap_or(&[]);
    if ins_b.len() != ins_a.len()
        || ins_b
            .iter()
            .zip(ins_a.iter())
            .any(|(&vb, &va)| vmap.get(&vb).copied() != Some(va))
    {
        return Err(mode.err("node input edge wiring mismatch"));
    }
    check_kind_iso(before, after, node_b.kind, node_a.kind, mode, in_par, vmap)?;
    let outs_b = before.node_outputs(nb).unwrap_or(&[]);
    let outs_a = after.node_outputs(na).unwrap_or(&[]);
    if outs_b.len() != outs_a.len() {
        return Err(mode.err("node output arity mismatch"));
    }
    for (&ob, &oa) in outs_b.iter().zip(outs_a.iter()) {
        vmap.insert(ob, oa);
    }
    Ok(())
}

fn check_kind_iso(
    before: &ZirModule,
    after: &ZirModule,
    kb: NodeKind,
    ka: NodeKind,
    mode: &IsoMode<'_>,
    in_par: bool,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), RcSpecCertError> {
    match (kb, ka) {
        (NodeKind::Const(cb), NodeKind::Const(ca))
            if before.consts.get(cb) == after.consts.get(ca) =>
        {
            Ok(())
        }
        (NodeKind::Prim(pb), NodeKind::Prim(pa)) if pb == pa => Ok(()),
        (NodeKind::LoadParam { index: ib }, NodeKind::LoadParam { index: ia }) if ib == ia => {
            Ok(())
        }
        (NodeKind::Return, NodeKind::Return) => Ok(()),
        (NodeKind::PortCall { port: pb, op: ob }, NodeKind::PortCall { port: pa, op: oa })
            if pb == pa && ob == oa =>
        {
            Ok(())
        }
        (NodeKind::Apply { target: tb }, NodeKind::Apply { target: ta }) => {
            if mode.allows_apply(tb, ta, in_par) {
                Ok(())
            } else {
                Err(mode.err("Apply target changed outside certified specialization set"))
            }
        }
        (NodeKind::Theta { body: bb }, NodeKind::Theta { body: ba }) => {
            check_region_iso(before, after, bb, ba, mode, in_par, vmap)
        }
        (
            NodeKind::Lambda {
                body: bb,
                param_count: pb,
                result_count: rb,
            },
            NodeKind::Lambda {
                body: ba,
                param_count: pa,
                result_count: ra,
            },
        ) if pb == pa && rb == ra => check_region_iso(before, after, bb, ba, mode, in_par, vmap),
        (NodeKind::Gamma { branches: bb }, NodeKind::Gamma { branches: ba }) => {
            check_branch_slice_iso(before, after, bb, ba, mode, in_par, vmap)
        }
        (
            NodeKind::ParBool {
                op: ob,
                full_scan: fb,
                branches: bb,
            },
            NodeKind::ParBool {
                op: oa,
                full_scan: fa,
                branches: ba,
            },
        ) if ob == oa && fb == fa => {
            check_branch_slice_iso(before, after, bb, ba, mode, true, vmap)
        }
        (
            NodeKind::ParFork {
                join_mode: jb,
                fork_mode: fb,
                spec_arm_mask: sb,
                branches: bb,
            },
            NodeKind::ParFork {
                join_mode: ja,
                fork_mode: fa,
                spec_arm_mask: sa,
                branches: ba,
            },
        ) if jb == ja && fb == fa && sb == sa => {
            check_branch_slice_iso(before, after, bb, ba, mode, true, vmap)
        }
        (
            NodeKind::DagSchedule {
                fork_mode: fb,
                schedule_idx: sb,
                chunks: bb,
            },
            NodeKind::DagSchedule {
                fork_mode: fa,
                schedule_idx: sa,
                chunks: ba,
            },
        ) if fb == fa && sb == sa => {
            check_branch_slice_iso(before, after, bb, ba, mode, true, vmap)
        }
        (
            NodeKind::ElseHandle {
                body: bb,
                arms: ab,
                default_arm: db,
            },
            NodeKind::ElseHandle {
                body: ba,
                arms: aa,
                default_arm: da,
            },
        ) => check_else_iso(before, after, bb, ba, ab, aa, db, da, mode, in_par, vmap),
        _ => Err(mode.err("unsupported or mismatched NodeKind during isomorphism check")),
    }
}

fn check_branch_slice_iso(
    before: &ZirModule,
    after: &ZirModule,
    bb: IdSpan,
    ba: IdSpan,
    mode: &IsoMode<'_>,
    in_par: bool,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), RcSpecCertError> {
    let br_b = before.gamma_branches(bb).unwrap_or(&[]);
    let br_a = after.gamma_branches(ba).unwrap_or(&[]);
    if br_b.len() != br_a.len() {
        return Err(mode.err("branch count mismatch"));
    }
    for (&rb, &ra) in br_b.iter().zip(br_a.iter()) {
        check_region_iso(before, after, rb, ra, mode, in_par, vmap)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies ElseHandle body, arm atoms/handlers, and optional default arm isomorphism"
)]
fn check_else_iso(
    before: &ZirModule,
    after: &ZirModule,
    bb: RegionId,
    ba: RegionId,
    ab: IdSpan,
    aa: IdSpan,
    db: Option<RegionId>,
    da: Option<RegionId>,
    mode: &IsoMode<'_>,
    in_par: bool,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), RcSpecCertError> {
    check_region_iso(before, after, bb, ba, mode, in_par, vmap)?;
    let arms_b = before.else_arms(ab).unwrap_or(&[]);
    let arms_a = after.else_arms(aa).unwrap_or(&[]);
    if arms_b.len() != arms_a.len() {
        return Err(mode.err("ElseHandle arm count mismatch"));
    }
    for (x, y) in arms_b.iter().zip(arms_a.iter()) {
        if x.atom != y.atom {
            return Err(mode.err("ElseHandle arm atom mismatch"));
        }
        check_region_iso(before, after, x.handler, y.handler, mode, in_par, vmap)?;
    }
    match (db, da) {
        (Some(x), Some(y)) => check_region_iso(before, after, x, y, mode, in_par, vmap),
        (None, None) => Ok(()),
        _ => Err(mode.err("ElseHandle default arm presence mismatch")),
    }
}
