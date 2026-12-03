//! Structured RVSDG lowering for validated [`FrameWindowPlan`] descriptors
//! (`design/03-04 §4.1–§4.6`, `R4-01b/frame-ring`).
//!
//! Emits `step_fn` (`O(1)` carried buffer handles `[t, n, break_at, latest, rings]`),
//! per-site `access_fns` (with zero-`Gamma` static `#outOfBounds` guard elision
//! when [`crate::frames::FrameBoundsProof::StaticallyProved`] holds and explicit
//! guarded `Gamma` bounds checks otherwise), and `snapshot_fn`, verifying every
//! emitted [`ZirModule`] through `validate_module`, `plan_module_rc`,
//! `apply_alias_facts`, and `verify_rc_balance`.

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::frames::FrameWindowPlan;
use crate::frames_hash::compute_frame_lowered_digest;
use crate::frames_lower_access::{emit_access_fn, emit_slice_last_k_zir, emit_snapshot_fn};
use crate::frames_validate::{FramePlanError, validate_frame_window_plan};
use crate::hash::alpha_hash_module;
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};
use crate::rc_insert::{ModuleRcPlan, apply_alias_facts, plan_module_rc};
use crate::rc_verify::verify_rc_balance;
use crate::theta::ThetaRetentionSpec;
use crate::theta_lower::ZirAppender;
use crate::validate::validate_module;

/// Verified RVSDG bundle emitted by [`lower_frame_window_to_zir`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameLoweredIr {
    /// Original validated [`FrameWindowPlan`].
    pub plan: FrameWindowPlan,
    /// Step driver function `(n_steps, init_seed, break_at) -> (total, latest, rings)`.
    pub step_fn: FuncId,
    /// One lowered accessor function per entry in `plan.access_sites`.
    pub access_fns: Vec<FuncId>,
    /// Bounded trailing slice helper `(ring_buf, k) -> Array(Int)`.
    pub snapshot_fn: FuncId,
    /// Interned `#outOfBounds` sentinel atom symbol used by runtime-guarded accessors.
    pub oob_atom: SymId,
    /// Verified static Perceus RC plan (`verify_rc_balance == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// α-invariant BLAKE3-256 digest of the emitted [`ZirModule`].
    pub module_digest: Digest,
    /// Framed BLAKE3-256 digest over `(plan.digest, step_fn, access_fns, snapshot_fn, module_digest)`.
    pub digest: Digest,
}

impl FrameLoweredIr {
    /// Returns `true` iff both `plan` and `digest` match recomputed α-invariant hashes.
    #[must_use]
    pub fn verify_digest(&self, module: &ZirModule, interner: &Interner) -> bool {
        self.plan.verify_digest(interner)
            && alpha_hash_module(module, interner).is_ok_and(|h| {
                self.module_digest == h
                    && self.digest
                        == compute_frame_lowered_digest(
                            self.plan.digest,
                            self.step_fn,
                            &self.access_fns,
                            self.snapshot_fn,
                            h,
                        )
            })
    }
}

/// Validates `plan`, lowers it into a structurally validated and Perceus-RC-verified
/// RVSDG [`ZirModule`], and returns `(module, FrameLoweredIr)`.
pub fn lower_frame_window_to_zir(
    plan: &FrameWindowPlan,
    interner: &mut Interner,
) -> Result<(ZirModule, FrameLoweredIr), FramePlanError> {
    validate_frame_window_plan(plan, interner)?;
    if !plan.verify_digest(interner) {
        return Err(FramePlanError::DigestMismatch);
    }
    let oob_atom = interner.intern("outOfBounds");
    let step_name = interner.intern("__frame_window_step");
    let snap_name = interner.intern("__frame_window_snapshot");

    let mut module = ZirModule::new();
    let (step_fn, access_fns, snapshot_fn) = {
        let mut app = ZirAppender::new(&mut module);
        let step_fn = emit_step_driver_fn(&mut app, plan, step_name);
        let mut access_fns = Vec::with_capacity(plan.access_sites.len());
        for (idx, site) in plan.access_sites.iter().enumerate() {
            let var = &plan.vars[site.var_slot as usize];
            let fn_name = interner.intern(&format!("__frame_access_{idx}"));
            access_fns.push(emit_access_fn(&mut app, var, *site, oob_atom, fn_name));
        }
        let snapshot_fn = emit_snapshot_fn(&mut app, snap_name, plan.span);
        app.take_err()?;
        (step_fn, access_fns, snapshot_fn)
    };

    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan)?;
    let module_digest = alpha_hash_module(&module, interner)?;
    let digest = compute_frame_lowered_digest(
        plan.digest,
        step_fn,
        &access_fns,
        snapshot_fn,
        module_digest,
    );
    Ok((
        module,
        FrameLoweredIr {
            plan: plan.clone(),
            step_fn,
            access_fns,
            snapshot_fn,
            oob_atom,
            rc_plan,
            module_digest,
            digest,
        },
    ))
}

pub(crate) fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(crate) fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(crate) fn arr_int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn rings_arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Array(Box::new(
        ZirType::Int,
    )))))
}

fn emit_step_driver_fn(a: &mut ZirAppender<'_>, plan: &FrameWindowPlan, name: SymId) -> FuncId {
    let sp = plan.span;
    let specs = [
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (fid, fn_reg, p) = a.begin_function(name, &specs, true, sp);
    let (n_steps, init_seed, break_at) = (p[0], p[1], p[2]);

    let zero = a.emit_int(fn_reg, 0, sp);
    let init_lat = emit_init_latest(a, fn_reg, init_seed, plan.vars.len(), sp);
    let init_rng = emit_init_rings(a, fn_reg, plan.vars.len(), sp);
    let enter_pred = a.emit_prim(fn_reg, PrimOp::Gt, &[n_steps, zero], bool_fact(), sp);

    let carried_facts = [
        int_fact(),
        int_fact(),
        int_fact(),
        int_fact(),
        arr_int_fact(),
        rings_arr_fact(),
    ];
    let carried_specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let (br_zero, pz) = a.create_region(RegionKind::GammaBranch, &carried_specs);
    a.set_region_results(br_zero, &[pz[0], pz[1], pz[4], pz[5]]);

    let (br_run, pr) = a.create_region(RegionKind::GammaBranch, &carried_specs);
    let theta_body = emit_theta_body_region(a, plan, &carried_specs, &carried_facts);
    let touts = a.emit_theta(br_run, theta_body, &pr, &carried_facts, sp).1;
    a.set_region_results(br_run, &[touts[0], touts[1], touts[4], touts[5]]);

    let out_facts = [int_fact(), int_fact(), arr_int_fact(), rings_arr_fact()];
    let outs = a.emit_gamma(
        fn_reg,
        enter_pred,
        &[zero, zero, n_steps, break_at, init_lat, init_rng],
        &[br_zero, br_run],
        &out_facts,
        sp,
    );
    let tup_fact = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Int,
        ZirType::Int,
        arr_int_fact().ty,
        rings_arr_fact().ty,
    ]));
    let res = a.emit_prim(fn_reg, PrimOp::TupleMake, &outs, tup_fact, sp);
    a.set_region_results(fn_reg, &[res]);
    fid
}

fn emit_init_latest(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    seed: ValueId,
    var_count: usize,
    sp: Span,
) -> ValueId {
    let mut items = Vec::with_capacity(var_count);
    for v in 0..var_count {
        let off = a.emit_int(reg, i64::try_from(v).unwrap_or(0), sp);
        items.push(a.emit_prim(reg, PrimOp::Add, &[seed, off], int_fact(), sp));
    }
    a.emit_prim(reg, PrimOp::ArrayMake, &items, arr_int_fact(), sp)
}

fn emit_init_rings(a: &mut ZirAppender<'_>, reg: RegionId, var_count: usize, sp: Span) -> ValueId {
    let mut rings = Vec::with_capacity(var_count);
    for _ in 0..var_count {
        rings.push(a.emit_prim(reg, PrimOp::ArrayMake, &[], arr_int_fact(), sp));
    }
    a.emit_prim(reg, PrimOp::ArrayMake, &rings, rings_arr_fact(), sp)
}

fn emit_theta_body_region(
    a: &mut ZirAppender<'_>,
    plan: &FrameWindowPlan,
    carried_specs: &[ParamSpec],
    carried_facts: &[EdgeFact],
) -> RegionId {
    let sp = plan.span;
    let (body, p) = a.create_region(RegionKind::ThetaBody, carried_specs);
    if !plan.has_break_checkpoints {
        let res = emit_step_updates(a, body, plan, &p);
        a.set_region_results(body, &res);
        return body;
    }
    let zero = a.emit_int(body, 0, sp);
    let brk_on = a.emit_prim(body, PrimOp::Ge, &[p[3], zero], bool_fact(), sp);
    let brk_eq = a.emit_prim(body, PrimOp::Eq, &[p[0], p[3]], bool_fact(), sp);
    let hit_brk = a.emit_prim(body, PrimOp::And, &[brk_on, brk_eq], bool_fact(), sp);

    let (cont_br, pc) = a.create_region(RegionKind::GammaBranch, carried_specs);
    let cont_res = emit_step_updates(a, cont_br, plan, &pc);
    a.set_region_results(cont_br, &cont_res);

    let (brk_br, pb) = a.create_region(RegionKind::GammaBranch, carried_specs);
    let brk_res = emit_break_final_frame(a, brk_br, plan, &pb);
    a.set_region_results(brk_br, &brk_res);

    let mut res_facts = Vec::with_capacity(carried_facts.len() + 1);
    res_facts.push(bool_fact());
    res_facts.extend(carried_facts.iter().cloned());
    let g_outs = a.emit_gamma(body, hit_brk, &p, &[cont_br, brk_br], &res_facts, sp);
    a.set_region_results(body, &g_outs);
    body
}

fn emit_break_final_frame(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &FrameWindowPlan,
    pb: &[ValueId],
) -> [ValueId; 7] {
    let sp = plan.span;
    let stop_f = a.emit_const(reg, ConstVal::Bool(false), bool_fact(), sp);
    let one = a.emit_int(reg, 1, sp);
    let next_flen = a.emit_prim(reg, PrimOp::Add, &[pb[0], one], int_fact(), sp);
    let mut cur_rng = pb[5];
    for (v, var) in plan.vars.iter().enumerate() {
        let v_idx = a.emit_int(reg, i64::try_from(v).unwrap_or(0), sp);
        let kept_v = a.emit_prim(reg, PrimOp::ArrayGet, &[pb[4], v_idx], int_fact(), sp);
        cur_rng = emit_var_ring_push(a, reg, cur_rng, v_idx, kept_v, var.retention, sp);
    }
    [stop_f, pb[0], next_flen, pb[2], pb[3], pb[4], cur_rng]
}

fn emit_step_updates(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &FrameWindowPlan,
    p: &[ValueId],
) -> [ValueId; 7] {
    let sp = plan.span;
    let (cur_t, cur_n, cur_brk) = (p[0], p[2], p[3]);
    let mut cur_lat = p[4];
    let mut cur_rng = p[5];
    let one = a.emit_int(reg, 1, sp);
    let next_t = a.emit_prim(reg, PrimOp::Add, &[cur_t, one], int_fact(), sp);

    for (v, var) in plan.vars.iter().enumerate() {
        let v_idx = a.emit_int(reg, i64::try_from(v).unwrap_or(0), sp);
        let v_plus1 = a.emit_int(reg, i64::try_from(v + 1).unwrap_or(1), sp);
        let old_v = a.emit_prim(reg, PrimOp::ArrayGet, &[cur_lat, v_idx], int_fact(), sp);
        let delta = a.emit_prim(reg, PrimOp::Add, &[next_t, v_plus1], int_fact(), sp);
        let next_v = a.emit_prim(reg, PrimOp::Add, &[old_v, delta], int_fact(), sp);
        cur_lat = a.emit_prim(
            reg,
            PrimOp::ArraySet,
            &[cur_lat, v_idx, next_v],
            arr_int_fact(),
            sp,
        );
        cur_rng = emit_var_ring_push(a, reg, cur_rng, v_idx, next_v, var.retention, sp);
    }

    let cont = a.emit_prim(reg, PrimOp::Lt, &[next_t, cur_n], bool_fact(), sp);
    [cont, next_t, next_t, cur_n, cur_brk, cur_lat, cur_rng]
}

fn emit_var_ring_push(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur_rng: ValueId,
    v_idx: ValueId,
    next_v: ValueId,
    retention: ThetaRetentionSpec,
    sp: Span,
) -> ValueId {
    let af = arr_int_fact();
    match retention {
        ThetaRetentionSpec::InPlaceZero => cur_rng,
        ThetaRetentionSpec::FullHistory => {
            let r_v = a.emit_prim(reg, PrimOp::ArrayGet, &[cur_rng, v_idx], af.clone(), sp);
            let pushed = a.emit_prim(reg, PrimOp::ArrayPush, &[r_v, next_v], af, sp);
            a.emit_prim(
                reg,
                PrimOp::ArraySet,
                &[cur_rng, v_idx, pushed],
                rings_arr_fact(),
                sp,
            )
        }
        ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
            let r_v = a.emit_prim(reg, PrimOp::ArrayGet, &[cur_rng, v_idx], af.clone(), sp);
            let pushed = a.emit_prim(reg, PrimOp::ArrayPush, &[r_v, next_v], af.clone(), sp);
            let cap_v = a.emit_int(reg, i64::from(cap), sp);
            let trimmed = emit_slice_last_k_zir(a, reg, pushed, cap_v, &af, sp);
            a.emit_prim(
                reg,
                PrimOp::ArraySet,
                &[cur_rng, v_idx, trimmed],
                rings_arr_fact(),
                sp,
            )
        }
    }
}
