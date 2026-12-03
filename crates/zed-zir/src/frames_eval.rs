//! Pure reference evaluator and lowered-ZIR parity runner for
//! [`FrameWindowPlan`] / [`FrameLoweredIr`] (`R4-01b/frame-ring`).

use crate::frames::{FrameAccessKind, FrameAccessSite, FrameWindowPlan};
use crate::frames_eval_vm::{ZVal, eval_err, run_zir_func};
use crate::frames_lower::FrameLoweredIr;
use crate::frames_validate::FramePlanError;
use crate::ir::ZirModule;
use crate::theta::ThetaRetentionSpec;

/// Execution input shared by [`eval_frame_plan_ref`] and [`eval_lowered_frame_zir`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameEvalInput {
    /// Total loop iterations requested (`n_steps`).
    pub n_steps: u64,
    /// Initial integer seed (`var[v]` starts at `init_seed + v`).
    pub init_seed: i64,
    /// Optional 0-based step index at which a `break;` checkpoint fires before committing.
    pub break_at: Option<u64>,
    /// Optional preloaded negative boundary sentinels per variable (`sentinels[v]` in
    /// chronological order ending at frame `-1`).
    pub sentinels: Vec<Vec<i64>>,
    /// Trailing slice count evaluated via `snapshot_fn`.
    pub slice_k: u32,
}

/// Scalar, slice, or `#outOfBounds` outcome returned by one [`FrameAccessSite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrameEvalVal {
    /// Successfully loaded integer value from the frame window or sentinel store.
    Int(i64),
    /// Bounded trailing history slice (`FrameAccessKind::SliceLastK`).
    Slice(Vec<i64>),
    /// Out-of-window access (`#outOfBounds`).
    OutOfBounds,
}

/// Deterministic parity output produced by both [`eval_frame_plan_ref`] and [`eval_lowered_frame_zir`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameEvalResult {
    /// Total committed steps (`sim::len` excluding any broken final step).
    pub total_committed: u64,
    /// Latest committed value per variable (`sim.v`, or initial sentinel if `total_committed == 0`).
    pub latest: Vec<i64>,
    /// Retained chronological history per variable (empty for `InPlaceZero`).
    pub retained_histories: Vec<Vec<i64>>,
    /// Output for every planned [`FrameAccessSite`].
    pub access_results: Vec<FrameEvalVal>,
    /// Trailing `slice_k` slice per variable evaluated via `snapshot_fn`.
    pub snapshot_slices: Vec<Vec<i64>>,
}

/// Pure mathematical reference evaluator implementing exact `FrameWindowPlan` semantics.
pub fn eval_frame_plan_ref(
    plan: &FrameWindowPlan,
    input: &FrameEvalInput,
) -> Result<FrameEvalResult, FramePlanError> {
    let (total_committed, latest, rings) = run_ref_steps(plan, input);
    let access_results = plan
        .access_sites
        .iter()
        .map(|site| eval_ref_access_site(plan, *site, total_committed, &rings, &input.sentinels))
        .collect();
    let k_u = input.slice_k as usize;
    let snapshot_slices = rings
        .iter()
        .map(|r| {
            let take = k_u.min(r.len());
            r[r.len() - take..].to_vec()
        })
        .collect();

    Ok(FrameEvalResult {
        total_committed,
        latest,
        retained_histories: rings,
        access_results,
        snapshot_slices,
    })
}

fn run_ref_steps(plan: &FrameWindowPlan, input: &FrameEvalInput) -> (u64, Vec<i64>, Vec<Vec<i64>>) {
    let v_count = plan.vars.len();
    let mut latest: Vec<i64> = (0..v_count)
        .map(|v| input.init_seed.wrapping_add(i64::try_from(v).unwrap_or(0)))
        .collect();
    let mut rings: Vec<Vec<i64>> = vec![Vec::new(); v_count];
    let mut total_committed = 0u64;

    for t in 0..input.n_steps {
        if plan.has_break_checkpoints && input.break_at == Some(t) {
            break;
        }
        let next_t = i64::try_from(t + 1).unwrap_or(i64::MAX);
        for (v, var) in plan.vars.iter().enumerate() {
            let delta = next_t.wrapping_add(i64::try_from(v + 1).unwrap_or(1));
            let next_v = latest[v].wrapping_add(delta);
            latest[v] = next_v;
            match var.retention {
                ThetaRetentionSpec::InPlaceZero => {}
                ThetaRetentionSpec::FullHistory => rings[v].push(next_v),
                ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
                    rings[v].push(next_v);
                    let cap_u = cap as usize;
                    if rings[v].len() > cap_u {
                        let drop_n = rings[v].len() - cap_u;
                        rings[v].drain(..drop_n);
                    }
                }
            }
        }
        total_committed += 1;
    }
    (total_committed, latest, rings)
}

fn eval_ref_access_site(
    plan: &FrameWindowPlan,
    site: FrameAccessSite,
    total_committed: u64,
    rings: &[Vec<i64>],
    sentinels: &[Vec<i64>],
) -> FrameEvalVal {
    let v = site.var_slot as usize;
    let ring = &rings[v];
    let sents = sentinels.get(v).map_or(&[][..], Vec::as_slice);
    match site.kind {
        FrameAccessKind::RelativeLookback { dist } => {
            let d_u = dist as usize;
            let covers = plan.vars[v].retention.covers_lookback(dist);
            if covers && ring.len() >= d_u {
                FrameEvalVal::Int(ring[ring.len() - d_u])
            } else if total_committed < u64::from(dist) {
                let neg = (u64::from(dist) - total_committed) as usize;
                if neg > 0 && neg <= sents.len() {
                    FrameEvalVal::Int(sents[sents.len() - neg])
                } else {
                    FrameEvalVal::OutOfBounds
                }
            } else {
                FrameEvalVal::OutOfBounds
            }
        }
        FrameAccessKind::AbsoluteIndex { gen_index } => {
            let win_start = total_committed.saturating_sub(ring.len() as u64);
            if gen_index >= win_start && gen_index < total_committed {
                FrameEvalVal::Int(ring[(gen_index - win_start) as usize])
            } else {
                FrameEvalVal::OutOfBounds
            }
        }
        FrameAccessKind::SliceLastK { k } => {
            let take = (k as usize).min(ring.len());
            FrameEvalVal::Slice(ring[ring.len() - take..].to_vec())
        }
    }
}

/// Strictly iterative RVSDG ZIR interpreter executing `lowered.step_fn`,
/// `lowered.access_fns`, and `lowered.snapshot_fn` directly on `module`.
pub fn eval_lowered_frame_zir(
    module: &ZirModule,
    lowered: &FrameLoweredIr,
    plan: &FrameWindowPlan,
    input: &FrameEvalInput,
) -> Result<FrameEvalResult, FramePlanError> {
    let brk_arg = input
        .break_at
        .map_or(-1i64, |b| i64::try_from(b).unwrap_or(i64::MAX));
    let step_out = run_zir_func(
        module,
        lowered.step_fn,
        &[
            ZVal::Int(i64::try_from(input.n_steps).unwrap_or(i64::MAX)),
            ZVal::Int(input.init_seed),
            ZVal::Int(brk_arg),
        ],
    )?;
    let (total_i64, latest, ring_vals) = unpack_step_tuple(step_out)?;
    let mut retained_histories = Vec::with_capacity(ring_vals.len());
    for rv in &ring_vals {
        retained_histories.push(rv.as_int_vec()?);
    }

    let mut access_results = Vec::with_capacity(plan.access_sites.len());
    for (idx, site) in plan.access_sites.iter().enumerate() {
        let v = site.var_slot as usize;
        let val = eval_lowered_access_site(
            module,
            lowered,
            idx,
            total_i64,
            &ring_vals[v],
            input.sentinels.get(v).map_or(&[][..], Vec::as_slice),
        )?;
        access_results.push(val);
    }

    let mut snapshot_slices = Vec::with_capacity(ring_vals.len());
    for rv in &ring_vals {
        let sliced = run_zir_func(
            module,
            lowered.snapshot_fn,
            &[rv.clone(), ZVal::Int(i64::from(input.slice_k))],
        )?;
        snapshot_slices.push(sliced.as_int_vec()?);
    }

    Ok(FrameEvalResult {
        total_committed: u64::try_from(total_i64).unwrap_or(0),
        latest,
        retained_histories,
        access_results,
        snapshot_slices,
    })
}

fn unpack_step_tuple(step_out: ZVal) -> Result<(i64, Vec<i64>, Vec<ZVal>), FramePlanError> {
    let ZVal::Tuple(parts) = step_out else {
        return Err(eval_err("step_fn did not return 3-tuple"));
    };
    let [tot_v, lat_v, rng_v]: [ZVal; 3] = parts
        .try_into()
        .map_err(|_| eval_err("step_fn tuple arity mismatch"))?;
    let ZVal::Array(ring_vals) = rng_v else {
        return Err(eval_err("step_fn rings slot not Array"));
    };
    Ok((tot_v.as_int()?, lat_v.as_int_vec()?, ring_vals))
}

fn eval_lowered_access_site(
    module: &ZirModule,
    lowered: &FrameLoweredIr,
    idx: usize,
    total_i64: i64,
    ring_val: &ZVal,
    sents: &[i64],
) -> Result<FrameEvalVal, FramePlanError> {
    let sent_arr = ZVal::Array(sents.iter().copied().map(ZVal::Int).collect());
    let raw = run_zir_func(
        module,
        lowered.access_fns[idx],
        &[ZVal::Int(total_i64), ring_val.clone(), sent_arr],
    )?;
    match raw {
        ZVal::Int(n) => Ok(FrameEvalVal::Int(n)),
        ZVal::Atom(sym) if sym == lowered.oob_atom => Ok(FrameEvalVal::OutOfBounds),
        ZVal::Array(_) => Ok(FrameEvalVal::Slice(raw.as_int_vec()?)),
        _ => Err(eval_err("unexpected access_fn return value")),
    }
}
