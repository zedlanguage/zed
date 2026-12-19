//! `d == 1` matrix-power lowering (`Wave O22A`) and `O(min(m, n))` `Ring2` emitter (`W6`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, PrimOp, RegionId, RegionKind, ThetaGenVarSpec,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec,
    ThetaStopKind, ThetaStopSpec, ThetaWavefrontSpec, ValueId, ZirModule, ZirType,
    validate_theta_plan,
};

use super::RecDpError;
use super::affine_solve::ring2_clone::eval_cell_expr;
use super::affine_wf::ring2_types::{Ring2Plan, Row0ZeroSpec};
use super::analyze::{MatrixPlan, RecDpPlan};
use super::emit::{
    CallImpl, Em, clone_body, dummy_value, eval_slice_expr, int_fact, param_map, widen_step_fact,
};

pub(crate) struct Ring2LowerPatch {
    pub(crate) touched_regions: Vec<(RegionId, usize)>,
    pub(crate) insertions: Vec<(RegionId, NodeId, NodeId)>,
    pub(crate) dead_nids: Vec<NodeId>,
    pub(crate) substs: Vec<(ValueId, ValueId)>,
    pub(crate) plan_attached: bool,
}

pub(crate) fn lower_matrix(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    m: &MatrixPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
) -> ValueId {
    let lag = m.coeffs.len();
    let Some((&p0, lag_i64)) = p.first().zip(i64::try_from(lag).ok().filter(|&l| l > 0)) else {
        em.fail();
        return ValueId(0);
    };
    if m.n0.checked_sub(lag_i64).is_none() {
        em.fail();
        return ValueId(0);
    }
    let affine = m.constant != 0;
    let (n, dummy) = (lag + usize::from(affine), dummy_value(plan));
    let nn = n * n;
    let mut init = Vec::with_capacity(1 + nn + n);
    let base = em.int(dp_r, m.n0 - 1);
    init.push(em.sub(dp_r, p0, base));
    (0..nn).for_each(|k| init.push(em.int(dp_r, matrix_entry(m, k / n, k % n))));
    for off in 1..=lag_i64 {
        let pv = em.int(dp_r, m.n0 - off);
        let pm = param_map(plan, fparams, &[pv]);
        init.push(clone_body(
            src,
            em,
            plan,
            dp_r,
            &pm,
            &CallImpl::Dummy(dummy),
        ));
    }
    if affine {
        init.push(em.int(dp_r, 1));
    }
    let facts = vec![int_fact(); 1 + nn + n];
    let (body, ps) = em.region(RegionKind::ThetaBody, &facts);
    let (e, two, one, zero) = (
        ps[0],
        em.exact_int(body, 2),
        em.exact_int(body, 1),
        em.exact_int(body, 0),
    );
    let bit = em.prim(body, PrimOp::Mod, &[e, two], int_fact());
    let odd = em.cmp(body, PrimOp::Eq, bit, one);
    let v_next = em.select(body, odd, &ps[1..], nn..nn + n, |em, r, fw| {
        mat_vec(em, r, &fw[..nn], &fw[nn..], n)
    });
    let e_next = em.prim(body, PrimOp::Div, &[e, two], int_fact());
    let more = em.cmp(body, PrimOp::Gt, e_next, zero);
    let p_next = em.select(body, more, &ps[1..=nn], 0..nn, |em, r, fw| {
        mat_sq(em, r, fw, n)
    });
    let mut res = Vec::with_capacity(2 + nn + n);
    res.extend([more, e_next]);
    res.extend(p_next);
    res.extend(v_next);
    em.set_results(body, &res);
    em.theta(dp_r, body, &init, &facts)
        .get(1 + nn)
        .copied()
        .unwrap_or(ValueId(0))
}

fn matrix_entry(m: &MatrixPlan, i: usize, j: usize) -> i64 {
    let lag = m.coeffs.len();
    if i == 0 {
        return if j < lag { m.coeffs[j] } else { m.constant };
    }
    i64::from(if i < lag { j + 1 == i } else { j == lag })
}

fn mat_vec(em: &mut Em<'_>, r: RegionId, pm: &[ValueId], v: &[ValueId], n: usize) -> Vec<ValueId> {
    (0..n)
        .map(|i| {
            let row: Vec<(ValueId, ValueId)> = (0..n).map(|j| (pm[i * n + j], v[j])).collect();
            dot(em, r, &row)
        })
        .collect()
}

fn mat_sq(em: &mut Em<'_>, r: RegionId, pm: &[ValueId], n: usize) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(n * n);
    for i in 0..n {
        for k in 0..n {
            let row: Vec<(ValueId, ValueId)> =
                (0..n).map(|j| (pm[i * n + j], pm[j * n + k])).collect();
            out.push(dot(em, r, &row));
        }
    }
    out
}

fn dot(em: &mut Em<'_>, r: RegionId, row: &[(ValueId, ValueId)]) -> ValueId {
    let mut acc = em.mul(r, row[0].0, row[0].1);
    for &(a, b) in &row[1..] {
        let t = em.mul(r, a, b);
        acc = em.add(r, acc, t);
    }
    acc
}

pub(crate) fn attach_ring_plan(
    em: &mut Em<'_>,
    (name, ty): (SymId, ZirType),
    (ring, max_lookback): (u32, u32),
    wavefront: Option<ThetaWavefrontSpec>,
    interner: &Interner,
) -> bool {
    let gv = ThetaGenVarSpec {
        slot: 0,
        ty,
        local: false,
        carry_forward: false,
        max_lookback,
        retention: ThetaRetentionSpec::FixedRing(ring),
        may_carry_skipped_sentinel: false,
        debug_name: Some(name),
    };
    let stop = ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    };
    let steps = ThetaStepCountSpec::PresburgerSymbolic {
        min_steps: 1,
        has_upper_bound: true,
    };
    let mut plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![gv],
        Vec::new(),
        vec![stop],
        Vec::new(),
        steps,
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(name),
        em.span,
        interner,
    );
    if let Some(wf) = wavefront {
        plan = plan.with_wavefront(wf, interner);
    }
    let ok = validate_theta_plan(&plan).is_ok();
    ok.then(|| em.b.attach_theta_plan(plan)).is_some()
}

fn emit_at<T>(
    em: &mut Em<'_>,
    src: &ZirModule,
    reg: RegionId,
    anchor: NodeId,
    touched: &mut Vec<(RegionId, usize)>,
    insertions: &mut Vec<(RegionId, NodeId, NodeId)>,
    f: impl FnOnce(&mut Em<'_>) -> T,
) -> T {
    let before =
        em.b.module()
            .regions
            .get(reg)
            .map_or(0, |rg| rg.nodes.len());
    let out = f(em);
    if !touched.iter().any(|&(r, _)| r == reg) {
        touched.push((reg, src.regions.get(reg).map_or(0, |rg| rg.nodes.len())));
    }
    if let Some(rg) = em.b.module().regions.get(reg) {
        rg.nodes[before..]
            .iter()
            .for_each(|&nid| insertions.push((reg, anchor, nid)));
    }
    out
}

pub(crate) fn lower_ring2_plan(
    src: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &Ring2Plan,
    interner: &Interner,
) -> Result<Ring2LowerPatch, RecDpError> {
    let fname = src.funcs.get(plan.func).ok_or(RecDpError::Malformed)?.name;
    let mut em = Em::new(b, plan.span);
    let brs = [false, true].map(|tr| {
        let (br, _) = em.region(RegionKind::GammaBranch, &[]);
        let (row, idx) = emit_oriented_ring2(src, &mut em, br, plan, tr);
        em.set_results(br, &[row, idx]);
        br
    });
    let (mut touched_regions, mut insertions) = (Vec::new(), Vec::new());
    let (hi0_v, hi1_v) = plan.bounds;
    let g_outs = emit_at(
        &mut em,
        src,
        plan.reg_id,
        plan.entry_nid,
        &mut touched_regions,
        &mut insertions,
        |em| {
            let zero = em.exact_int(plan.reg_id, 0);
            let ge0 = em.cmp(plan.reg_id, PrimOp::Ge, hi0_v, zero);
            let lt = em.cmp(plan.reg_id, PrimOp::Lt, hi0_v, hi1_v);
            let cond = em.and(plan.reg_id, ge0, lt);
            em.gamma(
                plan.reg_id,
                cond,
                &[],
                &brs,
                &[plan.facts.0.clone(), int_fact()],
                plan.span,
            )
        },
    );
    let chosen = [
        g_outs.first().copied().unwrap_or(ValueId(0)),
        g_outs.get(1).copied().unwrap_or(ValueId(0)),
    ];
    let mut dead_nids = plan.dead_nids.clone();
    let mut substs = Vec::with_capacity(plan.post_gets.len());
    for &(get_reg, get_nid, old_out, ref gf) in &plan.post_gets {
        let new_out = emit_at(
            &mut em,
            src,
            get_reg,
            get_nid,
            &mut touched_regions,
            &mut insertions,
            |em| em.prim(get_reg, PrimOp::ArrayGet, &chosen, gf.clone()),
        );
        dead_nids.push(get_nid);
        substs.push((old_out, new_out));
    }
    let deps = vec![vec![1, 0], vec![0, 1], vec![1, 1]];
    let wf = ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: deps,
    };
    let plan_attached = attach_ring_plan(
        &mut em,
        (fname, plan.facts.0.ty.clone()),
        (2, 1),
        Some(wf),
        interner,
    );
    em.finish(Ring2LowerPatch {
        touched_regions,
        insertions,
        dead_nids,
        substs,
        plan_attached,
    })
}

fn emit_thin_guard(em: &mut Em<'_>, r: RegionId, outer_hi: ValueId, inner_hi: ValueId) -> ValueId {
    let (c64, c256, c2) = (
        em.exact_int(r, 64),
        em.exact_int(r, 256),
        em.exact_int(r, 2),
    );
    let ge64 = em.cmp(r, PrimOp::Ge, outer_hi, c64);
    let lt256 = em.cmp(r, PrimOp::Lt, inner_hi, c256);
    let twice = em.prim(r, PrimOp::Mul, &[inner_hi, c2], int_fact());
    let skew = em.cmp(r, PrimOp::Gt, outer_hi, twice);
    let t0 = em.and(r, ge64, lt256);
    em.and(r, t0, skew)
}

fn emit_oriented_ring2(
    src: &ZirModule,
    em: &mut Em<'_>,
    r: RegionId,
    plan: &Ring2Plan,
    transposed: bool,
) -> (ValueId, ValueId) {
    let (hi0_v, hi1_v) = plan.bounds;
    let (ref row_fact, _, ref i_fact, ref j_fact) = plan.facts;
    let (outer_hi, inner_hi, fi, fj) = if transposed {
        (hi1_v, hi0_v, j_fact, i_fact)
    } else {
        (hi0_v, hi1_v, i_fact, j_fact)
    };
    let (o_fact, c_fact) = (widen_step_fact(fi), widen_step_fact(fj));
    let (z0, one) = (em.exact_int(r, 0), em.exact_int(r, 1));
    let stride = em.prim(r, PrimOp::Add, &[inner_hi, one], c_fact.clone());
    let v00 = match plan.r0_zero {
        Row0ZeroSpec::OuterVal(v) => v,
        Row0ZeroSpec::EvalStepAtZero => eval_slice_expr(src, em, r, &plan.steps.0, z0),
    };
    let base = emit_prefill_row(em, r, stride, v00, row_fact, &c_fact);
    let step_slice = if transposed {
        &plan.steps.1
    } else {
        &plan.steps.0
    };
    let row0 = emit_guarded_1d_row_loop(
        em,
        r,
        (1, inner_hi, PrimOp::Le),
        (base, row_fact, &c_fact),
        |em, tb, k, arr| {
            let val = eval_slice_expr(src, em, tb, step_slice, k);
            em.prim(tb, PrimOp::ArraySet, &[arr, k, val], row_fact.clone())
        },
    );
    let dv = em.exact_int(r, plan.dummy_val);
    let scratch = emit_prefill_row(em, r, stride, dv, row_fact, &c_fact);
    let enter_o = em.cmp(r, PrimOp::Le, one, outer_hi);
    let two_rows = [row_fact.clone(), row_fact.clone()];
    let (br_z, pz) = em.region(RegionKind::GammaBranch, &two_rows);
    em.set_results(br_z, &[pz[0]]);
    let (br_r, pr) = em.region(RegionKind::GammaBranch, &two_rows);
    let thin = emit_thin_guard(em, br_r, outer_hi, inner_hi);
    let bounds = (outer_hi, inner_hi, &o_fact, &c_fact);
    let tbrs = [false, true].map(|is_thin| {
        let (bt, pt) = em.region(RegionKind::GammaBranch, &two_rows);
        let vt = emit_outer_theta(
            src,
            em,
            bt,
            (pt[0], pt[1]),
            bounds,
            plan,
            (transposed, is_thin),
        );
        em.set_results(bt, &[vt]);
        bt
    });
    let one_row = std::slice::from_ref(row_fact);
    let r_outs = em.gamma(br_r, thin, &[pr[0], pr[1]], &tbrs, one_row, plan.span);
    em.set_results(br_r, &r_outs);
    let f_outs = em.gamma(
        r,
        enter_o,
        &[row0, scratch],
        &[br_z, br_r],
        one_row,
        plan.span,
    );
    (f_outs.first().copied().unwrap_or(ValueId(0)), inner_hi)
}

fn emit_guarded_1d_row_loop(
    em: &mut Em<'_>,
    r: RegionId,
    (lo_c, hi_v, cmp_op): (i64, ValueId, PrimOp),
    (init_row, row_fact, idx_fact): (ValueId, &EdgeFact, &EdgeFact),
    mut step: impl FnMut(&mut Em<'_>, RegionId, ValueId, ValueId) -> ValueId,
) -> ValueId {
    let lo_v = em.emit_const(r, ConstVal::Int(Int::from(lo_c)), idx_fact.clone(), em.span);
    let enter = em.cmp(r, cmp_op, lo_v, hi_v);
    let one_row = std::slice::from_ref(row_fact);
    let (br_z, pz) = em.region(RegionKind::GammaBranch, one_row);
    em.set_results(br_z, &[pz[0]]);
    let (br_r, pr) = em.region(RegionKind::GammaBranch, one_row);
    let specs = [idx_fact.clone(), row_fact.clone()];
    let (tbody, tp) = em.region(RegionKind::ThetaBody, &specs);
    let next_row = step(em, tbody, tp[0], tp[1]);
    let one = em.exact_int(tbody, 1);
    let next_k = em.prim(tbody, PrimOp::Add, &[tp[0], one], idx_fact.clone());
    let cont = em.cmp(tbody, cmp_op, next_k, hi_v);
    em.set_results(tbody, &[cont, next_k, next_row]);
    let touts = em.theta(br_r, tbody, &[lo_v, pr[0]], &specs);
    em.set_results(br_r, &[touts.get(1).copied().unwrap_or(pr[0])]);
    em.gamma(r, enter, &[init_row], &[br_z, br_r], one_row, em.span)
        .first()
        .copied()
        .unwrap_or(init_row)
}

fn emit_prefill_row(
    em: &mut Em<'_>,
    r: RegionId,
    len_v: ValueId,
    fill_v: ValueId,
    row_fact: &EdgeFact,
    idx_fact: &EdgeFact,
) -> ValueId {
    let empty = em.prim(r, PrimOp::ArrayMake, &[], row_fact.clone());
    emit_guarded_1d_row_loop(
        em,
        r,
        (0, len_v, PrimOp::Lt),
        (empty, row_fact, idx_fact),
        |em, tb, _, arr| em.prim(tb, PrimOp::ArrayPush, &[arr, fill_v], row_fact.clone()),
    )
}

fn emit_outer_theta(
    src: &ZirModule,
    em: &mut Em<'_>,
    r: RegionId,
    (row0, scratch): (ValueId, ValueId),
    (outer_hi, inner_hi, o_fact, c_fact): (ValueId, ValueId, &EdgeFact, &EdgeFact),
    plan: &Ring2Plan,
    (transposed, thin): (bool, bool),
) -> ValueId {
    let (ref row_fact, ref elem_fact, _, _) = plan.facts;
    let start_o = em.emit_const(r, ConstVal::Int(Int::from(1)), o_fact.clone(), em.span);
    let (rf, of) = (row_fact.clone(), o_fact.clone());
    let (init, facts) = if thin {
        ([row0, scratch, start_o], [rf.clone(), rf, of])
    } else {
        ([start_o, row0, scratch], [of, rf.clone(), rf])
    };
    let (obody, op) = em.region(RegionKind::ThetaBody, &facts);
    let (p_o, p_prev, p_cur) = if thin {
        (op[2], op[0], op[1])
    } else {
        (op[0], op[1], op[2])
    };
    let bslice = if transposed {
        &plan.steps.0
    } else {
        &plan.steps.1
    };
    let (bval, z0) = (
        eval_slice_expr(src, em, obody, bslice, p_o),
        em.exact_int(obody, 0),
    );
    let cur_pre = em.prim(
        obody,
        PrimOp::ArraySet,
        &[p_cur, z0, bval],
        row_fact.clone(),
    );
    let cur_after = emit_guarded_1d_row_loop(
        em,
        obody,
        (1, inner_hi, PrimOp::Le),
        (cur_pre, row_fact, c_fact),
        |em, ib, c_idx, cur_arr| {
            let rhs = eval_cell_expr(
                src,
                em,
                ib,
                &plan.cell,
                (p_o, c_idx, p_prev, cur_arr),
                (elem_fact, c_fact),
                transposed,
            );
            em.prim(
                ib,
                PrimOp::ArraySet,
                &[cur_arr, c_idx, rhs],
                row_fact.clone(),
            )
        },
    );
    let one_o = em.exact_int(obody, 1);
    let next_o = em.prim(obody, PrimOp::Add, &[p_o, one_o], o_fact.clone());
    let cont_o = em.cmp(obody, PrimOp::Le, next_o, outer_hi);
    let ores = if thin {
        [cont_o, cur_after, p_prev, next_o]
    } else {
        [cont_o, next_o, cur_after, p_prev]
    };
    em.set_results(obody, &ores);
    em.theta(r, obody, &init, &facts)
        .get(usize::from(!thin))
        .copied()
        .unwrap_or(row0)
}
