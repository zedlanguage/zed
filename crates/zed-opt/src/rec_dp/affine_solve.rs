//! Exact `d`-dimensional separating-hyperplane normal solver (`Wave O22A`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};

#[must_use]
pub(crate) fn solve_normal(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    if dims == 0
        || deps
            .iter()
            .any(|d| d.len() != dims || d.iter().all(|&c| c == 0))
    {
        return None;
    }
    if deps.is_empty() {
        return Some(vec![1; dims]);
    }
    match dims {
        1 => solve_1d(deps),
        2 => solve_2d(deps),
        _ => solve_nd(dims, deps),
    }
}

fn solve_1d(deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let (p, n) = (deps.iter().any(|d| d[0] > 0), deps.iter().any(|d| d[0] < 0));
    (p ^ n).then(|| vec![if p { 1 } else { -1 }])
}

fn solve_2d(deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let mut u = (i128::from(deps[0][0]), i128::from(deps[0][1]));
    let mut v = u;
    for d_vec in deps.iter().skip(1) {
        let d = (i128::from(d_vec[0]), i128::from(d_vec[1]));
        let (c_ud, c_dv) = (cross2_cmp(u, d), cross2_cmp(d, v));
        if (c_ud == Ordering::Equal && dot2(u, d) < 0)
            || (c_dv == Ordering::Equal && dot2(v, d) < 0)
        {
            return None;
        }
        if cross2_cmp(u, v) == Ordering::Equal {
            match c_ud {
                Ordering::Greater => v = d,
                Ordering::Less => u = d,
                Ordering::Equal => {}
            }
            continue;
        }
        if c_ud != Ordering::Less && c_dv != Ordering::Less {
            continue;
        }
        if c_ud == Ordering::Less && c_dv == Ordering::Greater {
            u = d;
        } else if c_dv == Ordering::Less && c_ud == Ordering::Greater {
            v = d;
        } else {
            return None;
        }
    }
    extract_2d_normal(u, v, deps)
}

fn extract_2d_normal(u: (i128, i128), v: (i128, i128), deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    const CANON_2D: [(i64, i64); 8] = [
        (1, 0),
        (0, 1),
        (-1, 0),
        (0, -1),
        (1, 1),
        (-1, 1),
        (1, -1),
        (-1, -1),
    ];
    for (nx, ny) in CANON_2D {
        if verify_normal(&[nx, ny], deps) {
            return Some(vec![nx, ny]);
        }
    }
    let raw = if cross2_cmp(u, v) == Ordering::Greater {
        (v.1 - u.1, u.0 - v.0)
    } else {
        u
    };
    let g = i128::try_from(gcd_u128(raw.0.unsigned_abs(), raw.1.unsigned_abs()).max(1)).ok()?;
    let n = vec![
        i64::try_from(raw.0 / g).ok()?,
        i64::try_from(raw.1 / g).ok()?,
    ];
    verify_normal(&n, deps).then_some(n)
}

fn solve_nd(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    canonical_nd_normal(dims, deps).or_else(|| {
        solve_simplex_nd(dims, &normalized_unique_rays(deps)).filter(|n| verify_normal(n, deps))
    })
}

fn canonical_nd_normal(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let mut cand = vec![0i64; dims];
    for axis in 0..=dims {
        for sign in [1i64, -1] {
            cand.fill(if axis == dims { sign } else { 0 });
            if axis < dims {
                cand[axis] = sign;
            }
            if verify_normal(&cand, deps) {
                return Some(cand);
            }
        }
    }
    let mut sums = vec![0i128; dims];
    for d in deps {
        for (s, &c) in sums.iter_mut().zip(d) {
            *s = s.saturating_add(i128::from(c));
        }
    }
    let g = i128::try_from(
        sums.iter()
            .fold(0u128, |acc, &s| gcd_u128(acc, s.unsigned_abs())),
    )
    .ok()
    .filter(|&g| g > 0)?;
    let n = sums
        .iter()
        .map(|&s| i64::try_from(s / g).ok())
        .collect::<Option<Vec<i64>>>()?;
    verify_normal(&n, deps).then_some(n)
}

fn normalized_unique_rays(deps: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let mut out: Vec<Vec<i64>> = deps
        .iter()
        .map(|d| {
            let g = i64::try_from(
                d.iter()
                    .fold(0u64, |acc, &c| gcd_u64(acc, c.unsigned_abs()))
                    .max(1),
            )
            .unwrap_or(1);
            d.iter().map(|&c| c / g).collect()
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

fn solve_simplex_nd(dims: usize, rays: &[Vec<i64>]) -> Option<Vec<i64>> {
    let (n_vars, t_col, m_rows) = (2 * dims + 1, 2 * dims, rays.len() + 2);
    let total_cols = n_vars + m_rows;
    let rhs_col = total_cols;
    let mut tab = vec![vec![Rat::zero(); total_cols + 1]; m_rows + 1];
    let mut basis: Vec<usize> = (n_vars..total_cols).collect();
    for (k, ray) in rays.iter().enumerate() {
        for (j, &c) in ray.iter().enumerate() {
            let r = Rat::from_int(Int::from(c));
            tab[k][j] = r.neg();
            tab[k][dims + j] = r;
        }
        tab[k][t_col] = Rat::one();
        tab[k][n_vars + k] = Rat::one();
    }
    let (norm_row, t_row) = (rays.len(), rays.len() + 1);
    tab[norm_row][..2 * dims].fill(Rat::one());
    tab[norm_row][n_vars + norm_row] = Rat::one();
    tab[norm_row][rhs_col] = Rat::one();
    tab[t_row][t_col] = Rat::one();
    tab[t_row][n_vars + t_row] = Rat::one();
    tab[t_row][rhs_col] = Rat::one();
    tab[m_rows][t_col] = Rat::one().neg();
    for _ in 0..(m_rows + total_cols).saturating_mul(64).max(256) {
        let Some(enter) = (0..total_cols).find(|&c| tab[m_rows][c].is_negative()) else {
            break;
        };
        let leave = bland_leave_row(&tab, &basis, enter, m_rows, rhs_col)?;
        pivot_tableau(&mut tab, leave, enter);
        basis[leave] = enter;
    }
    if !tab[m_rows][rhs_col].is_positive() {
        return None;
    }
    let mut vals = vec![Rat::zero(); n_vars];
    for (r, &b_col) in basis.iter().enumerate() {
        if b_col < n_vars {
            vals[b_col] = tab[r][rhs_col].clone();
        }
    }
    let n_rats: Vec<Rat> = (0..dims).map(|j| vals[j].sub(&vals[dims + j])).collect();
    scale_rats_to_int_normal(&n_rats)
}

fn bland_leave_row(
    tab: &[Vec<Rat>],
    basis: &[usize],
    enter: usize,
    m_rows: usize,
    rhs_col: usize,
) -> Option<usize> {
    let mut best: Option<(usize, Rat)> = None;
    for r in 0..m_rows {
        if !tab[r][enter].is_positive() {
            continue;
        }
        let ratio = tab[r][rhs_col].div(&tab[r][enter]).ok()?;
        if best
            .as_ref()
            .is_none_or(|(br, brat)| ratio < *brat || (ratio == *brat && basis[r] < basis[*br]))
        {
            best = Some((r, ratio));
        }
    }
    best.map(|(r, _)| r)
}

fn pivot_tableau(tab: &mut [Vec<Rat>], leave: usize, enter: usize) {
    let piv = tab[leave][enter].clone();
    for cell in &mut tab[leave] {
        if !cell.is_zero()
            && let Ok(q) = cell.div(&piv)
        {
            *cell = q;
        }
    }
    let cols = tab[leave].len();
    for r in 0..tab.len() {
        if r != leave && !tab[r][enter].is_zero() {
            let factor = tab[r][enter].clone();
            for c in 0..cols {
                tab[r][c] = tab[r][c].sub(&factor.mul(&tab[leave][c]));
            }
        }
    }
}

fn scale_rats_to_int_normal(rats: &[Rat]) -> Option<Vec<i64>> {
    let lcm_den = rats.iter().fold(Int::one(), |acc, r| acc.lcm(&r.den()));
    let (mut scaled, mut g) = (Vec::with_capacity(rats.len()), Int::zero());
    for r in rats {
        let val = r.num().mul(&lcm_den.div_floor(&r.den()).ok()?);
        g = g.gcd(&val.abs());
        scaled.push(val);
    }
    (!g.is_zero())
        .then(|| {
            scaled
                .into_iter()
                .map(|v| v.div_floor(&g).ok().and_then(|q| q.to_i64()))
                .collect()
        })
        .flatten()
}

#[must_use]
pub(crate) fn dot_i128(normal: &[i64], dep: &[i64]) -> Option<i128> {
    (normal.len() == dep.len())
        .then(|| {
            normal.iter().zip(dep).try_fold(0i128, |acc, (&a, &b)| {
                i128::from(a)
                    .checked_mul(i128::from(b))
                    .and_then(|p| acc.checked_add(p))
            })
        })
        .flatten()
}

#[must_use]
pub(crate) fn verify_normal(normal: &[i64], deps: &[Vec<i64>]) -> bool {
    deps.iter()
        .all(|d| dot_i128(normal, d).is_some_and(|v| v >= 1))
}

const fn cross2_cmp(a: (i128, i128), b: (i128, i128)) -> Ordering {
    let (lhs, rhs) = (a.0 * b.1, a.1 * b.0);
    if lhs < rhs {
        Ordering::Less
    } else if lhs > rhs {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn dot2(a: (i128, i128), b: (i128, i128)) -> i128 {
    (a.0 * b.0).saturating_add(a.1 * b.1)
}

pub(crate) const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
pub(crate) const fn gcd_u64(a: u64, b: u64) -> u64 {
    gcd_u128(a as u128, b as u128) as u64
}

pub(super) mod ring2_clone {
    use zed_ds::{DenseMap, Id};
    use zed_hash::FastHashSet;
    use zed_span::Span;
    use zed_zir::{EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule};

    use crate::contify_scc_clone::{
        bind_slice, clone_node_normal, direct_child_regions, region_param_specs, sanitize_fact,
    };
    use crate::rec_dp::affine_wf::ring2_types::{CellExpr, Ring2Index};
    use crate::rec_dp::emit::Em;
    use crate::rec_dp::guard::const_int_of;
    use crate::rec_dp::guard::ring2_match::prim_of;

    pub(in crate::rec_dp) fn peel_point_zero(
        src: &ZirModule,
        idx: &Ring2Index,
        reg_id: RegionId,
        mut v: ValueId,
        chain: &mut Vec<NodeId>,
    ) -> Option<(ValueId, Option<ValueId>)> {
        let mut p0 = None;
        while let Some((snid, PrimOp::ArraySet, sins)) = prim_of(src, v) {
            if sins.len() != 3
                || const_int_of(src, sins[1]) != Some(0)
                || src.nodes.get(snid)?.region != reg_id
                || idx.base.use_counts[sins[0].index()] != 1
                || idx.in_results[sins[0].index()]
            {
                return None;
            }
            p0.get_or_insert(sins[2]);
            chain.push(snid);
            v = sins[0];
        }
        Some((v, p0))
    }

    pub(in crate::rec_dp) fn eval_cell_expr(
        src: &ZirModule,
        em: &mut Em<'_>,
        dst: RegionId,
        cell: &CellExpr,
        (p_o, p_c, t_prev, t_cur): (ValueId, ValueId, ValueId, ValueId),
        (elem_fact, c_fact): (&EdgeFact, &EdgeFact),
        transposed: bool,
    ) -> ValueId {
        let mut vmap: DenseMap<ValueId, ValueId> = DenseMap::with_capacity(src.values.len());
        let (p_i, p_j, p_prev, p_cur_in) = cell.params;
        let (i_v, j_v) = if transposed { (p_c, p_o) } else { (p_o, p_c) };
        for (k, v) in [(p_i, i_v), (p_j, j_v), (p_prev, t_prev), (p_cur_in, t_cur)] {
            vmap.insert(k, v);
        }
        let one = em.exact_int(dst, 1);
        let c_m1 = em.prim(dst, PrimOp::Sub, &[p_c, one], c_fact.clone());
        let mut skip = FastHashSet::default();
        let [up, left, diag] = &cell.gets;
        let (up_ins, left_ins) = if transposed {
            ([t_cur, c_m1], [t_prev, p_c])
        } else {
            ([t_prev, p_c], [t_cur, c_m1])
        };
        for (gets, ins) in [(up, up_ins), (left, left_ins), (diag, [t_prev, c_m1])] {
            if !gets.is_empty() {
                let val = em.prim(dst, PrimOp::ArrayGet, &ins, elem_fact.clone());
                for &(gn, gv) in gets {
                    skip.insert(gn);
                    vmap.insert(gv, val);
                }
            }
        }
        for &nid in &cell.nodes {
            clone_node_skipping(src, em, dst, nid, &mut vmap, &skip);
        }
        vmap.get(cell.result).copied().unwrap_or(cell.result)
    }

    fn tree_has_skip(src: &ZirModule, nid: NodeId, skip: &FastHashSet<NodeId>) -> bool {
        skip.contains(&nid)
            || src.nodes.get(nid).is_some_and(|n| {
                direct_child_regions(src, n.kind).into_iter().any(|r| {
                    src.regions
                        .get(r)
                        .is_some_and(|rg| rg.nodes.iter().any(|&c| tree_has_skip(src, c, skip)))
                })
            })
    }

    fn clone_node_skipping(
        src: &ZirModule,
        em: &mut Em<'_>,
        dst: RegionId,
        nid: NodeId,
        vmap: &mut DenseMap<ValueId, ValueId>,
        skip: &FastHashSet<NodeId>,
    ) {
        if skip.contains(&nid) {
            return;
        }
        if !tree_has_skip(src, nid, skip) {
            let res = clone_node_normal(src, em.b, dst, nid, vmap);
            em.latch(res, ());
            return;
        }
        let Some(NodeKind::Gamma { branches }) = src.nodes.get(nid).map(|n| n.kind) else {
            return;
        };
        let br_srcs = src.gamma_branches(branches).unwrap_or(&[]);
        let mut br_dsts = Vec::with_capacity(br_srcs.len());
        for &child in br_srcs {
            let Some(creg) = src.regions.get(child) else {
                return;
            };
            let (cdst, cps) = em.region_specs(creg.kind, &region_param_specs(src, &creg.params));
            bind_slice(vmap, &creg.params, &cps);
            creg.nodes
                .iter()
                .for_each(|&cnid| clone_node_skipping(src, em, cdst, cnid, vmap, skip));
            let cres: Vec<ValueId> = creg
                .results
                .iter()
                .map(|&v| vmap.get(v).copied().unwrap_or(v))
                .collect();
            em.set_results(cdst, &cres);
            br_dsts.push(cdst);
        }
        let ins: Vec<ValueId> = src
            .node_inputs(nid)
            .unwrap_or(&[])
            .iter()
            .map(|&v| vmap.get(v).copied().unwrap_or(v))
            .collect();
        let outs = src.node_outputs(nid).unwrap_or(&[]);
        let facts: Vec<EdgeFact> = outs
            .iter()
            .map(|&v| sanitize_fact(src.edge_fact(v)))
            .collect();
        if let Some((&pred, fwd)) = ins.split_first() {
            bind_slice(
                vmap,
                outs,
                &em.gamma(
                    dst,
                    pred,
                    fwd,
                    &br_dsts,
                    &facts,
                    src.node_span(nid).unwrap_or(Span::synthetic()),
                ),
            );
        }
    }

    pub(in crate::rec_dp) fn collect_dead_nids(
        src: &ZirModule,
        idx: &Ring2Index,
        reg_id: RegionId,
        entry_pos: u32,
        seed_nids: &[NodeId],
        protected: &[ValueId],
    ) -> Vec<NodeId> {
        let mut dead: FastHashSet<NodeId> = seed_nids.iter().copied().collect();
        let mut rem = idx.base.use_counts.clone();
        protected
            .iter()
            .for_each(|&pv| rem[pv.index()] = rem[pv.index()].saturating_add(1_000_000));
        let Some(reg) = src.regions.get(reg_id) else {
            return seed_nids.to_vec();
        };
        for &nid in reg.nodes[..(entry_pos as usize + 1).min(reg.nodes.len())]
            .iter()
            .rev()
        {
            let kill = dead.contains(&nid)
                || src.nodes.get(nid).is_some_and(|n| {
                    matches!(n.kind, NodeKind::Const(_) | NodeKind::Prim(_)) && {
                        let outs = src.node_outputs(nid).unwrap_or(&[]);
                        !outs.is_empty()
                            && outs.iter().all(|&ov| {
                                !idx.in_results[ov.index()]
                                    && rem[ov.index()] == 0
                                    && src.edge_fact(ov).is_some_and(|f| f.purity == Purity::Pure)
                            })
                    }
                });
            if kill {
                dead.insert(nid);
                src.node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .for_each(|&inp| rem[inp.index()] = rem[inp.index()].saturating_sub(1));
            }
        }
        dead.into_iter().collect()
    }
}
