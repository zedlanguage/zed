//! Catalog Entry 5: `O(m log m)` piecewise disjoint-interval and disjoint-image
//! verification with exact `egcd` linear overlap collision synthesis.

use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BinaryHeap};

use zed_num::{DEFAULT_CRT_MAX_BITS, Int, ceil_div, egcd};

use crate::bound::Bound;
use crate::congruence::Congruence;
use crate::injective::eval::{default_witness_vec, pick_int_in_domain, verify_collision_pair};
use crate::injective::{
    CatalogEntry, CheckMode, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityOutcome,
    InjectivityRefusal, InjectivityWitness, KeyDomain, KeyExpr, PieceBranch, WitnessDetail,
    WitnessVal,
};
use crate::interval::Interval;
use crate::product::IntDomain;

struct LinearPiece {
    dom: IntDomain,
    a: Int,
    b: Int,
    img_iv: Interval,
    img_cong: Congruence,
}

/// Checks Catalog Entry 5 on a piecewise integer map over disjoint intervals in
/// `O(m log m)` time.
pub(crate) fn check_piecewise_monotone(
    expr: &KeyExpr,
    coord: u32,
    branches: &[PieceBranch],
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if branches.is_empty() {
        return piecewise_refusal(
            "piecewise key map has no branches",
            "provide at least one monotone branch or widen with `.group(...)`",
        );
    }
    let KeyDomain::Int(base_dom) = &domains[coord as usize] else {
        return piecewise_refusal(
            "piecewise monotone witness requires an integer key domain",
            "narrow the key type to an integer domain or widen with `.group(...)`",
        );
    };
    let mut pieces = match collect_linear_pieces(expr, coord, branches, base_dom, domains, mode) {
        PieceCollect::Pieces(ps) => ps,
        PieceCollect::Early(early) => return early,
    };

    pieces.sort_by(|p, q| cmp_interval_lo(p.dom.interval(), q.dom.interval()));
    for win in pieces.windows(2) {
        if !win[0].dom.interval().meet(win[1].dom.interval()).is_empty() {
            return piecewise_refusal(
                "piecewise branches have overlapping input intervals",
                "partition branches over pairwise-disjoint intervals",
            );
        }
    }
    verify_disjoint_images(expr, coord, &pieces, domains, mode)
}

enum PieceCollect {
    Pieces(Vec<LinearPiece>),
    Early(InjectivityOutcome),
}

fn collect_linear_pieces(
    expr: &KeyExpr,
    coord: u32,
    branches: &[PieceBranch],
    base_dom: &IntDomain,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> PieceCollect {
    let mut pieces = Vec::with_capacity(branches.len());
    for (idx, br) in branches.iter().enumerate() {
        let Some(br_dom) = IntDomain::reduce(br.domain.clone(), Congruence::top(), None) else {
            continue;
        };
        let active_dom = match br_dom.meet(base_dom, DEFAULT_CRT_MAX_BITS) {
            Ok(Some(dom)) => dom,
            Ok(None) => continue,
            Err(domain_refusal) => {
                return PieceCollect::Early(InjectivityOutcome::Refused(InjectivityRefusal {
                    nearest_entry: CatalogEntry::StrictMonotone,
                    domain_refusal: Some(domain_refusal),
                    reason: format!("piecewise branch {idx} exceeded congruence bit bound"),
                    repair_hint: "use compatible congruence moduli or widen with `.group(...)`",
                }));
            }
        };
        let Some((a, b)) = extract_univariate_int_linear(&br.expr, coord) else {
            return PieceCollect::Early(piecewise_refusal(
                &format!("piecewise branch {idx} is not a strictly monotone linear map"),
                "use strictly monotone linear branches `a * k + b` (`a != 0`) or `.group(...)`",
            ));
        };
        if a.is_zero()
            && let Some((x1, x2)) = pick_two_ints_in_int_domain(&active_dom)
        {
            if mode.wants_collision() {
                let mut k1 = default_witness_vec(domains);
                let mut k2 = k1.clone();
                k1[coord as usize] = WitnessVal::Int(x1);
                k2[coord as usize] = WitnessVal::Int(x2);
                if let Some(col) = verify_collision_pair(
                    expr,
                    k1,
                    k2,
                    CatalogEntry::StrictMonotone,
                    "piecewise branch is constant over multiple keys",
                ) {
                    return PieceCollect::Early(InjectivityOutcome::Collision(col));
                }
            }
            return PieceCollect::Early(piecewise_refusal(
                "piecewise branch is constant over multiple keys",
                "use strictly monotone branches or widen with `.group(...)`",
            ));
        }
        let img_iv = active_dom
            .interval()
            .mul(&Interval::singleton(a.clone()))
            .add(&Interval::singleton(b.clone()));
        let img_cong = active_dom
            .congruence()
            .mul(&Congruence::singleton(a.clone()))
            .add(&Congruence::singleton(b.clone()));
        pieces.push(LinearPiece {
            dom: active_dom,
            a,
            b,
            img_iv,
            img_cong,
        });
    }
    PieceCollect::Pieces(pieces)
}

struct SweepState {
    heap: BinaryHeap<Reverse<(Bound, usize)>>,
    active_mod: Option<Int>,
    by_res: BTreeMap<Int, usize>,
    singletons: BTreeMap<Int, usize>,
}

impl SweepState {
    fn new() -> Self {
        Self {
            heap: BinaryHeap::new(),
            active_mod: None,
            by_res: BTreeMap::new(),
            singletons: BTreeMap::new(),
        }
    }

    fn expire_finished(&mut self, cur_lo: &Bound, pieces: &[LinearPiece]) {
        while let Some(Reverse((hi, old_idx))) = self.heap.peek() {
            if hi < cur_lo {
                let old = *old_idx;
                self.heap.pop();
                let old_cong = &pieces[old].img_cong;
                if old_cong.modulus.is_zero() {
                    if self.singletons.get(&old_cong.residue) == Some(&old) {
                        self.singletons.remove(&old_cong.residue);
                    }
                } else if self.by_res.get(&old_cong.residue) == Some(&old) {
                    self.by_res.remove(&old_cong.residue);
                }
            } else {
                break;
            }
        }
        if self.by_res.is_empty() {
            self.active_mod = None;
        }
    }
}

fn verify_disjoint_images(
    expr: &KeyExpr,
    coord: u32,
    pieces: &[LinearPiece],
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    let mut by_img: Vec<usize> = (0..pieces.len()).collect();
    by_img.sort_by(|&i, &j| cmp_interval_lo(&pieces[i].img_iv, &pieces[j].img_iv));
    let mut state = SweepState::new();

    for idx in by_img {
        let cur = &pieces[idx];
        let cur_lo = cur.img_iv.lo().cloned().unwrap_or(Bound::PosInf);
        let cur_hi = cur.img_iv.hi().cloned().unwrap_or(Bound::NegInf);
        state.expire_finished(&cur_lo, pieces);
        if let Some(early) =
            insert_active_piece(expr, coord, idx, &cur_lo, pieces, domains, &mut state, mode)
        {
            return early;
        }
        state.heap.push(Reverse((cur_hi, idx)));
    }

    InjectivityOutcome::Proven(InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::PiecewiseMonotone {
            branch_count: pieces.len(),
        },
    })
}

fn insert_singleton_piece(
    expr: &KeyExpr,
    coord: u32,
    idx: usize,
    pieces: &[LinearPiece],
    domains: &[KeyDomain],
    state: &mut SweepState,
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    let cur = &pieces[idx];
    let cur_r = &cur.img_cong.residue;
    if let Some(&prev_idx) = state.singletons.get(cur_r) {
        return Some(resolve_piece_overlap(
            expr,
            coord,
            &pieces[prev_idx],
            cur,
            domains,
            mode,
        ));
    }
    if let Some(prev_m) = state.active_mod.as_ref()
        && let Ok(rem) = cur_r.rem_positive(prev_m)
        && let Some(&prev_idx) = state.by_res.get(&rem)
    {
        return Some(resolve_piece_overlap(
            expr,
            coord,
            &pieces[prev_idx],
            cur,
            domains,
            mode,
        ));
    }
    state.singletons.insert(cur_r.clone(), idx);
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal sweep-line helper mutating active congruence cluster in place"
)]
fn insert_active_piece(
    expr: &KeyExpr,
    coord: u32,
    idx: usize,
    cur_lo: &Bound,
    pieces: &[LinearPiece],
    domains: &[KeyDomain],
    state: &mut SweepState,
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    let cur = &pieces[idx];
    let cur_m = &cur.img_cong.modulus;
    let cur_r = &cur.img_cong.residue;
    if cur_m.is_zero() {
        return insert_singleton_piece(expr, coord, idx, pieces, domains, state, mode);
    }
    if let Bound::Finite(lo_val) = cur_lo
        && let Some(&prev_idx) = state.singletons.get(lo_val)
        && cur.img_cong.contains(lo_val)
    {
        return Some(resolve_piece_overlap(
            expr,
            coord,
            &pieces[prev_idx],
            cur,
            domains,
            mode,
        ));
    }
    if let Some(prev_m) = state.active_mod.as_ref() {
        if prev_m == cur_m {
            if let Some(&prev_idx) = state.by_res.get(cur_r) {
                return Some(resolve_piece_overlap(
                    expr,
                    coord,
                    &pieces[prev_idx],
                    cur,
                    domains,
                    mode,
                ));
            }
            state.by_res.insert(cur_r.clone(), idx);
            return None;
        }
        if let Some((_, &prev_idx)) = state.by_res.iter().next() {
            let prev = &pieces[prev_idx];
            if prev
                .img_cong
                .meet(&cur.img_cong, DEFAULT_CRT_MAX_BITS)
                .is_ok_and(|opt| opt.is_some())
            {
                return Some(resolve_piece_overlap(expr, coord, prev, cur, domains, mode));
            }
        }
        return Some(piecewise_refusal(
            "overlapping piecewise branch images use distinct congruence moduli",
            "separate output intervals or align overlapping branches to a shared stride",
        ));
    }
    state.active_mod = Some(cur_m.clone());
    state.by_res.insert(cur_r.clone(), idx);
    None
}

fn resolve_piece_overlap(
    expr: &KeyExpr,
    coord: u32,
    prev: &LinearPiece,
    cur: &LinearPiece,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if mode.wants_collision()
        && let Some((x1, x2)) = find_linear_overlap_witness(prev, cur)
    {
        let mut k1 = default_witness_vec(domains);
        let mut k2 = k1.clone();
        k1[coord as usize] = WitnessVal::Int(x1);
        k2[coord as usize] = WitnessVal::Int(x2);
        if let Some(col) = verify_collision_pair(
            expr,
            k1,
            k2,
            CatalogEntry::StrictMonotone,
            "two piecewise branches map distinct inputs to the same output key",
        ) {
            return InjectivityOutcome::Collision(col);
        }
    }
    piecewise_refusal(
        "piecewise branch output images overlap",
        "shift one branch offset so output ranges are disjoint, or use `.group(...)`",
    )
}

fn extract_univariate_int_linear(expr: &KeyExpr, coord: u32) -> Option<(Int, Int)> {
    match expr {
        KeyExpr::Coord(c) if *c == coord => Some((Int::one(), Int::zero())),
        KeyExpr::ConstInt(n) => Some((Int::zero(), n.clone())),
        KeyExpr::IntLinear { terms, offset } => {
            let mut slope = Int::zero();
            for (c, coeff) in terms {
                if *c == coord {
                    slope = slope.add(coeff);
                } else if !coeff.is_zero() {
                    return None;
                }
            }
            Some((slope, offset.clone()))
        }
        _ => None,
    }
}

fn cmp_interval_lo(a: &Interval, b: &Interval) -> Ordering {
    let a_lo = a.lo().cloned().unwrap_or(Bound::PosInf);
    let b_lo = b.lo().cloned().unwrap_or(Bound::PosInf);
    let a_hi = a.hi().cloned().unwrap_or(Bound::NegInf);
    let b_hi = b.hi().cloned().unwrap_or(Bound::NegInf);
    a_lo.cmp(&b_lo).then(a_hi.cmp(&b_hi))
}

fn find_linear_overlap_witness(p1: &LinearPiece, p2: &LinearPiece) -> Option<(Int, Int)> {
    if p1.a.is_zero() && p2.a.is_zero() {
        let x1 = pick_int_in_domain(&p1.dom);
        let x2 = pick_int_in_domain(&p2.dom);
        return (p1.b == p2.b && x1 != x2).then_some((x1, x2));
    }
    if p1.a.is_zero() {
        return solve_const_vs_linear(p1, p2);
    }
    if p2.a.is_zero() {
        return solve_const_vs_linear(p2, p1).map(|(x2, x1)| (x1, x2));
    }
    let rhs = p2.b.sub(&p1.b);
    let (g, s, t) = egcd(&p1.a, &p2.a.neg());
    if !rhs.mod_floor(&g).unwrap_or(Int::one()).is_zero() {
        return None;
    }
    let scale = rhs.div_floor(&g).unwrap_or(Int::zero());
    let x1_0 = s.mul(&scale);
    let x2_0 = t.mul(&scale);
    let step1 = p2.a.div_floor(&g).unwrap_or(Int::one());
    let step2 = p1.a.div_floor(&g).unwrap_or(Int::one());

    let k_iv = param_interval_for_linear(&x1_0, &step1, p1.dom.interval())
        .meet(&param_interval_for_linear(&x2_0, &step2, p2.dom.interval()));
    let k_val = pick_int_in_interval(&k_iv)?;
    let x1 = x1_0.add(&k_val.mul(&step1));
    let x2 = x2_0.add(&k_val.mul(&step2));
    (x1 != x2 && p1.dom.contains(&x1) && p2.dom.contains(&x2)).then_some((x1, x2))
}

fn solve_const_vs_linear(const_p: &LinearPiece, lin_p: &LinearPiece) -> Option<(Int, Int)> {
    let x1 = pick_int_in_domain(&const_p.dom);
    let diff = const_p.b.sub(&lin_p.b);
    let abs_a = lin_p.a.abs();
    if !diff.rem_positive(&abs_a).unwrap_or(Int::one()).is_zero() {
        return None;
    }
    let x2 = diff.div_floor(&lin_p.a).ok()?;
    (x1 != x2 && lin_p.dom.contains(&x2)).then_some((x1, x2))
}

fn param_interval_for_linear(x0: &Int, step: &Int, dom: &Interval) -> Interval {
    let shifted = dom.sub(&Interval::singleton(x0.clone()));
    let lo = shifted.lo().cloned().unwrap_or(Bound::NegInf);
    let hi = shifted.hi().cloned().unwrap_or(Bound::PosInf);
    let (new_lo, new_hi) = if step.is_positive() {
        (div_bound_ceil(lo, step), div_bound_floor(hi, step))
    } else {
        let neg_s = step.neg();
        (
            div_bound_ceil(neg_bound(hi), &neg_s),
            div_bound_floor(neg_bound(lo), &neg_s),
        )
    };
    Interval::closed(new_lo, new_hi)
}

fn neg_bound(b: Bound) -> Bound {
    match b {
        Bound::NegInf => Bound::PosInf,
        Bound::PosInf => Bound::NegInf,
        Bound::Finite(v) => Bound::Finite(v.neg()),
    }
}

fn div_bound_ceil(b: Bound, d: &Int) -> Bound {
    match b {
        Bound::Finite(v) => Bound::Finite(ceil_div(&v, d).unwrap_or(v)),
        other => other,
    }
}

fn div_bound_floor(b: Bound, d: &Int) -> Bound {
    match b {
        Bound::Finite(v) => Bound::Finite(v.div_floor(d).unwrap_or(v)),
        other => other,
    }
}

fn pick_int_in_interval(iv: &Interval) -> Option<Int> {
    if iv.is_empty() {
        return None;
    }
    Some(match (iv.lo(), iv.hi()) {
        (Some(Bound::Finite(lo)), _) => lo.clone(),
        (_, Some(Bound::Finite(hi))) => hi.clone(),
        _ => Int::zero(),
    })
}

fn pick_two_ints_in_int_domain(id: &IntDomain) -> Option<(Int, Int)> {
    if let Some(set) = id.finite_set() {
        let mut it = set.iter();
        if let (Some(a), Some(b)) = (it.next(), it.next()) {
            return Some((a.clone(), b.clone()));
        }
        return None;
    }
    let m = &id.congruence().modulus;
    let a = pick_int_in_domain(id);
    let b = a.add(m);
    if id.contains(&b) {
        return Some((a, b));
    }
    let c = a.sub(m);
    id.contains(&c).then_some((c, a))
}

fn piecewise_refusal(reason: &str, hint: &'static str) -> InjectivityOutcome {
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::StrictMonotone,
        domain_refusal: None,
        reason: reason.to_string(),
        repair_hint: hint,
    })
}
