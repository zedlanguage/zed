//! Polarity-propagating overflow witness construction, diagnostic builder, and
//! topological DAG compaction for `zed-check::quant` (`design/04-05 §5`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_hash::FastHashMap;
use zed_num::Rat;
use zed_span::Span;
use zed_types::quant::FixedSpec;

use super::E_FIXED_OVERFLOW;
use super::fixed_check::FixedExpr;

/// Iteratively back-propagates extremum polarity (`want_max`) from `root_idx` down to
/// `FixedExpr::Input` leaves in `O(|V|)` to construct a genuine overflowing witness.
pub(super) fn build_corner_witness(
    nodes: &[FixedExpr],
    bounds: &[(Rat, Rat)],
    root_idx: usize,
    want_max: bool,
) -> Vec<(String, Rat)> {
    let mut visited = vec![0u8; bounds.len()];
    let mut chosen: FastHashMap<usize, Rat> = FastHashMap::default();
    let mut work = vec![(root_idx, want_max)];
    while let Some((idx, max_dir)) = work.pop() {
        let bit = if max_dir { 2u8 } else { 1u8 };
        if idx >= bounds.len() || (visited[idx] & bit) != 0 {
            continue;
        }
        visited[idx] |= bit;
        propagate_witness_step(&nodes[idx], bounds, idx, max_dir, &mut chosen, &mut work);
    }
    let mut out = Vec::new();
    for (idx, node) in nodes.iter().enumerate() {
        if let FixedExpr::Input { name, .. } = node
            && let Some(val) = chosen.get(&idx)
        {
            out.push((name.clone(), val.clone()));
        }
    }
    out
}

fn propagate_witness_step(
    node: &FixedExpr,
    bounds: &[(Rat, Rat)],
    idx: usize,
    max_dir: bool,
    chosen: &mut FastHashMap<usize, Rat>,
    work: &mut Vec<(usize, bool)>,
) {
    match node {
        FixedExpr::Input { lo, hi, .. } => {
            chosen
                .entry(idx)
                .or_insert_with(|| if max_dir { hi.clone() } else { lo.clone() });
        }
        FixedExpr::Const(_) => {}
        FixedExpr::Neg(a) => work.push((*a as usize, !max_dir)),
        FixedExpr::Abs(a) => {
            let (al, ah) = &bounds[*a as usize];
            if max_dir {
                work.push((*a as usize, ah.abs() >= al.abs()));
            } else if !al.is_negative() {
                work.push((*a as usize, false));
            } else if !ah.is_positive() {
                work.push((*a as usize, true));
            }
        }
        FixedExpr::Add(a, b) => {
            work.push((*b as usize, max_dir));
            work.push((*a as usize, max_dir));
        }
        FixedExpr::Sub(a, b) => {
            work.push((*b as usize, !max_dir));
            work.push((*a as usize, max_dir));
        }
        FixedExpr::Mul(a, b) => {
            let (da, db) = pick_mul_corner(&bounds[*a as usize], &bounds[*b as usize], max_dir);
            work.push((*b as usize, db));
            work.push((*a as usize, da));
        }
        FixedExpr::Min(a, b) | FixedExpr::Max(a, b) | FixedExpr::Join(a, b) => {
            propagate_select_witness(node, bounds, *a as usize, *b as usize, max_dir, work);
        }
        FixedExpr::Rescale { src, .. } => work.push((*src as usize, max_dir)),
    }
}

fn propagate_select_witness(
    node: &FixedExpr,
    bounds: &[(Rat, Rat)],
    a: usize,
    b: usize,
    max_dir: bool,
    work: &mut Vec<(usize, bool)>,
) {
    match node {
        FixedExpr::Min(_, _) => {
            if max_dir {
                work.push((b, true));
                work.push((a, true));
            } else if bounds[a].0 <= bounds[b].0 {
                work.push((a, false));
            } else {
                work.push((b, false));
            }
        }
        FixedExpr::Max(_, _) => {
            if max_dir {
                if bounds[a].1 >= bounds[b].1 {
                    work.push((a, true));
                } else {
                    work.push((b, true));
                }
            } else {
                work.push((b, false));
                work.push((a, false));
            }
        }
        FixedExpr::Join(_, _) => {
            if max_dir {
                if bounds[a].1 >= bounds[b].1 {
                    work.push((a, true));
                } else {
                    work.push((b, true));
                }
            } else if bounds[a].0 <= bounds[b].0 {
                work.push((a, false));
            } else {
                work.push((b, false));
            }
        }
        _ => {}
    }
}

fn pick_mul_corner((al, ah): &(Rat, Rat), (bl, bh): &(Rat, Rat), max_dir: bool) -> (bool, bool) {
    let corners = [
        (false, false, al.mul(bl)),
        (false, true, al.mul(bh)),
        (true, false, ah.mul(bl)),
        (true, true, ah.mul(bh)),
    ];
    let mut best = (corners[0].0, corners[0].1, &corners[0].2);
    for (da, db, v) in &corners[1..] {
        let better = if max_dir { v > best.2 } else { v < best.2 };
        if better {
            best = (*da, *db, v);
        }
    }
    (best.0, best.1)
}

pub(super) fn diag_fixed_overflow(
    span: Span,
    target: FixedSpec,
    required_int_bits: u16,
    out_lo: &Rat,
    out_hi: &Rat,
    witness: &[(String, Rat)],
) -> DiagDoc {
    let name = if target.signed { "Fixed" } else { "UFixed" };
    let mut doc = DiagDoc::error(
        E_FIXED_OVERFLOW,
        span,
        format!(
            "fixed-point overflow in `{target}`: derived range [{out_lo}, {out_hi}] exceeds [{}, {}] (requires `intBits: {required_int_bits}`)",
            target.min_rat(),
            target.max_rat(),
        ),
    )
    .with_note("`zed-domains` derives exact worst-case integer bits for every fixed-point node (`design/04-05 §5`)");
    if !witness.is_empty() {
        let pts: Vec<String> = witness.iter().map(|(k, v)| format!("{k} = {v}")).collect();
        doc = doc.with_note(format!("overflow witness: {}", pts.join(", ")));
    }
    let widened = format!(
        "{name}(intBits: {required_int_bits}, fracBits: {})",
        target.frac_bits
    );
    doc.with_repair(
        RepairOption::single(
            span,
            widened.clone(),
            format!("widen container to `{widened}`"),
        )
        .with_safety(RepairSafety::ApiChanging),
    )
}

/// Extracts the reachable sub-DAG ending at `root` in strict topological order (`O(|V|)`).
pub(super) fn compact_fixed_dag(nodes: &[FixedExpr], root: u32) -> Option<Vec<FixedExpr>> {
    let root_i = root as usize;
    if root_i >= nodes.len() {
        return None;
    }
    let mut keep = vec![false; root_i + 1];
    let mut work = vec![root_i];
    while let Some(i) = work.pop() {
        if i > root_i || keep[i] {
            continue;
        }
        keep[i] = true;
        push_node_children(&nodes[i], &mut work);
    }
    let mut remap = vec![0u32; root_i + 1];
    let mut out = Vec::new();
    for i in 0..=root_i {
        if !keep[i] {
            continue;
        }
        remap[i] = u32::try_from(out.len()).ok()?;
        out.push(remap_node(&nodes[i], &remap));
    }
    Some(out)
}

fn push_node_children(node: &FixedExpr, work: &mut Vec<usize>) {
    match node {
        FixedExpr::Input { .. } | FixedExpr::Const(_) => {}
        FixedExpr::Neg(a) | FixedExpr::Abs(a) | FixedExpr::Rescale { src: a, .. } => {
            work.push(*a as usize);
        }
        FixedExpr::Add(a, b)
        | FixedExpr::Sub(a, b)
        | FixedExpr::Mul(a, b)
        | FixedExpr::Min(a, b)
        | FixedExpr::Max(a, b)
        | FixedExpr::Join(a, b) => {
            work.push(*a as usize);
            work.push(*b as usize);
        }
    }
}

fn remap_node(node: &FixedExpr, remap: &[u32]) -> FixedExpr {
    match node {
        FixedExpr::Input { .. } | FixedExpr::Const(_) => node.clone(),
        FixedExpr::Neg(a) => FixedExpr::Neg(remap[*a as usize]),
        FixedExpr::Abs(a) => FixedExpr::Abs(remap[*a as usize]),
        FixedExpr::Add(a, b) => FixedExpr::Add(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Sub(a, b) => FixedExpr::Sub(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Mul(a, b) => FixedExpr::Mul(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Min(a, b) => FixedExpr::Min(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Max(a, b) => FixedExpr::Max(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Join(a, b) => FixedExpr::Join(remap[*a as usize], remap[*b as usize]),
        FixedExpr::Rescale { src, dst } => FixedExpr::Rescale {
            src: remap[*src as usize],
            dst: *dst,
        },
    }
}
