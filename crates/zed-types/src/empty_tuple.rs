//! Iterative Cartesian tuple emptiness solver (`TupleWorkState`) with exact
//! arity partitioning, `TypeId` pre-filtering, coordinate factoring, batched
//! single-axis unit propagation, the 2-oblique-box theorem, and deterministic
//! structural refusal on coupled multi-box covers.

use zed_hash::{FastHashMap, FastHashSet};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::empty::EmptyGoal;
use crate::error::TypeRefusal;

/// Narrowed positive tuple coordinate `(⋂ pos) \ (⋃ neg)` held without mutating
/// [`TypeArena`].
#[derive(Clone, Debug)]
pub(crate) struct CoordSpec {
    pub pos: Vec<TypeId>,
    pub neg: Vec<TypeId>,
}

/// Negative tuple box whose `r`-th coordinate is a union of `TypeId`s (allowing
/// exact coordinate factoring without arena mutation).
#[derive(Clone, Debug)]
pub(crate) struct NegBox {
    pub coords: Vec<Vec<TypeId>>,
}

/// Explicit state machine for deciding `(T_0, ..., T_{k-1}) \ (⋃_j B_j) == ∅`.
#[derive(Clone, Debug)]
pub(crate) struct TupleWorkState {
    arity: usize,
    coords: Vec<CoordSpec>,
    boxes: Vec<NegBox>,
    phase: TuplePhase,
}

impl TupleWorkState {
    /// Constructs a tuple-cover work state directly from parameter coordinates
    /// and negative boxes (reused by multi-arrow domain coverage checks).
    #[must_use]
    pub(crate) fn new_for_params(arity: usize, coords: Vec<CoordSpec>, boxes: Vec<NegBox>) -> Self {
        Self {
            arity,
            coords,
            boxes,
            phase: TuplePhase::Start,
        }
    }
}

#[derive(Clone, Debug)]
struct ClassifyCtx {
    box_idx: usize,
    coord_idx: usize,
    splits: Vec<usize>,
    next_boxes: Vec<NegBox>,
    unit_negs: Vec<Vec<TypeId>>,
    unit_applied: bool,
}

#[derive(Clone, Debug)]
enum TuplePhase {
    Start,
    CheckCoordEmpty { coord_idx: usize },
    ClassifyStart,
    ClassifyAwaitCover(ClassifyCtx),
    ClassifyAwaitDisjoint(ClassifyCtx),
    CheckProjection { coord_idx: usize },
}

/// Schedules emptiness checks for a tuple [`CompoundClause`], returning `false`
/// immediately if proven non-empty in `O(1)`.
pub(crate) fn schedule_tuple_clause(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
    neg: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) -> bool {
    if pos_conj.is_empty() && pos_disj.is_empty() {
        return false;
    }
    let mut neg_set = FastHashSet::default();
    let mut neg_by_arity: FastHashMap<usize, Vec<TypeId>> = FastHashMap::default();
    for &n in neg {
        neg_set.insert(n);
        if let Some(TypeNode::Tuple(elems)) = arena.get(n) {
            neg_by_arity.entry(elems.len()).or_default().push(n);
        }
    }
    if !pos_conj.is_empty() {
        return schedule_tuple_conj(arena, pos_conj, &neg_by_arity, out);
    }
    for &p in pos_disj {
        if neg_set.contains(&p) {
            continue;
        }
        let Some(TypeNode::Tuple(elems)) = arena.get(p) else {
            continue;
        };
        let arity = elems.len();
        let neg_k = neg_by_arity.get(&arity).map_or(&[][..], Vec::as_slice);
        let coords = elems
            .iter()
            .map(|&e| CoordSpec {
                pos: vec![e],
                neg: Vec::new(),
            })
            .collect();
        schedule_single_tuple(arena, arity, coords, neg_k, out);
    }
    true
}

fn schedule_tuple_conj(
    arena: &TypeArena,
    pos_conj: &[TypeId],
    neg_by_arity: &FastHashMap<usize, Vec<TypeId>>,
    out: &mut Vec<EmptyGoal>,
) -> bool {
    let mut arity: Option<usize> = None;
    let mut coords: Vec<CoordSpec> = Vec::new();
    for &p in pos_conj {
        let Some(TypeNode::Tuple(elems)) = arena.get(p) else {
            return true;
        };
        match arity {
            None => {
                arity = Some(elems.len());
                coords = elems
                    .iter()
                    .map(|&e| CoordSpec {
                        pos: vec![e],
                        neg: Vec::new(),
                    })
                    .collect();
            }
            Some(k) if k != elems.len() => return true,
            Some(_) => {
                for (slot, &e) in coords.iter_mut().zip(elems.iter()) {
                    slot.pos.push(e);
                }
            }
        }
    }
    if let Some(k) = arity {
        let neg_k = neg_by_arity.get(&k).map_or(&[][..], Vec::as_slice);
        schedule_single_tuple(arena, k, coords, neg_k, out);
    }
    true
}

fn schedule_single_tuple(
    arena: &TypeArena,
    arity: usize,
    coords: Vec<CoordSpec>,
    neg_k: &[TypeId],
    out: &mut Vec<EmptyGoal>,
) {
    let boxes = neg_k
        .iter()
        .filter_map(|&n| match arena.get(n) {
            Some(TypeNode::Tuple(elems)) if elems.len() == arity => Some(NegBox {
                coords: elems.iter().map(|&e| vec![e]).collect(),
            }),
            _ => None,
        })
        .collect();
    out.push(EmptyGoal::TupleWork(Box::new(
        TupleWorkState::new_for_params(arity, coords, boxes),
    )));
}

/// Executes one non-recursive step of [`TupleWorkState`].
pub(crate) fn step_tuple_work(
    arena: &TypeArena,
    mut state: TupleWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    let phase = std::mem::replace(&mut state.phase, TuplePhase::Start);
    match phase {
        TuplePhase::Start => step_start(state, stack, vals),
        TuplePhase::CheckCoordEmpty { coord_idx } => {
            step_check_coord_empty(state, coord_idx, stack, vals)
        }
        TuplePhase::ClassifyStart => {
            factor_boxes(&mut state.boxes, state.arity);
            let ctx = ClassifyCtx {
                box_idx: 0,
                coord_idx: 0,
                splits: Vec::new(),
                next_boxes: Vec::new(),
                unit_negs: vec![Vec::new(); state.arity],
                unit_applied: false,
            };
            advance_classify(arena, state, ctx, stack, vals)
        }
        TuplePhase::ClassifyAwaitCover(mut ctx) => {
            let covers = vals.pop().unwrap_or(false);
            if covers {
                ctx.coord_idx += 1;
                return advance_classify(arena, state, ctx, stack, vals);
            }
            let dis_goal = coord_disjoint_goal(
                arena,
                &state.coords[ctx.coord_idx],
                &state.boxes[ctx.box_idx].coords[ctx.coord_idx],
            );
            state.phase = TuplePhase::ClassifyAwaitDisjoint(ctx);
            stack.push(EmptyGoal::TupleWork(Box::new(state)));
            stack.push(dis_goal);
            Ok(())
        }
        TuplePhase::ClassifyAwaitDisjoint(mut ctx) => {
            let disjoint = vals.pop().unwrap_or(false);
            if disjoint {
                ctx.box_idx += 1;
                ctx.coord_idx = 0;
                ctx.splits.clear();
            } else {
                ctx.splits.push(ctx.coord_idx);
                ctx.coord_idx += 1;
            }
            advance_classify(arena, state, ctx, stack, vals)
        }
        TuplePhase::CheckProjection { coord_idx } => {
            step_check_projection(state, coord_idx, stack, vals)
        }
    }
}

fn step_start(
    mut state: TupleWorkState,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    factor_boxes(&mut state.boxes, state.arity);
    if state.arity == 0 {
        vals.push(!state.boxes.is_empty());
        return Ok(());
    }
    state.phase = TuplePhase::CheckCoordEmpty { coord_idx: 0 };
    let goal = coord_empty_goal(&state.coords[0]);
    stack.push(EmptyGoal::TupleWork(Box::new(state)));
    stack.push(goal);
    Ok(())
}

fn step_check_coord_empty(
    mut state: TupleWorkState,
    coord_idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if vals.pop().unwrap_or(false) {
        vals.push(true);
        return Ok(());
    }
    let next_r = coord_idx + 1;
    if next_r < state.arity {
        state.phase = TuplePhase::CheckCoordEmpty { coord_idx: next_r };
        let goal = coord_empty_goal(&state.coords[next_r]);
        stack.push(EmptyGoal::TupleWork(Box::new(state)));
        stack.push(goal);
        return Ok(());
    }
    if state.boxes.is_empty() {
        vals.push(false);
        return Ok(());
    }
    state.phase = TuplePhase::ClassifyStart;
    stack.push(EmptyGoal::TupleWork(Box::new(state)));
    Ok(())
}

fn step_check_projection(
    mut state: TupleWorkState,
    coord_idx: usize,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if !vals.pop().unwrap_or(false) {
        vals.push(false);
        return Ok(());
    }
    let next_r = coord_idx + 1;
    if next_r < state.arity {
        let goal = coord_projection_goal(&state.coords[next_r], &state.boxes, next_r);
        state.phase = TuplePhase::CheckProjection { coord_idx: next_r };
        stack.push(EmptyGoal::TupleWork(Box::new(state)));
        stack.push(goal);
        return Ok(());
    }
    Err(TypeRefusal::coupled_tuple_cover(
        state.arity,
        state.boxes.len(),
    ))
}

fn advance_classify(
    arena: &TypeArena,
    mut state: TupleWorkState,
    mut ctx: ClassifyCtx,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    loop {
        if ctx.box_idx >= state.boxes.len() {
            return finish_classify_round(state, ctx, stack, vals);
        }
        if ctx.coord_idx >= state.arity {
            match ctx.splits.as_slice() {
                [] => {
                    vals.push(true);
                    return Ok(());
                }
                [only_r] => {
                    ctx.unit_negs[*only_r]
                        .extend(state.boxes[ctx.box_idx].coords[*only_r].iter().copied());
                    ctx.unit_applied = true;
                }
                _ => ctx.next_boxes.push(state.boxes[ctx.box_idx].clone()),
            }
            ctx.box_idx += 1;
            ctx.coord_idx = 0;
            ctx.splits.clear();
            continue;
        }
        let coord = &state.coords[ctx.coord_idx];
        let box_c = &state.boxes[ctx.box_idx].coords[ctx.coord_idx];
        if fast_coord_covers(arena, coord, box_c) {
            ctx.coord_idx += 1;
            continue;
        }
        if fast_coord_disjoint(arena, coord, box_c) {
            ctx.box_idx += 1;
            ctx.coord_idx = 0;
            ctx.splits.clear();
            continue;
        }
        let goal = coord_covers_goal(coord, box_c);
        state.phase = TuplePhase::ClassifyAwaitCover(ctx);
        stack.push(EmptyGoal::TupleWork(Box::new(state)));
        stack.push(goal);
        return Ok(());
    }
}

fn finish_classify_round(
    mut state: TupleWorkState,
    ctx: ClassifyCtx,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    state.boxes = ctx.next_boxes;
    if ctx.unit_applied {
        for (coord, negs) in state.coords.iter_mut().zip(ctx.unit_negs) {
            if !negs.is_empty() {
                coord.neg.extend(negs);
                coord.neg.sort_unstable();
                coord.neg.dedup();
            }
        }
        state.phase = TuplePhase::CheckCoordEmpty { coord_idx: 0 };
        let goal = coord_empty_goal(&state.coords[0]);
        stack.push(EmptyGoal::TupleWork(Box::new(state)));
        stack.push(goal);
        return Ok(());
    }
    // Theorem: <= 2 remaining boxes each having >= 2 splitting coordinates
    // can never cover a non-empty Cartesian product (pick r* != s -> witness).
    if state.boxes.len() <= 2 {
        vals.push(false);
        return Ok(());
    }
    let goal = coord_projection_goal(&state.coords[0], &state.boxes, 0);
    state.phase = TuplePhase::CheckProjection { coord_idx: 0 };
    stack.push(EmptyGoal::TupleWork(Box::new(state)));
    stack.push(goal);
    Ok(())
}

fn factor_boxes(boxes: &mut Vec<NegBox>, arity: usize) {
    if boxes.len() <= 1 || arity == 0 {
        return;
    }
    for b in boxes.iter_mut() {
        for c in &mut b.coords {
            c.sort_unstable();
            c.dedup();
        }
    }
    let mut changed = true;
    while changed && boxes.len() > 1 {
        changed = false;
        for varying in 0..arity {
            let before = boxes.len();
            factor_along_coord(boxes, arity, varying);
            if boxes.len() < before {
                changed = true;
            }
        }
    }
}

fn factor_along_coord(boxes: &mut Vec<NegBox>, arity: usize, varying: usize) {
    let mut groups: FastHashMap<Vec<Vec<TypeId>>, usize> = FastHashMap::default();
    let mut out: Vec<NegBox> = Vec::with_capacity(boxes.len());
    for b in boxes.drain(..) {
        let mut key = Vec::with_capacity(arity - 1);
        for (idx, c) in b.coords.iter().enumerate() {
            if idx != varying {
                key.push(c.clone());
            }
        }
        if let Some(&slot) = groups.get(&key) {
            out[slot].coords[varying].extend(b.coords[varying].iter().copied());
            out[slot].coords[varying].sort_unstable();
            out[slot].coords[varying].dedup();
        } else {
            let slot = out.len();
            groups.insert(key, slot);
            out.push(b);
        }
    }
    *boxes = out;
}

fn fast_coord_covers(arena: &TypeArena, coord: &CoordSpec, box_union: &[TypeId]) -> bool {
    box_union.contains(&arena.any) || coord.pos.iter().any(|p| box_union.contains(p))
}

fn fast_coord_disjoint(arena: &TypeArena, coord: &CoordSpec, box_union: &[TypeId]) -> bool {
    let pos_mask = coord
        .pos
        .iter()
        .fold(CarrierMask::ALL, |acc, &p| acc.inter(arena.carriers(p)));
    box_union
        .iter()
        .all(|&b| !pos_mask.intersects(arena.carriers(b)))
}

fn coord_empty_goal(coord: &CoordSpec) -> EmptyGoal {
    if coord.pos.len() == 1 && coord.neg.is_empty() {
        EmptyGoal::EmptyType(coord.pos[0])
    } else {
        EmptyGoal::ConjDiff {
            pos: coord.pos.clone(),
            neg: coord.neg.clone(),
        }
    }
}

fn coord_covers_goal(coord: &CoordSpec, box_union: &[TypeId]) -> EmptyGoal {
    if coord.pos.len() == 1 && coord.neg.is_empty() && box_union.len() == 1 {
        return EmptyGoal::Subtype(coord.pos[0], box_union[0]);
    }
    let mut neg = coord.neg.clone();
    neg.extend(box_union.iter().copied());
    EmptyGoal::ConjDiff {
        pos: coord.pos.clone(),
        neg,
    }
}

fn coord_disjoint_goal(arena: &TypeArena, coord: &CoordSpec, box_union: &[TypeId]) -> EmptyGoal {
    let mut pending: Vec<EmptyGoal> = Vec::with_capacity(box_union.len());
    for &b in box_union {
        if b == arena.never {
            continue;
        }
        let mut pos = Vec::with_capacity(coord.pos.len() + 1);
        pos.extend(coord.pos.iter().copied());
        pos.push(b);
        pending.push(EmptyGoal::ConjDiff {
            pos,
            neg: coord.neg.clone(),
        });
    }
    pending.reverse();
    EmptyGoal::All {
        pending,
        memo: None,
    }
}

fn coord_projection_goal(coord: &CoordSpec, boxes: &[NegBox], r: usize) -> EmptyGoal {
    let mut neg = coord.neg.clone();
    for b in boxes {
        neg.extend(b.coords[r].iter().copied());
    }
    neg.sort_unstable();
    neg.dedup();
    EmptyGoal::ConjDiff {
        pos: coord.pos.clone(),
        neg,
    }
}
