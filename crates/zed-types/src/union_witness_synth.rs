//! Iterative concrete witness synthesis worklist (`zero native recursion`)
//! for scalars, payload atoms, tuples, and structural records.

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId};
use crate::dnf::{Dnf, normalize_dnf};
use crate::empty::EmptyEngine;
use crate::error::TypeRefusal;
use crate::union::payload_expr_to_ty;
use crate::union_witness::{TypeWitness, WitnessHints};
use crate::union_witness_compound::{
    CompoundCandidate, NextBoxMode, collect_compound_candidates, expand_coord_at,
    reduce_unit_boxes, witness_to_exact_type,
};
use crate::union_witness_scalar::synth_scalar_witness;

#[derive(Clone)]
struct CoordState {
    field_names: Option<Vec<SymId>>,
    coords: Vec<TypeId>,
    boxes: Vec<Vec<TypeId>>,
    coord_idx: usize,
    chosen: Vec<TypeWitness>,
    active_boxes: Vec<usize>,
}

enum SynthFrame {
    EvalType(TypeId),
    LeaveMu(TypeId),
    TryPayloads {
        rest: Vec<(SymId, TypeId)>,
        fallback: Vec<CompoundCandidate>,
        orig_ty: TypeId,
    },
    AfterPayload {
        tag: SymId,
        rest: Vec<(SymId, TypeId)>,
        fallback: Vec<CompoundCandidate>,
        orig_ty: TypeId,
    },
    TryCompounds {
        rest: Vec<CompoundCandidate>,
        orig_ty: TypeId,
    },
    AfterCompoundTry {
        rest: Vec<CompoundCandidate>,
        orig_ty: TypeId,
    },
    StepCoords(Box<CoordState>),
    TryCoordAlts {
        state: Box<CoordState>,
        rest: Vec<(TypeId, NextBoxMode)>,
    },
    AfterCoordPick {
        state: Box<CoordState>,
        mode: NextBoxMode,
    },
    AfterCoordBranch {
        state: Box<CoordState>,
        rest: Vec<(TypeId, NextBoxMode)>,
    },
}

const MAX_COORD_BRANCHES: usize = 256;

pub(crate) fn synth_witness_iter(
    arena: &mut TypeArena,
    interner: &Interner,
    root_ty: TypeId,
    hints: &WitnessHints<'_>,
) -> Result<Option<TypeWitness>, TypeRefusal> {
    let mut work = vec![SynthFrame::EvalType(root_ty)];
    let mut results: Vec<Option<TypeWitness>> = Vec::new();
    let mut active_mu: FastHashSet<TypeId> = FastHashSet::default();
    let mut branch_budget = MAX_COORD_BRANCHES;
    while let Some(frame) = work.pop() {
        match frame {
            SynthFrame::EvalType(ty) => {
                step_eval_type(
                    arena,
                    interner,
                    ty,
                    hints,
                    &mut active_mu,
                    &mut work,
                    &mut results,
                )?;
            }
            SynthFrame::LeaveMu(ty) => {
                active_mu.remove(&ty);
            }
            other => step_frame(arena, other, &mut branch_budget, &mut work, &mut results)?,
        }
    }
    Ok(results.pop().flatten())
}

fn step_frame(
    arena: &mut TypeArena,
    frame: SynthFrame,
    branch_budget: &mut usize,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    match frame {
        SynthFrame::TryPayloads {
            mut rest,
            fallback,
            orig_ty,
        } => {
            if let Some((tag, pty)) = rest.pop() {
                work.push(SynthFrame::AfterPayload {
                    tag,
                    rest,
                    fallback,
                    orig_ty,
                });
                work.push(SynthFrame::EvalType(pty));
            } else {
                work.push(SynthFrame::TryCompounds {
                    rest: fallback,
                    orig_ty,
                });
            }
            Ok(())
        }
        SynthFrame::AfterPayload {
            tag,
            rest,
            fallback,
            orig_ty,
        } => {
            if let Some(pw) = results.pop().flatten() {
                results.push(Some(TypeWitness::Atom {
                    name: tag,
                    payload: Some(Box::new(pw)),
                }));
            } else {
                work.push(SynthFrame::TryPayloads {
                    rest,
                    fallback,
                    orig_ty,
                });
            }
            Ok(())
        }
        other => step_compound_frame(arena, other, branch_budget, work, results),
    }
}

fn step_compound_frame(
    arena: &mut TypeArena,
    frame: SynthFrame,
    branch_budget: &mut usize,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    match frame {
        SynthFrame::TryCompounds { mut rest, orig_ty } => {
            if let Some(cand) = rest.pop() {
                work.push(SynthFrame::AfterCompoundTry { rest, orig_ty });
                push_compound_candidate(arena, cand, work, results)?;
            } else {
                let mut engine = EmptyEngine::new(arena);
                let res = (!engine.is_empty(orig_ty)?).then_some(TypeWitness::TypedWild(orig_ty));
                results.push(res);
            }
            Ok(())
        }
        SynthFrame::AfterCompoundTry { rest, orig_ty } => {
            if let Some(w) = results.pop().flatten() {
                results.push(Some(w));
            } else {
                work.push(SynthFrame::TryCompounds { rest, orig_ty });
            }
            Ok(())
        }
        SynthFrame::StepCoords(st) => step_coords(arena, *st, branch_budget, work, results),
        SynthFrame::TryCoordAlts { state, mut rest } => {
            let Some((cand_ty, mode)) = rest.pop() else {
                results.push(None);
                return Ok(());
            };
            if !rest.is_empty() {
                work.push(SynthFrame::AfterCoordBranch {
                    state: state.clone(),
                    rest,
                });
            }
            work.push(SynthFrame::AfterCoordPick { state, mode });
            work.push(SynthFrame::EvalType(cand_ty));
            Ok(())
        }
        SynthFrame::AfterCoordPick { state, mode } => {
            after_coord_pick(arena, *state, mode, work, results)
        }
        SynthFrame::AfterCoordBranch { state, rest } => {
            if let Some(full) = results.pop().flatten() {
                results.push(Some(full));
            } else {
                work.push(SynthFrame::TryCoordAlts { state, rest });
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn step_eval_type(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    hints: &WitnessHints<'_>,
    active_mu: &mut FastHashSet<TypeId>,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    if ty == arena.never {
        results.push(None);
        return Ok(());
    }
    if arena.contains_mu(ty) {
        if !active_mu.insert(ty) {
            results.push(None);
            return Ok(());
        }
        work.push(SynthFrame::LeaveMu(ty));
        if EmptyEngine::new(arena).is_empty(ty)? {
            results.push(None);
            return Ok(());
        }
    }
    let dnf = normalize_dnf(arena, ty)?;
    if let Some(w) = synth_scalar_witness(&dnf, interner, hints)? {
        results.push(Some(w));
        return Ok(());
    }
    if let Some(w) = synth_simple_atom(&dnf, interner) {
        results.push(Some(w));
        return Ok(());
    }
    let mut payloads = collect_atom_payloads(arena, interner, &dnf);
    payloads.reverse();
    let mut compounds = collect_compound_candidates(arena, interner, &dnf);
    compounds.reverse();
    work.push(SynthFrame::TryPayloads {
        rest: payloads,
        fallback: compounds,
        orig_ty: ty,
    });
    Ok(())
}

fn synth_simple_atom(dnf: &Dnf, interner: &Interner) -> Option<TypeWitness> {
    if dnf.atoms.cofinite {
        return Some(TypeWitness::AnyAtom);
    }
    let mut bare: Vec<SymId> = dnf.atoms.bare.iter().copied().collect();
    bare.sort_unstable_by(|a, b| interner.resolve(*a).cmp(&interner.resolve(*b)));
    bare.first().map(|&name| TypeWitness::Atom {
        name,
        payload: None,
    })
}

fn collect_atom_payloads(
    arena: &mut TypeArena,
    interner: &Interner,
    dnf: &Dnf,
) -> Vec<(SymId, TypeId)> {
    let mut payloads = dnf.atoms.sorted_payloads();
    payloads.sort_by(|(a, _), (b, _)| interner.resolve(*a).cmp(&interner.resolve(*b)));
    payloads
        .into_iter()
        .map(|(tag, pe)| (tag, payload_expr_to_ty(arena, &pe)))
        .collect()
}

fn push_compound_candidate(
    arena: &mut TypeArena,
    cand: CompoundCandidate,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    match cand {
        CompoundCandidate::Immediate(w) => results.push(Some(w)),
        CompoundCandidate::Coords {
            field_names,
            coords,
            boxes,
        } => {
            if coords.is_empty() {
                let res = (boxes.is_empty() && field_names.is_some())
                    .then(|| TypeWitness::Record(Vec::new()));
                results.push(res);
                return Ok(());
            }
            let Some((coords, boxes)) = reduce_unit_boxes(arena, coords, boxes)? else {
                results.push(None);
                return Ok(());
            };
            if boxes.is_empty() {
                work.push(SynthFrame::StepCoords(Box::new(CoordState {
                    field_names,
                    coords,
                    boxes,
                    coord_idx: 0,
                    chosen: Vec::new(),
                    active_boxes: Vec::new(),
                })));
                return Ok(());
            }
            if let Some(axis_idx) = find_single_falsifying_axis(arena, &coords, &boxes)? {
                let mut narrowed = coords;
                let neg_union = arena.union(boxes.iter().map(|b| b[axis_idx]));
                narrowed[axis_idx] = arena.diff(narrowed[axis_idx], neg_union);
                work.push(SynthFrame::StepCoords(Box::new(CoordState {
                    field_names,
                    coords: narrowed,
                    boxes: Vec::new(),
                    coord_idx: 0,
                    chosen: Vec::new(),
                    active_boxes: Vec::new(),
                })));
                return Ok(());
            }
            let active: Vec<usize> = (0..boxes.len()).collect();
            work.push(SynthFrame::StepCoords(Box::new(CoordState {
                field_names,
                coords,
                boxes,
                coord_idx: 0,
                chosen: Vec::new(),
                active_boxes: active,
            })));
        }
    }
    Ok(())
}

fn find_single_falsifying_axis(
    arena: &mut TypeArena,
    coords: &[TypeId],
    boxes: &[Vec<TypeId>],
) -> Result<Option<usize>, TypeRefusal> {
    for (c, &base_ty) in coords.iter().enumerate() {
        let neg_union = arena.union(boxes.iter().map(|b| b[c]));
        let outside = arena.diff(base_ty, neg_union);
        if outside == arena.never {
            continue;
        }
        let mut engine = EmptyEngine::new(arena);
        if !engine.is_empty(outside)? {
            return Ok(Some(c));
        }
    }
    Ok(None)
}

fn step_coords(
    arena: &mut TypeArena,
    st: CoordState,
    branch_budget: &mut usize,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    if st.coord_idx == st.coords.len() {
        let res = st.active_boxes.is_empty().then(|| match st.field_names {
            Some(names) => TypeWitness::Record(names.into_iter().zip(st.chosen).collect()),
            None => TypeWitness::Tuple(st.chosen),
        });
        results.push(res);
        return Ok(());
    }
    if st.active_boxes.is_empty() {
        let ty = st.coords[st.coord_idx];
        work.push(SynthFrame::AfterCoordPick {
            state: Box::new(st),
            mode: NextBoxMode::ClearAll,
        });
        work.push(SynthFrame::EvalType(ty));
        return Ok(());
    }
    if *branch_budget == 0 {
        return Err(TypeRefusal::coupled_tuple_cover(
            st.coords.len(),
            st.active_boxes.len(),
        ));
    }
    *branch_budget -= 1;
    let mut attempts = expand_coord_at(
        arena,
        st.coords[st.coord_idx],
        &st.boxes,
        &st.active_boxes,
        st.coord_idx,
    );
    if attempts.is_empty() {
        results.push(None);
        return Ok(());
    }
    attempts.reverse();
    work.push(SynthFrame::TryCoordAlts {
        state: Box::new(st),
        rest: attempts,
    });
    Ok(())
}

fn after_coord_pick(
    arena: &mut TypeArena,
    mut st: CoordState,
    mode: NextBoxMode,
    work: &mut Vec<SynthFrame>,
    results: &mut Vec<Option<TypeWitness>>,
) -> Result<(), TypeRefusal> {
    let Some(w) = results.pop().flatten() else {
        results.push(None);
        return Ok(());
    };
    let next_active = match mode {
        NextBoxMode::ClearAll => Vec::new(),
        NextBoxMode::KeepSame => st.active_boxes,
        NextBoxMode::FilterByWitness { excluded_box } => {
            let w_ty = witness_to_exact_type(arena, &w);
            let mut kept = Vec::new();
            for bi in st.active_boxes {
                if bi == excluded_box {
                    continue;
                }
                let hits = match w_ty {
                    Some(wt) => {
                        let inter = arena.inter([wt, st.boxes[bi][st.coord_idx]]);
                        let mut engine = EmptyEngine::new(arena);
                        !engine.is_empty(inter)?
                    }
                    None => true,
                };
                if hits {
                    kept.push(bi);
                }
            }
            kept
        }
    };
    st.chosen.push(w);
    st.coord_idx += 1;
    st.active_boxes = next_active;
    work.push(SynthFrame::StepCoords(Box::new(st)));
    Ok(())
}
