//! Strictly iterative differentiability classification and tangent-space type
//! projection over hash-consed [`TypeArena`] graphs (including DAG sharing and
//! recursive `mu` cycle guards).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_types::{FloatKind, TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};

use super::AdCheckError;

/// Static differentiability classification of a semantic [`TypeId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiffClass {
    /// Contains at least one continuous differentiable leaf (`f16`/`bf16`/`f32`/`f64`/`rat`).
    Continuous,
    /// Pure discrete value (`int`, `bool`, `()`, `Utf8String`, `Bytes`, `#atom`, `Range`) whose
    /// tangent is `()`.
    Discrete,
    /// Cannot participate in forward-mode AD (`any`, `Set`, `Morphism`, `Neg`, `Inter`, `Diff`, `Mu`).
    NonDifferentiable,
}

impl DiffClass {
    const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::NonDifferentiable, _) | (_, Self::NonDifferentiable) => Self::NonDifferentiable,
            (Self::Continuous, _) | (_, Self::Continuous) => Self::Continuous,
            (Self::Discrete, Self::Discrete) => Self::Discrete,
        }
    }
}

enum ClassFrame {
    Enter(TypeId),
    Combine(TypeId, usize),
}

/// Classifies `ty` into [`DiffClass`] using an explicit iterative worklist with
/// memoization (`O(|DAG|)` even on exponentially shared type graphs).
#[must_use]
pub fn classify_differentiability(arena: &mut TypeArena, ty: TypeId) -> DiffClass {
    let mut memo: FastHashMap<TypeId, DiffClass> = FastHashMap::default();
    let mut frames = vec![ClassFrame::Enter(ty)];
    let mut results: Vec<DiffClass> = Vec::new();

    while let Some(frame) = frames.pop() {
        match frame {
            ClassFrame::Enter(cur) => {
                classify_enter(arena, cur, &mut memo, &mut frames, &mut results);
            }
            ClassFrame::Combine(cur, count) => {
                let start = results.len().saturating_sub(count);
                let mut acc = DiffClass::Discrete;
                for c in results.drain(start..) {
                    acc = acc.join(c);
                }
                memo.insert(cur, acc);
                results.push(acc);
            }
        }
    }
    results.pop().unwrap_or(DiffClass::NonDifferentiable)
}

fn classify_enter(
    arena: &mut TypeArena,
    cur: TypeId,
    memo: &mut FastHashMap<TypeId, DiffClass>,
    frames: &mut Vec<ClassFrame>,
    results: &mut Vec<DiffClass>,
) {
    if let Some(&cached) = memo.get(&cur) {
        results.push(cached);
        return;
    }
    let Some(node) = arena.get(cur).cloned() else {
        results.push(DiffClass::NonDifferentiable);
        return;
    };
    match node {
        TypeNode::Float(_) | TypeNode::Rat => {
            finish_leaf(cur, DiffClass::Continuous, memo, results);
        }
        TypeNode::Unit
        | TypeNode::Bool
        | TypeNode::BoolLit(_)
        | TypeNode::Int(_)
        | TypeNode::Utf8String
        | TypeNode::Bytes
        | TypeNode::AnyAtom
        | TypeNode::Atom(_)
        | TypeNode::AtomPayload { .. }
        | TypeNode::Range { .. } => {
            finish_leaf(cur, DiffClass::Discrete, memo, results);
        }
        TypeNode::Tuple(elems) => {
            frames.push(ClassFrame::Combine(cur, elems.len()));
            frames.extend(elems.iter().rev().copied().map(ClassFrame::Enter));
        }
        TypeNode::Record(rec) => {
            frames.push(ClassFrame::Combine(cur, rec.fields.len()));
            frames.extend(rec.fields.iter().rev().map(|f| ClassFrame::Enter(f.ty)));
        }
        TypeNode::Array { elem, .. } => {
            frames.push(ClassFrame::Combine(cur, 1));
            frames.push(ClassFrame::Enter(elem));
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite: true,
        } if is_sized_array_morphism(arena, guarantee, permission) => {
            frames.push(ClassFrame::Combine(cur, 1));
            frames.push(ClassFrame::Enter(val));
        }
        TypeNode::Union(arms) => classify_union(arena, cur, &arms, memo, frames, results),
        TypeNode::Fn { params, ret } => {
            frames.push(ClassFrame::Combine(cur, params.len() + 1));
            frames.push(ClassFrame::Enter(ret));
            frames.extend(params.iter().rev().copied().map(ClassFrame::Enter));
        }
        _ => finish_leaf(cur, DiffClass::NonDifferentiable, memo, results),
    }
}

fn classify_union(
    arena: &mut TypeArena,
    cur: TypeId,
    arms: &[TypeId],
    memo: &mut FastHashMap<TypeId, DiffClass>,
    frames: &mut Vec<ClassFrame>,
    results: &mut Vec<DiffClass>,
) {
    let stripped = without_atoms(arena, cur);
    if stripped == arena.never {
        finish_leaf(cur, DiffClass::Discrete, memo, results);
    } else if stripped != cur {
        frames.push(ClassFrame::Combine(cur, 1));
        frames.push(ClassFrame::Enter(stripped));
    } else {
        frames.push(ClassFrame::Combine(cur, arms.len()));
        frames.extend(arms.iter().rev().copied().map(ClassFrame::Enter));
    }
}

fn finish_leaf(
    cur: TypeId,
    class: DiffClass,
    memo: &mut FastHashMap<TypeId, DiffClass>,
    results: &mut Vec<DiffClass>,
) {
    memo.insert(cur, class);
    results.push(class);
}

enum TanBuild {
    Tuple(TypeId, usize),
    Record(TypeId, Vec<SymId>, bool),
    Array(TypeId, Option<zed_domains::IntDomain>),
    SizedMorphism(TypeId, TypeId, TypeId),
    Union(TypeId, usize),
    Fn(TypeId, Vec<TypeId>, TypeId),
}

fn is_sized_array_morphism(arena: &TypeArena, guarantee: TypeId, permission: TypeId) -> bool {
    guarantee == permission && matches!(arena.get(guarantee), Some(TypeNode::Int(_)))
}

enum TanFrame {
    Enter(TypeId),
    Build(TanBuild),
}

/// Projects a primal semantic type `ty` into its canonical tangent-space type
/// using an explicit iterative post-order worklist (`O(|DAG|)` time, zero native recursion).
pub fn tangent_space_type(arena: &mut TypeArena, ty: TypeId) -> Result<TypeId, AdCheckError> {
    let mut memo: FastHashMap<TypeId, TypeId> = FastHashMap::default();
    let mut frames = vec![TanFrame::Enter(ty)];
    let mut out: Vec<TypeId> = Vec::new();

    while let Some(frame) = frames.pop() {
        match frame {
            TanFrame::Enter(cur) => {
                enter_tangent_node(arena, cur, &mut memo, &mut frames, &mut out)?;
            }
            TanFrame::Build(build) => build_tangent_frame(arena, build, &mut memo, &mut out),
        }
    }
    out.pop().ok_or(AdCheckError::UnknownType { ty })
}

fn enter_tangent_node(
    arena: &mut TypeArena,
    cur: TypeId,
    memo: &mut FastHashMap<TypeId, TypeId>,
    frames: &mut Vec<TanFrame>,
    out: &mut Vec<TypeId>,
) -> Result<(), AdCheckError> {
    if let Some(&cached) = memo.get(&cur) {
        out.push(cached);
        return Ok(());
    }
    let node = arena
        .get(cur)
        .cloned()
        .ok_or(AdCheckError::UnknownType { ty: cur })?;
    match node {
        TypeNode::Float(dom) => {
            let base = match dom.kind() {
                FloatKind::F16 => arena.f16_ty,
                FloatKind::Bf16 => arena.bf16_ty,
                FloatKind::F32 => arena.f32_ty,
                FloatKind::F64 => arena.f64_ty,
            };
            push_tan_leaf(cur, base, memo, out);
        }
        TypeNode::Rat => push_tan_leaf(cur, arena.rat_ty, memo, out),
        TypeNode::Unit
        | TypeNode::Bool
        | TypeNode::BoolLit(_)
        | TypeNode::Int(_)
        | TypeNode::Utf8String
        | TypeNode::Bytes
        | TypeNode::AnyAtom
        | TypeNode::Atom(_)
        | TypeNode::AtomPayload { .. }
        | TypeNode::Range { .. } => push_tan_leaf(cur, arena.unit, memo, out),
        TypeNode::Tuple(elems) => {
            frames.push(TanFrame::Build(TanBuild::Tuple(cur, elems.len())));
            frames.extend(elems.iter().rev().copied().map(TanFrame::Enter));
        }
        TypeNode::Record(rec) => {
            let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
            frames.push(TanFrame::Build(TanBuild::Record(cur, names, rec.open)));
            frames.extend(rec.fields.iter().rev().map(|f| TanFrame::Enter(f.ty)));
        }
        TypeNode::Array { elem, len } => {
            frames.push(TanFrame::Build(TanBuild::Array(cur, len)));
            frames.push(TanFrame::Enter(elem));
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite: true,
        } if is_sized_array_morphism(arena, guarantee, permission) => {
            frames.push(TanFrame::Build(TanBuild::SizedMorphism(
                cur, guarantee, permission,
            )));
            frames.push(TanFrame::Enter(val));
        }
        TypeNode::Union(arms) => enter_tangent_union(arena, cur, &arms, memo, frames, out),
        TypeNode::Fn { params, ret } => {
            let p_vec: Vec<TypeId> = params.to_vec();
            frames.push(TanFrame::Build(TanBuild::Fn(cur, p_vec.clone(), ret)));
            frames.push(TanFrame::Enter(ret));
            frames.extend(p_vec.iter().rev().copied().map(TanFrame::Enter));
        }
        _ => {
            return Err(AdCheckError::NonDifferentiableType {
                ty: cur,
                reason: "type carrier is not differentiable in forward-mode AD",
            });
        }
    }
    Ok(())
}

fn enter_tangent_union(
    arena: &mut TypeArena,
    cur: TypeId,
    arms: &[TypeId],
    memo: &mut FastHashMap<TypeId, TypeId>,
    frames: &mut Vec<TanFrame>,
    out: &mut Vec<TypeId>,
) {
    let stripped = without_atoms(arena, cur);
    if stripped == arena.never {
        push_tan_leaf(cur, arena.unit, memo, out);
    } else if stripped != cur {
        frames.push(TanFrame::Build(TanBuild::Union(cur, 1)));
        frames.push(TanFrame::Enter(stripped));
    } else {
        frames.push(TanFrame::Build(TanBuild::Union(cur, arms.len())));
        frames.extend(arms.iter().rev().copied().map(TanFrame::Enter));
    }
}

fn build_tangent_frame(
    arena: &mut TypeArena,
    frame: TanBuild,
    memo: &mut FastHashMap<TypeId, TypeId>,
    out: &mut Vec<TypeId>,
) {
    match frame {
        TanBuild::Tuple(cur, len) => {
            let start = out.len().saturating_sub(len);
            let tid = arena.tuple(out.drain(start..).collect::<Vec<_>>());
            push_tan_leaf(cur, tid, memo, out);
        }
        TanBuild::Record(cur, names, open) => {
            let start = out.len().saturating_sub(names.len());
            let pairs: Vec<(SymId, TypeId)> = names.into_iter().zip(out.drain(start..)).collect();
            let tid = if open {
                arena.record(pairs)
            } else {
                arena.closed_record(pairs)
            };
            push_tan_leaf(cur, tid, memo, out);
        }
        TanBuild::Array(cur, len) => {
            let elem_tan = out.pop().unwrap_or(arena.unit);
            let tid = arena.intern(TypeNode::Array {
                elem: elem_tan,
                len,
            });
            push_tan_leaf(cur, tid, memo, out);
        }
        TanBuild::SizedMorphism(cur, guarantee, permission) => {
            let elem_tan = out.pop().unwrap_or(arena.unit);
            let tid = arena.intern(TypeNode::Morphism {
                guarantee,
                permission,
                val: elem_tan,
                finite: true,
            });
            push_tan_leaf(cur, tid, memo, out);
        }
        TanBuild::Union(cur, len) => {
            let start = out.len().saturating_sub(len);
            let tid = arena.union(out.drain(start..).collect::<Vec<_>>());
            push_tan_leaf(cur, tid, memo, out);
        }
        TanBuild::Fn(cur, orig_params, orig_ret) => {
            let n = orig_params.len();
            let ret_tan = out.pop().unwrap_or(arena.unit);
            let start = out.len().saturating_sub(n);
            let mut all_params = Vec::with_capacity(n * 2);
            all_params.extend_from_slice(&orig_params);
            all_params.extend(out.drain(start..));
            let pair_ret = arena.tuple([orig_ret, ret_tan]);
            let tid = arena.func(all_params, pair_ret);
            push_tan_leaf(cur, tid, memo, out);
        }
    }
}

fn push_tan_leaf(
    cur: TypeId,
    tid: TypeId,
    memo: &mut FastHashMap<TypeId, TypeId>,
    out: &mut Vec<TypeId>,
) {
    memo.insert(cur, tid);
    out.push(tid);
}

/// Computes the curried `jvp(f)` function type `(P_0.., dP_0..) -> (R, dR_out)`
/// for callable `fn_ty: (P_0..) -> R`, attaching `| #notDifferentiable` to `dR_out`
/// when `not_diff_atom` is `Some(sym)`.
pub fn jvp_curried_type(
    arena: &mut TypeArena,
    fn_ty: TypeId,
    not_diff_atom: Option<SymId>,
) -> Result<(Vec<TypeId>, TypeId, TypeId, TypeId), AdCheckError> {
    let Some(TypeNode::Fn { params, ret }) = arena.get(fn_ty).cloned() else {
        return Err(AdCheckError::NotAFunction { ty: fn_ty });
    };
    let mut param_tans = Vec::with_capacity(params.len());
    for &p in &params {
        param_tans.push(tangent_space_type(arena, p)?);
    }
    let mut ret_tan = tangent_space_type(arena, ret)?;
    let existing_atoms = extract_atoms(arena, ret);
    if existing_atoms != arena.never {
        ret_tan = arena.union([ret_tan, existing_atoms]);
    }
    if let Some(sym) = not_diff_atom
        && classify_differentiability(arena, ret) == DiffClass::Continuous
    {
        let nd_ty = arena.atom(sym);
        ret_tan = arena.union([ret_tan, nd_ty]);
    }
    let mut curried_params = Vec::with_capacity(params.len() * 2);
    curried_params.extend_from_slice(&params);
    curried_params.extend_from_slice(&param_tans);
    let pair_ret = arena.tuple([ret, ret_tan]);
    let curried_fn_ty = arena.func(curried_params, pair_ret);
    Ok((param_tans, ret, ret_tan, curried_fn_ty))
}
