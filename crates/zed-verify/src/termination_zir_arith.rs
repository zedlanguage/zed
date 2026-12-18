//! Exact `i64` interval arithmetic, forbidden `!=` interval sets, and heap-allocation
//! classification for `@preallocated` ZIR-bound verification (`design/05-01`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{DomainSummary, PrimOp, ValueId, ZirModule, ZirType};

/// Tracked statically-proved `i64` interval `(lo, hi)` plus sorted member
/// parameters whose `EdgeFact` bounds were relied on to derive it.
#[derive(Clone)]
pub(crate) struct I64Bound {
    pub(crate) lo: i64,
    pub(crate) hi: i64,
    pub(crate) param_deps: Vec<u32>,
}

/// Extracts candidate `(lo, hi)` integer bounds from `dom` across closed/open
/// intervals, singleton congruences (`modulus == 0`), and non-empty finite sets.
///
/// Rejects bottom domains and inverted closed intervals (`lo > hi`) fail-closed
/// so callers never observe contradictory bounds (`lo > hi`).
pub(crate) fn domain_int_bounds(dom: &DomainSummary) -> (Option<Int>, Option<Int>) {
    if dom.is_bottom {
        return (None, None);
    }
    if let Some(iv) = &dom.interval
        && let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
        && lo <= hi
    {
        return (Some(lo.clone()), Some(hi.clone()));
    }
    if let Some(cg) = &dom.congruence
        && cg.modulus.is_zero()
    {
        return (Some(cg.rem.clone()), Some(cg.rem.clone()));
    }
    if let Some(fs) = &dom.finite_set
        && let Some(first) = fs.first()
    {
        let (mut lo, mut hi) = (first, first);
        for v in &fs[1..] {
            lo = lo.min(v);
            hi = hi.max(v);
        }
        return (Some(lo.clone()), Some(hi.clone()));
    }
    if let Some(iv) = &dom.interval
        && !matches!((&iv.lo, &iv.hi), (Some(l), Some(h)) if l > h)
    {
        return (iv.lo.clone(), iv.hi.clone());
    }
    (None, None)
}

/// Extracts an exact `i64` interval from a parameter's `EdgeFact` when its
/// `ZirType` is `Int` and its `DomainSummary` fits in a machine word.
pub(crate) fn param_edge_fact_i64_bound(
    module: &ZirModule,
    vid: ValueId,
    param_idx: u32,
) -> Option<I64Bound> {
    let ef = module.edge_fact(vid)?;
    if ef.ty != ZirType::Int {
        return None;
    }
    let dom = ef.domain.as_ref()?;
    let (Some(lo_i), Some(hi_i)) = domain_int_bounds(dom) else {
        return None;
    };
    let (lo, hi) = (lo_i.as_small()?, hi_i.as_small()?);
    Some(I64Bound {
        lo,
        hi,
        param_deps: vec![param_idx],
    })
}

/// Returns `true` for exact-`Int` arithmetic and bitwise ops that may allocate a
/// heap `BigInt` unless all operands statically prove an `i64`-bounded result.
pub(crate) const fn is_exact_arith_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Pow
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
    )
}

/// Returns `true` ONLY when the runtime operands themselves prove non-allocating
/// floating-point arithmetic (`rt_arith.rs`), never trusting output `EdgeFact`s.
pub(crate) fn is_non_alloc_scalar_arith(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    let is_fp = |vid: ValueId| {
        module
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.ty, ZirType::F64 | ZirType::F32))
    };
    match op {
        PrimOp::Pow => {
            inputs.len() == 2
                && is_fp(inputs[0])
                && module
                    .edge_fact(inputs[1])
                    .is_some_and(|f| matches!(f.ty, ZirType::F64 | ZirType::F32 | ZirType::Int))
        }
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Div
        | PrimOp::Mod
        | PrimOp::Neg
        | PrimOp::Abs => !inputs.is_empty() && inputs.iter().all(|&v| is_fp(v)),
        _ => false,
    }
}

/// Evaluates an exact `i64` result interval for `op(inputs)` strictly from the
/// inputs' proved `i64` intervals (never trusting unverified output `EdgeFact`s).
pub(crate) fn eval_exact_i64_arith(
    op: PrimOp,
    inputs: &[ValueId],
    bounds: &FastHashMap<ValueId, I64Bound>,
) -> Option<I64Bound> {
    let a = bounds.get(inputs.first()?)?;
    match op {
        PrimOp::Neg => {
            let (lo, hi) = fit_i64(-i128::from(a.hi), -i128::from(a.lo))?;
            Some(I64Bound {
                lo,
                hi,
                param_deps: a.param_deps.clone(),
            })
        }
        PrimOp::BitNot => Some(I64Bound {
            lo: !a.hi,
            hi: !a.lo,
            param_deps: a.param_deps.clone(),
        }),
        PrimOp::Abs => {
            let (a0, a1) = (i128::from(a.lo), i128::from(a.hi));
            let hi = a0.abs().max(a1.abs());
            let lo = if a0 >= 0 {
                a0
            } else if a1 <= 0 {
                -a1
            } else {
                0
            };
            let (lo, hi) = fit_i64(lo, hi)?;
            Some(I64Bound {
                lo,
                hi,
                param_deps: a.param_deps.clone(),
            })
        }
        _ => {
            let b = bounds.get(inputs.get(1)?)?;
            let (lo, hi) = eval_binary_i64(op, (a.lo, a.hi), (b.lo, b.hi))?;
            Some(I64Bound {
                lo,
                hi,
                param_deps: merge_sorted_deps(&a.param_deps, &b.param_deps),
            })
        }
    }
}

fn merge_sorted_deps(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&va), Some(&vb)) = (a.get(i), b.get(j)) {
        match va.cmp(&vb) {
            Ordering::Less => {
                out.push(va);
                i += 1;
            }
            Ordering::Greater => {
                out.push(vb);
                j += 1;
            }
            Ordering::Equal => {
                out.push(va);
                i += 1;
                j += 1;
            }
        }
    }
    if let Some(tail) = a.get(i..) {
        out.extend_from_slice(tail);
    }
    if let Some(tail) = b.get(j..) {
        out.extend_from_slice(tail);
    }
    out
}

fn eval_binary_i64(op: PrimOp, a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    let (a0, a1) = (i128::from(a.0), i128::from(a.1));
    let (b0, b1) = (i128::from(b.0), i128::from(b.1));
    match op {
        PrimOp::Add => fit_i64(a0 + b0, a1 + b1),
        PrimOp::Sub => fit_i64(a0 - b1, a1 - b0),
        PrimOp::Mul => {
            let (p1, p2, p3, p4) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
            fit_i64(p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4))
        }
        PrimOp::Div => {
            if b0 >= 1 {
                fit_i64(a0.min(0), a1.max(0))
            } else if b1 <= -1 {
                fit_i64((-a1).min(0), (-a0).max(0))
            } else {
                None
            }
        }
        PrimOp::Mod => {
            if b0 >= 1 {
                let m = b1 - 1;
                fit_i64(-m, m)
            } else if b1 <= -1 {
                let m = (-b0) - 1;
                fit_i64(-m, m)
            } else {
                None
            }
        }
        PrimOp::Shl => {
            if b0 >= 0 && b1 <= 62 {
                let (s0, s1) = (b0 as u32, b1 as u32);
                fit_i64((a0 << s0).min(a0 << s1), (a1 << s0).max(a1 << s1))
            } else {
                None
            }
        }
        PrimOp::Shr => {
            if b0 >= 0 {
                let (s0, s1) = (b0.min(63) as u32, b1.min(63) as u32);
                Some((
                    (a0 >> s0).min(a0 >> s1) as i64,
                    (a1 >> s0).max(a1 >> s1) as i64,
                ))
            } else {
                None
            }
        }
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => Some((i64::MIN, i64::MAX)),
        _ => {
            if b0 >= 0 && b1 <= 62 {
                let mag = a0.abs().max(a1.abs());
                let top = mag.checked_pow(b1 as u32)?;
                let lo = if a0 < 0 && b1 >= 1 { -top } else { 0 };
                fit_i64(lo, top.max(1))
            } else {
                None
            }
        }
    }
}

fn fit_i64(lo: i128, hi: i128) -> Option<(i64, i64)> {
    Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?))
}

/// Classifies unconditional heap-allocating ZIR primitive ops (including
/// Value-Hole TRMC [`PrimOp::BoxAllocZeroed`]).
pub(crate) const fn prim_allocates_heap(op: PrimOp, arity: usize) -> bool {
    match op {
        PrimOp::TupleMake => arity > 0,
        PrimOp::BoxAllocZeroed
        | PrimOp::ArrayMake
        | PrimOp::ArrayPush
        | PrimOp::ArrayPop
        | PrimOp::ArraySet
        | PrimOp::ArraySlice
        | PrimOp::ArrayConcat
        | PrimOp::RecordMake
        | PrimOp::RecordWith(_)
        | PrimOp::AtomWrap(_)
        | PrimOp::MapMake
        | PrimOp::MapSet
        | PrimOp::MapRemove
        | PrimOp::MapKeys
        | PrimOp::MapValues
        | PrimOp::MapInverse
        | PrimOp::MapImage
        | PrimOp::SetMake
        | PrimOp::SetInsert
        | PrimOp::SetRemove
        | PrimOp::SetUnion
        | PrimOp::SetInter
        | PrimOp::SetDiff
        | PrimOp::BytesMake
        | PrimOp::BytesSlice
        | PrimOp::BytesConcat
        | PrimOp::CodecApply
        | PrimOp::DbspApply
        | PrimOp::StoreOp => true,
        other => prim_allocates_text_or_rel(other),
    }
}

const fn prim_allocates_text_or_rel(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::StrFromCodepoint
            | PrimOp::StrCharAt
            | PrimOp::StrSlice
            | PrimOp::StrBytes
            | PrimOp::StrFromBytes
            | PrimOp::CastToInt
            | PrimOp::CastToStr
            | PrimOp::CastF32ToStr
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrJoin
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd
            | PrimOp::KeypathShow
            | PrimOp::KeypathOrigin
            | PrimOp::KeypathOriginShow
            | PrimOp::KeypathShard
            | PrimOp::KeypathEntries
            | PrimOp::RtCompile
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeSlice
            | PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::Classes
            | PrimOp::SeqMake
            | PrimOp::SeqConcat
            | PrimOp::SeqSlice
            | PrimOp::SeqSliceByKey
            | PrimOp::SeqSort
            | PrimOp::SeqChunkBy
            | PrimOp::SeqOrderedValues
            | PrimOp::PrefixScan
            | PrimOp::Join3
            | PrimOp::JoinDiff
            | PrimOp::JoinNWay
            | PrimOp::CollPartWin
            | PrimOp::CollPatch
    )
}

/// Undo token restoring [`ForbiddenIntervals`] in `O(log V)` on DFS exit.
pub(crate) struct ForbiddenUndo {
    inserted_lo: Int,
    restored_left: Option<(Int, Int)>,
    restored_right: Option<(Int, Int)>,
}

/// Disjoint non-adjacent forbidden integer intervals `[lo..=hi]` for `O(log V)` `!=` tightening.
#[derive(Default)]
pub(crate) struct ForbiddenIntervals {
    intervals: BTreeMap<Int, Int>,
}

impl ForbiddenIntervals {
    pub(crate) fn insert(&mut self, x: Int) -> Option<ForbiddenUndo> {
        let one = Int::one();
        let mut restored_left = None;
        if let Some((l, h)) = self.intervals.range(..=&x).next_back() {
            if *h >= x {
                return None;
            }
            if h.add(&one) == x {
                restored_left = Some((l.clone(), h.clone()));
            }
        }
        let x_plus_1 = x.add(&one);
        let restored_right = self.intervals.remove(&x_plus_1).map(|h| (x_plus_1, h));
        let new_lo = match &restored_left {
            Some((l, _)) => l.clone(),
            None => x.clone(),
        };
        let new_hi = match &restored_right {
            Some((_, h)) => h.clone(),
            None => x,
        };
        self.intervals.insert(new_lo.clone(), new_hi);
        Some(ForbiddenUndo {
            inserted_lo: new_lo,
            restored_left,
            restored_right,
        })
    }

    pub(crate) fn undo(&mut self, u: ForbiddenUndo) {
        self.intervals.remove(&u.inserted_lo);
        if let Some((l, h)) = u.restored_left {
            self.intervals.insert(l, h);
        }
        if let Some((l, h)) = u.restored_right {
            self.intervals.insert(l, h);
        }
    }

    pub(crate) fn tightest_lb(&self, raw_lb: &Int) -> Int {
        match self.intervals.range(..=raw_lb).next_back() {
            Some((_, hi)) if hi >= raw_lb => hi.add(&Int::one()),
            _ => raw_lb.clone(),
        }
    }

    pub(crate) fn tightest_ub(&self, raw_ub: &Int) -> Int {
        match self.intervals.range(..=raw_ub).next_back() {
            Some((lo, hi)) if hi >= raw_ub => lo.sub(&Int::one()),
            _ => raw_ub.clone(),
        }
    }
}
