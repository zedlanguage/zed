//! Strictly iterative `O(V + E)` C-ABI representability analysis over
//! [`TypeArena`] (`design/05-06 §§2, 9`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, IntDomain};
use zed_hash::{FastHashMap, Hasher};
use zed_span::Span;
use zed_types::{FloatKind, TypeArena, TypeId, TypeNode};

use super::model::{FfiExportMode, FfiTargetAbi, FfiViolation};
use super::represent_agg::{
    eval_record_repr, eval_seq_fields_repr, eval_tagged_payload, eval_union_repr,
};

/// C ABI representation category deduced for a representable Zed [`TypeId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CReprKind {
    /// Unit `()` lowered to C `void` (valid in return position).
    Void,
    /// Boolean `_Bool` (`1` byte).
    Bool,
    /// Fixed-width C integer (`1`/`2`/`4`/`8` bytes, signed or unsigned).
    Int {
        /// Byte width (`1`, `2`, `4`, or `8`).
        bytes: u8,
        /// `true` for signed (`intN_t`), `false` for unsigned (`uintN_t`).
        signed: bool,
    },
    /// IEEE 754 `float` (`4` bytes).
    F32,
    /// IEEE 754 `double` (`8` bytes).
    F64,
    /// Fixed-length inline array `T[len]`.
    FixedArray {
        /// Constant element count (`>= 1`).
        len: u64,
    },
    /// Closed C-compatible struct / record or tuple.
    ClosedStruct,
    /// C enum (bare atom union).
    CEnum,
    /// C tagged union (`struct { tag; union payload; }`).
    TaggedUnion,
    /// Symmetric `--c-library` contiguous-arena marshaled collection or string (`§9.1(5)`).
    CLibraryArenaValue,
}

impl CReprKind {
    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Void => 1,
            Self::Bool => 2,
            Self::Int { .. } => 3,
            Self::F32 => 4,
            Self::F64 => 5,
            Self::FixedArray { .. } => 6,
            Self::ClosedStruct => 7,
            Self::CEnum => 8,
            Self::TaggedUnion => 9,
            Self::CLibraryArenaValue => 10,
        }
    }

    /// Hashes full category discriminant and payload metadata (`bytes`,
    /// `signed`, fixed array `len`) into a BLAKE3 [`Hasher`].
    pub fn hash_into(self, h: &mut Hasher) {
        h.write_u8(self.tag());
        match self {
            Self::Int { bytes, signed } => {
                h.write_u8(bytes);
                h.write_bool(signed);
            }
            Self::FixedArray { len } => h.write_u64(len),
            _ => {}
        }
    }
}

/// Checked C-ABI size, alignment, and representation summary for a [`TypeId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CReprSummary {
    /// Deduced C ABI representation category.
    pub kind: CReprKind,
    /// Solved byte size on the target ABI.
    pub size: u64,
    /// Solved alignment in bytes on the target ABI.
    pub align: u64,
}

/// `O(1)` zero-allocation fast-path predicate returning `true` iff `ty` is a
/// directly C11-representable scalar primitive (`bool`, fixed-width bounded int
/// `<= 64` bits, `f32`, or `f64`).
#[must_use]
pub fn is_c_abi_scalar_prim(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Bool | TypeNode::BoolLit(_)) => true,
        Some(TypeNode::Float(fd)) => matches!(fd.kind(), FloatKind::F32 | FloatKind::F64),
        Some(TypeNode::Int(dom)) => classify_int_domain(dom).is_some(),
        _ => false,
    }
}

/// Checked alignment rounding helper (`None` on invalid align or `u64` overflow).
#[inline]
#[must_use]
pub const fn align_up_checked(offset: u64, align: u64) -> Option<u64> {
    if align == 0 || !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match offset.checked_add(mask) {
        Some(sum) => Some(sum & !mask),
        None => None,
    }
}

/// Classifies a refined [`IntDomain`] into its smallest C11 fixed-width integer
/// `(bytes, signed)`, returning `None` for unbounded `int` or `> 64`-bit ranges.
#[must_use]
pub fn classify_int_domain(dom: &IntDomain) -> Option<(u8, bool)> {
    let lo = match dom.interval().lo()? {
        Bound::Finite(v) => v,
        Bound::NegInf | Bound::PosInf => return None,
    };
    let hi = match dom.interval().hi()? {
        Bound::Finite(v) => v,
        Bound::NegInf | Bound::PosInf => return None,
    };
    if lo.to_u8().is_some() && hi.to_u8().is_some() {
        return Some((1, false));
    }
    if lo.to_i8().is_some() && hi.to_i8().is_some() {
        return Some((1, true));
    }
    if lo.to_u16().is_some() && hi.to_u16().is_some() {
        return Some((2, false));
    }
    if lo.to_i16().is_some() && hi.to_i16().is_some() {
        return Some((2, true));
    }
    if lo.to_u32().is_some() && hi.to_u32().is_some() {
        return Some((4, false));
    }
    if lo.to_i32().is_some() && hi.to_i32().is_some() {
        return Some((4, true));
    }
    if lo.to_u64().is_some() && hi.to_u64().is_some() {
        return Some((8, false));
    }
    if lo.to_i64().is_some() && hi.to_i64().is_some() {
        return Some((8, true));
    }
    None
}

pub(super) struct ReprCtx<'a> {
    pub(super) arena: &'a TypeArena,
    pub(super) target: FfiTargetAbi,
    pub(super) mode: FfiExportMode,
    pub(super) context: &'a str,
    pub(super) span: Span,
}

/// Strictly iterative `O(V + E)` C-ABI representability check over `arena`.
pub fn check_type_c_representable(
    arena: &TypeArena,
    root: TypeId,
    target: FfiTargetAbi,
    mode: FfiExportMode,
    is_return_pos: bool,
    context: &str,
    span: Span,
) -> Result<CReprSummary, FfiViolation> {
    if is_return_pos && matches!(arena.get(root), Some(TypeNode::Unit)) {
        return Ok(CReprSummary {
            kind: CReprKind::Void,
            size: 0,
            align: 1,
        });
    }
    let ctx = ReprCtx {
        arena,
        target,
        mode,
        context,
        span,
    };
    let mut memo: FastHashMap<TypeId, CReprSummary> = FastHashMap::default();
    let mut work: Vec<(TypeId, bool)> = vec![(root, false)];

    while let Some((tid, expanded)) = work.pop() {
        if memo.contains_key(&tid) {
            continue;
        }
        if !expanded {
            work.push((tid, true));
            push_type_children(arena, tid, mode, &mut work);
            continue;
        }
        let summary = eval_type_repr(&ctx, tid, &memo)?;
        memo.insert(tid, summary);
    }

    if let Some(&summary) = memo.get(&root) {
        Ok(summary)
    } else {
        Err(unrep(
            span,
            context,
            "failed to resolve C ABI representation",
            None,
            None,
        ))
    }
}

fn push_type_children(
    arena: &TypeArena,
    tid: TypeId,
    mode: FfiExportMode,
    work: &mut Vec<(TypeId, bool)>,
) {
    let Some(node) = arena.get(tid) else {
        return;
    };
    match node {
        TypeNode::AtomPayload { payload, .. } => work.push((*payload, false)),
        TypeNode::Tuple(elems) => work.extend(elems.iter().rev().map(|&e| (e, false))),
        TypeNode::Record(rec) if !rec.open => {
            work.extend(rec.fields.iter().rev().map(|f| (f.ty, false)));
        }
        TypeNode::Array { elem, len } if len.is_some() || mode == FfiExportMode::CLibraryArena => {
            work.push((*elem, false));
        }
        TypeNode::Set(elem) if mode == FfiExportMode::CLibraryArena => work.push((*elem, false)),
        TypeNode::Morphism {
            permission,
            val,
            finite: true,
            ..
        } if mode == FfiExportMode::CLibraryArena => {
            work.push((*val, false));
            work.push((*permission, false));
        }
        TypeNode::Union(members) => work.extend(members.iter().rev().map(|&m| (m, false))),
        _ => {}
    }
}

fn eval_type_repr(
    ctx: &ReprCtx<'_>,
    tid: TypeId,
    memo: &FastHashMap<TypeId, CReprSummary>,
) -> Result<CReprSummary, FfiViolation> {
    let Some(node) = ctx.arena.get(tid) else {
        return Err(unrep(ctx.span, ctx.context, "unknown type id", None, None));
    };
    match node {
        TypeNode::Bool | TypeNode::BoolLit(_) => Ok(CReprSummary {
            kind: CReprKind::Bool,
            size: 1,
            align: 1,
        }),
        TypeNode::Int(dom) => eval_int_repr(ctx, dom),
        TypeNode::Float(fd) => eval_float_repr(ctx, fd.kind()),
        TypeNode::Utf8String | TypeNode::Bytes => eval_arena_or_reject(
            ctx,
            2,
            "`Utf8String`/`Bytes` is not a raw C11 scalar; pass `(ptr, len)` or export via `--c-library`",
        ),
        TypeNode::Array { elem, len } => eval_array_repr(ctx, *elem, len.as_ref(), memo),
        TypeNode::Set(_) => eval_arena_or_reject(
            ctx,
            2,
            "dynamic `Set` collection has no raw C11 layout; use `--c-library` export or a fixed array",
        ),
        TypeNode::Morphism { finite: true, .. } => eval_arena_or_reject(
            ctx,
            3,
            "dynamic `Map` collection has no raw C11 layout; use `--c-library` export or a fixed array",
        ),
        TypeNode::Record(rec) => eval_record_repr(ctx, rec, memo),
        TypeNode::Tuple(elems) => eval_seq_fields_repr(ctx, elems, "tuple", memo),
        TypeNode::Atom(_) => Ok(CReprSummary {
            kind: CReprKind::CEnum,
            size: 4,
            align: 4,
        }),
        TypeNode::AtomPayload { payload, .. } => eval_tagged_payload(ctx, memo[payload]),
        TypeNode::Union(members) => eval_union_repr(ctx, members, memo),
        other => Err(reject_non_c_node(ctx, other)),
    }
}

fn reject_non_c_node(ctx: &ReprCtx<'_>, node: &TypeNode) -> FfiViolation {
    match node {
        TypeNode::Unit => unrep(
            ctx.span,
            ctx.context,
            "unit `()` (`void`) is only valid as a function return type, not a value parameter or struct field",
            Some("u8".to_owned()),
            Some("replace `()` field/parameter with an explicit `u8` tag".to_owned()),
        ),
        TypeNode::Rat => unrep(
            ctx.span,
            ctx.context,
            "exact arbitrary-precision `rat` cannot cross the C ABI directly",
            Some("f64".to_owned()),
            Some(
                "convert `rat` to `f64` or an explicit `{ num: i64, den: i64 }` struct".to_owned(),
            ),
        ),
        TypeNode::Fn { .. } => unrep(
            ctx.span,
            ctx.context,
            "GC/RC closure type `(P) -> R` cannot cross C FFI directly; declare a non-capturing `@foreign` function pointer",
            None,
            None,
        ),
        TypeNode::Morphism { .. } => unrep(
            ctx.span,
            ctx.context,
            "infinite or partial morphism cannot cross C FFI",
            None,
            None,
        ),
        TypeNode::Range { .. } => unrep(
            ctx.span,
            ctx.context,
            "`Range` iterator has no direct C ABI layout; pass explicit `{ start: i64, end: i64 }` bounds",
            None,
            None,
        ),
        _ => unrep(
            ctx.span,
            ctx.context,
            "type has no concrete C ABI representation (open/negated/recursive/any/never)",
            None,
            None,
        ),
    }
}

fn eval_int_repr(ctx: &ReprCtx<'_>, dom: &IntDomain) -> Result<CReprSummary, FfiViolation> {
    match classify_int_domain(dom) {
        Some((bytes, signed)) => Ok(CReprSummary {
            kind: CReprKind::Int { bytes, signed },
            size: u64::from(bytes),
            align: u64::from(bytes).min(ctx.target.max_align()),
        }),
        None => Err(unrep(
            ctx.span,
            ctx.context,
            "unbounded or >64-bit `int` has no fixed C11 integer width",
            Some("int[-9223372036854775808..=9223372036854775807]".to_owned()),
            Some("narrow `int` to fixed 64-bit range (`i64`)".to_owned()),
        )),
    }
}

fn eval_float_repr(ctx: &ReprCtx<'_>, kind: FloatKind) -> Result<CReprSummary, FfiViolation> {
    match kind {
        FloatKind::F32 => Ok(CReprSummary {
            kind: CReprKind::F32,
            size: 4,
            align: 4,
        }),
        FloatKind::F64 => Ok(CReprSummary {
            kind: CReprKind::F64,
            size: 8,
            align: 8,
        }),
        FloatKind::F16 | FloatKind::Bf16 => Err(unrep(
            ctx.span,
            ctx.context,
            "`f16`/`bf16` is not a standard portable C11 ABI scalar; widen to `f32` or pass raw `u16` bits",
            Some("f32".to_owned()),
            Some("widen half-precision float to `f32` at the C ABI boundary".to_owned()),
        )),
    }
}

fn eval_arena_or_reject(
    ctx: &ReprCtx<'_>,
    ptr_words: u64,
    msg: &str,
) -> Result<CReprSummary, FfiViolation> {
    if ctx.mode == FfiExportMode::CLibraryArena {
        Ok(CReprSummary {
            kind: CReprKind::CLibraryArenaValue,
            size: ctx.target.ptr_size() * ptr_words,
            align: ctx.target.ptr_align(),
        })
    } else {
        Err(unrep(ctx.span, ctx.context, msg, None, None))
    }
}

fn eval_array_repr(
    ctx: &ReprCtx<'_>,
    elem: TypeId,
    len: Option<&IntDomain>,
    memo: &FastHashMap<TypeId, CReprSummary>,
) -> Result<CReprSummary, FfiViolation> {
    if let Some(dom) = len
        && let Some(exact) = dom.interval().as_singleton()
        && let Some(n) = exact.to_u64()
        && n > 0
    {
        let e = memo[&elem];
        let total = e
            .size
            .checked_mul(n)
            .ok_or_else(|| FfiViolation::SizeOverflow {
                span: ctx.span,
                detail: format!(
                    "fixed array size overflow (`{} * {n}`) in {}",
                    e.size, ctx.context
                ),
            })?;
        return Ok(CReprSummary {
            kind: CReprKind::FixedArray { len: n },
            size: total,
            align: e.align,
        });
    }
    eval_arena_or_reject(
        ctx,
        2,
        "dynamic-length `[T]` array has no raw C11 inline size; specify a constant length `[T; N]` or use `--c-library`",
    )
}

pub(super) fn unrep(
    span: Span,
    context: &str,
    reason: &str,
    repair_snippet: Option<String>,
    repair_label: Option<String>,
) -> FfiViolation {
    FfiViolation::UnrepresentableType {
        span,
        context: context.to_owned(),
        reason: reason.to_owned(),
        repair_snippet,
        repair_label,
    }
}
