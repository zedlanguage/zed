//! Safe, heap-verified [`OwnedWord`] and [`WordRef`] counterparts to `zed-codegen`'s
//! raw-`Word` arithmetic, atom-payload, comparison, and canonical-formatting helpers.
//!
//! Enables 100% safe crates with `unsafe_code = "forbid"` (such as `zed-driver`)
//! to encode, inspect, compare, and format runtime values without touching raw
//! heap pointers.

use std::cmp::Ordering;

use num_bigint::{BigInt, Sign};
use zed_hash::FastHashSet;
use zed_num::{Int, Rat};
use zed_rt::{ObjTag, OwnedWord, RtContext, RtError, Word, WordRef, builtin_atom, tag};
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::abi_map::{
    INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG, INTERNAL_RAT_TAG, INTERNAL_RESOURCE_TAG,
};
use crate::rt_cmp;

/// Converts a [`zed_num::Int`] into an owned runtime handle (inline `i64` or RC `BigInt`),
/// returning `Err(RtError::OutOfMemory)` on heap budget exhaustion.
pub fn try_int_to_owned_word(ctx: &mut RtContext, value: &Int) -> Result<OwnedWord, RtError> {
    if let Some(small) = value.as_small() {
        return Ok(OwnedWord::int(small));
    }
    let big = value.to_bigint();
    let (sign, digits) = big.to_u64_digits();
    let sign_i8 = if sign == Sign::Minus { -1 } else { 1 };
    ctx.heap.alloc_bigint_owned(sign_i8, &digits)
}

/// Converts a [`zed_num::Int`] into an owned runtime handle, falling back to
/// `OwnedWord::atom(alloc_failed)` on heap budget exhaustion.
pub fn int_to_owned_word_with_atom(
    ctx: &mut RtContext,
    value: &Int,
    alloc_failed: u32,
) -> OwnedWord {
    try_int_to_owned_word(ctx, value).unwrap_or_else(|_| OwnedWord::atom(alloc_failed))
}

/// Converts a [`zed_num::Int`] into an owned runtime handle (inline `i64` or RC `BigInt`).
pub fn int_to_owned_word(ctx: &mut RtContext, value: &Int) -> OwnedWord {
    int_to_owned_word_with_atom(ctx, value, builtin_atom::ALLOC_FAILED)
}

/// Decodes a borrowed inline `Int` or heap `BigInt` handle into a [`zed_num::Int`].
#[must_use]
pub fn word_ref_to_int(ctx: &RtContext, word: WordRef<'_>) -> Option<Int> {
    if let Some(n) = word.as_int() {
        return Some(Int::from(n));
    }
    let (sign, limbs) = ctx.heap.inspect_bigint(word).ok()?;
    let s = match sign {
        -1 => Sign::Minus,
        1 => Sign::Plus,
        _ => Sign::NoSign,
    };
    let mut digits = Vec::with_capacity(limbs.len() * 2);
    for &limb in limbs {
        digits.push(limb as u32);
        digits.push((limb >> 32) as u32);
    }
    Some(Int::from_bigint(BigInt::from_slice(s, &digits)))
}

/// Converts a [`zed_num::Rat`] into an owned RC runtime handle, returning
/// `Err(RtError::OutOfMemory)` without leaking intermediate handles on failure.
pub fn try_rat_to_owned_word(ctx: &mut RtContext, value: &Rat) -> Result<OwnedWord, RtError> {
    let num_w = try_int_to_owned_word(ctx, &value.num())?;
    let den_w = match try_int_to_owned_word(ctx, &value.den()) {
        Ok(w) => w,
        Err(err) => {
            let _ = ctx.heap.release(num_w);
            return Err(err);
        }
    };
    let tup = ctx.heap.alloc_tuple_owned(&[&num_w, &den_w]);
    let _ = ctx.heap.release(num_w);
    let _ = ctx.heap.release(den_w);
    let tup_w = tup?;
    let out = ctx.heap.alloc_atom_payload_owned(INTERNAL_RAT_TAG, &tup_w);
    let _ = ctx.heap.release(tup_w);
    out
}

/// Converts a [`zed_num::Rat`] into an owned RC runtime handle, falling back to
/// `OwnedWord::atom(alloc_failed)` on heap budget exhaustion.
pub fn rat_to_owned_word_with_atom(
    ctx: &mut RtContext,
    value: &Rat,
    alloc_failed: u32,
) -> OwnedWord {
    try_rat_to_owned_word(ctx, value).unwrap_or_else(|_| OwnedWord::atom(alloc_failed))
}

/// Converts a [`zed_num::Rat`] into an owned RC runtime handle.
pub fn rat_to_owned_word(ctx: &mut RtContext, value: &Rat) -> OwnedWord {
    rat_to_owned_word_with_atom(ctx, value, builtin_atom::ALLOC_FAILED)
}

/// Decodes an internal `Rat` handle back into a [`zed_num::Rat`].
#[must_use]
pub fn word_ref_to_rat(ctx: &RtContext, word: WordRef<'_>) -> Option<Rat> {
    let (id, tup) = ctx.heap.inspect_atom_payload(word).ok()?;
    if id != INTERNAL_RAT_TAG {
        return None;
    }
    let items = ctx.heap.inspect_tuple_items(tup).ok()?;
    let [num_w, den_w] = items.as_slice() else {
        return None;
    };
    Rat::new(word_ref_to_int(ctx, *num_w)?, word_ref_to_int(ctx, *den_w)?).ok()
}

/// Returns `Some(atom_id)` when `word` is a user/failure atom (excluding internal
/// `Rat`, `Bytes`, and multi-payload encodings).
#[must_use]
pub fn user_atom_id_of_ref(ctx: &RtContext, word: WordRef<'_>) -> Option<u32> {
    if let Some(id) = word.as_atom() {
        return (id != zed_rt::abi::PAR_BOOL_CANCELLED_ATOM).then_some(id);
    }
    if let Ok((id, _)) = ctx.heap.inspect_atom_payload(word)
        && id != INTERNAL_RAT_TAG
        && id != INTERNAL_BYTES_TAG
        && id != INTERNAL_MULTI_PAYLOAD_TAG
        && id != INTERNAL_RESOURCE_TAG
    {
        return Some(id);
    }
    None
}

/// Safely encodes an atom with `0`, `1`, or `>= 2` payload handles belonging to `ctx.heap`.
pub fn encode_atom_payload_owned(
    ctx: &mut RtContext,
    atom_id: u32,
    items: &[&OwnedWord],
) -> Result<OwnedWord, RtError> {
    match items {
        [] => Ok(OwnedWord::atom(atom_id)),
        [single] => ctx.heap.alloc_atom_payload_owned(atom_id, single),
        many => {
            let tup = ctx.heap.alloc_tuple_owned(many)?;
            let marker = match ctx
                .heap
                .alloc_atom_payload_owned(INTERNAL_MULTI_PAYLOAD_TAG, &tup)
            {
                Ok(m) => {
                    let _ = ctx.heap.release(tup);
                    m
                }
                Err(err) => {
                    let _ = ctx.heap.release(tup);
                    return Err(err);
                }
            };
            let out = ctx.heap.alloc_atom_payload_owned(atom_id, &marker);
            let _ = ctx.heap.release(marker);
            out
        }
    }
}

/// Safely decodes a bare, single-payload, or multi-payload user atom handle into
/// `(atom_id, payload_refs)` bound to `&'a RtContext`.
#[must_use]
pub fn decode_atom_payload_ref<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
) -> Option<(u32, Vec<WordRef<'a>>)> {
    if let Some(id) = word.as_atom() {
        return (id != zed_rt::abi::PAR_BOOL_CANCELLED_ATOM).then_some((id, Vec::new()));
    }
    let id = user_atom_id_of_ref(ctx, word)?;
    let (_, pay) = ctx.heap.inspect_atom_payload(word).ok()?;
    if let Ok((INTERNAL_MULTI_PAYLOAD_TAG, inner)) = ctx.heap.inspect_atom_payload(pay)
        && let Ok(items) = ctx.heap.inspect_tuple_items(inner)
    {
        return Some((id, items));
    }
    Some((id, vec![pay]))
}

/// Safely computes iterative IEEE-754 structural equality on two borrowed handles
/// after verifying both belong to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "heap-verified WordRef bridge to raw word_surface_eq"
)]
pub fn word_ref_surface_eq<'a>(
    ctx: &'a RtContext,
    lhs: WordRef<'a>,
    rhs: WordRef<'a>,
) -> Result<bool, RtError> {
    if !ctx.heap.owns_word_ref(lhs) || !ctx.heap.owns_word_ref(rhs) {
        return Err(RtError::RefCount {
            reason: "WordRef does not belong to this RtHeap",
        });
    }
    // SAFETY: Both `lhs` and `rhs` are lifetime-bound to `ctx.heap` and verified owned by it.
    Ok(unsafe { rt_cmp::word_surface_eq(ctx, lhs.as_word(), rhs.as_word()) })
}

/// Safely computes iterative IEEE-754 relational ordering on two borrowed handles
/// after verifying both belong to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "heap-verified WordRef bridge to raw word_ieee_order"
)]
pub fn word_ref_ieee_order<'a>(
    ctx: &'a RtContext,
    lhs: WordRef<'a>,
    rhs: WordRef<'a>,
) -> Result<Option<Option<Ordering>>, RtError> {
    if !ctx.heap.owns_word_ref(lhs) || !ctx.heap.owns_word_ref(rhs) {
        return Err(RtError::RefCount {
            reason: "WordRef does not belong to this RtHeap",
        });
    }
    // SAFETY: Both `lhs` and `rhs` are lifetime-bound to `ctx.heap` and verified owned by it.
    Ok(unsafe { rt_cmp::word_ieee_order(ctx, lhs.as_word(), rhs.as_word()) })
}

/// Safely formats a borrowed handle into Zed's deterministic canonical wire string
/// after verifying it belongs to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "heap-verified WordRef bridge to raw format_word_canonical"
)]
pub fn format_word_ref_canonical<'a>(
    ctx: &'a RtContext,
    word: WordRef<'a>,
) -> Result<String, RtError> {
    if !ctx.heap.owns_word_ref(word) {
        return Err(RtError::RefCount {
            reason: "WordRef does not belong to this RtHeap",
        });
    }
    // SAFETY: `word` is lifetime-bound to `ctx.heap` and verified owned by it.
    Ok(unsafe { rt_cmp::format_word_canonical(ctx, word.as_word()) })
}

#[expect(
    unsafe_code,
    reason = "traversing raw Word graph in RtHeap for closures"
)]
pub(crate) unsafe fn contains_closure(ctx: &RtContext, root: Word) -> bool {
    if root.tag() != tag::HEAP_PTR {
        return false;
    }
    // SAFETY: Caller guarantees `root` and all reachable heap words live in `ctx.heap`.
    unsafe {
        let Ok(hdr) = ctx.heap.header(root) else {
            return false;
        };
        if hdr.tag == ObjTag::Closure {
            return true;
        }
        if matches!(
            hdr.tag,
            ObjTag::RopeLeaf
                | ObjTag::RopeConcat
                | ObjTag::BigInt
                | ObjTag::BytesSlice
                | ObjTag::Range
                | ObjTag::IntervalSet
                | ObjTag::FlatI64
                | ObjTag::FlatF64
        ) {
            return false;
        }
        let mut visited: FastHashSet<u64> = FastHashSet::default();
        let mut stack = vec![root];
        while let Some(w) = stack.pop() {
            if w.tag() != tag::HEAP_PTR || !visited.insert(w.payload_bits()) {
                continue;
            }
            let Ok(h) = ctx.heap.header(w) else {
                continue;
            };
            match h.tag {
                ObjTag::Closure => return true,
                tag => push_word_children(ctx, tag, w, &mut stack),
            }
        }
    }
    false
}

#[expect(
    unsafe_code,
    reason = "pushing child heap pointers from a live container Word"
)]
unsafe fn push_word_children(ctx: &RtContext, tag: ObjTag, w: Word, stack: &mut Vec<Word>) {
    // SAFETY: Caller verified `w` is live in `ctx.heap` and carries `tag`.
    unsafe {
        match tag {
            ObjTag::Tuple => push_heap_words(ctx.heap.tuple_items(w).unwrap_or(&[]), stack),
            ObjTag::Array => push_heap_words(ctx.heap.array_items(w).unwrap_or(&[]), stack),
            ObjTag::PamSeq => {
                push_heap_words(&ctx.heap.pam_seq_to_vec(w).unwrap_or_default(), stack);
            }
            ObjTag::PVecRoot => {
                let _ = ctx.heap.pvec_for_each(w, |e| push_if_heap(e, stack));
            }
            ObjTag::Record => {
                for f in ctx.heap.record_fields(w).unwrap_or(&[]) {
                    push_if_heap(f.value, stack);
                }
            }
            ObjTag::PMap | ObjTag::FlatMap => {
                for (k, v) in ctx.heap.pmap_entries(w).unwrap_or_default() {
                    push_if_heap(k, stack);
                    push_if_heap(v, stack);
                }
            }
            ObjTag::PSet => push_heap_words(&ctx.heap.pset_to_vec(w).unwrap_or_default(), stack),
            ObjTag::AtomPayload => {
                if let Ok((_, pay)) = ctx.heap.atom_payload_parts(w) {
                    push_if_heap(pay, stack);
                }
            }
            _ => {}
        }
    }
}

fn push_if_heap(w: Word, stack: &mut Vec<Word>) {
    if w.tag() == tag::HEAP_PTR {
        stack.push(w);
    }
}

fn push_heap_words(words: &[Word], stack: &mut Vec<Word>) {
    for &w in words {
        push_if_heap(w, stack);
    }
}

/// Per-function flag: function (or a reachable direct callee) constructs a `Lambda` closure.
pub(crate) const FUNC_MAY_LAMBDA: u8 = 1;
/// Per-function flag: function (or a reachable direct callee) performs an indirect closure
/// call (`ApplyTarget::Indirect`) or invokes a closure-accepting collection primitive.
pub(crate) const FUNC_MAY_INDIRECT: u8 = 2;

/// Computes per-function transitive closure-activity flags ([`FUNC_MAY_LAMBDA`],
/// [`FUNC_MAY_INDIRECT`]) across all nested regions and `ApplyTarget::Direct` call edges
/// in `O(|nodes| + |edges|)` iterative time.
pub(crate) fn compute_func_closure_flags(zir: &ZirModule) -> Vec<u8> {
    let n = zir.funcs.len();
    let mut flags = vec![0u8; n];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut stack: Vec<RegionId> = Vec::new();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let fi = fid.0 as usize;
        stack.clear();
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            if let Some(reg) = zir.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = zir.nodes.get(nid) {
                        record_closure_node(
                            zir,
                            fi,
                            nid,
                            node.kind,
                            &mut flags,
                            &mut callers,
                            &mut stack,
                        );
                    }
                }
            }
        }
    }
    let mut worklist: Vec<usize> = (0..n).filter(|&i| flags[i] != 0).collect();
    while let Some(callee) = worklist.pop() {
        let cf = flags[callee];
        for &caller in &callers[callee] {
            let next = flags[caller] | cf;
            if next != flags[caller] {
                flags[caller] = next;
                worklist.push(caller);
            }
        }
    }
    flags
}

fn record_closure_node(
    zir: &ZirModule,
    fi: usize,
    nid: NodeId,
    kind: NodeKind,
    flags: &mut [u8],
    callers: &mut [Vec<usize>],
    stack: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Lambda { body, .. } => {
            flags[fi] |= FUNC_MAY_LAMBDA;
            stack.push(body);
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => flags[fi] |= FUNC_MAY_INDIRECT,
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            if let Some(slot) = callers.get_mut(callee.0 as usize) {
                slot.push(fi);
            }
        }
        NodeKind::Prim(op) if prim_may_invoke_closure(zir, nid, op) => {
            flags[fi] |= FUNC_MAY_INDIRECT;
        }
        NodeKind::Theta { body } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            if let Some(slice) = zir.else_arms(arms) {
                stack.extend(slice.iter().map(|arm| arm.handler));
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

fn const_int_input(zir: &ZirModule, inputs: &[ValueId], idx: usize) -> Option<i64> {
    let vid = *inputs.get(idx)?;
    let ValueOrigin::NodeOutput { node, index: 0 } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

fn is_local_lambda(zir: &ZirModule, vid: ValueId) -> bool {
    matches!(
        zir.values.get(vid).map(|v| v.origin),
        Some(ValueOrigin::NodeOutput { node, index: 0 })
            if matches!(zir.nodes.get(node).map(|n| n.kind), Some(NodeKind::Lambda { .. }))
    )
}

fn prim_may_invoke_closure(zir: &ZirModule, nid: NodeId, op: PrimOp) -> bool {
    let inputs = zir.node_inputs(nid).unwrap_or(&[]);
    match op {
        PrimOp::SeqSort => {
            const_int_input(zir, inputs, 1).is_none_or(|f| (f & 8) == 0 && (f & 4) != 0)
                && inputs.get(2).is_none_or(|&v| !is_local_lambda(zir, v))
        }
        PrimOp::SeqSliceByKey => {
            const_int_input(zir, inputs, 1).is_none_or(|f| (f & 2) != 0)
                && inputs.last().is_none_or(|&v| !is_local_lambda(zir, v))
        }
        PrimOp::PrefixScan => {
            const_int_input(zir, inputs, 1).is_none_or(|f| ((f >> 5) & 0x1F) == 0)
                && inputs.get(2).is_none_or(|&v| !is_local_lambda(zir, v))
        }
        PrimOp::Join3 => {
            const_int_input(zir, inputs, 2).is_none_or(|f| (f & 1024) != 0)
                && inputs
                    .get(3..)
                    .is_none_or(|hs| hs.iter().any(|&v| !is_local_lambda(zir, v)))
        }
        PrimOp::SeqChunkBy | PrimOp::Discard | PrimOp::Group => {
            inputs.get(1).is_none_or(|&v| !is_local_lambda(zir, v))
        }
        PrimOp::Reindex => {
            inputs.len() < 2 || inputs[1..].iter().any(|&v| !is_local_lambda(zir, v))
        }
        _ => false,
    }
}
