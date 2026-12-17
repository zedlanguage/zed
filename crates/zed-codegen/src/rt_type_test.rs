//! Standalone zero-allocation C-ABI runtime evaluator for `ZEDTY\x01\x00\x00`
//! dynamic type-test descriptors (`R1-07b/lower-expr`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RtContext, Word};

use crate::abi_map::INTERNAL_MULTI_PAYLOAD_TAG;
use crate::rt_shims::{ctx_ref, slice_from_raw, user_atom_id_of};
use crate::rt_type_test_ops::{
    EvalStep, INLINE_CAP, Task, TaskStack, eval_comb_node, index_node_offsets, matches_carrier,
    matches_float_bound, matches_int_bound, matches_int_mod, matches_int_set, read_u32_at,
    step_comb_cont,
};

const TYPE_TEST_MAGIC: &[u8; 8] = b"ZEDTY\x01\x00\x00";
const MAX_TYPE_TEST_STEPS: usize = 1 << 20;

/// Evaluates a pinned `.rodata` `ZEDTY\x01\x00\x00` descriptor against borrowed
/// `Word(wt, wp)`, returning `1` on match and `0` otherwise with zero heap
/// allocations on scalar and shallow compound checks.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for dynamic type tests")]
pub(crate) unsafe extern "C" fn zed_jit_type_test(
    ctx: *const RtContext,
    spec_ptr: *const u8,
    spec_len: usize,
    wt: u64,
    wp: u64,
) -> u8 {
    // SAFETY: Caller passes valid `ctx`, pinned `.rodata` descriptor slice, and live `Word`.
    unsafe {
        let (Some(c), Some(bytes)) = (ctx_ref(ctx), slice_from_raw(spec_ptr, spec_len)) else {
            return 0;
        };
        let w = Word::from_raw_parts(wt, wp);
        u8::from(eval_type_test_word(c, bytes, w))
    }
}

#[expect(unsafe_code, reason = "inspecting live RtHeap word in type test")]
unsafe fn eval_type_test_word(ctx: &RtContext, bytes: &[u8], root_word: Word) -> bool {
    if bytes.len() < 17 || &bytes[..8] != TYPE_TEST_MAGIC {
        return false;
    }
    let negated = (bytes[8] & 1) != 0;
    let root = u32::from_le_bytes([bytes[9], bytes[10], bytes[11], bytes[12]]) as usize;
    let count = u32::from_le_bytes([bytes[13], bytes[14], bytes[15], bytes[16]]) as usize;
    if count == 0 || root >= count || count > (bytes.len() - 17) / 2 {
        return false;
    }
    let mut inline_offs = [0usize; INLINE_CAP];
    let mut heap_offs = Vec::new();
    let offs: &[usize] = if count <= INLINE_CAP {
        if !index_node_offsets(bytes, count, &mut inline_offs[..count]) {
            return false;
        }
        &inline_offs[..count]
    } else {
        heap_offs.resize(count, 0);
        if !index_node_offsets(bytes, count, &mut heap_offs) {
            return false;
        }
        &heap_offs
    };
    // SAFETY: Caller guarantees `root_word` and reachable children live in `ctx.heap`.
    let hit = unsafe { eval_indexed(ctx, bytes, offs, root, root_word) };
    if negated { !hit } else { hit }
}

#[expect(unsafe_code, reason = "iterative RtHeap Word type-test walker")]
unsafe fn eval_indexed(
    ctx: &RtContext,
    b: &[u8],
    offs: &[usize],
    root: usize,
    root_word: Word,
) -> bool {
    let mut stack = TaskStack::new();
    stack.push(Task::Eval {
        node: root,
        word: root_word,
    });
    let mut result = false;
    let mut steps = 0usize;

    while let Some(task) = stack.pop() {
        steps += 1;
        if steps > MAX_TYPE_TEST_STEPS {
            return false;
        }
        match task {
            Task::Eval { node, word } => {
                // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
                if let EvalStep::Done(leaf) =
                    // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
                    unsafe { step_eval(ctx, b, offs, node, word, &mut stack) }
                {
                    result = leaf;
                }
            }
            Task::Not => result = !result,
            other => {
                // SAFETY: All queued Words come from live `root_word` descendants.
                unsafe { step_cont(ctx, b, offs, other, &mut result, &mut stack) };
            }
        }
    }
    result
}

#[expect(unsafe_code, reason = "stepping compound type-test continuations")]
unsafe fn step_cont(
    ctx: &RtContext,
    b: &[u8],
    offs: &[usize],
    task: Task,
    result: &mut bool,
    stack: &mut TaskStack,
) {
    match task {
        Task::Any {
            node,
            next_idx,
            word,
        } if !*result => step_comb_cont(b, offs[node], node, next_idx, word, true, stack),
        Task::All {
            node,
            next_idx,
            word,
        } if *result => step_comb_cont(b, offs[node], node, next_idx, word, false, stack),
        Task::Tuple {
            node,
            next_idx,
            tup_word,
        } if *result => {
            // SAFETY: `tup_word` was validated as a live Tuple word.
            unsafe { step_tuple_cont(ctx, b, offs[node], node, next_idx, tup_word, stack) };
        }
        Task::Record {
            node,
            next_idx,
            rec_word,
        } if *result => {
            // SAFETY: `rec_word` was validated as a live Record word.
            unsafe {
                step_record_cont(ctx, b, offs[node], node, next_idx, rec_word, result, stack)
            };
        }
        Task::ArraySlice {
            elem_node,
            next_idx,
            arr_word,
        } if *result => {
            // SAFETY: Caller guarantees `arr_word` is a live Array word.
            if let Ok(items) = unsafe { ctx.heap.array_items(arr_word) }
                && let Some(&ew) = items.get(next_idx)
            {
                stack.push(Task::ArraySlice {
                    elem_node,
                    next_idx: next_idx + 1,
                    arr_word,
                });
                stack.push(Task::Eval {
                    node: elem_node,
                    word: ew,
                });
            }
        }
        Task::ArrayVec {
            elem_node,
            next_idx,
            items,
        } if *result => {
            if let Some(&ew) = items.get(next_idx) {
                stack.push(Task::ArrayVec {
                    elem_node,
                    next_idx: next_idx + 1,
                    items,
                });
                stack.push(Task::Eval {
                    node: elem_node,
                    word: ew,
                });
            }
        }
        _ => {}
    }
}

#[expect(unsafe_code, reason = "reading Tuple element from live RtHeap Word")]
unsafe fn step_tuple_cont(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    node: usize,
    next_idx: usize,
    tup_word: Word,
    stack: &mut TaskStack,
) {
    let len = read_u32_at(b, pos + 1).unwrap_or(0) as usize;
    if next_idx >= len {
        return;
    }
    // SAFETY: Caller guarantees `tup_word` is a live Tuple word.
    let Ok(items) = (unsafe { ctx.heap.tuple_items(tup_word) }) else {
        return;
    };
    if let Some(&ew) = items.get(next_idx) {
        let child = read_u32_at(b, pos + 5 + next_idx * 4).unwrap_or(0) as usize;
        stack.push(Task::Tuple {
            node,
            next_idx: next_idx + 1,
            tup_word,
        });
        stack.push(Task::Eval {
            node: child,
            word: ew,
        });
    }
}

#[expect(unsafe_code, reason = "reading Record field from live RtHeap Word")]
#[expect(
    clippy::too_many_arguments,
    reason = "record continuation threads ctx, wire slice, pos, node, field idx, word, result, and stack"
)]
unsafe fn step_record_cont(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    node: usize,
    next_idx: usize,
    rec_word: Word,
    result: &mut bool,
    stack: &mut TaskStack,
) {
    let len = read_u32_at(b, pos + 2).unwrap_or(0) as usize;
    if next_idx >= len {
        return;
    }
    // SAFETY: Caller guarantees `rec_word` is a live Record word.
    let Ok(fields) = (unsafe { ctx.heap.record_fields(rec_word) }) else {
        return;
    };
    let k = read_u32_at(b, pos + 6 + next_idx * 8).unwrap_or(0);
    let pred = read_u32_at(b, pos + 10 + next_idx * 8).unwrap_or(0) as usize;
    let Ok(fi) = fields.binary_search_by_key(&k, |f| f.key) else {
        *result = false;
        return;
    };
    stack.push(Task::Record {
        node,
        next_idx: next_idx + 1,
        rec_word,
    });
    stack.push(Task::Eval {
        node: pred,
        word: fields[fi].value,
    });
}

#[expect(unsafe_code, reason = "evaluating one ZEDTY node against live Word")]
unsafe fn step_eval(
    ctx: &RtContext,
    b: &[u8],
    offs: &[usize],
    node: usize,
    word: Word,
    stack: &mut TaskStack,
) -> EvalStep {
    let Some(&pos) = offs.get(node) else {
        return EvalStep::Done(false);
    };
    let Some(&op) = b.get(pos) else {
        return EvalStep::Done(false);
    };
    // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
    unsafe {
        match op {
            0 => EvalStep::Done(matches_carrier(ctx, b[pos + 1], word)),
            1 => EvalStep::Done(word.as_bool() == Some(b[pos + 1] != 0)),
            2 => EvalStep::Done(matches_int_bound(ctx, b, pos, word)),
            3 => EvalStep::Done(matches_int_mod(ctx, b, pos, word)),
            4 => EvalStep::Done(matches_int_set(ctx, b, pos, word)),
            5 => EvalStep::Done(matches_float_bound(b, pos, word)),
            6 => EvalStep::Done(user_atom_id_of(ctx, word) == read_u32_at(b, pos + 1)),
            7 => EvalStep::Done(word.as_atom() == read_u32_at(b, pos + 1)),
            14 => {
                let inner = read_u32_at(b, pos + 1).unwrap_or(u32::MAX) as usize;
                stack.push(Task::Not);
                stack.push(Task::Eval { node: inner, word });
                EvalStep::Pushed
            }
            8 => eval_atom_payload_node(ctx, b, pos, word, stack),
            9 => eval_tuple_node(ctx, b, pos, node, word, stack),
            10 => eval_record_node(ctx, b, pos, node, word, stack),
            11 => eval_array_node(ctx, b, pos, word, stack),
            12 | 13 => {
                let before = stack.len();
                match eval_comb_node(b, offs, pos, op, node, word, stack) {
                    Some(v) => EvalStep::Done(v),
                    None if stack.len() > before => EvalStep::Pushed,
                    None => EvalStep::Done(false),
                }
            }
            _ => EvalStep::Done(false),
        }
    }
}

#[expect(unsafe_code, reason = "evaluating AtomPayload node against live Word")]
unsafe fn eval_atom_payload_node(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    word: Word,
    stack: &mut TaskStack,
) -> EvalStep {
    let tag = read_u32_at(b, pos + 1).unwrap_or(u32::MAX);
    let pn = read_u32_at(b, pos + 5).unwrap_or(u32::MAX);
    // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
    let Ok((id, pay)) = (unsafe { ctx.heap.atom_payload_parts(word) }) else {
        return EvalStep::Done(false);
    };
    // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
    let uid = unsafe { user_atom_id_of(ctx, word) };
    if id != tag || uid != Some(tag) {
        return EvalStep::Done(false);
    }
    // SAFETY: `pay` was extracted from a live AtomPayload in `ctx.heap`.
    let inner = match unsafe { ctx.heap.atom_payload_parts(pay) } {
        Ok((INTERNAL_MULTI_PAYLOAD_TAG, tup)) => tup,
        _ => pay,
    };
    stack.push(Task::Eval {
        node: pn as usize,
        word: inner,
    });
    EvalStep::Pushed
}

#[expect(unsafe_code, reason = "evaluating Tuple node against live Word")]
unsafe fn eval_tuple_node(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    node: usize,
    word: Word,
    stack: &mut TaskStack,
) -> EvalStep {
    let len = read_u32_at(b, pos + 1).unwrap_or(0) as usize;
    // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
    let Ok(items) = (unsafe { ctx.heap.tuple_items(word) }) else {
        return EvalStep::Done(false);
    };
    if items.len() != len {
        return EvalStep::Done(false);
    }
    if len == 0 {
        return EvalStep::Done(true);
    }
    let first_child = read_u32_at(b, pos + 5).unwrap_or(u32::MAX);
    stack.push(Task::Tuple {
        node,
        next_idx: 1,
        tup_word: word,
    });
    stack.push(Task::Eval {
        node: first_child as usize,
        word: items[0],
    });
    EvalStep::Pushed
}

#[expect(unsafe_code, reason = "evaluating Record node against live Word")]
unsafe fn eval_record_node(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    node: usize,
    word: Word,
    stack: &mut TaskStack,
) -> EvalStep {
    let open = b[pos + 1] != 0;
    let len = read_u32_at(b, pos + 2).unwrap_or(0) as usize;
    // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
    let Ok(fields) = (unsafe { ctx.heap.record_fields(word) }) else {
        return EvalStep::Done(false);
    };
    if (!open && fields.len() != len) || fields.len() < len {
        return EvalStep::Done(false);
    }
    let mut first = None;
    for i in 0..len {
        let k = read_u32_at(b, pos + 6 + i * 8).unwrap_or(0);
        let pred = read_u32_at(b, pos + 10 + i * 8).unwrap_or(u32::MAX);
        let Ok(fi) = fields.binary_search_by_key(&k, |f| f.key) else {
            return EvalStep::Done(false);
        };
        if i == 0 {
            first = Some((pred as usize, fields[fi].value));
        }
    }
    let Some((fp, fval)) = first else {
        return EvalStep::Done(true);
    };
    stack.push(Task::Record {
        node,
        next_idx: 1,
        rec_word: word,
    });
    stack.push(Task::Eval {
        node: fp,
        word: fval,
    });
    EvalStep::Pushed
}

#[expect(unsafe_code, reason = "evaluating Array node against live Word")]
unsafe fn eval_array_node(
    ctx: &RtContext,
    b: &[u8],
    pos: usize,
    word: Word,
    stack: &mut TaskStack,
) -> EvalStep {
    let elem_node = read_u32_at(b, pos + 1).unwrap_or(u32::MAX) as usize;
    // SAFETY: Caller guarantees `word` lives in `ctx.heap`.
    unsafe {
        let Ok(hdr) = ctx.heap.header(word) else {
            return EvalStep::Done(false);
        };
        match hdr.tag {
            ObjTag::Array => {
                let Ok(items) = ctx.heap.array_items(word) else {
                    return EvalStep::Done(false);
                };
                let Some(&first) = items.first() else {
                    return EvalStep::Done(true);
                };
                stack.push(Task::ArraySlice {
                    elem_node,
                    next_idx: 1,
                    arr_word: word,
                });
                stack.push(Task::Eval {
                    node: elem_node,
                    word: first,
                });
                EvalStep::Pushed
            }
            ObjTag::PVecRoot | ObjTag::PamSeq | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                let Ok(items) = (match hdr.tag {
                    ObjTag::PVecRoot => ctx.heap.pvec_to_vec(word),
                    ObjTag::PamSeq => ctx.heap.pam_seq_to_vec(word),
                    _ => ctx.heap.flat_to_words(word),
                }) else {
                    return EvalStep::Done(false);
                };
                let Some(&first) = items.first() else {
                    return EvalStep::Done(true);
                };
                stack.push(Task::ArrayVec {
                    elem_node,
                    next_idx: 1,
                    items,
                });
                stack.push(Task::Eval {
                    node: elem_node,
                    word: first,
                });
                EvalStep::Pushed
            }
            _ => EvalStep::Done(false),
        }
    }
}
