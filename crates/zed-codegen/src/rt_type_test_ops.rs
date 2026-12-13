//! Wire indexing and scalar/carrier leaf matchers for [`crate::rt_type_test`]
//! (standalone-compatible with `libzed_aot_rt.a`).

use std::cmp::Ordering;

use zed_num::Int;
use zed_rt::{ObjTag, RtContext, Word};

use crate::abi_map::INTERNAL_BYTES_TAG;
use crate::rt_arith::{word_to_int, word_to_rat};
use crate::rt_cmp::is_rope;
use crate::rt_shims::user_atom_id_of;

pub(crate) const INLINE_CAP: usize = 32;

#[derive(Clone)]
pub(crate) enum Task {
    Eval {
        node: usize,
        word: Word,
    },
    Not,
    Any {
        node: usize,
        next_idx: usize,
        word: Word,
    },
    All {
        node: usize,
        next_idx: usize,
        word: Word,
    },
    Tuple {
        node: usize,
        next_idx: usize,
        tup_word: Word,
    },
    Record {
        node: usize,
        next_idx: usize,
        rec_word: Word,
    },
    ArraySlice {
        elem_node: usize,
        next_idx: usize,
        arr_word: Word,
    },
    ArrayVec {
        elem_node: usize,
        next_idx: usize,
        items: Vec<Word>,
    },
}

pub(crate) struct TaskStack {
    inline: [Option<Task>; INLINE_CAP],
    inline_len: usize,
    overflow: Vec<Task>,
}

impl TaskStack {
    pub(crate) const fn new() -> Self {
        Self {
            inline: [const { None }; INLINE_CAP],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    pub(crate) fn push(&mut self, task: Task) {
        if self.overflow.is_empty() && self.inline_len < INLINE_CAP {
            self.inline[self.inline_len] = Some(task);
            self.inline_len += 1;
        } else {
            self.overflow.push(task);
        }
    }

    pub(crate) fn pop(&mut self) -> Option<Task> {
        if let Some(t) = self.overflow.pop() {
            return Some(t);
        }
        if self.inline_len > 0 {
            self.inline_len -= 1;
            return self.inline[self.inline_len].take();
        }
        None
    }
}

pub(crate) fn step_comb_cont(
    b: &[u8],
    pos: usize,
    node: usize,
    next_idx: usize,
    word: Word,
    is_any: bool,
    stack: &mut TaskStack,
) {
    let len = read_u32_at(b, pos + 1).unwrap_or(0) as usize;
    if next_idx < len {
        let child = read_u32_at(b, pos + 5 + next_idx * 4).unwrap_or(0) as usize;
        stack.push(if is_any {
            Task::Any {
                node,
                next_idx: next_idx + 1,
                word,
            }
        } else {
            Task::All {
                node,
                next_idx: next_idx + 1,
                word,
            }
        });
        stack.push(Task::Eval { node: child, word });
    }
}

pub(crate) fn eval_comb_node(
    b: &[u8],
    offs: &[usize],
    pos: usize,
    op: u8,
    node: usize,
    word: Word,
    stack: &mut TaskStack,
) -> Option<bool> {
    let len = read_u32_at(b, pos + 1)? as usize;
    if len == 0 {
        return Some(op == 13);
    }
    let first = read_u32_at(b, pos + 5)? as usize;
    if first >= offs.len() {
        return Some(false);
    }
    if op == 12 {
        stack.push(Task::Any {
            node,
            next_idx: 1,
            word,
        });
    } else {
        stack.push(Task::All {
            node,
            next_idx: 1,
            word,
        });
    }
    stack.push(Task::Eval { node: first, word });
    None
}

pub(crate) fn index_node_offsets(bytes: &[u8], count: usize, out: &mut [usize]) -> bool {
    let mut cur = 17usize;
    for slot in out.iter_mut().take(count) {
        *slot = cur;
        let Some(next) = skip_node(bytes, cur) else {
            return false;
        };
        cur = next;
    }
    cur == bytes.len()
}

pub(crate) fn read_u32_at(b: &[u8], pos: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*b.get(pos..)?.first_chunk::<4>()?))
}

pub(crate) fn read_i64_at(b: &[u8], pos: usize) -> Option<i64> {
    Some(i64::from_le_bytes(*b.get(pos..)?.first_chunk::<8>()?))
}

pub(crate) fn read_u64_at(b: &[u8], pos: usize) -> Option<u64> {
    Some(u64::from_le_bytes(*b.get(pos..)?.first_chunk::<8>()?))
}

fn skip_node(b: &[u8], pos: usize) -> Option<usize> {
    let op = *b.get(pos)?;
    match op {
        0 | 1 => pos.checked_add(2),
        2 | 5 => pos.checked_add(18),
        3 => pos.checked_add(17),
        4 => {
            let n = read_u32_at(b, pos + 1)? as usize;
            pos.checked_add(5)?.checked_add(n.checked_mul(16)?)
        }
        6 | 7 | 11 | 14 => pos.checked_add(5),
        8 => pos.checked_add(9),
        9 | 12 | 13 => {
            let n = read_u32_at(b, pos + 1)? as usize;
            pos.checked_add(5)?.checked_add(n.checked_mul(4)?)
        }
        10 => {
            let n = read_u32_at(b, pos + 2)? as usize;
            pos.checked_add(6)?.checked_add(n.checked_mul(8)?)
        }
        _ => None,
    }
}

#[expect(unsafe_code, reason = "checking runtime Word carrier tag")]
pub(crate) unsafe fn matches_carrier(ctx: &RtContext, code: u8, word: Word) -> bool {
    // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
    unsafe {
        match code {
            0 => word.is_unit(),
            1 => word.is_bool(),
            2 => word.is_int() || ctx.heap.header(word).is_ok_and(|h| h.tag == ObjTag::BigInt),
            3 => word_to_rat(ctx, word).is_some(),
            4 => word.is_f64(),
            5 => is_rope(ctx, word),
            6 => {
                word.is_small_bytes()
                    || ctx
                        .heap
                        .header(word)
                        .is_ok_and(|h| matches!(h.tag, ObjTag::BytesBuf | ObjTag::BytesSlice))
                    || ctx
                        .heap
                        .atom_payload_parts(word)
                        .is_ok_and(|(id, _)| id == INTERNAL_BYTES_TAG)
            }
            7 => ctx.heap.header(word).is_ok_and(|h| {
                matches!(
                    h.tag,
                    ObjTag::Array
                        | ObjTag::PVecRoot
                        | ObjTag::PamSeq
                        | ObjTag::FlatI64
                        | ObjTag::FlatF64
                )
            }),
            8 => ctx.heap.header(word).is_ok_and(|h| h.tag == ObjTag::PSet),
            9 => ctx
                .heap
                .header(word)
                .is_ok_and(|h| matches!(h.tag, ObjTag::PMap | ObjTag::FlatMap)),
            10 => ctx.heap.header(word).is_ok_and(|h| h.tag == ObjTag::Range),
            11 => ctx
                .heap
                .header(word)
                .is_ok_and(|h| h.tag == ObjTag::IntervalSet),
            12 => ctx.heap.header(word).is_ok_and(|h| h.tag == ObjTag::Record),
            13 => ctx.heap.header(word).is_ok_and(|h| h.tag == ObjTag::Tuple),
            14 => ctx
                .heap
                .header(word)
                .is_ok_and(|h| h.tag == ObjTag::Closure),
            15 => user_atom_id_of(ctx, word).is_some(),
            16 => true,
            _ => false,
        }
    }
}

#[expect(
    unsafe_code,
    reason = "checking IntBound against inline or BigInt Word"
)]
pub(crate) unsafe fn matches_int_bound(ctx: &RtContext, b: &[u8], pos: usize, word: Word) -> bool {
    let flags = b[pos + 1];
    let has_lo = (flags & 1) != 0;
    let has_hi = (flags & 2) != 0;
    let Some(lo) = read_i64_at(b, pos + 2) else {
        return false;
    };
    let Some(hi) = read_i64_at(b, pos + 10) else {
        return false;
    };
    if let Some(x) = word.as_int() {
        return (!has_lo || x >= lo) && (!has_hi || x <= hi);
    }
    // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
    let Some(n) = (unsafe { word_to_int(ctx, word) }) else {
        return false;
    };
    (!has_lo || n >= Int::from(lo)) && (!has_hi || n <= Int::from(hi))
}

#[expect(unsafe_code, reason = "checking IntMod against inline or BigInt Word")]
pub(crate) unsafe fn matches_int_mod(ctx: &RtContext, b: &[u8], pos: usize, word: Word) -> bool {
    let Some(modulus) = read_i64_at(b, pos + 1) else {
        return false;
    };
    let Some(rem) = read_i64_at(b, pos + 9) else {
        return false;
    };
    if modulus <= 0 {
        return false;
    }
    if let Some(x) = word.as_int() {
        return x.rem_euclid(modulus) == rem;
    }
    // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
    let Some(n) = (unsafe { word_to_int(ctx, word) }) else {
        return false;
    };
    n.rem_positive(&Int::from(modulus))
        .is_ok_and(|r| r == Int::from(rem))
}

#[expect(unsafe_code, reason = "checking IntSet against inline or BigInt Word")]
pub(crate) unsafe fn matches_int_set(ctx: &RtContext, b: &[u8], pos: usize, word: Word) -> bool {
    let Some(len) = read_u32_at(b, pos + 1).map(|n| n as usize) else {
        return false;
    };
    let x = if let Some(v) = word.as_int() {
        v
    } else {
        // SAFETY: Caller guarantees `word` is live in `ctx.heap`.
        let Some(v) = (unsafe { word_to_int(ctx, word) }).and_then(|n| n.to_i64()) else {
            return false;
        };
        v
    };
    let (mut lo_i, mut hi_i) = (0usize, len);
    while lo_i < hi_i {
        let mid = lo_i + (hi_i - lo_i) / 2;
        let off = pos + 5 + mid * 16;
        let (Some(iv_lo), Some(iv_hi)) = (read_i64_at(b, off), read_i64_at(b, off + 8)) else {
            return false;
        };
        if x < iv_lo {
            hi_i = mid;
        } else if x > iv_hi {
            lo_i = mid + 1;
        } else {
            return true;
        }
    }
    false
}

pub(crate) fn matches_float_bound(b: &[u8], pos: usize, word: Word) -> bool {
    let Some(x) = word.as_f64() else {
        return false;
    };
    let flags = b[pos + 1];
    let (has_lo, has_hi, may_nan) = ((flags & 1) != 0, (flags & 2) != 0, (flags & 4) != 0);
    if x.is_nan() {
        return may_nan;
    }
    if has_lo
        && read_u64_at(b, pos + 2)
            .is_none_or(|lb| x.total_cmp(&f64::from_bits(lb)) == Ordering::Less)
    {
        return false;
    }
    if has_hi
        && read_u64_at(b, pos + 10)
            .is_none_or(|hb| x.total_cmp(&f64::from_bits(hb)) == Ordering::Greater)
    {
        return false;
    }
    true
}

#[cfg(test)]
#[path = "rt_type_test_ops_tests.rs"]
mod tests;
