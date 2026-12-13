//! C-ABI runtime entrypoints for embedded PEG user grammars (`R7-03b/user-grammar`,
//! `design/02-02 §7`).
//!
//! Bridges compiled `ZUG1` bytecode blobs and [`crate::RtHeap`] [`Word`] values
//! using strictly iterative conversion worklists (safe at arbitrary nesting depth,
//! `live_objects() == 0` on both success and error paths, zero compiler deps).

#![expect(
    unsafe_code,
    reason = "unmangled C-ABI entrypoints for compiled user grammar parse/serialize"
)]

use crate::abi::{ctx_mut, slice_from_raw};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::stack::RtContext;
use crate::user_grammar_rt::{
    RtGrammarMode, RtGrammarOutcome, RtGrammarProgram, RtGrammarSyntaxError, RtGrammarVal,
    decode_zug1, parse_bytes, parse_text, parse_text_recovering, serialize_bytes, serialize_text,
};
use crate::word::{Word, builtin_atom};

/// Parses UTF-8 text or raw bytes `args[2]` under rule `args[1]` of `ZUG1` table
/// `args[0]`. All inputs are borrowed; returns one owned [`Word`] (parsed value or
/// `#syntaxError(pos:, expected:)`).
///
/// Uses a packed `(args_ptr, args_len)` slice so all C-ABI parameters fit in
/// 5 scalar registers with zero struct-register straddling on x86_64 SysV / AArch64.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args_ptr` must point to
/// `args_len` initialized live [`Word`]s from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_user_grammar_parse(
    ctx: *mut RtContext,
    invalid_atom: u32,
    alloc_failed: u32,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller guarantees `ctx` and `(args_ptr, args_len)` satisfy C-ABI preconditions.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let [blob, rule_idx, input] = *args else {
        return Word::atom(invalid_atom);
    };
    let Some(prog) = decode_blob(&c.heap, blob) else {
        return Word::atom(invalid_atom);
    };
    let Some(ri) = rule_idx.as_int().and_then(|v| u32::try_from(v).ok()) else {
        return Word::atom(invalid_atom);
    };
    let outcome = match prog.mode {
        RtGrammarMode::Text => match c.heap.rope_to_string_inner(input) {
            Ok(text) => parse_text(&prog, ri, &text),
            Err(_) => RtGrammarOutcome::Invalid,
        },
        RtGrammarMode::Binary => match c.heap.bytes_as_slice_inner(input) {
            Ok(bytes) => parse_bytes(&prog, ri, &bytes),
            Err(_) => RtGrammarOutcome::Invalid,
        },
    };
    write_outcome(&mut c.heap, &prog, outcome, invalid_atom, alloc_failed)
}

/// Parses delimited text records in `args[2]` separated by `args[3]` with linear
/// error recovery under rule `args[1]` of `ZUG1` table `args[0]`.
/// All inputs are borrowed; returns one owned array [`Word`] of parsed values /
/// `#syntaxError(pos:, expected:)` atoms.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args_ptr` must point to
/// `args_len` initialized live [`Word`]s from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_user_grammar_parse_recover(
    ctx: *mut RtContext,
    invalid_atom: u32,
    alloc_failed: u32,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller guarantees `ctx` and `(args_ptr, args_len)` satisfy C-ABI preconditions.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let [blob, rule_idx, input, delim] = *args else {
        return Word::atom(invalid_atom);
    };
    let Some(prog) = decode_blob(&c.heap, blob) else {
        return Word::atom(invalid_atom);
    };
    let Some(ri) = rule_idx.as_int().and_then(|v| u32::try_from(v).ok()) else {
        return Word::atom(invalid_atom);
    };
    let (Ok(text), Ok(sep)) = (
        c.heap.rope_to_string_inner(input),
        c.heap.rope_to_string_inner(delim),
    ) else {
        return Word::atom(invalid_atom);
    };
    let Some(outcomes) = parse_text_recovering(&prog, ri, &text, &sep) else {
        return Word::atom(invalid_atom);
    };
    let mut words = Vec::with_capacity(outcomes.len());
    for outcome in outcomes {
        words.push(write_outcome(
            &mut c.heap,
            &prog,
            outcome,
            invalid_atom,
            alloc_failed,
        ));
    }
    let arr = c.heap.alloc_pvec_inner(&words);
    for w in words {
        let _ = c.heap.dec_rc_inner(w);
    }
    arr.unwrap_or_else(|_| Word::atom(alloc_failed))
}

/// Canonically prints `args[2]` under rule `args[1]` of `ZUG1` table `args[0]`
/// (returning `Utf8String` in text mode or `Bytes` in binary mode).
/// All inputs are borrowed; returns one owned [`Word`].
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args_ptr` must point to
/// `args_len` initialized live [`Word`]s from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_user_grammar_serialize(
    ctx: *mut RtContext,
    invalid_atom: u32,
    alloc_failed: u32,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller guarantees `ctx` and `(args_ptr, args_len)` satisfy C-ABI preconditions.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let [blob, rule_idx, value] = *args else {
        return Word::atom(invalid_atom);
    };
    let Some(prog) = decode_blob(&c.heap, blob) else {
        return Word::atom(invalid_atom);
    };
    let Some(ri) = rule_idx.as_int().and_then(|v| u32::try_from(v).ok()) else {
        return Word::atom(invalid_atom);
    };
    let Some(gval) = read_word_iter(&c.heap, prog.none_sym, value) else {
        return Word::atom(invalid_atom);
    };
    let outcome = match prog.mode {
        RtGrammarMode::Text => serialize_text(&prog, ri, &gval),
        RtGrammarMode::Binary => serialize_bytes(&prog, ri, &gval),
    };
    write_outcome(&mut c.heap, &prog, outcome, invalid_atom, alloc_failed)
}

fn decode_blob(heap: &RtHeap, blob: Word) -> Option<RtGrammarProgram> {
    let view = heap.bytes_as_slice_inner(blob).ok()?;
    decode_zug1(&view)
}

fn write_outcome(
    heap: &mut RtHeap,
    prog: &RtGrammarProgram,
    outcome: RtGrammarOutcome,
    invalid_atom: u32,
    alloc_failed: u32,
) -> Word {
    match outcome {
        RtGrammarOutcome::Ok(val) => write_grammar_val_iter(heap, prog.none_sym, &val)
            .unwrap_or_else(|_| Word::atom(alloc_failed)),
        RtGrammarOutcome::SyntaxError(err) => {
            write_syntax_error(heap, prog, &err).unwrap_or_else(|_| Word::atom(alloc_failed))
        }
        RtGrammarOutcome::Invalid => Word::atom(invalid_atom),
    }
}

fn write_syntax_error(
    heap: &mut RtHeap,
    prog: &RtGrammarProgram,
    err: &RtGrammarSyntaxError,
) -> Result<Word, RtError> {
    let exp_w = heap.alloc_rope_str(&err.expected)?;
    let rec = heap.alloc_record_inner(&[
        (prog.pos_sym, Word::int(err.pos)),
        (prog.expected_sym, exp_w),
    ]);
    let _ = heap.dec_rc_inner(exp_w);
    let rec = rec?;
    let atom = heap.alloc_atom_payload_inner(prog.syntax_error_sym, rec);
    let _ = heap.dec_rc_inner(rec);
    atom
}

enum WriteTask<'a> {
    Enter(&'a RtGrammarVal),
    FinishList(usize),
    FinishRecord(Vec<u32>),
}

fn write_grammar_val_iter(
    heap: &mut RtHeap,
    none_sym: u32,
    root: &RtGrammarVal,
) -> Result<Word, RtError> {
    let mut work = vec![WriteTask::Enter(root)];
    let mut vals: Vec<Word> = Vec::new();
    let res = (|| -> Result<Word, RtError> {
        while let Some(task) = work.pop() {
            match task {
                WriteTask::Enter(v) => match v {
                    RtGrammarVal::Str(s) => vals.push(heap.alloc_rope_str(s)?),
                    RtGrammarVal::Bytes(b) => vals.push(heap.alloc_bytes(b)?),
                    RtGrammarVal::Int(n) => vals.push(Word::int(*n)),
                    RtGrammarVal::F64(f) => vals.push(Word::f64(*f)),
                    RtGrammarVal::Bool(b) => vals.push(Word::bool(*b)),
                    RtGrammarVal::NoneAtom => vals.push(Word::atom(none_sym)),
                    RtGrammarVal::List(items) => {
                        work.push(WriteTask::FinishList(items.len()));
                        for it in items.iter().rev() {
                            work.push(WriteTask::Enter(it));
                        }
                    }
                    RtGrammarVal::Record(fields) => {
                        let syms: Vec<u32> = fields.iter().map(|(k, _)| *k).collect();
                        work.push(WriteTask::FinishRecord(syms));
                        for (_, fv) in fields.iter().rev() {
                            work.push(WriteTask::Enter(fv));
                        }
                    }
                },
                WriteTask::FinishList(len) => {
                    let start = vals.len().saturating_sub(len);
                    let items: Vec<Word> = vals.drain(start..).collect();
                    let out = heap.alloc_pvec_inner(&items);
                    for w in items {
                        let _ = heap.dec_rc_inner(w);
                    }
                    vals.push(out?);
                }
                WriteTask::FinishRecord(syms) => {
                    let start = vals.len().saturating_sub(syms.len());
                    let items: Vec<Word> = vals.drain(start..).collect();
                    let pairs: Vec<(u32, Word)> =
                        syms.into_iter().zip(items.iter().copied()).collect();
                    let out = heap.alloc_record_inner(&pairs);
                    for w in items {
                        let _ = heap.dec_rc_inner(w);
                    }
                    vals.push(out?);
                }
            }
        }
        Ok(vals.pop().unwrap_or_else(Word::unit))
    })();
    if res.is_err() {
        for w in vals {
            let _ = heap.dec_rc_inner(w);
        }
    }
    res
}

enum ReadTask {
    Enter(Word),
    FinishList(usize),
    FinishRecord(Vec<u32>),
}

fn read_word_iter(heap: &RtHeap, none_sym: u32, root: Word) -> Option<RtGrammarVal> {
    let mut work = vec![ReadTask::Enter(root)];
    let mut vals: Vec<RtGrammarVal> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            ReadTask::Enter(word) => {
                if let Some(n) = word.as_int() {
                    vals.push(RtGrammarVal::Int(n));
                } else if let Some(f) = word.as_f64() {
                    vals.push(RtGrammarVal::F64(f));
                } else if let Some(b) = word.as_bool() {
                    vals.push(RtGrammarVal::Bool(b));
                } else if let Some(atom) = word.as_atom() {
                    if atom != none_sym {
                        return None;
                    }
                    vals.push(RtGrammarVal::NoneAtom);
                } else {
                    push_heap_read_task(heap, word, &mut work, &mut vals)?;
                }
            }
            ReadTask::FinishList(len) => {
                let start = vals.len().saturating_sub(len);
                let items: Vec<RtGrammarVal> = vals.drain(start..).collect();
                vals.push(RtGrammarVal::List(items));
            }
            ReadTask::FinishRecord(syms) => {
                let start = vals.len().saturating_sub(syms.len());
                let items: Vec<RtGrammarVal> = vals.drain(start..).collect();
                let mut fields: Vec<(u32, RtGrammarVal)> = syms.into_iter().zip(items).collect();
                fields.sort_by_key(|(k, _)| *k);
                vals.push(RtGrammarVal::Record(fields));
            }
        }
    }
    vals.pop()
}

fn push_heap_read_task(
    heap: &RtHeap,
    word: Word,
    work: &mut Vec<ReadTask>,
    vals: &mut Vec<RtGrammarVal>,
) -> Option<()> {
    if word.is_small_str() {
        vals.push(RtGrammarVal::Str(heap.rope_to_string_inner(word).ok()?));
        return Some(());
    }
    if word.is_small_bytes() {
        vals.push(RtGrammarVal::Bytes(
            heap.bytes_as_slice_inner(word).ok()?.to_vec(),
        ));
        return Some(());
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            vals.push(RtGrammarVal::Str(heap.rope_to_string_inner(word).ok()?));
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            vals.push(RtGrammarVal::Bytes(
                heap.bytes_as_slice_inner(word).ok()?.to_vec(),
            ));
        }
        ObjTag::Record => {
            let raw = heap.record_fields_inner(word).ok()?;
            let syms: Vec<u32> = raw.iter().map(|rf| rf.key).collect();
            work.push(ReadTask::FinishRecord(syms));
            for rf in raw.iter().rev() {
                work.push(ReadTask::Enter(rf.value));
            }
        }
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let ws = heap.flat_to_words_inner(word).ok()?;
            work.push(ReadTask::FinishList(ws.len()));
            for &w in ws.iter().rev() {
                work.push(ReadTask::Enter(w));
            }
        }
        ObjTag::PVecRoot => {
            let ws = heap.pvec_to_vec_inner(word).ok()?;
            work.push(ReadTask::FinishList(ws.len()));
            for &w in ws.iter().rev() {
                work.push(ReadTask::Enter(w));
            }
        }
        ObjTag::Array => {
            let ws = heap.array_items_inner(word).ok()?;
            work.push(ReadTask::FinishList(ws.len()));
            for &w in ws.iter().rev() {
                work.push(ReadTask::Enter(w));
            }
        }
        ObjTag::PamSeq => {
            let ws = heap.pam_seq_to_vec_inner(word).ok()?;
            work.push(ReadTask::FinishList(ws.len()));
            for &w in ws.iter().rev() {
                work.push(ReadTask::Enter(w));
            }
        }
        _ => return None,
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::user_grammar_rt::ZUG1_MAGIC;

    fn tiny_text_zug1_blob() -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(ZUG1_MAGIC);
        b.push(0); // Text mode
        for sym in [10u32, 11, 12, 13] {
            b.extend_from_slice(&sym.to_le_bytes());
        }
        b.extend_from_slice(&1u32.to_le_bytes()); // 1 rule
        b.extend_from_slice(&1u16.to_le_bytes()); // name len = 1
        b.push(b'T');
        b.push(2); // Token
        b.push(0); // is_lr = false
        b.extend_from_slice(&0u32.to_le_bytes()); // root_expr = 0
        b.extend_from_slice(&0u16.to_le_bytes()); // field_syms len = 0
        b.extend_from_slice(&1u32.to_le_bytes()); // 1 expr
        b.push(0); // Literal
        b.extend_from_slice(&2u16.to_le_bytes()); // "ok"
        b.extend_from_slice(b"ok");
        b.extend_from_slice(&0u32.to_le_bytes()); // children len = 0
        b.extend_from_slice(&0u32.to_le_bytes()); // tags len = 0
        b
    }

    #[test]
    fn packed_abi_handles_null_ctx_short_args_and_roundtrip_without_leaks() {
        let mut ctx = RtContext::default();
        let inv = 99u32;
        let oom = 98u32;
        let empty: [Word; 0] = [];
        // SAFETY: Testing null context and zero-length argument slices fail closed.
        unsafe {
            assert_eq!(
                zed_rt_user_grammar_parse(std::ptr::null_mut(), inv, oom, empty.as_ptr(), 0)
                    .as_atom(),
                Some(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_user_grammar_parse_recover(
                    std::ptr::null_mut(),
                    inv,
                    oom,
                    empty.as_ptr(),
                    0
                )
                .as_atom(),
                Some(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_user_grammar_serialize(std::ptr::null_mut(), inv, oom, empty.as_ptr(), 0)
                    .as_atom(),
                Some(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_user_grammar_parse(&mut ctx, inv, oom, empty.as_ptr(), 0).as_atom(),
                Some(inv)
            );
            assert_eq!(
                zed_rt_user_grammar_parse_recover(&mut ctx, inv, oom, empty.as_ptr(), 0).as_atom(),
                Some(inv)
            );
            assert_eq!(
                zed_rt_user_grammar_serialize(&mut ctx, inv, oom, empty.as_ptr(), 0).as_atom(),
                Some(inv)
            );
        }

        let blob = ctx.heap.alloc_bytes(&tiny_text_zug1_blob()).unwrap();
        let input = ctx.heap.alloc_rope_str("ok").unwrap();
        let batch = ctx.heap.alloc_rope_str("ok\nno").unwrap();
        let delim = ctx.heap.alloc_rope_str("\n").unwrap();
        let parse_args = [blob, Word::int(0), input];
        let rec_args = [blob, Word::int(0), batch, delim];

        // SAFETY: `ctx` is exclusively borrowed and all `Word` arguments are live in `ctx.heap`.
        let (parsed, serialized, recovered) = unsafe {
            let p = zed_rt_user_grammar_parse(
                &mut ctx,
                inv,
                oom,
                parse_args.as_ptr(),
                parse_args.len(),
            );
            let ser_args = [blob, Word::int(0), p];
            let s = zed_rt_user_grammar_serialize(
                &mut ctx,
                inv,
                oom,
                ser_args.as_ptr(),
                ser_args.len(),
            );
            let r = zed_rt_user_grammar_parse_recover(
                &mut ctx,
                inv,
                oom,
                rec_args.as_ptr(),
                rec_args.len(),
            );
            (p, s, r)
        };
        assert_eq!(ctx.heap.rope_to_string_inner(parsed).unwrap(), "ok");
        assert_eq!(ctx.heap.rope_to_string_inner(serialized).unwrap(), "ok");
        assert_eq!(ctx.heap.pvec_to_vec_inner(recovered).unwrap().len(), 2);

        for w in [blob, input, batch, delim, parsed, serialized, recovered] {
            ctx.heap.dec_rc_inner(w).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
