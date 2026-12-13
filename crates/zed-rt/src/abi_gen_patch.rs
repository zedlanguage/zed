//! Safe-delegating C-ABI (`extern "C"`) entrypoints for `O(|Delta| log n)`
//! persistent `PVec` `patch` / `splice` (`design/03-04 §4.5`, `R4-01b/patch-splice`),
//! with keyed `PMap` `patch` split into `abi_gen_patch_map`.

use crate::abi::{ctx_mut, error_atom, slice_from_raw};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapUpdateFn, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING,
    PATCH_ATOM_OUT_OF_BOUNDS, PatchAtoms, PatchError, RankPatchOutcome, patch_pvec_owned,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub use crate::abi_gen_patch_map::{zed_rt_pmap_patch, zed_rt_pvec_splice};

const FLAG_RANKED: u32 = 1 << 1;
const FLAG_ARRAY_EDITS: u32 = 1 << 2;
pub(crate) const FLAG_CHECK_OOB: u32 = 1 << 3;
const RESERVED_INTERNAL_ATOM_MIN: u32 = u32::MAX - 3;

#[derive(Clone, Copy)]
pub(crate) struct AbiPatchAtoms {
    pub(crate) set: u32,
    pub(crate) insert: u32,
    pub(crate) delete: u32,
    pub(crate) update: u32,
    pub(crate) exists: u32,
    pub(crate) missing: u32,
    pub(crate) oob: u32,
}

impl AbiPatchAtoms {
    pub(crate) fn from_ptr(atoms_ptr: *const u32) -> Self {
        #[expect(
            unsafe_code,
            reason = "reading optional 7-element u32 atom ID descriptor passed across C-ABI"
        )]
        // SAFETY: `slice_from_raw` checks null and alignment before reading 7 `u32` IDs.
        if let Some(a) = unsafe { slice_from_raw(atoms_ptr, 7) } {
            return Self {
                set: a[0],
                insert: a[1],
                delete: a[2],
                update: a[3],
                exists: a[4],
                missing: a[5],
                oob: a[6],
            };
        }
        Self {
            set: 0x2001,
            insert: 0x2002,
            delete: 0x2003,
            update: 0x2004,
            exists: PATCH_ATOM_EXISTS,
            missing: PATCH_ATOM_MISSING,
            oob: PATCH_ATOM_OUT_OF_BOUNDS,
        }
    }

    pub(crate) const fn patch_atoms(self) -> PatchAtoms {
        PatchAtoms {
            exists: self.exists,
            missing: self.missing,
            out_of_bounds: self.oob,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct NoopUpdate;

impl HeapUpdateFn for NoopUpdate {
    fn apply_heap_update(
        &self,
        _heap: &mut RtHeap,
        _old: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        Err(RtError::TagMismatch {
            expected: ObjTag::Closure,
            actual: ObjTag::Tuple,
        })
    }
}

#[derive(Clone, Copy)]
pub(crate) enum DecodedEdit {
    Set(Word),
    Insert(Word),
    Delete,
    Update(Word),
    Ignore,
}

fn is_user_atom(heap: &RtHeap, w: Word) -> bool {
    w.as_atom()
        .is_some_and(|id| id != crate::cancel_group_abi::PAR_BOOL_CANCELLED_ATOM)
        || heap
            .header_inner(w)
            .is_ok_and(|h| h.tag == ObjTag::AtomPayload && h.len < RESERVED_INTERNAL_ATOM_MIN)
}

pub(crate) fn propagate_atom(heap: &mut RtHeap, a: Word, b: Word) -> Option<Word> {
    let pick = if is_user_atom(heap, a) {
        Some(a)
    } else if is_user_atom(heap, b) {
        Some(b)
    } else {
        None
    }?;
    match heap.inc_rc_inner(pick) {
        Ok(()) => Some(pick),
        Err(ref err) => Some(error_atom(err)),
    }
}

fn decode_edit(heap: &RtHeap, ed: Word, atoms: AbiPatchAtoms) -> DecodedEdit {
    if ed.as_atom() == Some(atoms.delete) {
        return DecodedEdit::Delete;
    }
    if let Ok((tag, payload)) = heap.atom_payload_parts_inner(ed) {
        if tag == atoms.set {
            return DecodedEdit::Set(payload);
        }
        if tag == atoms.insert {
            return DecodedEdit::Insert(payload);
        }
        if tag == atoms.update {
            return DecodedEdit::Update(payload);
        }
    }
    DecodedEdit::Ignore
}

pub(crate) fn extract_edit_list(
    heap: &RtHeap,
    raw: Word,
    flags: u32,
    atoms: AbiPatchAtoms,
) -> Result<Vec<DecodedEdit>, RtError> {
    if (flags & FLAG_RANKED) != 0 {
        let entries = heap.pmap_entries_inner(raw)?;
        return Ok(entries
            .into_iter()
            .map(|(_, e)| decode_edit(heap, e, atoms))
            .collect());
    }
    if (flags & FLAG_ARRAY_EDITS) != 0 {
        let items = read_seq_words(heap, raw)?;
        return Ok(items
            .into_iter()
            .map(|e| decode_edit(heap, e, atoms))
            .collect());
    }
    Ok(vec![decode_edit(heap, raw, atoms)])
}

fn read_seq_words(heap: &RtHeap, word: Word) -> Result<Vec<Word>, RtError> {
    match heap.header_inner(word)?.tag {
        ObjTag::PVecRoot => heap.pvec_to_vec_inner(word),
        ObjTag::Array => Ok(heap.array_items_inner(word)?.to_vec()),
        ObjTag::PamSeq => heap.pam_seq_to_vec_inner(word),
        ObjTag::FlatI64 | ObjTag::FlatF64 => heap.flat_to_words_inner(word),
        actual => Err(RtError::TagMismatch {
            expected: ObjTag::PVecRoot,
            actual,
        }),
    }
}

pub(crate) fn retain_owned_pvec(heap: &mut RtHeap, word: Word) -> Result<OwnedWord, RtError> {
    let hdr = heap.header_inner(word)?;
    let pv = match hdr.tag {
        ObjTag::PVecRoot => {
            heap.inc_rc_inner(word)?;
            word
        }
        ObjTag::Array => {
            let items = heap.array_items_inner(word)?.to_vec();
            heap.alloc_pvec_inner(&items)?
        }
        ObjTag::PamSeq => {
            let items = heap.pam_seq_to_vec_inner(word)?;
            heap.alloc_pvec_inner(&items)?
        }
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let items = heap.flat_to_words_inner(word)?;
            heap.alloc_pvec_inner(&items)?
        }
        actual => {
            return Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual,
            });
        }
    };
    Ok(wrap_owned(heap, pv))
}

pub(crate) fn retain_owned_word(heap: &mut RtHeap, word: Word) -> Result<OwnedWord, RtError> {
    heap.inc_rc_inner(word)?;
    Ok(wrap_owned(heap, word))
}

pub(crate) fn wrap_owned(heap: &RtHeap, word: Word) -> OwnedWord {
    if word.is_heap_ptr() {
        OwnedWord::heap_word(heap.heap_id(), word)
    } else {
        OwnedWord::scalar_unchecked(word)
    }
}

pub(crate) fn release_pool(heap: &mut RtHeap, pool: Vec<OwnedWord>) {
    for item in pool {
        let _ = heap.release(item);
    }
}

type ClosureTrampoline = unsafe extern "C" fn(*mut RtContext, u64, u64, *const Word, usize) -> Word;

pub(crate) fn invoke_update_closure(c: &mut RtContext, clo: Word, old_val: Word) -> Word {
    let Ok((raw_fn_ptr, _arity, _)) = c.heap.closure_info_inner(clo) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if raw_fn_ptr == 0 {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    if c.heap.inc_rc_inner(old_val).is_err() {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    }
    let args = [old_val];
    #[expect(
        unsafe_code,
        reason = "invoking compiled Zed closure trampoline during #update(f) fold with exclusive RtContext"
    )]
    // SAFETY: `clo` is a live `ObjTag::Closure` on `c.heap`. Compiled Zed closures store
    // `(desc_addr | 1)` where `desc_addr` points to align-8 `[tail_fn, c_adapter_fn]`;
    // direct C-ABI trampolines store an even function pointer matching `ClosureTrampoline`.
    // `args[0]` transfers one owned reference; no `&mut c.heap` borrow is active across the call.
    unsafe {
        let fn_ptr = if (raw_fn_ptr & 1) != 0 {
            let desc_ptr = (raw_fn_ptr & !1usize) as *const [usize; 2];
            (*desc_ptr)[1]
        } else {
            raw_fn_ptr
        };
        if fn_ptr == 0 {
            let _ = c.heap.dec_rc_inner(old_val);
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        }
        let f: ClosureTrampoline = std::mem::transmute::<usize, ClosureTrampoline>(fn_ptr);
        f(
            c as *mut RtContext,
            clo.tag(),
            clo.payload_bits(),
            args.as_ptr(),
            1,
        )
    }
}

pub(crate) fn patch_err_atom(err: &PatchError, oob: u32) -> Word {
    match err {
        PatchError::Rt(rt) => error_atom(rt),
        PatchError::RankLevelInsertDelete | PatchError::SeqPatchInsertRejected => Word::atom(oob),
        _ => Word::atom(builtin_atom::TYPE_MISMATCH),
    }
}

/// Applies `O(|Delta| log n)` persistent rank-level `xs.patch(delta)` backed by
/// [`patch_pvec_owned`]. Borrows `arr` and `delta`; returns an owned `Word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `arr` and `delta` must be live
/// words in `ctx.heap`; `atoms_ptr` must be null or point to 7 `u32` atom IDs.
#[expect(unsafe_code, reason = "C-ABI O(|Delta| log n) PVec patch entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_patch(
    ctx: *mut RtContext,
    arr: Word,
    delta: Word,
    flags: u32,
    atoms_ptr: *const u32,
) -> Word {
    // SAFETY: Caller supplies valid exclusive `ctx` and live `arr`/`delta`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let atoms = AbiPatchAtoms::from_ptr(atoms_ptr);
    if let Some(atom) = propagate_atom(&mut c.heap, arr, delta) {
        return atom;
    }
    let Ok(base) = retain_owned_pvec(&mut c.heap, arr) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = run_pvec_patch_inner(c, &base, delta, flags, atoms);
    let _ = c.heap.release(base);
    out
}

fn run_pvec_patch_inner(
    c: &mut RtContext,
    base: &OwnedWord,
    delta: Word,
    flags: u32,
    atoms: AbiPatchAtoms,
) -> Word {
    let Ok(len) = c.heap.pvec_len_inner(base.as_raw_word()) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(entries) = c.heap.pmap_entries_inner(delta) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if entries.is_empty() {
        return c
            .heap
            .retain_owned(base)
            .map_or_else(|e| error_atom(&e), OwnedWord::into_raw_word);
    }
    let parsed = match parse_pvec_patch_entries(&c.heap, entries, len, flags, atoms) {
        Ok(p) => p,
        Err(atom) => return atom,
    };
    let mut owned_vals: Vec<OwnedWord> = Vec::new();
    let mut resolved: Vec<(i64, usize)> = Vec::with_capacity(parsed.len());
    for (idx, ops) in parsed {
        if idx < 0 || (idx as u64) >= len {
            continue;
        }
        match resolve_array_entry(c, base.as_raw_word(), idx as u64, &ops) {
            Ok(Some(ow)) => {
                resolved.push((idx, owned_vals.len()));
                owned_vals.push(ow);
            }
            Ok(None) => {}
            Err(ref err) => {
                release_pool(&mut c.heap, owned_vals);
                return error_atom(err);
            }
        }
    }
    let edits: Vec<HeapIndexEdit<'_, NoopUpdate>> = resolved
        .iter()
        .map(|&(index, slot)| HeapIndexEdit {
            index,
            rank: EditRank(0),
            op: HeapEditOp::Set(&owned_vals[slot]),
        })
        .collect();
    let res = patch_pvec_owned(&mut c.heap, base, &edits, atoms.patch_atoms());
    release_pool(&mut c.heap, owned_vals);
    match res {
        Ok(RankPatchOutcome::Applied(w)) => w.into_raw_word(),
        Ok(RankPatchOutcome::OutOfBounds(a)) => Word::atom(a),
        Err(ref err) => patch_err_atom(err, atoms.oob),
    }
}

fn parse_pvec_patch_entries(
    heap: &RtHeap,
    entries: Vec<(Word, Word)>,
    len: u64,
    flags: u32,
    atoms: AbiPatchAtoms,
) -> Result<Vec<(i64, Vec<DecodedEdit>)>, Word> {
    let check_oob = (flags & FLAG_CHECK_OOB) != 0;
    let mut parsed = Vec::with_capacity(entries.len());
    for (k, raw_e) in entries {
        let Some(idx) = k.as_int() else {
            return Err(Word::atom(atoms.oob));
        };
        if check_oob && (idx < 0 || (idx as u64) >= len) {
            return Err(Word::atom(atoms.oob));
        }
        let ops = extract_edit_list(heap, raw_e, flags, atoms)
            .map_err(|_| Word::atom(builtin_atom::TYPE_MISMATCH))?;
        parsed.push((idx, ops));
    }
    Ok(parsed)
}

fn resolve_array_entry(
    c: &mut RtContext,
    pvec_w: Word,
    idx: u64,
    ops: &[DecodedEdit],
) -> Result<Option<OwnedWord>, RtError> {
    let has_upd = ops.iter().any(|e| matches!(e, DecodedEdit::Update(_)));
    if !has_upd {
        let last_set = ops.iter().rev().find_map(|e| match *e {
            DecodedEdit::Set(v) => Some(v),
            _ => None,
        });
        return last_set
            .map(|v| retain_owned_word(&mut c.heap, v))
            .transpose();
    }
    let orig = c.heap.pvec_get_inner(pvec_w, idx)?;
    let mut cur = retain_owned_word(&mut c.heap, orig)?;
    for &op in ops {
        match op {
            DecodedEdit::Set(v) => {
                let next = retain_owned_word(&mut c.heap, v)?;
                let _ = c.heap.release(cur);
                cur = next;
            }
            DecodedEdit::Update(clo) => {
                let next_w = invoke_update_closure(c, clo, cur.as_raw_word());
                let _ = c.heap.release(cur);
                cur = wrap_owned(&c.heap, next_w);
            }
            DecodedEdit::Insert(_) | DecodedEdit::Delete | DecodedEdit::Ignore => {}
        }
    }
    Ok(Some(cur))
}
