//! C-ABI runtime entrypoints for typed persistent WAL/snapshot stores
//! (`R7-03b/persist-store`, `design/03-06 §6.8`).
//!
//! Operates directly on the explicit [`crate::PersistStoreRegistry`] owned by
//! [`RtContext`] (zero hidden global state, exact Perceus RC balance
//! `live_objects() == 0`, zero compiler deps).

#![expect(
    unsafe_code,
    reason = "unmangled C-ABI persistent store runtime entrypoint"
)]

use crate::abi::{ctx_mut, slice_from_raw};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::persist_store_host::{PersistOpCode, RtStoreVal, StoreAtomKind, StoreSymTable};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

#[derive(Clone, Copy)]
struct StoreAtoms {
    ok: u32,
    not_found: u32,
    collision: u32,
    io_error: u32,
    perm_denied: u32,
    contract_mismatch: u32,
    invalid: u32,
    none: u32,
    alloc_failed: u32,
}

impl StoreAtoms {
    const fn unpack(p0: u64, p1: u64, p2: u64, p3: u64, ok: u32, contract_mismatch: u32) -> Self {
        let perm_raw = p3 as u32;
        Self {
            ok,
            not_found: p0 as u32,
            collision: (p0 >> 32) as u32,
            io_error: p1 as u32,
            perm_denied: if perm_raw == 0 {
                builtin_atom::PERMISSION_DENIED
            } else {
                perm_raw
            },
            invalid: (p1 >> 32) as u32,
            contract_mismatch,
            none: p2 as u32,
            alloc_failed: (p2 >> 32) as u32,
        }
    }

    const fn atom_of(self, kind: StoreAtomKind) -> u32 {
        match kind {
            StoreAtomKind::Ok => self.ok,
            StoreAtomKind::NotFound => self.not_found,
            StoreAtomKind::Collision => self.collision,
            StoreAtomKind::IoError => self.io_error,
            StoreAtomKind::PermissionDenied => self.perm_denied,
            StoreAtomKind::ContractMismatch => self.contract_mismatch,
            StoreAtomKind::Invalid => self.invalid,
            StoreAtomKind::NoneAtom => self.none,
        }
    }
}

/// Dispatches one persistent store operation (`PersistOpCode`) against `ctx`'s
/// explicit [`crate::PersistStoreRegistry`] while enforcing [`crate::PortCaps`]
/// filesystem write grants on file-backed store opens.
///
/// `args[0]` is `op_code: int`, `args[1]` is `zst1_sym_blob: Bytes`, and
/// `args[2..]` are operation arguments. All input words are borrowed; returns
/// one owned [`Word`] (`live_objects() == 0` on teardown).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args_ptr` must point to
/// `args_len` live [`Word`]s from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_persist_store_op(
    ctx: *mut RtContext,
    atoms_p0: u64,
    atoms_p1: u64,
    atoms_p2: u64,
    atoms_p3: u64,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    let invalid_fallback = (atoms_p1 >> 32) as u32;
    // SAFETY: Caller guarantees `ctx` and `(args_ptr, args_len)` satisfy C-ABI preconditions.
    let (Some(c), Some(raw_args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if raw_args.len() < 2 {
        return Word::atom(invalid_fallback);
    }
    let Some(op) = raw_args[0]
        .as_int()
        .and_then(|v| u8::try_from(v).ok())
        .and_then(PersistOpCode::from_u8)
    else {
        return Word::atom(invalid_fallback);
    };
    let Some(sym_bytes) = c.heap.bytes_as_slice_inner(raw_args[1]).ok() else {
        return Word::atom(invalid_fallback);
    };
    let Some(syms) = StoreSymTable::decode(&sym_bytes) else {
        return Word::atom(invalid_fallback);
    };
    let atoms = StoreAtoms::unpack(
        atoms_p0,
        atoms_p1,
        atoms_p2,
        atoms_p3,
        syms.ok_sym,
        syms.contract_mismatch_sym,
    );
    let mut decoded_args = Vec::with_capacity(raw_args.len().saturating_sub(2));
    for &w in &raw_args[2..] {
        let Some(v) = read_store_word(&c.heap, atoms, w) else {
            return Word::atom(atoms.invalid);
        };
        decoded_args.push(v);
    }
    let out = if op == PersistOpCode::Open {
        let active_caps = c.ports().map(|h| h.caps().clone());
        c.persist_stores_mut()
            .execute_with_caps(op, &syms, &decoded_args, active_caps.as_ref())
    } else {
        c.persist_stores_mut().execute(op, &syms, &decoded_args)
    };
    write_store_val(&mut c.heap, atoms, &out).unwrap_or_else(|_| Word::atom(atoms.alloc_failed))
}

fn read_store_word(heap: &RtHeap, atoms: StoreAtoms, word: Word) -> Option<RtStoreVal> {
    if let Some(v) = read_store_scalar(heap, atoms, word) {
        return Some(v);
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::Record => {
            let raw = heap.record_fields_inner(word).ok()?;
            let mut fields = Vec::with_capacity(raw.len());
            for rf in raw {
                let fv = read_store_scalar(heap, atoms, rf.value)?;
                fields.push((rf.key, fv));
            }
            fields.sort_by_key(|(k, _)| *k);
            Some(RtStoreVal::Record(fields))
        }
        _ => None,
    }
}

fn read_store_scalar(heap: &RtHeap, atoms: StoreAtoms, word: Word) -> Option<RtStoreVal> {
    if let Some(n) = word.as_int() {
        return Some(RtStoreVal::Int(n));
    }
    if let Some(b) = word.as_bool() {
        return Some(RtStoreVal::Bool(b));
    }
    if let Some(f) = word.as_f64() {
        return Some(RtStoreVal::F64(f));
    }
    if let Some(atom) = word.as_atom() {
        return (atom == atoms.none).then_some(RtStoreVal::Atom(StoreAtomKind::NoneAtom));
    }
    if word.is_small_str() {
        return heap.rope_to_string_inner(word).ok().map(RtStoreVal::Str);
    }
    if word.is_small_bytes() {
        return heap
            .bytes_as_slice_inner(word)
            .ok()
            .map(|b| RtStoreVal::Bytes(b.to_vec()));
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            heap.rope_to_string_inner(word).ok().map(RtStoreVal::Str)
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => heap
            .bytes_as_slice_inner(word)
            .ok()
            .map(|b| RtStoreVal::Bytes(b.to_vec())),
        _ => None,
    }
}

fn write_store_val(
    heap: &mut RtHeap,
    atoms: StoreAtoms,
    val: &RtStoreVal,
) -> Result<Word, RtError> {
    match val {
        RtStoreVal::Int(n) => Ok(Word::int(*n)),
        RtStoreVal::Bool(b) => Ok(Word::bool(*b)),
        RtStoreVal::F64(f) => Ok(Word::f64(*f)),
        RtStoreVal::Str(s) => heap.alloc_rope_str(s),
        RtStoreVal::Bytes(b) => heap.alloc_bytes(b),
        RtStoreVal::Atom(kind) => Ok(Word::atom(atoms.atom_of(*kind))),
        RtStoreVal::Record(fields) => {
            let mut pairs = Vec::with_capacity(fields.len());
            let out = (|| {
                for (sym, fv) in fields {
                    pairs.push((*sym, write_store_scalar(heap, atoms, fv)?));
                }
                heap.alloc_record_inner(&pairs)
            })();
            for (_, w) in pairs {
                let _ = heap.dec_rc_inner(w);
            }
            out
        }
    }
}

fn write_store_scalar(
    heap: &mut RtHeap,
    atoms: StoreAtoms,
    val: &RtStoreVal,
) -> Result<Word, RtError> {
    match val {
        RtStoreVal::Int(n) => Ok(Word::int(*n)),
        RtStoreVal::Bool(b) => Ok(Word::bool(*b)),
        RtStoreVal::F64(f) => Ok(Word::f64(*f)),
        RtStoreVal::Str(s) => heap.alloc_rope_str(s),
        RtStoreVal::Bytes(b) => heap.alloc_bytes(b),
        RtStoreVal::Atom(kind) => Ok(Word::atom(atoms.atom_of(*kind))),
        RtStoreVal::Record(_) => Ok(Word::atom(atoms.invalid)),
    }
}
