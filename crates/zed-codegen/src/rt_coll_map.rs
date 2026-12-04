//! C-ABI runtime shims for `R3-01` canonical persistent maps (`PMap`) and
//! persistent sets (`PSet`) over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms, rt_err_atom};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

/// Allocates a canonical `PMap` from interleaved owned `(k0, v0, ...)` words.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PMap make")]
pub(crate) unsafe extern "C" fn zed_jit_pmap_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned words.
    unsafe {
        let (Some(c), tbl, Some(items)) =
            (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let (chunks, rem) = items.as_chunks::<2>();
        if !rem.is_empty() {
            release_items(c, items);
            return Word::atom(tbl.type_mismatch);
        }
        let pairs: Vec<(Word, Word)> = chunks.iter().map(|&[k, v]| (k, v)).collect();
        let out = or_rt_err(tbl, c.heap.alloc_pmap(&pairs));
        release_items(c, items);
        out
    }
}

/// Looks up `key` in a borrowed `PMap` or `PSet`, returning a retained value
/// (or retained `key` for `PSet`) or `#notFound`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for retained PMap/PSet lookup"
)]
pub(crate) unsafe extern "C" fn zed_jit_pmap_get_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    mt: u64,
    mp: u64,
    kt: u64,
    kp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `base`/`key`.
    unsafe {
        let base = Word::from_raw_parts(mt, mp);
        let key = Word::from_raw_parts(kt, kp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, base).is_some() {
            let _ = c.heap.inc_rc(base);
            return base;
        }
        let Ok(hdr) = c.heap.header(base) else {
            return Word::atom(tbl.type_mismatch);
        };
        match hdr.tag {
            ObjTag::PMap => match c.heap.pmap_get(base, key).ok().flatten() {
                Some(v) => {
                    let _ = c.heap.inc_rc(v);
                    v
                }
                None => Word::atom(tbl.not_found),
            },
            ObjTag::PSet => {
                if c.heap.pset_contains(base, key).unwrap_or(false) {
                    let _ = c.heap.inc_rc(key);
                    key
                } else {
                    Word::atom(tbl.not_found)
                }
            }
            _ => Word::atom(tbl.type_mismatch),
        }
    }
}

/// Inserts or updates `(key, val)` in `map` with Perceus in-place reuse,
/// consuming owned `map`, `key`, and `val`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PMap set")]
pub(crate) unsafe extern "C" fn zed_jit_pmap_set_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    mt: u64,
    mp: u64,
    kt: u64,
    kp: u64,
    vt: u64,
    vp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `map`/`key`/`val`.
    unsafe {
        let map = Word::from_raw_parts(mt, mp);
        let key = Word::from_raw_parts(kt, kp);
        let val = Word::from_raw_parts(vt, vp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, map).is_some() {
            let _ = c.heap.dec_rc(key);
            let _ = c.heap.dec_rc(val);
            return map;
        }
        let res = match promote_pset_to_pmap(c, map) {
            Ok(pmap) => match c.heap.pmap_insert(pmap, key, val) {
                Ok(out) => Ok(out),
                Err(err) => {
                    let _ = c.heap.dec_rc(pmap);
                    Err(err)
                }
            },
            Err(err) => Err(err),
        };
        let _ = c.heap.dec_rc(key);
        let _ = c.heap.dec_rc(val);
        match res {
            Ok(out) => out,
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

#[expect(
    unsafe_code,
    reason = "promoting owned PSet to identity PMap on RtHeap"
)]
unsafe fn promote_pset_to_pmap(c: &mut RtContext, map: Word) -> Result<Word, zed_rt::RtError> {
    // SAFETY: Caller passes a live owned `map` in `c.heap`.
    unsafe {
        if !matches!(c.heap.header(map), Ok(h) if h.tag == ObjTag::PSet) {
            return Ok(map);
        }
        let out = c.heap.pset_to_vec(map).and_then(|ks| {
            let pairs: Vec<(Word, Word)> = ks.into_iter().map(|k| (k, k)).collect();
            c.heap.alloc_pmap(&pairs)
        });
        let _ = c.heap.dec_rc(map);
        out
    }
}

/// Removes `key` from `map` with Perceus in-place reuse, consuming owned `map`
/// and borrowing `key`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PMap remove")]
pub(crate) unsafe extern "C" fn zed_jit_pmap_remove_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    mt: u64,
    mp: u64,
    kt: u64,
    kp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `map`/`key`.
    unsafe {
        let map = Word::from_raw_parts(mt, mp);
        let key = Word::from_raw_parts(kt, kp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, map).is_some() {
            return map;
        }
        let res = if matches!(c.heap.header(map), Ok(h) if h.tag == ObjTag::PSet) {
            c.heap
                .pset_remove(map, key)
                .map(|(new_set, _)| (new_set, None))
        } else {
            c.heap.pmap_remove(map, key)
        };
        match res {
            Ok((new_map, removed)) => {
                if let Some(rv) = removed {
                    let _ = c.heap.dec_rc(rv);
                }
                new_map
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(map);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Tests whether borrowed `map` (or `set`) contains borrowed `key`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for PMap/PSet key membership"
)]
pub(crate) unsafe extern "C" fn zed_jit_pmap_contains(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    mt: u64,
    mp: u64,
    kt: u64,
    kp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `base`/`key`.
    unsafe {
        let base = Word::from_raw_parts(mt, mp);
        let key = Word::from_raw_parts(kt, kp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, base).is_some() {
            let _ = c.heap.inc_rc(base);
            return base;
        }
        let Ok(hdr) = c.heap.header(base) else {
            return Word::atom(tbl.type_mismatch);
        };
        let ok = match hdr.tag {
            ObjTag::PMap => c.heap.pmap_contains(base, key).unwrap_or(false),
            ObjTag::PSet => c.heap.pset_contains(base, key).unwrap_or(false),
            _ => return Word::atom(tbl.type_mismatch),
        };
        Word::bool(ok)
    }
}

/// Extracts keys (`values == 0`) or values (`values != 0`) from borrowed `map`
/// in canonical ascending key order as an owned `PVec`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PMap keys/values")]
pub(crate) unsafe extern "C" fn zed_jit_pmap_extract_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    mt: u64,
    mp: u64,
    values: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `map`.
    unsafe {
        let map = Word::from_raw_parts(mt, mp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, map).is_some() {
            let _ = c.heap.inc_rc(map);
            return map;
        }
        let items_res = if matches!(c.heap.header(map), Ok(h) if h.tag == ObjTag::PSet) {
            c.heap.pset_to_vec(map)
        } else {
            c.heap.pmap_entries(map).map(|entries| {
                if values == 0 {
                    entries.into_iter().map(|(k, _)| k).collect()
                } else {
                    entries.into_iter().map(|(_, v)| v).collect()
                }
            })
        };
        let items = match items_res {
            Ok(xs) => xs,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        or_rt_err(tbl, c.heap.alloc_pvec(&items))
    }
}

/// Allocates a canonical `PSet` from owned elements `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PSet make")]
pub(crate) unsafe extern "C" fn zed_jit_pset_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned words.
    unsafe {
        let (Some(c), tbl, Some(items)) =
            (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let out = or_rt_err(tbl, c.heap.alloc_pset(items));
        release_items(c, items);
        out
    }
}

/// Inserts `elem` into `set` with Perceus in-place reuse, consuming owned `set` and `elem`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PSet insert")]
pub(crate) unsafe extern "C" fn zed_jit_pset_insert_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    et: u64,
    ep: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live owned `set`/`elem`.
    unsafe {
        let set = Word::from_raw_parts(st, sp);
        let elem = Word::from_raw_parts(et, ep);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, set).is_some() {
            let _ = c.heap.dec_rc(elem);
            return set;
        }
        match c.heap.pset_insert(set, elem) {
            Ok(out) => {
                let _ = c.heap.dec_rc(elem);
                out
            }
            Err(ref err) => {
                let _ = c.heap.dec_rc(set);
                let _ = c.heap.dec_rc(elem);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Removes `elem` from `set` with Perceus in-place reuse, consuming owned `set`
/// and borrowing `elem`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for owned-move PSet remove")]
pub(crate) unsafe extern "C" fn zed_jit_pset_remove_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    et: u64,
    ep: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `set`/`elem`.
    unsafe {
        let set = Word::from_raw_parts(st, sp);
        let elem = Word::from_raw_parts(et, ep);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, set).is_some() {
            return set;
        }
        match c.heap.pset_remove(set, elem) {
            Ok((new_set, _)) => new_set,
            Err(ref err) => {
                let _ = c.heap.dec_rc(set);
                rt_err_atom(tbl, err)
            }
        }
    }
}

/// Canonical set algebra (`op = 0`: union, `1`: inter, `2`: diff) on borrowed `a` and `b`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PSet set algebra")]
pub(crate) unsafe extern "C" fn zed_jit_pset_binary_owned(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
    bt: u64,
    bp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `a`/`b`.
    unsafe {
        let a = Word::from_raw_parts(at, ap);
        let b = Word::from_raw_parts(bt, bp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[a, b]) {
            return merged;
        }
        let res = match op {
            0 => c.heap.pset_union(a, b),
            1 => c.heap.pset_intersect(a, b),
            2 => c.heap.pset_diff(a, b),
            _ => return Word::atom(tbl.type_mismatch),
        };
        or_rt_err(tbl, res)
    }
}
