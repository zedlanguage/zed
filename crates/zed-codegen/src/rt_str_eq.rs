//! Zero-allocation C-ABI runtime shim comparing a borrowed [`Word`] against a
//! static UTF-8 byte slice in `.rodata` (`zed_jit_str_eq_static`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RcHeader, RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_shims::ctx_mut;

/// Compares a borrowed runtime [`Word`] against a static UTF-8 byte slice
/// `(ptr, len)` with zero heap allocations.
///
/// Matches `zed_jit_prim_eq` / `zed_kernel::eval_prim_eq_ne` bit-for-bit:
/// returns `Word::bool(true)` iff `w` is a `Utf8String` (`SmallString`,
/// `RopeLeaf`, or `RopeConcat`) whose UTF-8 bytes equal `ptr[..len]`, and
/// `Word::bool(false)` for mismatches and all non-string values (including
/// failure atoms).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim comparing borrowed Word against .rodata UTF-8 slice"
)]
pub(crate) unsafe extern "C" fn zed_jit_str_eq_static(
    ctx: *mut RtContext,
    _atoms: *const AtomTable,
    wt: u64,
    wp: u64,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and readable UTF-8 slice `(ptr, len)` (or `len == 0`).
    unsafe {
        if len > 0 && ptr.is_null() {
            return Word::bool(false);
        }
        let lit = if len == 0 {
            &[]
        } else {
            std::slice::from_raw_parts(ptr, len)
        };
        let w = Word::from_raw_parts(wt, wp);
        if w.is_small_str() {
            let (buf, n) = w.unpack_small_bytes();
            return Word::bool(n == len && &buf[..n] == lit);
        }
        if !w.is_heap_ptr() {
            return Word::bool(false);
        }
        let Some(c) = ctx_mut(ctx) else {
            return Word::bool(false);
        };
        let Ok(hdr) = c.heap.header(w) else {
            return Word::bool(false);
        };
        match hdr.tag {
            ObjTag::RopeLeaf => {
                let leaf_len = hdr.len as usize;
                if leaf_len != len {
                    return Word::bool(false);
                }
                let data = (hdr as *const RcHeader).add(1).cast::<u8>();
                let slice = std::slice::from_raw_parts(data, leaf_len);
                Word::bool(slice == lit)
            }
            ObjTag::RopeConcat => {
                if c.heap.rope_byte_len(w).ok() != Some(len as u64) {
                    return Word::bool(false);
                }
                let mut offset = 0usize;
                let mut matched = true;
                let res = c.heap.rope_for_each_chunk(w, |chunk| {
                    if !matched {
                        return;
                    }
                    let bytes = chunk.as_bytes();
                    let end = offset + bytes.len();
                    if end > len || &lit[offset..end] != bytes {
                        matched = false;
                    } else {
                        offset = end;
                    }
                });
                Word::bool(res.is_ok() && matched && offset == len)
            }
            _ => Word::bool(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::zed_jit_str_eq_static;
    use crate::abi_map::AtomTable;
    use zed_rt::{RtContext, Word};

    #[expect(
        unsafe_code,
        reason = "unit tests invoking C-ABI shim zed_jit_str_eq_static directly"
    )]
    #[test]
    fn static_str_eq_covers_small_leaf_concat_utf8_and_non_strings()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut ctx = RtContext::new(256);
        let atoms = AtomTable::default();
        let c: *mut RtContext = &raw mut ctx;
        let a: *const AtomTable = &raw const atoms;
        let eq = |w: Word, lit: &str| {
            // SAFETY: `c` and `a` are live stack pointers for the duration of this test.
            unsafe { zed_jit_str_eq_static(c, a, w.tag(), w.payload(), lit.as_ptr(), lit.len()) }
        };

        // SAFETY: Direct unit tests on C-ABI shim with live `RtContext`.
        let (checks, live_after) = unsafe {
            let leaf = (*c).heap.alloc_rope_str("x86_64-unknown-linux-gnu")?;
            let empty = (*c).heap.alloc_rope_str("")?;
            let small = (*c).heap.alloc_rope_str("wasm32-wasip1")?;
            let utf8_lit = "🚀🔥💎日本語テスト文字列-utf8";
            let utf8_w = (*c).heap.alloc_rope_str(utf8_lit)?;
            let p1 = (*c).heap.alloc_rope_str(&"a".repeat(260))?;
            let p2 = (*c).heap.alloc_rope_str(&"b".repeat(260))?;
            let concat = (*c).heap.rope_concat(p1, p2)?;
            let full = format!("{}{}", "a".repeat(260), "b".repeat(260));
            let wrong_first = format!("X{}{}", "a".repeat(259), "b".repeat(260));
            let wrong_second = format!("{}{}Y", "a".repeat(260), "b".repeat(259));
            let bytes = (*c).heap.alloc_bytes(b"x86_64-unknown-linux-gnu")?;
            let arr = (*c).heap.alloc_array(&[Word::int(1)])?;
            let invalid_heap = Word::from_raw_parts(leaf.tag(), 0);

            let checks = [
                zed_jit_str_eq_static(c, a, leaf.tag(), leaf.payload(), std::ptr::null(), 4)
                    == Word::bool(false),
                zed_jit_str_eq_static(
                    std::ptr::null_mut(),
                    a,
                    leaf.tag(),
                    leaf.payload(),
                    "x86_64-unknown-linux-gnu".as_ptr(),
                    24,
                ) == Word::bool(false),
                eq(invalid_heap, "x86_64-unknown-linux-gnu") == Word::bool(false),
                eq(empty, "") == Word::bool(true),
                eq(empty, "a") == Word::bool(false),
                small.is_small_str(),
                eq(small, "wasm32-wasip1") == Word::bool(true),
                eq(small, "wasm32-wasip2") == Word::bool(false),
                eq(small, "x86_64-unknown-linux-gnu") == Word::bool(false),
                eq(leaf, "x86_64-unknown-linux-gnu") == Word::bool(true),
                eq(leaf, "x86_64-unknown-linux-musl") == Word::bool(false),
                eq(leaf, "x86_64-unknown-linux-gn!") == Word::bool(false),
                eq(utf8_w, utf8_lit) == Word::bool(true),
                eq(utf8_w, "🚀🔥💎日本語テスト文字列-utf9") == Word::bool(false),
                eq(concat, &full) == Word::bool(true),
                eq(concat, "short") == Word::bool(false),
                eq(concat, &wrong_first) == Word::bool(false),
                eq(concat, &wrong_second) == Word::bool(false),
                [
                    Word::int(42),
                    Word::f64(3.5),
                    Word::bool(true),
                    Word::unit(),
                    Word::atom(atoms.type_mismatch),
                    bytes,
                    arr,
                ]
                .into_iter()
                .all(|w| eq(w, "x86_64-unknown-linux-gnu") == Word::bool(false)),
            ];

            for w in [leaf, utf8_w, p1, p2, concat, bytes, arr] {
                (*c).heap.dec_rc(w)?;
            }
            (checks, (*c).heap.live_objects())
        };
        assert!(checks.into_iter().all(|ok| ok) && live_after == 0);
        Ok(())
    }
}
