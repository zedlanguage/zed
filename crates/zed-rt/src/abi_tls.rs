//! Narrow audited C-ABI (`extern "C"`) runtime entrypoints for RFC 6125 hostname
//! matching, RFC 5280 X.509 CA-chain verification, and TLS 1.3 record sealing
//! (`R9-02c/ring2-crypto`).

use std::borrow::Cow;

use crate::abi::{ctx_mut, ctx_ref, error_atom};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::rope::RopeNode;
use crate::stack::RtContext;
use crate::tls_chain::{TlsChainError, TrustStore, match_dns_pattern, verify_certificate_chain};
use crate::tls_tcp::record::TLS_CT_APPLICATION_DATA;
use crate::word::{Word, builtin_atom};

fn borrow_rope_str<'a>(heap: &'a RtHeap, word: Word) -> Result<Cow<'a, str>, RtError> {
    let _ = heap.rope_meta(word)?;
    match heap.rope_node(word) {
        RopeNode::Leaf { bytes, .. } => match std::str::from_utf8(bytes) {
            Ok(s) => Ok(Cow::Borrowed(s)),
            Err(err) => Err(RtError::InvalidUtf8 {
                offset: err.valid_up_to(),
            }),
        },
        RopeNode::Concat(_) => Ok(Cow::Owned(heap.rope_to_string_inner(word)?)),
    }
}

fn read_word_seq(heap: &RtHeap, list_word: Word) -> Result<Vec<Word>, RtError> {
    let hdr = heap.header_inner(list_word)?;
    match hdr.tag {
        ObjTag::Array => Ok(heap.array_items_inner(list_word)?.to_vec()),
        ObjTag::PVecRoot => heap.pvec_to_vec_inner(list_word),
        ObjTag::FlatI64 | ObjTag::FlatF64 => heap.flat_to_words_inner(list_word),
        other => Err(RtError::TagMismatch {
            expected: ObjTag::Array,
            actual: other,
        }),
    }
}

fn extract_der_slices(
    heap: &RtHeap,
    list_word: Word,
) -> Result<Vec<crate::bytes::BytesView<'_>>, RtError> {
    let items = read_word_seq(heap, list_word)?;
    let mut slices = Vec::with_capacity(items.len());
    for item in items {
        slices.push(heap.bytes_as_slice_inner(item)?);
    }
    Ok(slices)
}

const fn chain_error_atom(err: &TlsChainError) -> Word {
    let id = match err {
        TlsChainError::UntrustedRoot => builtin_atom::PERMISSION_DENIED,
        TlsChainError::MalformedDer(_)
        | TlsChainError::UnsupportedSignatureAlgorithm
        | TlsChainError::UnsupportedPublicKey(_)
        | TlsChainError::UnsupportedCriticalExtension
        | TlsChainError::EmptyChain
        | TlsChainError::ChainTooLong { .. }
        | TlsChainError::NotYetValid { .. }
        | TlsChainError::Expired { .. }
        | TlsChainError::HostnameMismatch { .. }
        | TlsChainError::MissingLeafDigitalSignature
        | TlsChainError::InvalidExtendedKeyUsage
        | TlsChainError::MissingBasicConstraintsCa
        | TlsChainError::MissingKeyCertSign
        | TlsChainError::PathLenExceeded { .. }
        | TlsChainError::IssuerMismatch
        | TlsChainError::InvalidSignature
        | TlsChainError::TrailingCertificatesAfterRoot => builtin_atom::CONTRACT_MISMATCH,
    };
    Word::atom(id)
}

/// Evaluates zero-allocation RFC 6125 DNS/wildcard hostname matching over two borrowed
/// UTF-8 rope [`Word`]s, returning `Word::bool(matched)` or a built-in failure atom.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer; `pattern` and `host` must
/// be live words belonging to `ctx`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI TLS hostname matcher for Cranelift JIT/AOT linkage"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tls_match_hostname(
    ctx: *const RtContext,
    pattern: Word,
    host: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's live-context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (Ok(pat), Ok(h)) = (
        borrow_rope_str(&c.heap, pattern),
        borrow_rope_str(&c.heap, host),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    Word::bool(match_dns_pattern(&pat, &h))
}

/// Verifies a DER X.509 certificate chain (`chain_arr`, list of `Bytes`) against a list of
/// trusted root CA DER certificates (`roots_arr`, list of `Bytes`), `host` (UTF-8 rope),
/// and `now_utc` (`YYYYMMDDhhmmss`).
///
/// Returns `Word::bool(true)` on valid verification, `#permissionDenied` on untrusted root,
/// `#contractMismatch` on chain/signature/hostname/validity failure, or `#typeMismatch` on
/// invalid operand tags or negative timestamp.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer; all [`Word`] arguments must
/// be live words belonging to `ctx`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI X.509 chain verifier for Cranelift JIT/AOT linkage"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tls_verify_chain(
    ctx: *const RtContext,
    chain_arr: Word,
    roots_arr: Word,
    host: Word,
    now_utc: i64,
) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's live-context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(now) = u64::try_from(now_utc) else {
        return Word::atom(builtin_atom::INVALID_LIMIT);
    };
    let (Ok(chain_slices), Ok(root_slices), Ok(host_str)) = (
        extract_der_slices(&c.heap, chain_arr),
        extract_der_slices(&c.heap, roots_arr),
        borrow_rope_str(&c.heap, host),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let mut store = TrustStore::new();
    for root_der in &root_slices {
        if let Err(ref err) = store.add_root_der(root_der) {
            return chain_error_atom(err);
        }
    }
    let chain_refs: Vec<&[u8]> = chain_slices.iter().map(|v| v.as_slice()).collect();
    match verify_certificate_chain(&chain_refs, &store, &host_str, now) {
        Ok(_) => Word::bool(true),
        Err(ref err) => chain_error_atom(err),
    }
}

/// Seals one TLS 1.3 `TLS_CHACHA20_POLY1305_SHA256` application-data record from borrowed
/// `Bytes` words `(key32, iv12, plaintext)` at sequence number `seq`, returning a newly
/// allocated `Bytes` [`Word`] on `ctx.heap` (or a failure atom on invalid inputs/budget).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; all [`Word`]
/// arguments must be live words belonging to `ctx`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI TLS 1.3 record seal helper for Cranelift JIT/AOT linkage"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tls_seal_record(
    ctx: *mut RtContext,
    key_word: Word,
    iv_word: Word,
    seq: i64,
    plaintext_word: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive-context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(seq_u64) = u64::try_from(seq) else {
        return Word::atom(builtin_atom::INVALID_LIMIT);
    };
    let (Ok(k_slice), Ok(iv_slice), Ok(pt_slice)) = (
        c.heap.bytes_as_slice_inner(key_word),
        c.heap.bytes_as_slice_inner(iv_word),
        c.heap.bytes_as_slice_inner(plaintext_word),
    ) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if k_slice.len() != 32 || iv_slice.len() != 12 {
        return Word::atom(builtin_atom::CONTRACT_MISMATCH);
    }
    let mut key = [0u8; 32];
    let mut iv = [0u8; 12];
    key.copy_from_slice(&k_slice);
    iv.copy_from_slice(&iv_slice);
    let sealed = seal_at_seq(&key, &iv, seq_u64, &pt_slice);
    crate::tls_tcp::wipe_bytes(&mut key);
    crate::tls_tcp::wipe_bytes(&mut iv);
    let frame = match sealed {
        Ok(f) => f,
        Err(atom) => return atom,
    };
    if let Err(ref err) = c.heap.check_budget(frame.len()) {
        return error_atom(err);
    }
    match c.heap.alloc_bytes(&frame) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

fn seal_at_seq(key: &[u8; 32], iv: &[u8; 12], seq: u64, pt: &[u8]) -> Result<Vec<u8>, Word> {
    let Ok(nonce) = crate::tls_tcp::tls_record_nonce(iv, seq) else {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    };
    if pt.len() > crate::tls_tcp::TLS_MAX_PLAINTEXT_BYTES {
        return Err(Word::atom(builtin_atom::IO_TOO_LARGE));
    }
    let mut inner = Vec::with_capacity(pt.len() + 1);
    inner.extend_from_slice(pt);
    inner.push(TLS_CT_APPLICATION_DATA);
    let wire_len = inner.len() + 16;
    let hdr = [
        TLS_CT_APPLICATION_DATA,
        0x03,
        0x03,
        ((wire_len >> 8) & 0xff) as u8,
        (wire_len & 0xff) as u8,
    ];
    let Some((ct, tag)) = crate::tls_tcp::chacha20_poly1305_seal(key, &nonce, &hdr, &inner) else {
        crate::tls_tcp::wipe_bytes(&mut inner);
        return Err(Word::atom(builtin_atom::CONTRACT_MISMATCH));
    };
    crate::tls_tcp::wipe_bytes(&mut inner);
    let mut frame = Vec::with_capacity(5 + ct.len() + 16);
    frame.extend_from_slice(&hdr);
    frame.extend_from_slice(&ct);
    frame.extend_from_slice(&tag);
    Ok(frame)
}

#[cfg(test)]
#[path = "abi_tls_cov_tests.rs"]
mod cov_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{zed_rt_ctx_free_checked, zed_rt_ctx_new};
    use crate::limits::MainLimits;
    use crate::tls_tcp::record::TlsRecordLayer;

    #[test]
    #[expect(
        unsafe_code,
        reason = "testing C-ABI zed_rt_tls_* entrypoints with valid and null RtContext pointers"
    )]
    fn abi_tls_hostname_chain_and_seal_cover_all_paths() {
        // 1. Null-context fail-closed checks.
        // SAFETY: Passing null context is explicitly permitted and returns `#typeMismatch`.
        unsafe {
            assert_eq!(
                zed_rt_tls_match_hostname(std::ptr::null(), Word::unit(), Word::unit()),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_tls_verify_chain(
                    std::ptr::null(),
                    Word::unit(),
                    Word::unit(),
                    Word::unit(),
                    20300101000000
                ),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_tls_seal_record(
                    std::ptr::null_mut(),
                    Word::unit(),
                    Word::unit(),
                    0,
                    Word::unit()
                ),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
        }

        let ctx_ptr = zed_rt_ctx_new(0);
        // SAFETY: `ctx_ptr` was allocated by `zed_rt_ctx_new` and is exclusively owned here.
        unsafe {
            let ctx = &mut *ctx_ptr;
            // Hostname matching (valid wildcard, mismatch, invalid wildcard, bad tag).
            let pat = ctx.heap.alloc_rope_str("*.api.example.com").expect("pat");
            let ok_h = ctx.heap.alloc_rope_str("v1.api.example.com").expect("ok");
            let bad_h = ctx.heap.alloc_rope_str("a.b.api.example.com").expect("bad");
            assert_eq!(
                zed_rt_tls_match_hostname(ctx_ptr, pat, ok_h),
                Word::bool(true)
            );
            assert_eq!(
                zed_rt_tls_match_hostname(ctx_ptr, pat, bad_h),
                Word::bool(false)
            );
            assert_eq!(
                zed_rt_tls_match_hostname(ctx_ptr, Word::int(1), ok_h),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );

            // Chain verify error paths (negative time, bad tag, empty chain, invalid root DER).
            let empty_arr = ctx.heap.alloc_array_inner(&[]).expect("empty");
            let junk_bytes = ctx.heap.alloc_bytes(&[0x30, 0x00]).expect("junk");
            let junk_arr = ctx.heap.alloc_array_inner(&[junk_bytes]).expect("jarr");
            assert_eq!(
                zed_rt_tls_verify_chain(ctx_ptr, empty_arr, empty_arr, ok_h, -1),
                Word::atom(builtin_atom::INVALID_LIMIT)
            );
            assert_eq!(
                zed_rt_tls_verify_chain(ctx_ptr, Word::int(0), empty_arr, ok_h, 20300101000000),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_rt_tls_verify_chain(ctx_ptr, empty_arr, empty_arr, ok_h, 20300101000000),
                Word::atom(builtin_atom::CONTRACT_MISMATCH)
            );
            assert_eq!(
                zed_rt_tls_verify_chain(ctx_ptr, empty_arr, junk_arr, ok_h, 20300101000000),
                Word::atom(builtin_atom::CONTRACT_MISMATCH)
            );

            // Seal record round-trip + negative controls.
            let key_bytes = [0x42u8; 32];
            let iv_bytes = [0x11u8; 12];
            let k_w = ctx.heap.alloc_bytes(&key_bytes).expect("k");
            let iv_w = ctx.heap.alloc_bytes(&iv_bytes).expect("iv");
            let short_k = ctx.heap.alloc_bytes(&[1u8; 16]).expect("sk");
            let pt_w = ctx.heap.alloc_bytes(b"hello tls abi").expect("pt");
            let sealed_w = zed_rt_tls_seal_record(ctx_ptr, k_w, iv_w, 0, pt_w);
            let frame = ctx
                .heap
                .bytes_as_slice_inner(sealed_w)
                .expect("bytes")
                .to_vec();
            let mut dec = TlsRecordLayer::new([0u8; 32], [0u8; 12], key_bytes, iv_bytes);
            let (ct, opened) = dec.open_record(&frame).expect("open");
            assert_eq!(ct, TLS_CT_APPLICATION_DATA);
            assert_eq!(opened, b"hello tls abi");
            assert_eq!(
                zed_rt_tls_seal_record(ctx_ptr, k_w, iv_w, -1, pt_w),
                Word::atom(builtin_atom::INVALID_LIMIT)
            );
            assert_eq!(
                zed_rt_tls_seal_record(ctx_ptr, short_k, iv_w, 0, pt_w),
                Word::atom(builtin_atom::CONTRACT_MISMATCH)
            );
            assert_eq!(
                zed_rt_tls_seal_record(ctx_ptr, Word::int(0), iv_w, 0, pt_w),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );

            for w in [
                pat, ok_h, bad_h, empty_arr, junk_bytes, junk_arr, k_w, iv_w, short_k, pt_w,
                sealed_w,
            ] {
                ctx.heap.dec_rc_inner(w).expect("dec");
            }
            assert_eq!(zed_rt_ctx_free_checked(ctx_ptr), 0);
        }

        // OOM budget rejection check (inputs consume 384 B; 440 B leaves 56 B < 118 B sealed frame).
        let mut oom_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(440));
        let k_w = oom_ctx.heap.alloc_bytes(&[7u8; 32]).expect("k");
        let iv_w = oom_ctx.heap.alloc_bytes(&[8u8; 12]).expect("iv");
        let pt_w = oom_ctx.heap.alloc_bytes(&[9u8; 96]).expect("pt");
        // SAFETY: `oom_ctx` is exclusively borrowed and all words belong to `oom_ctx.heap`.
        let res = unsafe { zed_rt_tls_seal_record(&raw mut oom_ctx, k_w, iv_w, 0, pt_w) };
        assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
        for w in [k_w, iv_w, pt_w] {
            oom_ctx.heap.dec_rc_inner(w).expect("dec");
        }
        assert_eq!(oom_ctx.heap.live_objects(), 0);
    }
}
