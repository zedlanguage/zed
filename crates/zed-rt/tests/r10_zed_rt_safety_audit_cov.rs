//! Targeted edge-path coverage tests for `heap.rs`, `iter_drop_exit.rs`, and `tls_chain/sig.rs`.

#![allow(
    unsafe_code,
    clippy::expect_used,
    clippy::panic,
    reason = "audit coverage tests exercise zero-rc corruption, raw exit reclaim, and panic unwinds"
)]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use zed_rt::iter_drop::{ExitReclaimPolicy, ResourceFinalizerRegistry};
use zed_rt::tls_chain::sig::verify_x509_signature;
use zed_rt::tls_chain::{
    RsaPrivateKey, RsaPublicKey, X509SigAlg, rsa_pkcs1_sha256_verify, rsa_pss_sha256_sign,
    rsa_pss_sha256_verify,
};
use zed_rt::{RcHeader, RtError, RtHeap, Word};

const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const ROOT_N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
const ROOT_D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";

fn unhex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("utf8"), 16).expect("hex"))
        .collect()
}

#[test]
fn heap_zero_rc_guards_and_drop_retire_drain() {
    let mut heap = RtHeap::new();
    // SAFETY: Allocating tuple of scalar ints on exclusive local heap.
    let w = unsafe {
        heap.alloc_tuple(&[Word::int(10), Word::int(20)])
            .expect("tuple")
    };
    // SAFETY: `Word::int(0)` is scalar; `w` is a live unique tuple on `heap`.
    unsafe {
        assert!(!heap.is_unique(Word::int(0)));
        assert!(heap.is_unique(w));
    }
    let ptr = w.payload() as *mut RcHeader;
    // SAFETY: `w` is a live heap object; temporarily set refcount to 0 to test fail-closed guards.
    unsafe {
        (*ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(heap.refcount(w), Err(RtError::RefCount { .. })));
        assert!(matches!(heap.inc_rc(w), Err(RtError::RefCount { .. })));
        assert!(matches!(
            heap.tuple_get(w, 0),
            Err(RtError::RefCount { .. })
        ));
        (*ptr).refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc(w), Ok(()));
    }
    // Hit `drain_intrusive_queue_mut` error path in `dec_rc` via a child with rc == 0.
    // SAFETY: Allocating 2 tuples on exclusive local `heap` and corrupting child rc for test.
    unsafe {
        let inner = heap.alloc_tuple(&[Word::int(9)]).expect("inner");
        let outer = heap.alloc_tuple_moving(&[inner]).expect("outer");
        let inner_ptr = inner.payload() as *mut RcHeader;
        (*inner_ptr).refcount.store(0, Ordering::Relaxed);
        assert!(matches!(heap.dec_rc(outer), Err(RtError::RefCount { .. })));
        (*inner_ptr).refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc(inner), Ok(()));
    }
    // Exercise `slab_ok` branch in `try_reuse_or_alloc` via `atom_payload_or_reuse` on a 2-tuple slab.
    // SAFETY: Allocating and reusing a unique 2-tuple on exclusive local `heap`.
    unsafe {
        let t2 = heap
            .alloc_tuple_pair_owned(Word::int(1), Word::int(2))
            .expect("t2 slab");
        let ap = heap
            .atom_payload_or_reuse(t2, zed_rt::builtin_atom::NOT_FOUND, Word::int(3))
            .expect("reuse t2 as atom_payload");
        assert_eq!(heap.dec_rc(ap), Ok(()));
        let t2b = heap
            .alloc_tuple_pair_owned(Word::int(4), Word::int(5))
            .expect("t2b slab");
        let t2c = heap
            .tuple_set_or_reuse(t2b, 0, Word::int(6))
            .expect("reuse t2b");
        assert_eq!(heap.dec_rc(t2c), Ok(()));
    }
    assert_eq!(heap.live_objects(), 0);

    // Exercise `Drop for RtHeap` draining a non-empty retire queue (`retire_quantum > 0`).
    let mut drop_heap = RtHeap::new();
    drop_heap.set_retire_quantum(1);
    // SAFETY: Building a deep tuple chain so `dec_rc` defers nodes into `self.retire` before `Drop`.
    unsafe {
        let mut cur = drop_heap.alloc_tuple(&[Word::int(1)]).expect("leaf");
        for _ in 0..128 {
            cur = drop_heap.alloc_tuple_moving(&[cur]).expect("chain");
        }
        assert_eq!(drop_heap.dec_rc(cur), Ok(()));
    }
    assert!(drop_heap.retire_pending() > 0);
    drop(drop_heap);
}

#[test]
fn iter_drop_exit_raw_roots_normal_and_panic_unwind() {
    let should_panic = Arc::new(AtomicBool::new(true));
    let flag = Arc::clone(&should_panic);

    let mut heap = RtHeap::new();
    let mut reg: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
    reg.register("panic_raw_once", &[], move |_| {
        if flag.swap(false, Ordering::SeqCst) {
            panic!("simulated raw finalizer panic");
        }
    })
    .expect("register");

    // SAFETY: Allocating owned raw tuple on `heap`.
    let raw = unsafe {
        heap.alloc_tuple(&[Word::int(7), Word::int(8)])
            .expect("raw")
    };
    let res = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: `raw` belongs to `heap`.
        let _ = unsafe {
            heap.exit_reclaim_raw_roots(
                &mut reg,
                &mut (),
                &[raw],
                ExitReclaimPolicy::FullTeardownVerify,
            )
        };
    }));
    assert!(res.is_err());

    let mut empty_reg: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
    // SAFETY: `raw` was not freed before the finalizer panicked; retry reclaims it cleanly.
    let rep = unsafe {
        heap.exit_reclaim_raw_roots(
            &mut empty_reg,
            &mut (),
            &[raw],
            ExitReclaimPolicy::FullTeardownVerify,
        )
    }
    .expect("retry reclaim succeeds");
    assert_eq!(rep.freed_objects, 1);
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn tls_chain_sig_validation_and_x509_pss_edges() {
    let n = unhex(ROOT_N_HEX);
    let d = unhex(ROOT_D_HEX);
    assert!(RsaPublicKey::from_be_bytes(&n, &[2]).is_err());
    assert!(RsaPublicKey::from_der(&[0x30, 0x00]).is_err());
    // Negative ASN.1 INTEGER (high bit set without leading 0x00).
    assert!(RsaPublicKey::from_der(&[0x30, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x03]).is_err());
    assert!(RsaPrivateKey::from_be_bytes(&n, RSA_E, &[]).is_err());

    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk");
    let pk = sk.public_key();
    assert_eq!(pk.modulus_len(), 256);

    let msg = b"x509 pss verify edge coverage";
    let salt = [0x19u8; 32];
    let sig = rsa_pss_sha256_sign(&sk, msg, &salt).expect("pss sign");
    assert!(verify_x509_signature(
        X509SigAlg::RsaPssSha256,
        pk,
        msg,
        &sig
    ));
    assert!(!rsa_pss_sha256_verify(pk, msg, &[]));
    assert!(!rsa_pss_sha256_verify(pk, msg, &[0xffu8; 256]));
    assert!(!rsa_pkcs1_sha256_verify(pk, msg, &[]));
    assert!(!rsa_pkcs1_sha256_verify(pk, msg, &[0xffu8; 256]));
}

#[test]
fn heap_non_ptr_refcount_shared_budget_oom_and_memo_cross_heap() {
    use zed_rt::memo::{
        ArenaPolicy, ConcurrentMemoArena, FactAddr, MemoError, MemoLimits, PromotedWord,
    };
    use zed_rt::{OwnedWord, RtContext};

    let mut ctx = RtContext::with_limits(1024, 64);
    assert!(matches!(
        ctx.heap.alloc_bytes(&[0u8; 4096]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert_eq!(ctx.heap.live_objects(), 0);

    // Cross-heap `bind_or_check_heap_id` error in `ConcurrentMemoArena`.
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let mut arena = ConcurrentMemoArena::new();
    let wa = heap_a.alloc_tuple_owned(&[&OwnedWord::int(1)]).expect("wa");
    let wb = heap_b.alloc_tuple_owned(&[&OwnedWord::int(2)]).expect("wb");
    let pa = PromotedWord::promote(&mut heap_a, wa).expect("pa");
    let pb = PromotedWord::promote(&mut heap_b, wb).expect("pb");
    let k1 = FactAddr::from_bytes([1u8; 32]);
    let k2 = FactAddr::from_bytes([2u8; 32]);
    assert!(arena.insert(k1, pa, k1, 1).is_ok());
    let err = arena.insert(k2, pb, k2, 1);
    assert!(matches!(err, Err((_, MemoError::HeapMismatch { .. }))));
    if let Err((pb_ret, _)) = err {
        pb_ret.release(&mut heap_b).expect("release pb");
    }
    let _ = arena.release_all(&mut heap_a).expect("release_all");
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    let _ = (ArenaPolicy::default(), MemoLimits::default());
}
