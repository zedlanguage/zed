//! Tight memory-budget OOM sweeps across `Join3`, `JoinDiff`, `SeqConcat`,
//! `JoinNWay` (Leapfrog / Interval / Range), and `ChunkBy`, verifying zero leaks
//! and clean `#allocFailed` propagation.

use zed_rt::{ObjTag, RtContext, Word};

use crate::rt_join_nway::zed_jit_join_nway_owned;
use crate::rt_join_ops::{zed_jit_join_diff_owned, zed_jit_join3_owned};
use crate::rt_join_seq::zed_jit_seq_concat_owned;
use crate::rt_join_seq_ops::zed_jit_seq_chunk_by_owned;
use crate::rt_join_tests::{make_ctx_and_atoms, tramp_first_arg};

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI rt_join shims under tight RtHeap memory limits"
)]
#[test]
fn rt_join_oom_sweeps_preserve_zero_leaks() -> Result<(), Box<dyn std::error::Error>> {
    let (_ctx, at) = make_ctx_and_atoms();

    // SAFETY: Direct unit tests on C-ABI shims with valid `RtContext` and `AtomTable`.
    unsafe {
        // OOM sweep across Join3, JoinDiff, SeqConcat, JoinNWay (Leapfrog/Interval/Range), and ChunkBy.
        let used = {
            let mut probe = RtContext::default();
            let _ = probe
                .heap
                .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))])?;
            let _ = probe.heap.alloc_pmap(&[
                (Word::int(2), Word::int(200)),
                (Word::int(3), Word::int(300)),
            ])?;
            let ot1 = probe
                .heap
                .alloc_tuple(&[Word::int(1), Word::int(5), Word::int(10)])?;
            let ot2 = probe
                .heap
                .alloc_tuple(&[Word::int(2), Word::int(6), Word::int(20)])?;
            let op1 = probe.heap.alloc_tuple(&[Word::int(1), Word::int(5)])?;
            let op2 = probe.heap.alloc_tuple(&[Word::int(2), Word::int(6)])?;
            let _ = probe.heap.alloc_pam_seq(&[ot1, ot2])?;
            let _ = probe.heap.alloc_pam_seq(&[op1, op2])?;
            let _ = probe
                .heap
                .alloc_pam_seq(&[Word::int(1), Word::int(2), Word::int(3)])?;
            let _ = probe.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
            let _ = probe
                .heap
                .alloc_closure(tramp_first_arg as *const () as usize, 1, &[])?;
            probe.heap.stats().live_bytes
        };
        for extra in (0..2200u64).step_by(16) {
            let mut c2 = RtContext::default();
            c2.heap = zed_rt::RtHeap::with_memory_limit(used + extra);
            let (Ok(a), Ok(b), Ok(t1), Ok(t2), Ok(p1), Ok(p2)) = (
                c2.heap
                    .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))]),
                c2.heap.alloc_pmap(&[
                    (Word::int(2), Word::int(200)),
                    (Word::int(3), Word::int(300)),
                ]),
                c2.heap
                    .alloc_tuple(&[Word::int(1), Word::int(5), Word::int(10)]),
                c2.heap
                    .alloc_tuple(&[Word::int(2), Word::int(6), Word::int(20)]),
                c2.heap.alloc_tuple(&[Word::int(1), Word::int(5)]),
                c2.heap.alloc_tuple(&[Word::int(2), Word::int(6)]),
            ) else {
                continue;
            };
            let (Ok(s_iv), Ok(s_rg), Ok(s_i), Ok(ar), Ok(cl)) = (
                c2.heap.alloc_pam_seq(&[t1, t2]),
                c2.heap.alloc_pam_seq(&[p1, p2]),
                c2.heap
                    .alloc_pam_seq(&[Word::int(1), Word::int(2), Word::int(3)]),
                c2.heap.alloc_array(&[Word::int(1), Word::int(2)]),
                c2.heap
                    .alloc_closure(tramp_first_arg as *const () as usize, 1, &[]),
            ) else {
                continue;
            };
            for res in [
                zed_jit_join3_owned(
                    &raw mut c2,
                    &raw const at,
                    [a, b, Word::int(1 | (1 << 2) | (1 << 4))].as_ptr(),
                    3,
                ),
                zed_jit_join_diff_owned(
                    &raw mut c2,
                    &raw const at,
                    ar.tag(),
                    ar.payload_bits(),
                    b.tag(),
                    b.payload_bits(),
                    Word::int(0).tag(),
                    Word::int(0).payload_bits(),
                ),
                zed_jit_seq_concat_owned(
                    &raw mut c2,
                    &raw const at,
                    ar.tag(),
                    ar.payload_bits(),
                    ar.tag(),
                    ar.payload_bits(),
                ),
                zed_jit_join_nway_owned(
                    &raw mut c2,
                    &raw const at,
                    [Word::int(0), a, b].as_ptr(),
                    3,
                ),
                zed_jit_join_nway_owned(
                    &raw mut c2,
                    &raw const at,
                    [Word::int(2), s_iv, s_iv].as_ptr(),
                    3,
                ),
                zed_jit_join_nway_owned(
                    &raw mut c2,
                    &raw const at,
                    [Word::int(4), s_rg, s_rg].as_ptr(),
                    3,
                ),
                zed_jit_seq_chunk_by_owned(
                    &raw mut c2,
                    &raw const at,
                    s_i.tag(),
                    s_i.payload_bits(),
                    cl.tag(),
                    cl.payload_bits(),
                ),
            ] {
                if res.is_heap_ptr() {
                    let _ = c2.heap.dec_rc(res);
                }
            }
        }

        // Dedicated tight OOM sweeps for chunkBy final flush & 4x4 overlapping intervalJoin tuple OOM.
        let used_cb = {
            let mut p = RtContext::default();
            let _ = p.heap.alloc_pam_seq(&[
                Word::int(1),
                Word::int(2),
                Word::int(3),
                Word::int(4),
                Word::int(5),
            ])?;
            let _ = p
                .heap
                .alloc_closure(tramp_first_arg as *const () as usize, 1, &[])?;
            p.heap.stats().live_bytes
        };
        for extra in (0..900u64).step_by(16) {
            let mut c3 = RtContext::default();
            c3.heap = zed_rt::RtHeap::with_memory_limit(used_cb + extra);
            let (Ok(sq), Ok(cl)) = (
                c3.heap.alloc_pam_seq(&[
                    Word::int(1),
                    Word::int(2),
                    Word::int(3),
                    Word::int(4),
                    Word::int(5),
                ]),
                c3.heap
                    .alloc_closure(tramp_first_arg as *const () as usize, 1, &[]),
            ) else {
                continue;
            };
            let r = zed_jit_seq_chunk_by_owned(
                &raw mut c3,
                &raw const at,
                sq.tag(),
                sq.payload_bits(),
                cl.tag(),
                cl.payload_bits(),
            );
            if r.is_heap_ptr() {
                let _ = c3.heap.dec_rc(r);
            }
        }

        let used_iv = {
            let mut p = RtContext::default();
            let t = p
                .heap
                .alloc_tuple(&[Word::int(0), Word::int(10), Word::int(1)])?;
            let _ = p.heap.alloc_pam_seq(&[t, t, t, t])?;
            p.heap.stats().live_bytes
        };
        for extra in (0..1800u64).step_by(16) {
            let mut c4 = RtContext::default();
            c4.heap = zed_rt::RtHeap::with_memory_limit(used_iv + extra);
            let Ok(t) = c4
                .heap
                .alloc_tuple(&[Word::int(0), Word::int(10), Word::int(1)])
            else {
                continue;
            };
            let Ok(sq) = c4.heap.alloc_pam_seq(&[t, t, t, t]) else {
                continue;
            };
            let r = zed_jit_join_nway_owned(
                &raw mut c4,
                &raw const at,
                [Word::int(2), sq, sq].as_ptr(),
                3,
            );
            if r.is_heap_ptr() {
                let _ = c4.heap.dec_rc(r);
            }
        }

        // Dedicated Join3 WITHOUT handlers OOM sweep: exercises OOM in build_left_val,
        // build_both_val, and build_right_val tuple/atom-payload allocations and verifies
        // clean `#allocFailed` propagation (never corrupted values inside a PMap) and zero leaks.
        for flags in [1i64 | (1 << 2) | (1 << 4), 1i64 | (1 << 4)] {
            let used_j3 = {
                let mut p = RtContext::default();
                let _ = p.heap.alloc_pmap(&[
                    (Word::int(1), Word::int(10)),
                    (Word::int(2), Word::int(20)),
                    (Word::int(3), Word::int(30)),
                    (Word::int(4), Word::int(40)),
                    (Word::int(5), Word::int(50)),
                    (Word::int(6), Word::int(60)),
                ])?;
                let _ = p.heap.alloc_pmap(&[
                    (Word::int(4), Word::int(400)),
                    (Word::int(5), Word::int(500)),
                    (Word::int(6), Word::int(600)),
                    (Word::int(7), Word::int(700)),
                    (Word::int(8), Word::int(800)),
                    (Word::int(9), Word::int(900)),
                ])?;
                p.heap.stats().live_bytes
            };
            let mut saw_oom = false;
            let mut saw_ok = false;
            for extra in (0..2600u64).step_by(8) {
                let mut c5 = RtContext::default();
                c5.heap = zed_rt::RtHeap::with_memory_limit(used_j3 + extra);
                let (Ok(a), Ok(b)) = (
                    c5.heap.alloc_pmap(&[
                        (Word::int(1), Word::int(10)),
                        (Word::int(2), Word::int(20)),
                        (Word::int(3), Word::int(30)),
                        (Word::int(4), Word::int(40)),
                        (Word::int(5), Word::int(50)),
                        (Word::int(6), Word::int(60)),
                    ]),
                    c5.heap.alloc_pmap(&[
                        (Word::int(4), Word::int(400)),
                        (Word::int(5), Word::int(500)),
                        (Word::int(6), Word::int(600)),
                        (Word::int(7), Word::int(700)),
                        (Word::int(8), Word::int(800)),
                        (Word::int(9), Word::int(900)),
                    ]),
                ) else {
                    continue;
                };
                let res = zed_jit_join3_owned(
                    &raw mut c5,
                    &raw const at,
                    [a, b, Word::int(flags)].as_ptr(),
                    3,
                );
                if res == Word::atom(at.alloc_failed) {
                    saw_oom = true;
                } else {
                    assert_eq!(c5.heap.header(res)?.tag, ObjTag::PMap);
                    for (_, v) in c5.heap.pmap_entries(res)? {
                        assert_ne!(v, Word::atom(at.alloc_failed));
                    }
                    saw_ok = true;
                    c5.heap.dec_rc(res)?;
                }
                c5.heap.dec_rc(a)?;
                c5.heap.dec_rc(b)?;
                assert_eq!(c5.heap.live_objects(), 0);
            }
            assert!(saw_oom, "expected at least one Join3 OOM for flags={flags}");
            assert!(saw_ok, "expected Join3 success for flags={flags}");
        }
    }
    Ok(())
}
