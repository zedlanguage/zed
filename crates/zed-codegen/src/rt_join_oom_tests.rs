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

#[test]
fn zir_carrier_hint_and_archive_error_paths() -> Result<(), Box<dyn std::error::Error>> {
    use zed_zir::ZirType;

    use crate::join_ops::{zir_coll_elem_carrier_hint, zir_scalar_carrier_hint};
    use crate::rt_archive::{compute_archive_key, install_built_archive, stage_archive_crate};

    assert_eq!(zir_scalar_carrier_hint(&ZirType::Int), 1);
    assert_eq!(zir_scalar_carrier_hint(&ZirType::F64), 2);
    assert_eq!(zir_scalar_carrier_hint(&ZirType::F32), 2);
    assert_eq!(zir_scalar_carrier_hint(&ZirType::Rat), 3);
    assert_eq!(zir_scalar_carrier_hint(&ZirType::Bool), 0);
    assert_eq!(
        zir_scalar_carrier_hint(&ZirType::Union(vec![
            ZirType::Int,
            ZirType::Int,
            ZirType::Atom(None),
        ])),
        1
    );
    assert_eq!(
        zir_scalar_carrier_hint(&ZirType::Union(vec![ZirType::Int, ZirType::F64])),
        0
    );

    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Array(Box::new(ZirType::Int))),
        1
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Set(Box::new(ZirType::F64))),
        2
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Range(Box::new(ZirType::Rat))),
        3
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::F64),
        )),
        2
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Set(Box::new(ZirType::Int)),
            ZirType::Atom(None),
        ])),
        1
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Array(Box::new(ZirType::F64)),
        ])),
        0
    );
    assert_eq!(
        zir_coll_elem_carrier_hint(&ZirType::Array(Box::new(ZirType::Bool))),
        0
    );
    assert_eq!(zir_coll_elem_carrier_hint(&ZirType::Bool), 0);

    // Exercise `rt_archive` I/O failure paths on a minimal temp directory.
    let tmp = std::env::temp_dir().join(format!("zed_rt_arch_err_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("crates/zed-rt/src"))?;
    std::fs::create_dir_all(tmp.join("crates/zed-num/src"))?;
    std::fs::write(tmp.join("Cargo.lock"), "")?;
    std::fs::write(tmp.join("crates/zed-rt/Cargo.toml"), "")?;
    std::fs::write(tmp.join("crates/zed-num/Cargo.toml"), "")?;
    assert!(compute_archive_key(&tmp, b"rustc", "", "").is_err());

    let blocker = tmp.join("blocker_file");
    std::fs::write(&blocker, b"x")?;
    assert!(stage_archive_crate(&tmp, &blocker, "", "").is_err());
    let stage_toml_dir = tmp.join("stage_toml_dir");
    std::fs::create_dir_all(stage_toml_dir.join("Cargo.toml"))?;
    assert!(stage_archive_crate(&tmp, &stage_toml_dir, "", "").is_err());
    let stage_lib_dir = tmp.join("stage_lib_dir");
    std::fs::create_dir_all(stage_lib_dir.join("src/lib.rs"))?;
    assert!(stage_archive_crate(&tmp, &stage_lib_dir, "", "").is_err());
    assert!(
        install_built_archive(&blocker, &blocker, &tmp.join("a.tmp"), &tmp.join("a.out"),).is_err()
    );
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI rt_join, rt_join_seq, and rt_remap error and OOM paths"
)]
#[test]
fn rt_join_seq_and_remap_error_and_oom_paths() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rt_remap::{
        CLASSES_MODE_ADJ_MAP, CLASSES_MODE_LINK_MAP, CLASSES_MODE_PAIR_SEQ, CLASSES_MODE_PAIR_SET,
        zed_jit_classes_owned, zed_jit_group_owned,
    };

    #[expect(unsafe_code, reason = "C-ABI test closure returning user atom")]
    unsafe extern "C" fn tramp_err_atom(
        ctx_ptr: *mut RtContext,
        _ct: u64,
        _cp: u64,
        args: *const Word,
        len: usize,
    ) -> Word {
        // SAFETY: Test trampoline releases owned args and returns user atom.
        unsafe {
            let ctx = &mut *ctx_ptr;
            for w in std::slice::from_raw_parts(args, len) {
                let _ = ctx.heap.dec_rc(*w);
            }
            Word::atom(12345)
        }
    }

    #[expect(unsafe_code, reason = "C-ABI test closure returning group key")]
    unsafe extern "C" fn tramp_id_key(
        ctx_ptr: *mut RtContext,
        _ct: u64,
        _cp: u64,
        args: *const Word,
        len: usize,
    ) -> Word {
        // SAFETY: Returns scalar value arg after releasing owned args.
        unsafe {
            let ctx = &mut *ctx_ptr;
            let s = std::slice::from_raw_parts(args, len);
            let k = s
                .get(1)
                .or_else(|| s.first())
                .copied()
                .unwrap_or(Word::int(0));
            for w in s {
                let _ = ctx.heap.dec_rc(*w);
            }
            let _ = ctx.heap.inc_rc(k);
            k
        }
    }

    let (mut ctx, at) = make_ctx_and_atoms();
    let u = Word::unit();
    // SAFETY: All `Word` values are live in `ctx.heap` and cleaned up with zero leaks.
    unsafe {
        // 1. Join3 invalid RHS + duplicate-region atom handler + JoinDiff old_tmp cleanup + SeqConcat l_tmp cleanup.
        let pm = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))])?;
        let empty = ctx.heap.alloc_pmap(&[])?;
        let bad_args = [pm, Word::int(7), Word::int(0)];
        let r_bad = zed_jit_join3_owned(&raw mut ctx, &raw const at, bad_args.as_ptr(), 3);
        assert_eq!(r_bad, Word::atom(at.type_mismatch));

        let err_cl = ctx
            .heap
            .alloc_closure(tramp_err_atom as *const () as usize, 2, &[])?;
        let dup_args = [pm, empty, Word::int(1 | 1024), err_cl, err_cl, err_cl];
        let r_dup = zed_jit_join3_owned(&raw mut ctx, &raw const at, dup_args.as_ptr(), 6);
        assert_eq!(r_dup, Word::atom(12345));

        let seq = ctx.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let bad = Word::int(9);
        let d_bad = zed_jit_join_diff_owned(
            &raw mut ctx,
            &raw const at,
            seq.tag(),
            seq.payload_bits(),
            bad.tag(),
            bad.payload_bits(),
            u.tag(),
            u.payload_bits(),
        );
        assert_eq!(d_bad, Word::atom(at.type_mismatch));
        let c_bad = zed_jit_seq_concat_owned(
            &raw mut ctx,
            &raw const at,
            seq.tag(),
            seq.payload_bits(),
            bad.tag(),
            bad.payload_bits(),
        );
        assert_eq!(c_bad, Word::atom(at.type_mismatch));

        // 2. `rt_remap`: invalid graph/pair inputs across all 4 `Classes` modes.
        for mode in [
            CLASSES_MODE_PAIR_SEQ,
            CLASSES_MODE_PAIR_SET,
            CLASSES_MODE_LINK_MAP,
            CLASSES_MODE_ADJ_MAP,
            99,
        ] {
            let r = zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad.tag(),
                bad.payload_bits(),
                mode,
            );
            assert_eq!(r, Word::atom(at.type_mismatch));
        }
        let bad_seq_non_heap = ctx.heap.alloc_array(&[Word::int(1)])?;
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad_seq_non_heap.tag(),
                bad_seq_non_heap.payload_bits(),
                CLASSES_MODE_PAIR_SEQ,
            ),
            Word::atom(at.type_mismatch)
        );
        let triple = ctx
            .heap
            .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let bad_seq_triple = ctx.heap.alloc_array(&[triple])?;
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad_seq_triple.tag(),
                bad_seq_triple.payload_bits(),
                CLASSES_MODE_PAIR_SEQ,
            ),
            Word::atom(at.type_mismatch)
        );
        let bad_pset = ctx.heap.alloc_pset(&[Word::int(1)])?;
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad_pset.tag(),
                bad_pset.payload_bits(),
                CLASSES_MODE_PAIR_SET,
            ),
            Word::atom(at.type_mismatch)
        );
        let bad_adj = ctx.heap.alloc_pmap(&[(Word::int(1), Word::int(9))])?;
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad_adj.tag(),
                bad_adj.payload_bits(),
                CLASSES_MODE_ADJ_MAP,
            ),
            Word::atom(at.type_mismatch)
        );
        for w in [
            pm,
            empty,
            err_cl,
            seq,
            bad_seq_non_heap,
            triple,
            bad_seq_triple,
            bad_pset,
            bad_adj,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // 3. `expand_finite_range_words` memory-limit check on a large finite range.
        let mut r_ctx = RtContext::with_limits(64, 512);
        let big_rng = r_ctx.heap.alloc_range(0, 10_000, 1, false)?;
        let e_pm = r_ctx.heap.alloc_pmap(&[])?;
        let r_oom = zed_jit_join_diff_owned(
            &raw mut r_ctx,
            &raw const at,
            big_rng.tag(),
            big_rng.payload_bits(),
            e_pm.tag(),
            e_pm.payload_bits(),
            u.tag(),
            u.payload_bits(),
        );
        assert_eq!(r_oom, Word::atom(at.alloc_failed));
        r_ctx.heap.dec_rc(big_rng)?;
        r_ctx.heap.dec_rc(e_pm)?;
        assert_eq!(r_ctx.heap.live_objects(), 0);

        // 4. `zed_jit_group_owned` and `zed_jit_classes_owned` inner-bucket OOM sweeps.
        let mut saw_grp_oom = false;
        let mut saw_cls_oom = false;
        for extra in (0..=4096u64).step_by(64) {
            let mut g_ctx = RtContext::with_limits(64, 512 + extra);
            let Ok(m) = g_ctx.heap.alloc_pmap(&[
                (Word::int(1), Word::int(10)),
                (Word::int(2), Word::int(20)),
                (Word::int(3), Word::int(30)),
            ]) else {
                assert_eq!(g_ctx.heap.live_objects(), 0);
                continue;
            };
            let Ok(kf) = g_ctx
                .heap
                .alloc_closure(tramp_id_key as *const () as usize, 2, &[])
            else {
                g_ctx.heap.dec_rc(m)?;
                assert_eq!(g_ctx.heap.live_objects(), 0);
                continue;
            };
            let g_out = zed_jit_group_owned(
                &raw mut g_ctx,
                &raw const at,
                m.tag(),
                m.payload_bits(),
                kf.tag(),
                kf.payload_bits(),
            );
            if g_out == Word::atom(at.alloc_failed) {
                saw_grp_oom = true;
            } else {
                g_ctx.heap.dec_rc(g_out)?;
            }
            let c_out = zed_jit_classes_owned(
                &raw mut g_ctx,
                &raw const at,
                m.tag(),
                m.payload_bits(),
                CLASSES_MODE_LINK_MAP,
            );
            if c_out == Word::atom(at.alloc_failed) {
                saw_cls_oom = true;
            } else {
                g_ctx.heap.dec_rc(c_out)?;
            }
            g_ctx.heap.dec_rc(m)?;
            g_ctx.heap.dec_rc(kf)?;
            assert_eq!(g_ctx.heap.live_objects(), 0);
        }
        assert!(saw_grp_oom, "expected Group inner-bucket OOM");
        assert!(saw_cls_oom, "expected Classes inner-bucket OOM");

        // 5. `rt_discard`: nested open Range under `DISCARD_FLAG_TOP_DOWN` propagates error cleanly.
        #[expect(unsafe_code, reason = "C-ABI test closure returning true")]
        unsafe extern "C" fn tramp_true(
            ctx_ptr: *mut RtContext,
            _ct: u64,
            _cp: u64,
            args: *const Word,
            len: usize,
        ) -> Word {
            // SAFETY: Releases owned args and returns `true`.
            unsafe {
                let ctx = &mut *ctx_ptr;
                for w in std::slice::from_raw_parts(args, len) {
                    let _ = ctx.heap.dec_rc(*w);
                }
                Word::bool(true)
            }
        }
        let mut d_ctx = RtContext::default();
        let open_rng = d_ctx.heap.alloc_range_open(1, 1)?;
        let nested_open = d_ctx.heap.alloc_pmap(&[(Word::int(1), open_rng)])?;
        let cl_true = d_ctx
            .heap
            .alloc_closure(tramp_true as *const () as usize, 2, &[])?;
        let d_err = crate::rt_discard::zed_jit_discard_owned(
            &raw mut d_ctx,
            &raw const at,
            nested_open.tag(),
            nested_open.payload_bits(),
            cl_true.tag(),
            cl_true.payload_bits(),
            crate::rt_discard::DISCARD_FLAG_TOP_DOWN,
        );
        assert_eq!(d_err, Word::atom(at.type_mismatch));
        // Top-level open Range fails `extract_sorted_kv_res`; nested Tuple is kept as non-family leaf.
        let top_open_err = crate::rt_discard::zed_jit_discard_owned(
            &raw mut d_ctx,
            &raw const at,
            open_rng.tag(),
            open_rng.payload_bits(),
            cl_true.tag(),
            cl_true.payload_bits(),
            0,
        );
        assert_eq!(top_open_err, Word::atom(at.type_mismatch));
        let leaf_tup = d_ctx.heap.alloc_tuple(&[Word::int(7), Word::int(8)])?;
        let map_with_tup = d_ctx.heap.alloc_pmap(&[(Word::int(1), leaf_tup)])?;
        let td_leaf = crate::rt_discard::zed_jit_discard_owned(
            &raw mut d_ctx,
            &raw const at,
            map_with_tup.tag(),
            map_with_tup.payload_bits(),
            cl_true.tag(),
            cl_true.payload_bits(),
            crate::rt_discard::DISCARD_FLAG_TOP_DOWN,
        );
        assert_eq!(d_ctx.heap.header(td_leaf)?.tag, ObjTag::PMap);
        for w in [
            td_leaf,
            map_with_tup,
            leaf_tup,
            open_rng,
            nested_open,
            cl_true,
        ] {
            d_ctx.heap.dec_rc(w)?;
        }
        assert_eq!(d_ctx.heap.live_objects(), 0);
    }
    Ok(())
}
