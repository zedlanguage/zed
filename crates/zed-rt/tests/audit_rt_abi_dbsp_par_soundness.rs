#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::undocumented_unsafe_blocks,
    reason = "ABI soundness tests"
)]
//! Slice C Deep Audit: ABI, DBSP, Parallel Fold, Wavefront, Math, Ring,
//! Interval, Patch, Grammar & Codec soundness regressions and coverage closure.

use zed_rt::abi::zed_rt_dec_rc;
use zed_rt::abi_codecs::zed_rt_codec_apply;
use zed_rt::abi_dbsp::{
    zed_rt_dbsp_handle_free, zed_rt_dbsp_integrator_len, zed_rt_dbsp_integrator_new,
    zed_rt_dbsp_integrator_step, zed_rt_dbsp_integrator_weight_of, zed_rt_dbsp_live_handles,
    zed_rt_zset_insert, zed_rt_zset_new,
};
use zed_rt::abi_gen_wave::{
    zed_rt_wavefront_tiled_2d_run, zed_rt_wavefront_tiled_edit_distance_i64,
};
use zed_rt::abi_user_grammar::zed_rt_user_grammar_serialize;
use zed_rt::codec_value::{CodecValue, apply_codec};
use zed_rt::frame_ring::{FrameRetention, FrameRing, FrameRingError};
use zed_rt::user_grammar_rt::ZUG1_MAGIC;
use zed_rt::wavefront::{CellOutcome, StencilHalo1D, WavefrontError};
use zed_rt::{
    FrameBank, HeartbeatConfig, HeartbeatScheduler, OwnedWord, RtContext, RtHeap, StencilRing1D,
    TileSpec, Word, edit_distance_memo_pull, edit_distance_serial_omin_i64,
    edit_distance_tiled_i64_boundaries, edit_distance_wavefront, par_stencil_1d_step_unswitched,
};

const BAD_ENC: u32 = 9001;
const ALLOC_ERR: u32 = 9002;
const INVALID: u32 = 9003;

fn dec_all(ctx: &mut RtContext, ws: &[Word]) {
    #[expect(unsafe_code, reason = "releasing raw Word via C-ABI zed_rt_dec_rc")]
    unsafe {
        ws.iter().for_each(|&w| zed_rt_dec_rc(ctx, w));
    }
}

fn codec_call(ctx: &mut RtContext, op: i64, param: i64, input: Word) -> Word {
    #[expect(unsafe_code, reason = "testing C-ABI zed_rt_codec_apply")]
    unsafe {
        zed_rt_codec_apply(
            ctx,
            BAD_ENC,
            ALLOC_ERR,
            INVALID,
            Word::int(op),
            Word::int(param),
            input,
        )
    }
}

fn minimal_zug1_blob() -> Vec<u8> {
    let mut b = [ZUG1_MAGIC.as_slice(), &[1, 0, 0, 0]].concat();
    [1u32, 0, 0, 1, 0]
        .iter()
        .for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
    b.extend_from_slice(&[0u8; 9]);
    b
}

#[test]
fn abi_codecs_bigint_variants_lists_and_alloc_fail() {
    let mut ctx = RtContext::new(64);
    for val in [u64::MAX, (i64::MAX as u64) + 1] {
        let big = ctx.heap.alloc_bigint(1, &[val]).unwrap();
        let enc = codec_call(&mut ctx, 11, 0, big);
        let dec = codec_call(&mut ctx, -11, 0, enc);
        let re_enc = codec_call(&mut ctx, 11, 0, dec);
        let CodecValue::Bytes(exp) = apply_codec(11, 0, CodecValue::Int(i128::from(val))).unwrap()
        else {
            panic!("expected bytes");
        };
        let exp_w = ctx.heap.alloc_bytes(&exp).unwrap();
        #[expect(unsafe_code, reason = "comparing byte slices via RtHeap::bytes_eq")]
        unsafe {
            assert!(ctx.heap.bytes_eq(enc, exp_w).unwrap());
            assert!(ctx.heap.bytes_eq(re_enc, exp_w).unwrap());
        }
        dec_all(&mut ctx, &[big, enc, dec, re_enc, exp_w]);
    }
    for val in [
        i128::MAX,
        i128::MIN,
        (1i128 << 80) + 5,
        -((1i128 << 80) + 5),
    ] {
        let mag = val.unsigned_abs();
        let big = ctx
            .heap
            .alloc_bigint(val.signum() as i8, &[mag as u64, (mag >> 64) as u64])
            .unwrap();
        let res = codec_call(&mut ctx, 12, 0, big);
        assert_ne!(res.as_atom(), Some(ALLOC_ERR));
        dec_all(&mut ctx, &[res, big]);
    }
    // 3-limb BigInt -> read returns None -> INVALID
    let big3 = ctx.heap.alloc_bigint(1, &[1, 2, 3]).unwrap();
    assert_eq!(codec_call(&mut ctx, 12, 0, big3).as_atom(), Some(INVALID));
    dec_all(&mut ctx, &[big3]);

    // Int, Float, SmallBytes, BytesBuf, RopeLeaf, Tuple, Array, PVecRoot, PamSeq
    let sb = ctx.heap.alloc_bytes(b"hi").unwrap();
    let bb = ctx.heap.alloc_bytes(&[b'x'; 40]).unwrap();
    let bs = ctx.heap.alloc_rope_str(&"a".repeat(40)).unwrap();
    let r_int = codec_call(&mut ctx, 3, 1, Word::int(42));
    let r_flt = codec_call(&mut ctx, 9, 1, Word::f64(3.25));
    let r_flt_d = codec_call(&mut ctx, -9, 1, r_flt);
    assert_eq!(r_flt_d.as_f64(), Some(3.25));
    let r_sb = codec_call(&mut ctx, 17, 0, sb);
    let r_bb = codec_call(&mut ctx, 17, 0, bb);
    let r_bs = codec_call(&mut ctx, 18, 1, bs);
    // Entry tuple (path, 0, bytes) wrapped in Array, PVec, PamSeq -> ZIP encode (op 35)
    let p_ow = ctx.heap.alloc_rope_str_owned("f.txt").unwrap();
    let b_ow = ctx.heap.alloc_bytes_owned(b"abc").unwrap();
    let k_ow = OwnedWord::int(0);
    let tup = ctx.heap.alloc_tuple_owned(&[&p_ow, &k_ow, &b_ow]).unwrap();
    let arr = ctx.heap.alloc_array_owned(&[&tup]).unwrap();
    let pvec = ctx.heap.alloc_pvec_owned(&[&tup]).unwrap();
    #[expect(unsafe_code, reason = "allocating PamSeq from live Word")]
    let pam = unsafe { ctx.heap.alloc_pam_seq(&[tup.as_raw_word()]).unwrap() };
    let z_arr = codec_call(&mut ctx, 35, 0, arr.as_raw_word());
    let z_pvec = codec_call(&mut ctx, 35, 0, pvec.as_raw_word());
    let z_pam = codec_call(&mut ctx, 35, 0, pam);
    let z_dec = codec_call(&mut ctx, -35, 0, z_arr);
    let u_ow = OwnedWord::unit();
    let bad_arr = ctx.heap.alloc_array_owned(&[&u_ow]).unwrap();
    let bad_pvec = ctx.heap.alloc_pvec_owned(&[&u_ow]).unwrap();
    #[expect(unsafe_code, reason = "allocating PamSeq from scalar unit Word")]
    let bad_pam = unsafe { ctx.heap.alloc_pam_seq(&[Word::unit()]).unwrap() };
    for w in [bad_arr.as_raw_word(), bad_pvec.as_raw_word(), bad_pam] {
        assert_eq!(codec_call(&mut ctx, 35, 0, w).as_atom(), Some(INVALID));
    }
    ctx.heap.release(bad_arr).unwrap();
    ctx.heap.release(bad_pvec).unwrap();
    dec_all(&mut ctx, &[bad_pam]);
    dec_all(
        &mut ctx,
        &[
            r_int, r_flt, r_flt_d, r_sb, r_bb, r_bs, sb, bb, bs, z_arr, z_pvec, z_pam, z_dec, pam,
        ],
    );
    for ow in [p_ow, b_ow, tup, arr, pvec] {
        ctx.heap.release(ow).unwrap();
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut tight = RtContext::with_limits(64, 128);
    let inp = tight.heap.alloc_bytes(&[b'a'; 48]).unwrap();
    assert_eq!(
        codec_call(&mut tight, 17, 0, inp).as_atom(),
        Some(ALLOC_ERR)
    );
    dec_all(&mut tight, &[inp]);
    assert_eq!(tight.heap.live_objects(), 0);
}

#[test]
fn wavefront_tiled_stencil_and_abi_guards() {
    let cases: [(&[i64], &[i64]); 5] = [
        (&[], &[]),
        (&[1, 2, 3], &[]),
        (&[], &[4, 5, 6]),
        (&[10], &[10, 20, 30]),
        (&[1, 2, 3, 4, 5, 6, 7], &[1, 3, 3, 5, 6, 8, 9, 10, 11]),
    ];
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(2)).unwrap();
    let spec = TileSpec::new(2, 3).unwrap();
    for (a, b) in cases {
        let exp = edit_distance_serial_omin_i64(a, b);
        assert_eq!(
            edit_distance_tiled_i64_boundaries(a, b, spec, Some(&sched))
                .unwrap()
                .corner,
            exp
        );
        #[expect(
            unsafe_code,
            reason = "testing C-ABI zed_rt_wavefront_tiled_edit_distance_i64"
        )]
        let abi = unsafe {
            zed_rt_wavefront_tiled_edit_distance_i64(
                a.as_ptr(),
                a.len(),
                b.as_ptr(),
                b.len(),
                2,
                3,
                2,
            )
        };
        assert_eq!(abi, exp);
    }
    #[expect(unsafe_code, reason = "testing C-ABI null guard")]
    let bad = unsafe {
        zed_rt_wavefront_tiled_edit_distance_i64(std::ptr::null(), 4, std::ptr::null(), 4, 2, 2, 1)
    };
    assert_eq!(bad, -2);

    #[expect(unsafe_code, reason = "dummy C-ABI wavefront callback")]
    unsafe extern "C" fn cb(
        _: usize,
        _: usize,
        _: usize,
        _: usize,
        _: *mut i64,
        _: *const i64,
        _: *mut i64,
        _: *const u8,
        _: *mut usize,
    ) -> i64 {
        0
    }
    let (mut ov, mut fw, mut fc) = (0i64, 0usize, 0usize);
    let (np, nmp) = (std::ptr::null(), std::ptr::null_mut());
    #[expect(unsafe_code, reason = "testing C-ABI null guard")]
    let rc = unsafe {
        zed_rt_wavefront_tiled_2d_run(
            2,
            2,
            2,
            2,
            np,
            np,
            nmp,
            nmp,
            1,
            cb,
            std::ptr::null(),
            &mut ov,
            &mut fw,
            &mut fc,
        )
    };
    assert_eq!(rc, -2);
    assert_eq!(
        edit_distance_wavefront(b"kitten_wf", b"sitting_wf", Some(&sched)).unwrap(),
        edit_distance_memo_pull(b"kitten_wf", b"sitting_wf")
    );

    let halo = StencilHalo1D {
        max_lookback: 1,
        left_halo: 1,
        right_halo: 1,
    };
    assert!(matches!(
        StencilRing1D::new(0, 1, halo),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    assert!(matches!(
        StencilRing1D::new(4, 0, halo),
        Err(WavefrontError::InsufficientLookback { .. })
    ));
    let mut out = [0i64; 8];
    let err = par_stencil_1d_step_unswitched(
        None,
        &mut out,
        halo,
        3,
        &|i| {
            if i == 7 {
                CellOutcome::FailAtom(99)
            } else {
                CellOutcome::Ok(i as i64)
            }
        },
        &|i| {
            if i == 4 {
                CellOutcome::FailAtom(77)
            } else {
                CellOutcome::Ok(i as i64)
            }
        },
    );
    assert_eq!(
        err,
        Err(WavefrontError::FailureAtom {
            wave: 3,
            cell_idx: 4,
            atom_id: 77
        })
    );
    assert!(StencilRing1D::new(usize::MAX, 1, halo).is_err());
    let mut sring = StencilRing1D::new(4, 1, halo).unwrap();
    let mut h = RtHeap::new();
    assert!(sring.push_sentinel_scalars(&mut h, &[]).is_err());
    assert!(sring.push_initial_scalars(&mut h, &[]).is_err());
    sring
        .push_initial_scalars(&mut h, &[Word::int(1); 4])
        .unwrap();
    assert!(
        sring
            .step_unswitched(
                &mut h,
                None,
                &|i, _| if i == 0 {
                    CellOutcome::FailAtom(55)
                } else {
                    CellOutcome::Ok(Word::int(1))
                },
                &|_, _| CellOutcome::Ok(Word::int(2))
            )
            .is_err()
    );
    sring.release_into(&mut h).unwrap();
    assert_eq!(h.live_objects(), 0);
}

#[test]
fn dbsp_grammar_and_interval_set_abi_soundness() {
    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "testing C-ABI DBSP lifecycle")]
    unsafe {
        assert_eq!(zed_rt_dbsp_live_handles(std::ptr::null()), 0);
        let integ = zed_rt_dbsp_integrator_new(&mut ctx);
        let (d1, d2) = (zed_rt_zset_new(&mut ctx), zed_rt_zset_new(&mut ctx));
        for (h, k, v, w) in [
            (d1, 10, 100, 2),
            (d1, 20, 200, 1),
            (d2, 10, 100, -2),
            (d2, 30, 300, 5),
        ] {
            assert_eq!(zed_rt_zset_insert(&mut ctx, h, k, v, w), 0);
        }
        assert_eq!(zed_rt_dbsp_integrator_step(&mut ctx, integ, d1), 0);
        assert_eq!(zed_rt_dbsp_integrator_step(&mut ctx, integ, d2), 0);
        for (k, v, w) in [(10, 100, 0), (20, 200, 1), (30, 300, 5)] {
            assert_eq!(zed_rt_dbsp_integrator_weight_of(&ctx, integ, k, v), w);
        }
        assert_eq!(zed_rt_dbsp_integrator_len(&ctx, integ), 2);
        for h in [integ, d1, d2] {
            assert_eq!(zed_rt_dbsp_handle_free(&mut ctx, h), 1);
        }
        assert_eq!(zed_rt_dbsp_live_handles(&ctx), 0);
    }
    let blob = ctx.heap.alloc_bytes(&minimal_zug1_blob()).unwrap();
    let long_s = ctx.heap.alloc_rope_str(&"z".repeat(40)).unwrap();
    let long_b = ctx.heap.alloc_bytes(&[7u8; 40]).unwrap();
    let fi = ctx.heap.alloc_flat_i64(&[1, 2, 3], 4).unwrap();
    let ff = ctx.heap.alloc_flat_f64(&[1.5, 2.5], 4).unwrap();
    for val in [long_s, long_b, fi, ff] {
        let args = [blob, Word::int(0), val];
        #[expect(unsafe_code, reason = "testing C-ABI zed_rt_user_grammar_serialize")]
        let res = unsafe {
            zed_rt_user_grammar_serialize(&mut ctx, INVALID, ALLOC_ERR, args.as_ptr(), args.len())
        };
        dec_all(&mut ctx, &[res]);
    }
    // interval_set_from_words on FlatI64 & FlatF64
    #[expect(
        unsafe_code,
        reason = "testing RtHeap::interval_set_from_words on FlatI64/FlatF64"
    )]
    unsafe {
        let is1 = ctx.heap.interval_set_from_words(&[fi]).unwrap();
        dec_all(&mut ctx, &[is1]);
        let _ = ctx.heap.interval_set_from_words(&[ff]);
    }
    dec_all(&mut ctx, &[blob, long_s, long_b, fi, ff]);
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn frame_ring_objects_and_patch_cleanup() {
    assert!(matches!(
        FrameRing::new(FrameRetention::FixedRing(2), usize::MAX),
        Err(FrameRingError::CapacityOverflow)
    ));
    assert!(matches!(
        FrameRing::new(FrameRetention::FixedRing(2), usize::MAX / 4),
        Err(FrameRingError::CapacityOverflow)
    ));
    assert!(matches!(
        FrameRing::new(FrameRetention::BoundedHistory(2), usize::MAX / 2),
        Err(FrameRingError::CapacityOverflow)
    ));

    let mut c1 = RtContext::new(64);
    let mut c2 = RtContext::new(64);
    let r1 = c1.heap.alloc_rope_str_owned(&"x".repeat(40)).unwrap();
    let r2 = c2.heap.alloc_rope_str_owned(&"y".repeat(40)).unwrap();
    let r1_raw = c1.heap.alloc_rope_str(&"w".repeat(40)).unwrap();
    let r2_raw = c2.heap.alloc_rope_str(&"z".repeat(40)).unwrap();

    let mut ring = FrameRing::new(FrameRetention::FixedRing(1), 1).unwrap();
    ring.push_frame(&mut c1.heap, std::slice::from_ref(&r1))
        .unwrap();
    assert!(
        ring.push_sentinel(&mut c1.heap, std::slice::from_ref(&r2))
            .is_err()
    );
    assert!(ring.push_sentinel_scalars(&mut c1.heap, &[r2_raw]).is_err());
    ring.push_frame(&mut c1.heap, std::slice::from_ref(&r1))
        .unwrap();
    ring.clear(&mut c1.heap).unwrap();

    let mut ipz = FrameRing::new(FrameRetention::InPlaceZero, 1).unwrap();
    ipz.push_frame(&mut c1.heap, std::slice::from_ref(&r1))
        .unwrap();
    assert_eq!(ipz.latest_frame().unwrap().len(), 1);
    ipz.clear(&mut c1.heap).unwrap();
    let mut bank = FrameBank::new(&[FrameRetention::InPlaceZero]).unwrap();
    bank.push_step(&mut c1.heap, &[OwnedWord::int(7)]).unwrap();
    assert!(bank.push_step_scalars(&mut c1.heap, &[r2_raw]).is_err());
    bank.release_into(&mut c1.heap).unwrap();
    c1.heap.release(r1).unwrap();
    c2.heap.release(r2).unwrap();
    dec_all(&mut c1, &[r1_raw]);
    dec_all(&mut c2, &[r2_raw]);
    assert_eq!(c1.heap.live_objects(), 0);
    assert_eq!(c2.heap.live_objects(), 0);

    // objects.rs alloc_tuple_moving OOM cleanup (lines 52-53) + atom_payload_parts error (L206)
    let mut tight = RtHeap::with_memory_limit(128);
    let s = tight.alloc_rope_str_owned(&"q".repeat(40)).unwrap();
    let mut items = vec![Word::int(0); 32];
    items[0] = s.into_raw_word();
    #[expect(
        unsafe_code,
        reason = "testing RtHeap moving-tuple OOM and type-mismatch error paths in objects.rs"
    )]
    unsafe {
        assert!(tight.alloc_tuple_moving(&items).is_err());
        assert!(tight.array_get(Word::int(0), 0).is_err());
        assert!(tight.tuple_get(Word::int(0), 0).is_err());
        assert!(tight.array_slice(Word::int(0), 0, 1).is_err());
        assert!(tight.atom_payload_parts(Word::int(0)).is_err());
    }
    assert_eq!(tight.live_objects(), 0);

    // abi_codecs.rs rlib coverage: FlatI64/FlatF64, depth-3 limit, 1- & 2-limb BigInt, write_items OOM
    let mut c = RtContext::new(64);
    let (bad, oom, inv) = (901u32, 902u32, 903u32);
    #[expect(unsafe_code, reason = "exercising zed_rt_codec_apply rlib paths")]
    unsafe {
        let fi = c.heap.alloc_flat_i64(&[1, 2], 2).unwrap();
        let ff = c.heap.alloc_flat_f64(&[1.5], 1).unwrap();
        let ei = c.heap.alloc_flat_i64(&[], 0).unwrap();
        let ef = c.heap.alloc_flat_f64(&[], 0).unwrap();
        let t1 = c.heap.alloc_tuple(&[fi]).unwrap();
        let t2 = c.heap.alloc_tuple(&[t1]).unwrap();
        let t3 = c.heap.alloc_tuple(&[t2]).unwrap();
        let f1 = c.heap.alloc_tuple(&[ff]).unwrap();
        let f2 = c.heap.alloc_tuple(&[f1]).unwrap();
        let f3 = c.heap.alloc_tuple(&[f2]).unwrap();
        for w in [fi, ff, ei, ef] {
            let enc = zed_rt_codec_apply(&mut c, bad, oom, inv, Word::int(1), Word::int(0), w);
            assert!(enc.as_atom().is_none());
            dec_all(&mut c, &[enc]);
        }
        for w in [t3, f3] {
            let res = zed_rt_codec_apply(&mut c, bad, oom, inv, Word::int(1), Word::int(0), w);
            assert_eq!(res.as_atom(), Some(inv));
        }
        dec_all(&mut c, &[fi, ff, ei, ef, t1, t2, t3, f1, f2, f3]);
        for (sign, limbs) in [
            (1i8, &[u64::MAX, i64::MAX as u64][..]),
            (-1i8, &[0u64, 1u64 << 63][..]),
            (-1i8, &[7u64, 1u64 << 32][..]),
            (1i8, &[u64::MAX][..]),
            (1i8, &[1u64, 1, 1][..]),
        ] {
            let bi = c.heap.alloc_bigint(sign, limbs).unwrap();
            let out = zed_rt_codec_apply(&mut c, bad, oom, inv, Word::int(1), Word::int(0), bi);
            dec_all(&mut c, &[bi, out]);
        }
        let u64_txt = c.heap.alloc_rope_str("18446744073709551615").unwrap();
        let u64_bi =
            zed_rt_codec_apply(&mut c, bad, oom, inv, Word::int(-1), Word::int(0), u64_txt);
        dec_all(&mut c, &[u64_txt, u64_bi]);
    }
    assert_eq!(c.heap.live_objects(), 0);

    let mut c_oom = RtContext::with_limits(64, 192);
    #[expect(unsafe_code, reason = "exercising zed_rt_codec_apply write_items OOM")]
    unsafe {
        let arr_txt = c_oom
            .heap
            .alloc_rope_str(r#"["aaaaaaaaaa","bbbbbbbbbb","cccccccccc"]"#)
            .unwrap();
        let res = zed_rt_codec_apply(
            &mut c_oom,
            bad,
            oom,
            inv,
            Word::int(-1),
            Word::int(0),
            arr_txt,
        );
        assert_eq!(res.as_atom(), Some(oom));
        dec_all(&mut c_oom, &[arr_txt]);
    }
    assert_eq!(c_oom.heap.live_objects(), 0);
}
