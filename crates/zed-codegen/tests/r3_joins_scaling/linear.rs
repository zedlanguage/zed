use super::*;

pub(super) fn run_linear_work_scaling() -> TestRes {
    // SAFETY: Every Word passed to JIT belongs to the test's own live RtHeap.
    unsafe {
        let fid = FuncId(0);
        let arr_int = ZirType::Array(Box::new(ZirType::Int));
        let map_ii = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));

        // 5. Seq chunkBy: 1_024 -> 8_192, <= 9.0x work & bytes
        let (m, rc, at) = build_chunk_by_div16_fn()?;
        let jit_cb = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_seq_chunk_by_linear",
            1_024,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let xs: Vec<Word> = (0..n as i64).map(Word::int).collect();
                let seq = rt.heap.alloc_pam_seq(&xs).expect("alloc_pam_seq");
                (rt, seq, n)
            },
            |(mut rt, seq, n)| {
                let out = jit_cb.call_func(fid, &mut rt, &[seq]).expect("chunkBy");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), (n / 16) as u64);
                rt.heap.dec_rc(seq).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 6. Blelloch #parallel prefix scan: 2_048 -> 16_384, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "scan_par",
            PrimOp::PrefixScan,
            std::slice::from_ref(&arr_int),
            &[
                (
                    1,
                    ConstVal::Int(Int::from(SCAN_PAR_INT_ADD_FLAGS)),
                    ZirType::Int,
                ),
                (2, ConstVal::Unit, ZirType::Unit),
            ],
            arr_int.clone(),
        )?;
        let jit_sc = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_blelloch_parallel_scan_linear",
            2_048,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let xs: Vec<Word> = (1..=n as i64).map(Word::int).collect();
                let seq = rt.heap.alloc_pam_seq(&xs).expect("alloc_pam_seq");
                (rt, seq, n)
            },
            |(mut rt, seq, n)| {
                let out = jit_sc.call_func(fid, &mut rt, &[seq]).expect("scan_par");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), n as u64);
                let last = rt.heap.pam_seq_get(out, (n - 1) as u64).expect("last");
                assert_eq!(last, Word::int((n as i64) * (n as i64 + 1) / 2));
                rt.heap.dec_rc(seq).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                last
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 7. Binary 3-region outer join: 512 -> 4_096, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "join3_outer",
            PrimOp::Join3,
            &[map_ii.clone(), map_ii.clone()],
            &[(2, ConstVal::Int(Int::from(JOIN3_OUTER_FLAGS)), ZirType::Int)],
            map_ii.clone(),
        )?;
        let jit_j3 = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_binary_join3_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let pa: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k)))
                    .collect();
                let pb: Vec<(Word, Word)> = ((n / 2) as i64..(3 * n / 2) as i64)
                    .map(|k| (Word::int(k), Word::int(k * 10)))
                    .collect();
                let a = rt.heap.alloc_pmap(&pa).expect("a");
                let b = rt.heap.alloc_pmap(&pb).expect("b");
                (rt, a, b, n)
            },
            |(mut rt, a, b, n)| {
                let out = jit_j3.call_func(fid, &mut rt, &[a, b]).expect("join3");
                assert_eq!(rt.heap.pmap_len(out).expect("len"), (3 * n / 2) as u64);
                rt.heap.dec_rc(a).expect("dec");
                rt.heap.dec_rc(b).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 8. 3-way Leapfrog joinN: 512 -> 4_096, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "join_nway3",
            PrimOp::JoinNWay,
            &[map_ii.clone(), map_ii.clone(), map_ii.clone()],
            &[(0, ConstVal::Int(Int::from(NWAY_JOIN_INNER)), ZirType::Int)],
            map_ii,
        )?;
        let jit_nw = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_nway_leapfrog_join_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let p0: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k)))
                    .collect();
                let p1: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k * 2), Word::int(k * 20)))
                    .collect();
                let p2: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k * 3)))
                    .collect();
                let m0 = rt.heap.alloc_pmap(&p0).expect("m0");
                let m1 = rt.heap.alloc_pmap(&p1).expect("m1");
                let m2 = rt.heap.alloc_pmap(&p2).expect("m2");
                (rt, m0, m1, m2, n)
            },
            |(mut rt, m0, m1, m2, n)| {
                let out = jit_nw
                    .call_func(fid, &mut rt, &[m0, m1, m2])
                    .expect("joinN");
                assert_eq!(rt.heap.pmap_len(out).expect("len"), (n / 2) as u64);
                for w in [m0, m1, m2, out] {
                    rt.heap.dec_rc(w).expect("dec");
                }
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 9. MaxEnd interval overlap join: 512 -> 4_096 disjoint 1-to-1 overlapping pairs, <= 9.0x
        let (m, rc, at) = build_prim_wrapper(
            "iv_join",
            PrimOp::JoinNWay,
            &[arr_int.clone(), arr_int.clone()],
            &[(
                0,
                ConstVal::Int(Int::from(NWAY_INTERVAL_HALF_OPEN)),
                ZirType::Int,
            )],
            arr_int,
        )?;
        let jit_iv = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_interval_overlap_join_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let mut la = Vec::with_capacity(n);
                let mut rb = Vec::with_capacity(n);
                for i in 0..n as i64 {
                    let base = i * 4;
                    la.push(
                        rt.heap
                            .alloc_tuple(&[Word::int(base), Word::int(base + 3), Word::int(i)])
                            .expect("tup"),
                    );
                    rb.push(
                        rt.heap
                            .alloc_tuple(&[Word::int(base + 1), Word::int(base + 4), Word::int(i)])
                            .expect("tup"),
                    );
                }
                let sa = rt.heap.alloc_pam_seq(&la).expect("sa");
                let sb = rt.heap.alloc_pam_seq(&rb).expect("sb");
                for w in la.into_iter().chain(rb) {
                    rt.heap.dec_rc(w).expect("dec");
                }
                (rt, sa, sb, n)
            },
            |(mut rt, sa, sb, n)| {
                let out = jit_iv.call_func(fid, &mut rt, &[sa, sb]).expect("iv_join");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), n as u64);
                for w in [sa, sb, out] {
                    rt.heap.dec_rc(w).expect("dec");
                }
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );
        Ok(())
    }
}
