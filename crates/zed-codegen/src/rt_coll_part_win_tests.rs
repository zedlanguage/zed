//! Unit tests for `rt_coll_part_win.rs`, `rt_coll_part_win_seq.rs`, and
//! `rt_coll_part_win_dedup.rs` covering C-ABI guards, error paths,
//! atom propagation, open ranges, and edge cases.

use std::ptr::{null, null_mut};

use zed_rt::{RtContext, Word, builtin_atom};
use zed_zir::coll_part_win_mode as m;

use crate::rt_coll_part_win::zed_jit_coll_part_win_owned;
use crate::rt_join_tests::make_ctx_and_atoms;

#[expect(unsafe_code, reason = "C-ABI test closure returning #err atom")]
unsafe extern "C" fn tramp_err(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    _args: *const Word,
    _len: usize,
) -> Word {
    Word::atom(91)
}

#[expect(unsafe_code, reason = "C-ABI test closure returning non-bool int 123")]
unsafe extern "C" fn tramp_int(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    _args: *const Word,
    _len: usize,
) -> Word {
    Word::int(123)
}

#[expect(unsafe_code, reason = "C-ABI test closure returning false when x >= 2")]
unsafe extern "C" fn tramp_lt_2(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `(args, len)` slice.
    let s = unsafe { std::slice::from_raw_parts(args, len) };
    let v = s.last().and_then(|w| w.as_int()).unwrap_or(0);
    Word::bool(v < 2)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test closure returning int 1 on first elem and #err on second"
)]
unsafe extern "C" fn tramp_second_err(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `(args, len)` slice.
    let s = unsafe { std::slice::from_raw_parts(args, len) };
    let v = s.last().and_then(|w| w.as_int()).unwrap_or(0);
    if v == 1 { Word::int(1) } else { Word::atom(91) }
}

#[expect(unsafe_code, reason = "calling C-ABI runtime helper in unit test")]
unsafe fn call_cpw(ctx: &mut RtContext, at: &crate::abi_map::AtomTable, args: &[Word]) -> Word {
    // SAFETY: `ctx`, `at`, and `args` are valid for the duration of the call.
    unsafe { zed_jit_coll_part_win_owned(ctx, at, args.as_ptr(), args.len()) }
}

#[test]
#[expect(unsafe_code, reason = "testing C-ABI runtime helpers directly")]
fn rt_cpw_guards_errors_and_edges() {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: All pointers, heap words, and closures belong to live `ctx` / `oom` instances.
    unsafe {
        // Null ctx / atoms / ptr guards
        assert_eq!(
            zed_jit_coll_part_win_owned(null_mut(), &at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        // len < 2, non-int mode, atom recv, unknown mode
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(1)]),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::bool(true), Word::int(1)]),
            Word::atom(at.type_mismatch)
        );
        let err_a = Word::atom(91);
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::DISTINCT), err_a]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(9999), Word::int(1)]),
            Word::atom(at.type_mismatch)
        );

        let arr = ctx
            .heap
            .alloc_pvec(&[Word::int(1), Word::int(2)])
            .expect("arr");
        let bs = ctx
            .heap
            .alloc_bytes(&[
                1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
            ])
            .expect("bs");
        let open = ctx.heap.alloc_range_open(0, 1).expect("open");
        let closed = ctx.heap.alloc_range(1, 5, 1, true).expect("closed");
        let cl_err = ctx
            .heap
            .alloc_closure(tramp_err as *const () as usize, 1, &[])
            .expect("cl_err");
        let cl_int = ctx
            .heap
            .alloc_closure(tramp_int as *const () as usize, 1, &[])
            .expect("cl_int");
        let cl_lt2 = ctx
            .heap
            .alloc_closure(tramp_lt_2 as *const () as usize, 1, &[])
            .expect("cl_lt2");
        let cl_err2 = ctx
            .heap
            .alloc_closure(tramp_err as *const () as usize, 2, &[])
            .expect("cl_err2");
        let cl_int2 = ctx
            .heap
            .alloc_closure(tramp_int as *const () as usize, 2, &[])
            .expect("cl_int2");
        let none_a = Word::atom(at.none);
        let tm = Word::atom(at.type_mismatch);

        // Bad receiver (int) across all families
        for args in [
            vec![Word::int(m::WHERE_MAP_1), Word::int(7), cl_int, none_a],
            vec![Word::int(m::PARTITION_1), Word::int(7), cl_int],
            vec![Word::int(m::PARTITION_MAP_1), Word::int(7), cl_int],
            vec![Word::int(m::TAKE_WHILE_1), Word::int(7), cl_int],
            vec![Word::int(m::SPLIT_WHEN_1), Word::int(7), cl_int],
            vec![Word::int(m::SPLIT_BY_ELEM), Word::int(7), Word::int(1)],
            vec![Word::int(m::STARTS_WITH), Word::int(7), arr],
            vec![Word::int(m::STARTS_WITH), arr, Word::int(7)],
            vec![Word::int(m::IS_SORTED), Word::int(7)],
            vec![Word::int(m::DISTINCT), Word::int(7)],
            vec![Word::int(m::DEDUP), Word::int(7)],
            vec![Word::int(m::FREQUENCIES), Word::int(7)],
            vec![Word::int(m::PAIRS), Word::int(7)],
            vec![Word::int(m::WINDOWS), Word::int(7), Word::int(2)],
        ] {
            assert!(call_cpw(&mut ctx, &at, &args).is_atom());
        }

        // Callback atom propagation and non-bool errors
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::PARTITION_1), arr, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::PARTITION_1), arr, cl_int]),
            tm
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::TAKE_WHILE_1), arr, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::TAKE_WHILE_1), arr, cl_int]),
            tm
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::TAKE_WHILE_1), open, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::TAKE_WHILE_1), open, cl_int]),
            tm
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::SPLIT_WHEN_1), arr, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::SPLIT_WHEN_1), arr, cl_int]),
            tm
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::IS_SORTED_BY_1), arr, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::DISTINCT_BY_1), arr, cl_err]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::DEDUP_BY), arr, cl_err2]),
            err_a
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::DEDUP_BY), arr, cl_int2]),
            tm
        );
        assert_eq!(call_cpw(&mut ctx, &at, &[Word::int(m::DEDUP_BY), arr]), tm);
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::COUNTS_BY_1), arr, cl_err]),
            err_a
        );

        // Open-range dropWhile & span + closed-range isSorted fast path
        let dw_r = call_cpw(&mut ctx, &at, &[Word::int(m::DROP_WHILE_1), open, cl_lt2]);
        let _ = ctx.heap.dec_rc(dw_r);
        let sp_r = call_cpw(&mut ctx, &at, &[Word::int(m::SPAN_1), open, cl_lt2]);
        let _ = ctx.heap.dec_rc(sp_r);
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::IS_SORTED), closed]),
            Word::bool(true)
        );

        // partitionMap bad spec, non-tagged return, unmatched atom
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[
                    Word::int(m::PARTITION_MAP_1),
                    arr,
                    cl_int,
                    Word::int(5),
                    Word::int(0)
                ]
            ),
            tm
        );
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[
                    Word::int(m::PARTITION_MAP_1),
                    arr,
                    cl_int,
                    Word::atom(50),
                    Word::int(0)
                ]
            ),
            tm
        );
        let pm_unmatched = call_cpw(
            &mut ctx,
            &at,
            &[
                Word::int(m::PARTITION_MAP_1),
                arr,
                cl_err,
                Word::atom(50),
                Word::int(0),
            ],
        );
        let _ = ctx.heap.dec_rc(pm_unmatched);
        let pm_bytes = call_cpw(
            &mut ctx,
            &at,
            &[
                Word::int(m::PARTITION_MAP_1),
                bs,
                cl_err,
                Word::atom(91),
                Word::int(0),
            ],
        );
        let _ = ctx.heap.dec_rc(pm_bytes);

        // Bytes splitBy errors + windows/chunks/indexOfSubseq edges
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::SPLIT_BY_ELEM), bs, Word::bool(true)]
            ),
            tm
        );
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::SPLIT_BY_ELEM), bs, Word::int(999)]
            ),
            tm
        );
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::SPLIT_BY_SUBSEQ), bs, Word::int(1)]
            ),
            tm
        );
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::SPLIT_BY_SUBSEQ), arr, Word::int(1)]
            ),
            tm
        );
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::WINDOWS), arr, Word::bool(true)]
            ),
            tm
        );
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::WINDOWS), arr, Word::int(0)]),
            Word::atom(at.invalid)
        );
        let not_found = ctx.heap.alloc_pvec(&[Word::int(99)]).expect("nf");
        assert_eq!(
            call_cpw(
                &mut ctx,
                &at,
                &[Word::int(m::INDEX_OF_SUBSEQ), arr, not_found]
            ),
            none_a
        );

        // Bytes whereMap (hits detect_kind BytesBuf/BytesSlice -> out_kind Array)
        let wm_b = call_cpw(
            &mut ctx,
            &at,
            &[Word::int(m::WHERE_MAP_1), bs, cl_int, none_a],
        );
        let _ = ctx.heap.dec_rc(wm_b);
        // isSortedBy returning #err on 2nd element (hits prev_k dec_rc)
        let cl_s2 = ctx
            .heap
            .alloc_closure(tramp_second_err as *const () as usize, 1, &[])
            .expect("cl_s2");
        assert_eq!(
            call_cpw(&mut ctx, &at, &[Word::int(m::IS_SORTED_BY_1), arr, cl_s2]),
            err_a
        );
        let _ = ctx.heap.dec_rc(cl_s2);

        // Happy-path Bytes/Array coverage for rt_coll_part_win_dedup.rs in zed-codegen lib binary
        let arr_desc = ctx
            .heap
            .alloc_pvec(&[Word::int(3), Word::int(1)])
            .expect("desc");
        for args in [
            vec![Word::int(m::SPLIT_WHEN_1), bs, cl_lt2],
            vec![Word::int(m::IS_SORTED), arr],
            vec![Word::int(m::IS_SORTED), arr_desc],
            vec![Word::int(m::IS_SORTED_BY_1), arr, cl_int],
            vec![Word::int(m::IS_SORTED_BY_1), arr_desc, cl_lt2],
            vec![Word::int(m::DISTINCT), bs],
            vec![Word::int(m::DEDUP), bs],
            vec![Word::int(m::DEDUP), arr],
        ] {
            let r = call_cpw(&mut ctx, &at, &args);
            let _ = ctx.heap.dec_rc(r);
        }
        let _ = ctx.heap.dec_rc(arr_desc);

        // Deterministic OOM sweep across byte budgets to exercise every alloc error path
        for max_b in (128u64..=4096u64).step_by(32) {
            let mut oom = zed_rt::RtContext::with_limits(64, max_b);
            let (Ok(oa), Ok(ob), Ok(osep), Ok(obsep), Ok(ocl_lt), Ok(ocl_id)) = (
                oom.heap
                    .alloc_pvec(&[Word::int(1), Word::int(2), Word::int(3), Word::int(4)]),
                oom.heap.alloc_bytes(&[
                    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                ]),
                oom.heap.alloc_pvec(&[Word::int(2)]),
                oom.heap.alloc_bytes(&[2, 3]),
                oom.heap
                    .alloc_closure(tramp_lt_2 as *const () as usize, 1, &[]),
                oom.heap
                    .alloc_closure(tramp_int as *const () as usize, 1, &[]),
            ) else {
                continue;
            };
            for args in [
                vec![Word::int(m::SPLIT_WHEN_1), oa, ocl_lt],
                vec![Word::int(m::DISTINCT), oa],
                vec![Word::int(m::DISTINCT_BY_1), oa, ocl_id],
                vec![Word::int(m::FREQUENCIES), oa],
                vec![Word::int(m::COUNTS_BY_1), oa, ocl_id],
                vec![Word::int(m::SPLIT_BY_ELEM), oa, Word::int(2)],
                vec![Word::int(m::SPLIT_BY_SUBSEQ), oa, osep],
                vec![Word::int(m::SPLIT_BY_ELEM), ob, Word::int(2)],
                vec![Word::int(m::SPLIT_BY_SUBSEQ), ob, obsep],
                vec![Word::int(m::PAIRS), oa],
                vec![Word::int(m::WINDOWS), oa, Word::int(2)],
                vec![Word::int(m::CHUNKS), oa, Word::int(2)],
                vec![Word::int(m::CHUNKS_EXACT), oa, Word::int(2)],
                vec![Word::int(m::WINDOWS), ob, Word::int(2)],
                vec![Word::int(m::CHUNKS_EXACT), ob, Word::int(2)],
            ] {
                let r = call_cpw(&mut oom, &at, &args);
                let _ = oom.heap.dec_rc(r);
            }
            for w in [oa, ob, osep, obsep, ocl_lt, ocl_id] {
                let _ = oom.heap.dec_rc(w);
            }
        }

        for w in [
            arr, bs, open, closed, cl_err, cl_int, cl_lt2, cl_err2, cl_int2, not_found,
        ] {
            let _ = ctx.heap.dec_rc(w);
        }
    }
}
