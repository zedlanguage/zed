//! Multi-worker `#parallel` Blelloch summary execution tests (`R3-29`) verifying
//! worker participation (`promoted_tasks > 0`, `stolen_tasks > 0`), sequential ==
//! parallel bit parity across all 6 summary classes (`AddMul`, `MaxAdd`, `MinAdd`,
//! `OrAnd`, `FSM`, and coupled `TupleAffine` `dim=2`), and defensive OOM/overflow
//! fallbacks with `live_objects() == 0`.

use zed_rt::{RtContext, Word};

use crate::rt_join_scan::{FAST_OP_INT_ADD, FAST_OP_INT_MUL, ScanCfg, zed_jit_prefix_scan_owned};
use crate::rt_join_scan_par::{
    try_blelloch_fast_scan_with_stats, try_blelloch_summary_scan_with_stats,
};
use crate::rt_join_scan_par_tuple::PAR_SUMMARY_TUPLE_AFFINE;
use crate::rt_join_tests::make_ctx_and_atoms;

#[expect(
    unsafe_code,
    reason = "test closure trampolines consume owned Word args and return owned Word"
)]
unsafe fn take_pair(
    ctx: *mut RtContext,
    args: *const Word,
    len: usize,
) -> (&'static mut RtContext, Word, Word) {
    // SAFETY: Test trampoline invoked by `invoke_closure_borrowed` with live `ctx` and 2 owned words.
    unsafe {
        let c = &mut *ctx;
        assert_eq!(len, 2);
        let a = *args;
        let b = *args.add(1);
        (c, a, b)
    }
}

#[expect(unsafe_code, reason = "C-ABI test trampoline for AddMul recurrence")]
unsafe extern "C" fn tramp_add_mul(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned int words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let sv = s.as_int().unwrap_or(0);
        let xv = x.as_int().unwrap_or(0);
        let mult: i64 = if xv == 0 { 1 } else { -1 };
        let out = Word::int(mult.wrapping_mul(sv).wrapping_add(xv));
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline for MaxAdd tropical recurrence"
)]
unsafe extern "C" fn tramp_max_add(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned int words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let out = Word::int((s.as_int().unwrap_or(0) + x.as_int().unwrap_or(0)).max(0));
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline for MinAdd tropical recurrence"
)]
unsafe extern "C" fn tramp_min_add(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned int words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let out = Word::int((s.as_int().unwrap_or(0) + x.as_int().unwrap_or(0)).min(4));
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(unsafe_code, reason = "C-ABI test trampoline for OrAnd bool affine")]
unsafe extern "C" fn tramp_or_and(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned bool words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let out = Word::bool(s.as_bool().unwrap_or(false) && x.as_bool().unwrap_or(false));
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline for 4-state FSM transition"
)]
unsafe extern "C" fn tramp_fsm4(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned scalar words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let st = s.as_atom().unwrap_or(100);
        let cmd = x.as_int().unwrap_or(0);
        let next = match (st, cmd) {
            (100, 0) => 100,
            (100, 1) => 101,
            (100, _) => 102,
            (101, 0) => 101,
            (101, 1) => 100,
            (101, _) => 103,
            (102, 3) => 103,
            (102, _) => 101,
            (_, 0) => 100,
            _ => 102,
        };
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        Word::atom(next)
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline for coupled 2-tuple linear recurrence"
)]
unsafe extern "C" fn tramp_tuple_affine(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with live `ctx`, 2-tuple `s`, and int `x`.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let a = c
            .heap
            .tuple_get(s, 0)
            .ok()
            .and_then(Word::as_int)
            .unwrap_or(0);
        let b = c
            .heap
            .tuple_get(s, 1)
            .ok()
            .and_then(Word::as_int)
            .unwrap_or(0);
        let xv = x.as_int().unwrap_or(0);
        // Coupled linear recurrence: (a', b') = (b + xv, a - xv) (unit-norm, never overflows!)
        let out = c
            .heap
            .alloc_tuple(&[Word::int(b.wrapping_add(xv)), Word::int(a.wrapping_sub(xv))])
            .unwrap_or(Word::unit());
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline triggering tuple overflow/fallback"
)]
unsafe extern "C" fn tramp_tuple_overflow_or_bad(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with live `ctx`, tuple `s`, and mode int `x`.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let a = c
            .heap
            .tuple_get(s, 0)
            .ok()
            .and_then(Word::as_int)
            .unwrap_or(0);
        let b = c
            .heap
            .tuple_get(s, 1)
            .ok()
            .and_then(Word::as_int)
            .unwrap_or(0);
        let mode = x.as_int().unwrap_or(0);
        let out = match mode {
            // Mode 1: non-tuple on zero probe
            1 => Word::int(0),
            // Mode 2: non-tuple only on basis probe (a == 1)
            2 if a != 0 => Word::int(0),
            // Mode 3: probe y - b overflows i64 (b = i64::MIN, y(1) = i64::MAX)
            3 => {
                let v = if a == 0 { i64::MIN } else { i64::MAX };
                c.heap
                    .alloc_tuple(&[Word::int(v), Word::int(0)])
                    .unwrap_or(Word::unit())
            }
            // Mode 4: doubling recurrence `2*a + 1` -> overflows matrix multiply across n=80
            4 => c
                .heap
                .alloc_tuple(&[
                    Word::int(a.wrapping_mul(2).wrapping_add(1)),
                    Word::int(b.wrapping_add(1)),
                ])
                .unwrap_or(Word::unit()),
            // Mode 5: identity + 1 -> overflows apply_mat checked_add when init = (i64::MAX, 0)
            5 => c
                .heap
                .alloc_tuple(&[Word::int(a.wrapping_add(1)), Word::int(b)])
                .unwrap_or(Word::unit()),
            // Mode 6: (a + 5e18, b) -> overflows mul_mat checked_add across 2 elements
            6 => c
                .heap
                .alloc_tuple(&[
                    Word::int(a.wrapping_add(5_000_000_000_000_000_000)),
                    Word::int(b),
                ])
                .unwrap_or(Word::unit()),
            // Mode 7: (3*a, b) -> overflows apply_mat checked_mul when init = (i64::MAX / 2, 0)
            _ => c
                .heap
                .alloc_tuple(&[Word::int(a.wrapping_mul(3)), Word::int(b)])
                .unwrap_or(Word::unit()),
        };
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "verifying multi-worker R3-29 Blelloch summary execution and sequential parity"
)]
#[test]
fn r3_29_parallel_summary_scans_execute_multi_worker_with_exact_parity()
-> Result<(), Box<dyn std::error::Error>> {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: All closures, sequences, and tuples live in `ctx.heap` and are released cleanly.
    unsafe {
        let n = 4_096usize;
        let int_elems: Vec<Word> = (0..n).map(|i| Word::int((i as i64 % 7) - 3)).collect();
        let bool_elems: Vec<Word> = (0..n).map(|i| Word::bool(i % 5 != 0)).collect();
        let fsm_elems: Vec<Word> = (0..n)
            .map(|i| {
                Word::int(if i < 100 {
                    (i % 2) as i64
                } else {
                    (i % 4) as i64
                })
            })
            .collect();

        let int_seq = ctx.heap.alloc_pam_seq(&int_elems)?;
        let bool_seq = ctx.heap.alloc_pam_seq(&bool_elems)?;
        let fsm_seq = ctx.heap.alloc_pam_seq(&fsm_elems)?;

        let clo_add_mul = ctx
            .heap
            .alloc_closure(tramp_add_mul as *const () as usize, 2, &[])?;
        let clo_max_add = ctx
            .heap
            .alloc_closure(tramp_max_add as *const () as usize, 2, &[])?;
        let clo_min_add = ctx
            .heap
            .alloc_closure(tramp_min_add as *const () as usize, 2, &[])?;
        let clo_or_and = ctx
            .heap
            .alloc_closure(tramp_or_and as *const () as usize, 2, &[])?;
        let clo_fsm4 = ctx
            .heap
            .alloc_closure(tramp_fsm4 as *const () as usize, 2, &[])?;
        let clo_tuple = ctx
            .heap
            .alloc_closure(tramp_tuple_affine as *const () as usize, 2, &[])?;
        let tuple_init = ctx.heap.alloc_tuple(&[Word::int(3), Word::int(-2)])?;

        type ParSummaryCase<'a> = (&'static str, Word, &'a [Word], Word, Word, i64, bool);
        let cases: &[ParSummaryCase<'_>] = &[
            (
                "AddMul",
                int_seq,
                &int_elems,
                clo_add_mul,
                Word::int(5),
                1,
                false,
            ),
            (
                "MaxAdd",
                int_seq,
                &int_elems,
                clo_max_add,
                Word::int(0),
                2,
                false,
            ),
            (
                "MinAdd",
                int_seq,
                &int_elems,
                clo_min_add,
                Word::int(10),
                3,
                false,
            ),
            (
                "OrAnd",
                bool_seq,
                &bool_elems,
                clo_or_and,
                Word::bool(true),
                4,
                false,
            ),
            (
                "FSM4",
                fsm_seq,
                &fsm_elems,
                clo_fsm4,
                Word::atom(100),
                5 | (4 << 4),
                true,
            ),
            (
                "TupleAffine2",
                int_seq,
                &int_elems,
                clo_tuple,
                tuple_init,
                PAR_SUMMARY_TUPLE_AFFINE | (2 << 4),
                false,
            ),
        ];

        for &(label, seq_w, elems, clo, init_w, par_summary, allow_atom_acc) in cases {
            for exclusive in [false, true] {
                let cfg = ScanCfg {
                    exclusive,
                    strategy: 2,
                    has_init: true,
                    fast_op: 0,
                    allow_atom_acc,
                };
                let (par_w, stats) = try_blelloch_summary_scan_with_stats(
                    &mut ctx,
                    &at,
                    elems,
                    clo,
                    Some(init_w),
                    cfg,
                    par_summary,
                )
                .ok_or_else(|| format!("{label} (exclusive={exclusive}) fell back to None"))?;
                assert!(
                    stats.promoted_tasks > 0,
                    "{label} (exclusive={exclusive}) expected promoted_tasks > 0, got {stats:?}"
                );

                let seq_flags = i64::from(exclusive) | 16 | (i64::from(allow_atom_acc) << 10);
                let seq_out = zed_jit_prefix_scan_owned(
                    &raw mut ctx,
                    &raw const at,
                    [seq_w, Word::int(seq_flags), clo, init_w].as_ptr(),
                    4,
                );
                let par_vec = ctx.heap.pam_seq_to_vec(par_w)?;
                let seq_vec = ctx.heap.pam_seq_to_vec(seq_out)?;
                assert_eq!(par_vec.len(), n, "{label} length mismatch");
                assert_eq!(seq_vec.len(), n, "{label} seq length mismatch");
                if par_summary & 0xF == PAR_SUMMARY_TUPLE_AFFINE {
                    for idx in 0..n {
                        assert_eq!(
                            (
                                ctx.heap.tuple_get(par_vec[idx], 0)?,
                                ctx.heap.tuple_get(par_vec[idx], 1)?,
                            ),
                            (
                                ctx.heap.tuple_get(seq_vec[idx], 0)?,
                                ctx.heap.tuple_get(seq_vec[idx], 1)?,
                            ),
                            "{label} tuple mismatch at {idx} (exclusive={exclusive})"
                        );
                    }
                } else {
                    assert_eq!(
                        par_vec, seq_vec,
                        "{label} sequential vs parallel mismatch (exclusive={exclusive})"
                    );
                }
                ctx.heap.dec_rc(par_w)?;
                ctx.heap.dec_rc(seq_out)?;
            }
        }

        // Verify worker stealing (`stolen_tasks > 0`) on a large tuple-matrix scan (`n = 32_768`).
        let big_elems: Vec<Word> = (0..32_768).map(|i| Word::int((i as i64 % 5) - 2)).collect();
        let tup_cfg = ScanCfg {
            exclusive: false,
            strategy: 2,
            has_init: true,
            fast_op: 0,
            allow_atom_acc: false,
        };
        let mut saw_steal = false;
        for _ in 0..8 {
            let (out, stats) = try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &big_elems,
                clo_tuple,
                Some(tuple_init),
                tup_cfg,
                PAR_SUMMARY_TUPLE_AFFINE | (2 << 4),
            )
            .ok_or("expected large tuple-matrix scan to succeed")?;
            assert!(stats.promoted_tasks > 0);
            ctx.heap.dec_rc(out)?;
            if stats.stolen_tasks > 0 {
                saw_steal = true;
                break;
            }
        }
        assert!(
            saw_steal,
            "expected worker stealing on parallel tuple summary scan"
        );

        // End-to-end C-ABI shim routing with `PAR_SUMMARY_TUPLE_AFFINE`.
        let shim_flags = (2 << 2) | 16 | (PAR_SUMMARY_TUPLE_AFFINE << 11) | (2 << 15);
        let shim_out = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [int_seq, Word::int(shim_flags), clo_tuple, tuple_init].as_ptr(),
            4,
        );
        assert_eq!(ctx.heap.pam_seq_len(shim_out)?, n as u64);
        ctx.heap.dec_rc(shim_out)?;

        // Tuple summary defensive fallback & OOM branches (zero leaks across all paths).
        let clo_bad =
            ctx.heap
                .alloc_closure(tramp_tuple_overflow_or_bad as *const () as usize, 2, &[])?;
        let bad_len_init = ctx.heap.alloc_tuple(&[Word::int(0)])?;
        let bad_elem_init = ctx.heap.alloc_tuple(&[Word::bool(true), Word::int(0)])?;
        let rope_init = ctx.heap.alloc_rope_str("not-a-tuple")?;
        let max_init = ctx.heap.alloc_tuple(&[Word::int(i64::MAX), Word::int(0)])?;
        let half_max_init = ctx
            .heap
            .alloc_tuple(&[Word::int(i64::MAX / 2), Word::int(0)])?;
        let small = [Word::int(1), Word::int(2)];
        for (bad_sum, bad_init) in [
            (PAR_SUMMARY_TUPLE_AFFINE | (1 << 4), tuple_init),
            (PAR_SUMMARY_TUPLE_AFFINE | (5 << 4), tuple_init),
            (PAR_SUMMARY_TUPLE_AFFINE | (2 << 4), Word::int(0)),
            (PAR_SUMMARY_TUPLE_AFFINE | (2 << 4), rope_init),
            (PAR_SUMMARY_TUPLE_AFFINE | (2 << 4), bad_len_init),
            (PAR_SUMMARY_TUPLE_AFFINE | (2 << 4), bad_elem_init),
        ] {
            assert!(
                try_blelloch_summary_scan_with_stats(
                    &mut ctx,
                    &at,
                    &small,
                    clo_tuple,
                    Some(bad_init),
                    tup_cfg,
                    bad_sum,
                )
                .is_none()
            );
        }
        for (mode, count, init_w) in [
            (1i64, 2usize, tuple_init),
            (2, 2, tuple_init),
            (3, 2, tuple_init),
            (4, 80, tuple_init),
            (5, 2, max_init),
            (6, 4, tuple_init),
            (7, 2, half_max_init),
        ] {
            let mode_elems = vec![Word::int(mode); count];
            assert!(
                try_blelloch_summary_scan_with_stats(
                    &mut ctx,
                    &at,
                    &mode_elems,
                    clo_bad,
                    Some(init_w),
                    tup_cfg,
                    PAR_SUMMARY_TUPLE_AFFINE | (2 << 4),
                )
                .is_none(),
                "expected None fallback for mode {mode}"
            );
        }

        // OOM during `alloc_basis_tuples` (0th and 2nd basis tuple) & during output `alloc_tuple`.
        let base_used = {
            let mut probe = RtContext::new(64);
            let _ = probe.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
            let _ = probe
                .heap
                .alloc_closure(tramp_tuple_affine as *const () as usize, 2, &[])?;
            probe.heap.stats().live_bytes
        };
        for extra in (0..1024u64).step_by(16) {
            let mut tiny = RtContext::new(64);
            tiny.heap = zed_rt::RtHeap::with_memory_limit(base_used + extra);
            let Ok(t_init) = tiny.heap.alloc_tuple(&[Word::int(1), Word::int(2)]) else {
                continue;
            };
            let Ok(t_clo) =
                tiny.heap
                    .alloc_closure(tramp_tuple_affine as *const () as usize, 2, &[])
            else {
                tiny.heap.dec_rc(t_init)?;
                continue;
            };
            let res = try_blelloch_summary_scan_with_stats(
                &mut tiny,
                &at,
                &[Word::int(1), Word::int(2), Word::int(3)],
                t_clo,
                Some(t_init),
                tup_cfg,
                PAR_SUMMARY_TUPLE_AFFINE | (2 << 4),
            );
            if let Some((w, _)) = res {
                tiny.heap.dec_rc(w)?;
            }
            tiny.heap.dec_rc(t_init)?;
            tiny.heap.dec_rc(t_clo)?;
            assert_eq!(tiny.heap.live_objects(), 0);
        }

        for w in [
            int_seq,
            bool_seq,
            fsm_seq,
            clo_add_mul,
            clo_max_add,
            clo_min_add,
            clo_or_and,
            clo_fsm4,
            clo_tuple,
            tuple_init,
            clo_bad,
            bad_len_init,
            bad_elem_init,
            rope_init,
            max_init,
            half_max_init,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline exercising scalar/affine/tropical/FSM defensive fallbacks"
)]
unsafe extern "C" fn tramp_fallback_probe(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Invoked by `invoke_closure_borrowed` with valid `ctx` and 2 owned words.
    unsafe {
        let (c, s, x) = take_pair(ctx, args, len);
        let sv = s.as_int().unwrap_or(0);
        let mode = x.as_int().unwrap_or(99);
        let out = match mode {
            // 1: returns non-int on state == 0
            1 if sv == 0 => Word::bool(false),
            // 2: returns non-int on state != 0 (fails f1 probe in AddMul)
            2 if sv != 0 => Word::bool(false),
            // 3: AddMul f1 - b overflow (b = i64::MIN, f1 = i64::MAX)
            3 => Word::int(if sv == 0 { i64::MIN } else { i64::MAX }),
            // 4: AddMul combine a2 * a1 overflow (a = 1_000_000_000_000, b = 0)
            4 => Word::int(if sv == 0 { 0 } else { 1_000_000_000_000 }),
            // 5: AddMul combine a2 * b1 + b2 overflow (a = 1, b = 5_000_000_000_000_000_000)
            5 => Word::int(sv.wrapping_add(5_000_000_000_000_000_000)),
            // 6: AddMul final a * s0 overflow (a = 3, b = 0)
            6 => Word::int(sv.wrapping_mul(3)),
            // 7: AddMul final a*s0 + b overflow (a = 1, b = 10)
            7 => Word::int(sv.wrapping_add(10)),
            // 8: Tropical y_lo non-int (sv < 0)
            8 if sv < 0 => Word::bool(false),
            // 9: Tropical y_hi non-int (sv > 0)
            9 if sv > 0 => Word::bool(false),
            // 10: Tropical y_hi - M overflow (sv > 0 -> i64::MIN) / y_lo + M overflow (sv < 0 -> i64::MAX)
            10 => Word::int(if sv > 0 { i64::MIN } else { i64::MAX }),
            // 11: Tropical out-of-safe-bound |a| >= 2^40
            11 => Word::int(sv.wrapping_add(1i64 << 41)),
            // 12: Tropical final s0 + a overflow (a = 5, b = 0)
            12 => Word::int((sv.wrapping_add(5)).max(0)),
            // 13: FSM/OrAnd returns non-bool / user atom when disallowed
            13 => Word::atom(100),
            // 14: FSM returns heap rope (non-scalar)
            14 => c
                .heap
                .alloc_rope_str("heap-state-non-scalar")
                .unwrap_or(Word::unit()),
            // 15: FSM state growth: 0 -> 1 -> 2 -> 3 (exceeds max_states = 2)
            15 => Word::int((sv + 1) % 4),
            // 99: FSM with non-scalar element (rope elem): 0 -> 1 -> 0
            99 => Word::int(if sv == 0 { 1 } else { 0 }),
            _ => Word::int(sv),
        };
        let _ = c.heap.dec_rc(s);
        let _ = c.heap.dec_rc(x);
        out
    }
}

const fn scan_cfg(has_init: bool, exclusive: bool, fast_op: i64) -> ScanCfg {
    ScanCfg {
        exclusive,
        strategy: 2,
        has_init,
        fast_op,
        allow_atom_acc: false,
    }
}

#[expect(
    unsafe_code,
    reason = "verifying defensive fallback branches across direct, affine, tropical, and FSM scans"
)]
#[test]
fn r3_29_parallel_scan_defensive_fallbacks_and_edge_branches()
-> Result<(), Box<dyn std::error::Error>> {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: All closures, ropes, and outputs live in `ctx.heap` and are released cleanly.
    unsafe {
        let clo = ctx
            .heap
            .alloc_closure(tramp_fallback_probe as *const () as usize, 2, &[])?;
        let rope = ctx.heap.alloc_rope_str("elem-or-init-heap-rope")?;

        // 1. Direct fast-scan fallbacks: user atom elem, unknown fast_op, bad elem/init type,
        //    init combine overflow, and i64 add/mul overflow.
        let direct_cases = [
            (
                vec![Word::atom(100), Word::int(1)],
                None,
                scan_cfg(false, false, FAST_OP_INT_ADD),
            ),
            (
                vec![Word::int(1), Word::int(2)],
                None,
                scan_cfg(false, false, 99),
            ),
            (
                vec![Word::bool(true), Word::int(1)],
                None,
                scan_cfg(false, false, FAST_OP_INT_ADD),
            ),
            (
                vec![Word::int(1), Word::int(2)],
                Some(Word::bool(true)),
                scan_cfg(true, false, FAST_OP_INT_ADD),
            ),
            (
                vec![Word::int(1), Word::int(2)],
                Some(Word::int(i64::MAX)),
                scan_cfg(true, true, FAST_OP_INT_ADD),
            ),
            (
                vec![Word::int(i64::MAX), Word::int(1)],
                None,
                scan_cfg(false, false, FAST_OP_INT_ADD),
            ),
            (
                vec![Word::int(i64::MAX), Word::int(2)],
                None,
                scan_cfg(false, false, FAST_OP_INT_MUL),
            ),
        ];
        for (elems, init_opt, cfg) in direct_cases {
            assert!(
                try_blelloch_fast_scan_with_stats(&mut ctx, &at, &elems, init_opt, cfg).is_none()
            );
        }

        let base_cfg = scan_cfg(true, false, 0);
        // 2. Summary dispatch guards: missing init, disallowed atom elem, unknown summary kind,
        //    OrAnd non-bool init, OrAnd step returning non-bool.
        assert!(
            try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &[Word::int(1)],
                clo,
                Some(Word::int(0)),
                scan_cfg(false, false, 0),
                1,
            )
            .is_none()
        );
        assert!(
            try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &[Word::atom(100)],
                clo,
                Some(Word::int(0)),
                base_cfg,
                1,
            )
            .is_none()
        );
        assert!(
            try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &[Word::int(1)],
                clo,
                Some(Word::int(0)),
                base_cfg,
                99,
            )
            .is_none()
        );
        assert!(
            try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &[Word::int(1)],
                clo,
                Some(Word::int(0)),
                base_cfg,
                4,
            )
            .is_none()
        );
        assert!(
            try_blelloch_summary_scan_with_stats(
                &mut ctx,
                &at,
                &[Word::int(13)],
                clo,
                Some(Word::bool(true)),
                base_cfg,
                4,
            )
            .is_none()
        );

        // 3. AddMul (`1`) defensive branches: non-int init, non-int probe 0/1, f1-b overflow,
        //    combine mul/add overflow, and final a*s0 / +b overflow.
        for (elems, init_w) in [
            (vec![Word::int(1)], Word::bool(false)),
            (vec![Word::int(1)], Word::int(0)),
            (vec![Word::int(2)], Word::int(0)),
            (vec![Word::int(3)], Word::int(0)),
            (vec![Word::int(4); 4], Word::int(1)),
            (vec![Word::int(5); 4], Word::int(1)),
            (vec![Word::int(6); 2], Word::int(i64::MAX / 2)),
            (vec![Word::int(7); 2], Word::int(i64::MAX)),
        ] {
            assert!(
                try_blelloch_summary_scan_with_stats(
                    &mut ctx,
                    &at,
                    &elems,
                    clo,
                    Some(init_w),
                    base_cfg,
                    1,
                )
                .is_none()
            );
        }

        // 4. Tropical MaxAdd (`2`) & MinAdd (`3`) defensive branches.
        for sum_kind in [2i64, 3] {
            for (elems, init_w) in [
                (vec![Word::int(12)], Word::bool(false)),
                (vec![Word::int(8)], Word::int(0)),
                (vec![Word::int(9)], Word::int(0)),
                (vec![Word::int(10)], Word::int(0)),
                (vec![Word::int(11)], Word::int(0)),
                (vec![Word::int(12); 2], Word::int(i64::MAX)),
            ] {
                assert!(
                    try_blelloch_summary_scan_with_stats(
                        &mut ctx,
                        &at,
                        &elems,
                        clo,
                        Some(init_w),
                        base_cfg,
                        sum_kind,
                    )
                    .is_none()
                );
            }
        }

        // 5. FSM (`5`) defensive branches: non-scalar init, disallowed atom init, max_states 0/65,
        //    step returning disallowed atom / heap rope, exceeding max_states, and non-scalar elem.
        for (sum_code, init_w, elems) in [
            (5 | (4 << 4), rope, vec![Word::int(15)]),
            (5 | (4 << 4), Word::atom(100), vec![Word::int(15)]),
            (5, Word::int(0), vec![Word::int(15)]),
            (5 | (65 << 4), Word::int(0), vec![Word::int(15)]),
            (5 | (4 << 4), Word::int(0), vec![Word::int(13)]),
            (5 | (4 << 4), Word::int(0), vec![Word::int(14)]),
            (5 | (2 << 4), Word::int(0), vec![Word::int(15); 4]),
        ] {
            assert!(
                try_blelloch_summary_scan_with_stats(
                    &mut ctx,
                    &at,
                    &elems,
                    clo,
                    Some(init_w),
                    base_cfg,
                    sum_code,
                )
                .is_none()
            );
        }
        // Positive non-scalar element FSM (exercises `!elem.is_scalar()` cache bypass cleanly).
        let (fsm_non_scalar, _) = try_blelloch_summary_scan_with_stats(
            &mut ctx,
            &at,
            &[rope, rope, rope],
            clo,
            Some(Word::int(0)),
            base_cfg,
            5 | (4 << 4),
        )
        .ok_or("expected non-scalar element FSM scan to succeed")?;
        assert_eq!(ctx.heap.pam_seq_get(fsm_non_scalar, 0)?, Word::int(1));
        assert_eq!(ctx.heap.pam_seq_get(fsm_non_scalar, 1)?, Word::int(0));
        assert_eq!(ctx.heap.pam_seq_get(fsm_non_scalar, 2)?, Word::int(1));
        ctx.heap.dec_rc(fsm_non_scalar)?;

        ctx.heap.dec_rc(rope)?;
        ctx.heap.dec_rc(clo)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
