//! Unit tests for `rt_restitute` C-ABI shims covering unique, shared, OOB,
//! empty, type-mismatch, atom-bubbling, OOM, and null-context branches.

use std::error::Error;

use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_restitute::{
    zed_jit_pvec_pop_restitute, zed_jit_pvec_set_restitute, zed_jit_record_refill_owned,
    zed_jit_record_take_owned, zed_jit_tuple_refill_owned, zed_jit_tuple_take_owned,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing C-ABI §2.4.1/§2.4.2 runtime shims directly"
)]
fn rt_restitute_shims_cover_unique_shared_oob_empty_and_error_branches() -> TestRes {
    // SAFETY: All heap words and C-ABI shim pointers belong exclusively to each test context.
    unsafe {
        let mut rt = RtContext::default();
        let atoms = AtomTable::default();
        let ap = &raw const atoms;
        let cp = &raw mut rt;
        let null_c = std::ptr::null_mut::<RtContext>();

        // Null-context guards on all 6 shims.
        {
            assert_eq!(
                zed_jit_pvec_set_restitute(null_c, ap, 1, 0, 0, 0, 0, 0, 0),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_jit_pvec_pop_restitute(null_c, ap, 1, 0, 0),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_jit_record_take_owned(null_c, ap, 0, 0, 1),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            assert_eq!(
                zed_jit_tuple_take_owned(null_c, ap, 0, 0, 0),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            zed_jit_record_refill_owned(null_c, 0, 0, 1, 0, 0);
            zed_jit_tuple_refill_owned(null_c, 0, 0, 0, 0, 0);
        }

        // pvec_set_restitute: Array & PVec OOB (restituted + non-restituted), in-bounds, bad type, atom bubble.
        let arr = rt.heap.alloc_array(&[Word::int(10), Word::int(20)])?;
        let val_s = rt.heap.alloc_rope_str("heap-restitute-val-s")?;
        let idx_oob = Word::int(9);
        let idx_neg = Word::int(-1);
        let idx_ok = Word::int(1);
        let idx_bad = Word::bool(true);
        {
            let r1 = zed_jit_pvec_set_restitute(
                cp,
                ap,
                0b101,
                arr.tag(),
                arr.payload_bits(),
                idx_oob.tag(),
                idx_oob.payload_bits(),
                val_s.tag(),
                val_s.payload_bits(),
            );
            assert_eq!(r1, Word::atom(atoms.out_of_bounds));
            assert!(rt.heap.is_unique(arr));
            assert!(rt.heap.is_unique(val_s));

            let r_neg = zed_jit_pvec_set_restitute(
                cp,
                ap,
                0b101,
                arr.tag(),
                arr.payload_bits(),
                idx_neg.tag(),
                idx_neg.payload_bits(),
                val_s.tag(),
                val_s.payload_bits(),
            );
            assert_eq!(r_neg, Word::atom(atoms.out_of_bounds));

            rt.heap.inc_rc(arr)?;
            rt.heap.inc_rc(val_s)?;
            let r2 = zed_jit_pvec_set_restitute(
                cp,
                ap,
                0,
                arr.tag(),
                arr.payload_bits(),
                idx_oob.tag(),
                idx_oob.payload_bits(),
                val_s.tag(),
                val_s.payload_bits(),
            );
            assert_eq!(r2, Word::atom(atoms.out_of_bounds));
            assert!(rt.heap.is_unique(arr));
            assert!(rt.heap.is_unique(val_s));

            let r3 = zed_jit_pvec_set_restitute(
                cp,
                ap,
                0b101,
                arr.tag(),
                arr.payload_bits(),
                idx_ok.tag(),
                idx_ok.payload_bits(),
                val_s.tag(),
                val_s.payload_bits(),
            );
            assert_eq!(rt.heap.pvec_len(r3)?, 2);

            rt.heap.inc_rc(r3)?;
            let r_bad_i = zed_jit_pvec_set_restitute(
                cp,
                ap,
                1,
                r3.tag(),
                r3.payload_bits(),
                idx_bad.tag(),
                idx_bad.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
            );
            assert_eq!(r_bad_i, Word::atom(atoms.type_mismatch));
            let r_bad_a = zed_jit_pvec_set_restitute(
                cp,
                ap,
                1,
                Word::int(5).tag(),
                Word::int(5).payload_bits(),
                idx_ok.tag(),
                idx_ok.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
            );
            assert_eq!(r_bad_a, Word::atom(atoms.type_mismatch));
            let err_w = Word::atom(77);
            let r_bub = zed_jit_pvec_set_restitute(
                cp,
                ap,
                1,
                err_w.tag(),
                err_w.payload_bits(),
                idx_ok.tag(),
                idx_ok.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
            );
            assert_eq!(r_bub, err_w);
            rt.heap.dec_rc(r3)?;
        }

        // pvec_pop_restitute: empty (restituted + non-restituted), non-empty, atom bubble, bad type.
        let empty_pv = rt.heap.alloc_pvec(&[])?;
        let nonempty = rt.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        {
            let pe = zed_jit_pvec_pop_restitute(cp, ap, 1, empty_pv.tag(), empty_pv.payload_bits());
            assert_eq!(pe, Word::atom(atoms.empty));
            assert!(rt.heap.is_unique(empty_pv));
            let pe2 =
                zed_jit_pvec_pop_restitute(cp, ap, 0, empty_pv.tag(), empty_pv.payload_bits());
            assert_eq!(pe2, Word::atom(atoms.empty));

            let pop_ok =
                zed_jit_pvec_pop_restitute(cp, ap, 1, nonempty.tag(), nonempty.payload_bits());
            assert_eq!(rt.heap.tuple_get(pop_ok, 1)?, Word::int(2));
            rt.heap.dec_rc(pop_ok)?;

            let pop_bad = zed_jit_pvec_pop_restitute(
                cp,
                ap,
                1,
                Word::int(3).tag(),
                Word::int(3).payload_bits(),
            );
            assert_eq!(pop_bad, Word::atom(atoms.type_mismatch));
            let pop_atom = zed_jit_pvec_pop_restitute(
                cp,
                ap,
                1,
                Word::atom(88).tag(),
                Word::atom(88).payload_bits(),
            );
            assert_eq!(pop_atom, Word::atom(88));
        }

        // record_take + record_refill & tuple_take + tuple_refill: unique (rc==1) AND shared (rc==2).
        let xs = rt.heap.alloc_pvec(&[Word::int(42)])?;
        let rec = rt.heap.alloc_record(&[(1, Word::int(5)), (2, xs)])?;
        rt.heap.dec_rc(xs)?;
        {
            let taken = zed_jit_record_take_owned(cp, ap, rec.tag(), rec.payload_bits(), 2);
            assert!(rt.heap.is_unique(taken));
            assert_eq!(rt.heap.record_get(rec, 2)?, Word::unit());
            zed_jit_record_refill_owned(
                cp,
                rec.tag(),
                rec.payload_bits(),
                2,
                taken.tag(),
                taken.payload_bits(),
            );
            assert_eq!(rt.heap.pvec_len(rt.heap.record_get(rec, 2)?)?, 1);

            assert_eq!(
                zed_jit_record_take_owned(cp, ap, rec.tag(), rec.payload_bits(), 1),
                Word::int(5)
            );
            assert_eq!(
                zed_jit_record_take_owned(cp, ap, rec.tag(), rec.payload_bits(), 99),
                Word::atom(atoms.type_mismatch)
            );
            assert_eq!(
                zed_jit_record_take_owned(
                    cp,
                    ap,
                    Word::atom(55).tag(),
                    Word::atom(55).payload_bits(),
                    2
                ),
                Word::atom(55)
            );

            rt.heap.inc_rc(rec)?;
            let shared_v = zed_jit_record_take_owned(cp, ap, rec.tag(), rec.payload_bits(), 2);
            assert!(!rt.heap.is_unique(shared_v));
            assert_ne!(rt.heap.record_get(rec, 2)?, Word::unit());
            zed_jit_record_refill_owned(
                cp,
                rec.tag(),
                rec.payload_bits(),
                2,
                shared_v.tag(),
                shared_v.payload_bits(),
            );
            rt.heap.dec_rc(rec)?;
            rt.heap.dec_rc(rec)?;
        }

        let ys = rt.heap.alloc_pvec(&[Word::int(99)])?;
        let tup = rt.heap.alloc_tuple(&[ys, Word::int(7)])?;
        rt.heap.dec_rc(ys)?;
        {
            let t0 = zed_jit_tuple_take_owned(cp, ap, tup.tag(), tup.payload_bits(), 0);
            assert!(rt.heap.is_unique(t0));
            assert_eq!(rt.heap.tuple_get(tup, 0)?, Word::unit());
            zed_jit_tuple_refill_owned(
                cp,
                tup.tag(),
                tup.payload_bits(),
                0,
                t0.tag(),
                t0.payload_bits(),
            );
            assert_eq!(rt.heap.pvec_len(rt.heap.tuple_get(tup, 0)?)?, 1);
            assert_eq!(
                zed_jit_tuple_take_owned(cp, ap, tup.tag(), tup.payload_bits(), 1),
                Word::int(7)
            );
            assert_eq!(
                zed_jit_tuple_take_owned(cp, ap, tup.tag(), tup.payload_bits(), 9),
                Word::atom(atoms.out_of_bounds)
            );
            assert_eq!(
                zed_jit_tuple_take_owned(
                    cp,
                    ap,
                    Word::atom(66).tag(),
                    Word::atom(66).payload_bits(),
                    0
                ),
                Word::atom(66)
            );
            rt.heap.inc_rc(tup)?;
            let st0 = zed_jit_tuple_take_owned(cp, ap, tup.tag(), tup.payload_bits(), 0);
            assert!(!rt.heap.is_unique(st0));
            zed_jit_tuple_refill_owned(
                cp,
                tup.tag(),
                tup.payload_bits(),
                0,
                st0.tag(),
                st0.payload_bits(),
            );
            rt.heap.dec_rc(tup)?;
            rt.heap.dec_rc(tup)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);

        // Heap non-array tag hits `seq_len_checked` fallback arm `_ => None`.
        let non_arr = rt.heap.alloc_rope_str("not_a_vec")?;
        let non_arr2 = rt.heap.alloc_rope_str("not_a_vec2")?;
        {
            let bad_set = zed_jit_pvec_set_restitute(
                cp,
                ap,
                0,
                non_arr.tag(),
                non_arr.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
            );
            assert_eq!(bad_set, Word::atom(atoms.type_mismatch));
            let bad_pop =
                zed_jit_pvec_pop_restitute(cp, ap, 0, non_arr2.tag(), non_arr2.payload_bits());
            assert_eq!(bad_pop, Word::atom(atoms.type_mismatch));
        }
        assert_eq!(rt.heap.live_objects(), 0);

        // Tight OOM limits cover `ensure_pvec_owned` and `pvec_set`/`pvec_pop` error arms cleanly.
        let probe = rt.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let arr_bytes = rt.heap.stats().live_bytes;
        rt.heap.dec_rc(probe)?;
        let pv_probe = rt.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        let pv_bytes = rt.heap.stats().live_bytes;
        rt.heap.dec_rc(pv_probe)?;

        let mut oom_arr_set = RtContext::with_limits(64, arr_bytes);
        let a1 = oom_arr_set
            .heap
            .alloc_array(&[Word::int(1), Word::int(2)])?;
        {
            let r = zed_jit_pvec_set_restitute(
                &raw mut oom_arr_set,
                ap,
                1,
                a1.tag(),
                a1.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(9).tag(),
                Word::int(9).payload_bits(),
            );
            assert_eq!(r, Word::atom(atoms.alloc_failed));
        }
        assert_eq!(oom_arr_set.heap.live_objects(), 0);

        let mut oom_pv_set = RtContext::with_limits(64, pv_bytes);
        let p1 = oom_pv_set.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        oom_pv_set.heap.inc_rc(p1)?;
        {
            let r = zed_jit_pvec_set_restitute(
                &raw mut oom_pv_set,
                ap,
                1,
                p1.tag(),
                p1.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(9).tag(),
                Word::int(9).payload_bits(),
            );
            assert_eq!(r, Word::atom(atoms.alloc_failed));
        }
        oom_pv_set.heap.dec_rc(p1)?;
        assert_eq!(oom_pv_set.heap.live_objects(), 0);

        let mut oom_arr_pop = RtContext::with_limits(64, arr_bytes);
        let a2 = oom_arr_pop
            .heap
            .alloc_array(&[Word::int(1), Word::int(2)])?;
        {
            let r = zed_jit_pvec_pop_restitute(
                &raw mut oom_arr_pop,
                ap,
                1,
                a2.tag(),
                a2.payload_bits(),
            );
            assert_eq!(r, Word::atom(atoms.alloc_failed));
        }
        assert_eq!(oom_arr_pop.heap.live_objects(), 0);

        let mut oom_pv_pop = RtContext::with_limits(64, pv_bytes);
        let p2 = oom_pv_pop.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        oom_pv_pop.heap.inc_rc(p2)?;
        {
            let r =
                zed_jit_pvec_pop_restitute(&raw mut oom_pv_pop, ap, 1, p2.tag(), p2.payload_bits());
            assert_eq!(r, Word::atom(atoms.alloc_failed));
        }
        oom_pv_pop.heap.dec_rc(p2)?;
        assert_eq!(oom_pv_pop.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing C-ABI flat-array preflight, restitution atom RC, concat, and port translation"
)]
fn flat_array_preflight_restitute_atom_rc_pvec_concat_and_port_translate() -> TestRes {
    use crate::rt_atoms::{zed_jit_atom_wrap_reuse_owned, zed_jit_translate_port_word};
    use crate::rt_coll::{
        zed_jit_pvec_concat_owned, zed_jit_pvec_pop_owned, zed_jit_pvec_set_owned,
    };
    use zed_rt::{builtin_atom, tag};

    // SAFETY: All heap words and C-ABI shim pointers belong exclusively to each test context.
    unsafe {
        let mut interner = zed_intern::Interner::new();
        for i in 0..16 {
            let _ = interner.intern(&format!("pad_{i}"));
        }
        let atoms = AtomTable::from_interner(&mut interner);
        let ap = &raw const atoms;

        // 1. Port builtin atom translation covers every runtime error code + non-atom passthrough.
        for (raw, expected) in [
            (builtin_atom::DIV_BY_ZERO, atoms.div_by_zero),
            (builtin_atom::INT_OVERFLOW, atoms.int_overflow),
            (builtin_atom::OUT_OF_BOUNDS, atoms.out_of_bounds),
            (builtin_atom::TYPE_MISMATCH, atoms.type_mismatch),
            (builtin_atom::ARITY_MISMATCH, atoms.arity_mismatch),
            (builtin_atom::STACK_OVERFLOW, atoms.stack_overflow),
            (builtin_atom::ALLOC_FAILED, atoms.alloc_failed),
            (builtin_atom::INVALID_UTF8, atoms.invalid_utf8),
            (builtin_atom::TIMEOUT, atoms.timeout),
            (builtin_atom::PERMISSION_DENIED, atoms.permission_denied),
            (builtin_atom::IO_ERROR, atoms.io_error),
            (builtin_atom::REPLAY_MISMATCH, atoms.replay_mismatch),
            (builtin_atom::INVALID_LIMIT, atoms.invalid_limit),
        ] {
            let out = zed_jit_translate_port_word(ap, tag::ATOM, u64::from(raw));
            assert_eq!(out, Word::atom(expected));
        }
        let non_atom = zed_jit_translate_port_word(ap, tag::INT, 42);
        assert_eq!(non_atom, Word::int(42));

        // 2. Flat ObjTag::Array under ZERO remaining heap budget: OOB set & empty pop
        //    return #outOfBounds / #empty (NOT #allocFailed) on BOTH ordinary and restituting shims!
        let mut probe = RtContext::default();
        let p_arr = probe.heap.alloc_array(&[Word::int(10), Word::int(20)])?;
        let arr_bytes = probe.heap.stats().live_bytes;
        probe.heap.dec_rc(p_arr)?;

        let mut rt_set = RtContext::with_limits(64, arr_bytes);
        let a1 = rt_set.heap.alloc_array(&[Word::int(10), Word::int(20)])?;
        let r_oob = zed_jit_pvec_set_owned(
            &raw mut rt_set,
            ap,
            a1.tag(),
            a1.payload_bits(),
            tag::INT,
            99,
            tag::INT,
            7,
        );
        assert_eq!(r_oob, Word::atom(atoms.out_of_bounds));
        assert_eq!(rt_set.heap.live_objects(), 0);

        let mut rt_rset = RtContext::with_limits(64, arr_bytes);
        let a2 = rt_rset.heap.alloc_array(&[Word::int(10), Word::int(20)])?;
        let rr_oob = zed_jit_pvec_set_restitute(
            &raw mut rt_rset,
            ap,
            1,
            a2.tag(),
            a2.payload_bits(),
            tag::INT,
            99,
            tag::INT,
            7,
        );
        assert_eq!(rr_oob, Word::atom(atoms.out_of_bounds));
        rt_rset.heap.dec_rc(a2)?;
        assert_eq!(rt_rset.heap.live_objects(), 0);

        let mut rt_empty = RtContext::with_limits(64, arr_bytes);
        let e1 = rt_empty.heap.alloc_array(&[])?;
        let r_emp = zed_jit_pvec_pop_owned(&raw mut rt_empty, ap, e1.tag(), e1.payload_bits());
        assert_eq!(r_emp, Word::atom(atoms.empty));
        let e2 = rt_empty.heap.alloc_array(&[])?;
        let rr_emp =
            zed_jit_pvec_pop_restitute(&raw mut rt_empty, ap, 1, e2.tag(), e2.payload_bits());
        assert_eq!(rr_emp, Word::atom(atoms.empty));
        rt_empty.heap.dec_rc(e2)?;
        assert_eq!(rt_empty.heap.live_objects(), 0);

        // 3. Atom-operand restitution RC preservation when heap-payload atom matches out_of_bounds/empty!
        let mut rt = RtContext::default();
        let msg1 = rt.heap.alloc_rope_str("oob-pay")?;
        let ha_oob = rt.heap.alloc_atom_payload(atoms.out_of_bounds, msg1)?;
        rt.heap.dec_rc(msg1)?;
        let out_ha = zed_jit_pvec_set_restitute(
            &raw mut rt,
            ap,
            1,
            ha_oob.tag(),
            ha_oob.payload_bits(),
            tag::INT,
            0,
            tag::INT,
            1,
        );
        rt.heap.dec_rc(out_ha)?;
        rt.heap.dec_rc(ha_oob)?;

        let msg2 = rt.heap.alloc_rope_str("emp-pay")?;
        let ha_emp = rt.heap.alloc_atom_payload(atoms.empty, msg2)?;
        rt.heap.dec_rc(msg2)?;
        let out_he =
            zed_jit_pvec_pop_restitute(&raw mut rt, ap, 1, ha_emp.tag(), ha_emp.payload_bits());
        rt.heap.dec_rc(out_he)?;
        rt.heap.dec_rc(ha_emp)?;

        // 4. zed_jit_pvec_concat_owned fast paths: empty-left, empty-right, unique llen>=rlen, llen<rlen, flat arrays.
        let l_empty = rt.heap.alloc_pvec(&[])?;
        let r_one = rt.heap.alloc_pvec(&[Word::int(9)])?;
        let c1 = zed_jit_pvec_concat_owned(
            &raw mut rt,
            ap,
            l_empty.tag(),
            l_empty.payload_bits(),
            r_one.tag(),
            r_one.payload_bits(),
        );
        assert_eq!(rt.heap.pvec_len(c1)?, 1);
        rt.heap.dec_rc(c1)?;

        let l_big = rt
            .heap
            .alloc_pvec(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let r_empty = rt.heap.alloc_pvec(&[])?;
        let c2 = zed_jit_pvec_concat_owned(
            &raw mut rt,
            ap,
            l_big.tag(),
            l_big.payload_bits(),
            r_empty.tag(),
            r_empty.payload_bits(),
        );
        assert_eq!(rt.heap.pvec_len(c2)?, 3);
        let r_small = rt.heap.alloc_pvec(&[Word::int(4)])?;
        let c3 = zed_jit_pvec_concat_owned(
            &raw mut rt,
            ap,
            c2.tag(),
            c2.payload_bits(),
            r_small.tag(),
            r_small.payload_bits(),
        );
        assert_eq!(rt.heap.pvec_len(c3)?, 4);
        assert_eq!(rt.heap.pvec_get(c3, 3)?, Word::int(4));
        let l_tiny = rt.heap.alloc_array(&[Word::int(0)])?;
        let c4 = zed_jit_pvec_concat_owned(
            &raw mut rt,
            ap,
            l_tiny.tag(),
            l_tiny.payload_bits(),
            c3.tag(),
            c3.payload_bits(),
        );
        assert_eq!(rt.heap.pvec_len(c4)?, 5);
        assert_eq!(rt.heap.pvec_get(c4, 0)?, Word::int(0));
        rt.heap.dec_rc(c4)?;

        // 5. zed_jit_atom_wrap_reuse_owned multi-payload reuse path.
        let old_ap = rt.heap.alloc_atom_payload(55, Word::int(1))?;
        let items = [Word::int(10), Word::int(20)];
        let reused = zed_jit_atom_wrap_reuse_owned(
            &raw mut rt,
            ap,
            old_ap.tag(),
            old_ap.payload_bits(),
            55,
            items.as_ptr(),
            items.len(),
        );
        assert_eq!(
            crate::rt_atoms::decode_atom_payload(&rt, reused),
            Some((55, vec![Word::int(10), Word::int(20)]))
        );
        rt.heap.dec_rc(reused)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // 6. Additional rt_coll OOM & error-branch coverage for owned pop/set/concat.
        let mut rt_pop_oom = RtContext::with_limits(64, arr_bytes);
        let pa = rt_pop_oom
            .heap
            .alloc_array(&[Word::int(10), Word::int(20)])?;
        let r_poom = zed_jit_pvec_pop_owned(&raw mut rt_pop_oom, ap, pa.tag(), pa.payload_bits());
        assert_eq!(r_poom, Word::atom(atoms.alloc_failed));
        assert_eq!(rt_pop_oom.heap.live_objects(), 0);

        let mut rt_set_oom = RtContext::with_limits(64, arr_bytes);
        let sa = rt_set_oom
            .heap
            .alloc_array(&[Word::int(10), Word::int(20)])?;
        let r_soom = zed_jit_pvec_set_owned(
            &raw mut rt_set_oom,
            ap,
            sa.tag(),
            sa.payload_bits(),
            tag::INT,
            0,
            tag::INT,
            9,
        );
        assert_eq!(r_soom, Word::atom(atoms.alloc_failed));
        assert_eq!(rt_set_oom.heap.live_objects(), 0);

        // Shared PVec OOM inside pvec_set_owned.
        let mut probe_pv = RtContext::default();
        let pv_sample = probe_pv.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        let pv_b = probe_pv.heap.stats().live_bytes;
        probe_pv.heap.dec_rc(pv_sample)?;
        let mut rt_pv_oom = RtContext::with_limits(64, pv_b);
        let pv_sh = rt_pv_oom.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        rt_pv_oom.heap.inc_rc(pv_sh)?;
        let r_pv_soom = zed_jit_pvec_set_owned(
            &raw mut rt_pv_oom,
            ap,
            pv_sh.tag(),
            pv_sh.payload_bits(),
            tag::INT,
            0,
            tag::INT,
            9,
        );
        assert_eq!(r_pv_soom, Word::atom(atoms.alloc_failed));
        rt_pv_oom.heap.dec_rc(pv_sh)?;
        assert_eq!(rt_pv_oom.heap.live_objects(), 0);

        // Concat OOM on empty-right flat array, empty-left flat array, and unique in-place push.
        let mut probe_c = RtContext::default();
        let p_a2 = probe_c.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let p_a0 = probe_c.heap.alloc_array(&[])?;
        let pair_arr_bytes = probe_c.heap.stats().live_bytes;
        probe_c.heap.dec_rc(p_a2)?;
        probe_c.heap.dec_rc(p_a0)?;

        let mut rt_c_oom1 = RtContext::with_limits(64, pair_arr_bytes);
        let cl1 = rt_c_oom1.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let cr1 = rt_c_oom1.heap.alloc_array(&[])?;
        let rc1 = zed_jit_pvec_concat_owned(
            &raw mut rt_c_oom1,
            ap,
            cl1.tag(),
            cl1.payload_bits(),
            cr1.tag(),
            cr1.payload_bits(),
        );
        assert_eq!(rc1, Word::atom(atoms.alloc_failed));
        assert_eq!(rt_c_oom1.heap.live_objects(), 0);

        let mut rt_c_oom2 = RtContext::with_limits(64, pair_arr_bytes);
        let cl2 = rt_c_oom2.heap.alloc_array(&[])?;
        let cr2 = rt_c_oom2.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let rc2 = zed_jit_pvec_concat_owned(
            &raw mut rt_c_oom2,
            ap,
            cl2.tag(),
            cl2.payload_bits(),
            cr2.tag(),
            cr2.payload_bits(),
        );
        assert_eq!(rc2, Word::atom(atoms.alloc_failed));
        assert_eq!(rt_c_oom2.heap.live_objects(), 0);

        // Unique-left concat OOM during pvec_push loop (32-elem PVec + 1-elem PVec triggers new tail node).
        let v32: Vec<Word> = (0..32).map(Word::int).collect();
        let p_v32 = probe_c.heap.alloc_pvec(&v32)?;
        let p_v1 = probe_c.heap.alloc_pvec(&[Word::int(99)])?;
        let lim3 = probe_c.heap.stats().live_bytes;
        probe_c.heap.dec_rc(p_v32)?;
        probe_c.heap.dec_rc(p_v1)?;
        let mut rt_c_oom3 = RtContext::with_limits(64, lim3);
        let cl3 = rt_c_oom3.heap.alloc_pvec(&v32)?;
        let cr3 = rt_c_oom3.heap.alloc_pvec(&[Word::int(99)])?;
        let rc3 = zed_jit_pvec_concat_owned(
            &raw mut rt_c_oom3,
            ap,
            cl3.tag(),
            cl3.payload_bits(),
            cr3.tag(),
            cr3.payload_bits(),
        );
        assert_eq!(rc3, Word::atom(atoms.alloc_failed));
        assert_eq!(rt_c_oom3.heap.live_objects(), 0);

        // Self-refill at rc == 1 (`rec == val` / `tup == val`) must skip `*_with_or_reuse`
        // (which would otherwise clone+leak and free `rec` before `dec_rc(val)`).
        let rec = rt.heap.alloc_record(&[(1, Word::unit())])?;
        assert!(rt.heap.is_unique(rec));
        zed_jit_record_refill_owned(
            &raw mut rt,
            rec.tag(),
            rec.payload_bits(),
            1,
            rec.tag(),
            rec.payload_bits(),
        );
        let tup = rt.heap.alloc_tuple(&[Word::unit()])?;
        assert!(rt.heap.is_unique(tup));
        zed_jit_tuple_refill_owned(
            &raw mut rt,
            tup.tag(),
            tup.payload_bits(),
            0,
            tup.tag(),
            tup.payload_bits(),
        );
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
