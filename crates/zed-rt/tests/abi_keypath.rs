//! Direct C-ABI tests for `zed_rt_keypath_*` entrypoints (`R3-02a/keypaths`):
//! canonical step & value formatting, opaque `Origin` tuple allocation and O(1)
//! `.show` extraction, kernel-compatible BLAKE3 prefix sharding, collection
//! keypath enumeration, atom/error propagation, and strict RC zero-leak checks
//! (`live_objects() == 0`).

use std::error::Error;

use zed_rt::abi_keypath::{
    zed_rt_keypath_entries, zed_rt_keypath_origin, zed_rt_keypath_origin_show,
    zed_rt_keypath_shard, zed_rt_keypath_show,
};
use zed_rt::{RtContext, Word, builtin_atom};

type TestRes = Result<(), Box<dyn Error>>;

const INVALID_ATOM: u32 = 99;

#[test]
#[expect(
    unsafe_code,
    reason = "test directly exercises C-ABI zed_rt_keypath_show across all step and value kinds"
)]
fn keypath_show_formats_all_steps_and_value_carriers() -> TestRes {
    // Null ctx and empty args reject cleanly.
    // SAFETY: Null context check exercises ABI defensive guard.
    let null_res = unsafe { zed_rt_keypath_show(std::ptr::null_mut(), std::ptr::null(), 0) };
    assert_eq!(null_res.as_atom(), Some(builtin_atom::TYPE_MISMATCH));
    let mut ctx = RtContext::default();
    // SAFETY: Empty slice tests arity guard with live ctx.
    let empty_res = unsafe { zed_rt_keypath_show(&mut ctx, std::ptr::null(), 0) };
    assert_eq!(empty_res.as_atom(), Some(builtin_atom::ARITY_MISMATCH));
    // Odd step-pair tail returns error atom.
    let odd = [Word::int(0), Word::int(0)];
    // SAFETY: `odd` is a valid stack slice of inline scalar words.
    let odd_res = unsafe { zed_rt_keypath_show(&mut ctx, odd.as_ptr(), odd.len()) };
    assert_eq!(odd_res.as_atom(), Some(builtin_atom::OUT_OF_BOUNDS));
    // Non-int step tag returns error atom.
    let bad_tag = [Word::int(0), Word::bool(true), Word::int(1)];
    // SAFETY: `bad_tag` is a valid stack slice of inline scalar words.
    let bad_res = unsafe { zed_rt_keypath_show(&mut ctx, bad_tag.as_ptr(), bad_tag.len()) };
    assert_eq!(bad_res.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    // SAFETY: All allocated words are owned by `ctx.heap` and explicitly released before asserting live_objects == 0.
    unsafe {
        let s_field = ctx.heap.alloc_rope_str("name")?;
        let s_val = ctx.heap.alloc_rope_str("hi")?;
        let bytes_w = ctx.heap.alloc_bytes(b"abc")?;
        let big_pos = ctx.heap.alloc_bigint(1, &[0xFFFF_FFFF_FFFF_FFFF, 1])?;
        let big_neg = ctx.heap.alloc_bigint(-1, &[42])?;
        let big_zero = ctx.heap.alloc_bigint(0, &[])?;
        let tup = ctx.heap.alloc_tuple(&[Word::int(1), Word::bool(false)])?;
        let arr = ctx.heap.alloc_array(&[Word::unit(), Word::f64(1.5)])?;
        let pvec = ctx.heap.alloc_pvec(&[Word::int(9)])?;
        let pam = ctx.heap.alloc_pam_seq(&[Word::int(8)])?;
        let pmap = ctx.heap.alloc_pmap(&[(Word::int(1), Word::int(2))])?;
        let pset = ctx.heap.alloc_pset(&[Word::int(3), Word::int(4)])?;
        let rng_inc = ctx.heap.alloc_range(1, 3, 1, true)?;
        let rng_exc = ctx.heap.alloc_range(1, 3, 1, false)?;
        let rng_open = ctx.heap.alloc_range_open(5, 1)?;
        let apay = ctx.heap.alloc_atom_payload(7, Word::int(11))?;
        let rec = ctx.heap.alloc_record(&[(1, Word::int(5))])?;
        let ivs = ctx.heap.alloc_interval_set(&[(1, 3)])?;
        let clo = ctx.heap.alloc_closure(0, 1, &[])?;

        let args = [
            Word::unit(),
            Word::int(0),
            Word::unit(),
            Word::int(0),
            Word::bool(true),
            Word::int(0),
            Word::int(-7),
            Word::int(0),
            Word::atom(12),
            Word::int(0),
            s_val,
            Word::int(0),
            bytes_w,
            Word::int(0),
            big_pos,
            Word::int(0),
            big_neg,
            Word::int(0),
            big_zero,
            Word::int(0),
            tup,
            Word::int(0),
            arr,
            Word::int(0),
            pvec,
            Word::int(0),
            pam,
            Word::int(0),
            pmap,
            Word::int(0),
            pset,
            Word::int(0),
            rng_inc,
            Word::int(0),
            rng_exc,
            Word::int(0),
            rng_open,
            Word::int(0),
            apay,
            Word::int(0),
            rec,
            Word::int(0),
            ivs,
            Word::int(0),
            clo,
            Word::int(1),
            Word::int(4),
            Word::int(2),
            s_field,
            Word::int(3),
            Word::int(6),
            Word::int(4),
            Word::int(2),
            Word::int(5),
            Word::int(9),
            Word::int(99),
            Word::int(55),
        ];
        let out = zed_rt_keypath_show(&mut ctx, args.as_ptr(), args.len());
        let txt = ctx.heap.rope_to_string(out)?;
        assert!(txt.contains("(), true, -7, #12, \"hi\", bytes(3)"), "{txt}");
        assert!(
            txt.contains("-42, 0, (1, false), ((), 1.5), (9), (8)"),
            "{txt}"
        );
        assert!(
            txt.contains("family(1), family(2), 1..=3, 1..<3, 5.."),
            "{txt}"
        );
        assert!(txt.contains("#7(11), record(1), IntervalSet(1)"), "{txt}");
        assert!(
            txt.ends_with("@4, .name, gen(6), site(2), seq(9), 55]"),
            "{txt}"
        );

        for w in [
            out, s_field, s_val, bytes_w, big_pos, big_neg, big_zero, tup, arr, pvec, pam, pmap,
            pset, rng_inc, rng_exc, rng_open, apay, rec, ivs, clo,
        ] {
            ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test directly exercises C-ABI zed_rt_keypath_origin and zed_rt_keypath_origin_show"
)]
fn keypath_origin_and_show_preserve_rc_and_classify_failures() -> TestRes {
    // SAFETY: Null context checks defensive ABI guards.
    unsafe {
        assert_eq!(
            zed_rt_keypath_origin(std::ptr::null_mut(), std::ptr::null(), 0).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_keypath_origin_show(std::ptr::null_mut(), 0, 0).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
    }
    let mut ctx = RtContext::default();
    // SAFETY: All heap words belong to `ctx.heap` and are released cleanly.
    unsafe {
        let short = [Word::int(0), Word::int(0)];
        assert_eq!(
            zed_rt_keypath_origin(&mut ctx, short.as_ptr(), short.len()).as_atom(),
            Some(builtin_atom::ARITY_MISMATCH)
        );
        let bad_anchor = [Word::int(0), Word::int(1), Word::int(2)];
        assert_eq!(
            zed_rt_keypath_origin(&mut ctx, bad_anchor.as_ptr(), bad_anchor.len()).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        let anchor = ctx.heap.alloc_rope_str("kp:deadbeef0001")?;
        let bad_kind = [Word::int(0), anchor, Word::int(2)];
        assert_eq!(
            zed_rt_keypath_origin(&mut ctx, bad_kind.as_ptr(), bad_kind.len()).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        let kind = ctx.heap.alloc_rope_str("index")?;

        // Normal value origin:
        let ok_args = [Word::int(42), anchor, kind, Word::int(0), Word::int(7)];
        let ok_ori = zed_rt_keypath_origin(&mut ctx, ok_args.as_ptr(), ok_args.len());
        let ok_show = zed_rt_keypath_origin_show(&mut ctx, ok_ori.tag(), ok_ori.payload_bits());
        assert_eq!(
            ctx.heap.rope_to_string(ok_show)?,
            "kp:deadbeef0001@[7] (index)"
        );

        // Failure value origin (payloaded atom):
        let fail_val = ctx
            .heap
            .alloc_atom_payload(builtin_atom::NOT_FOUND, Word::int(7))?;
        let fail_args = [fail_val, anchor, kind, Word::int(0), Word::int(7)];
        let fail_ori = zed_rt_keypath_origin(&mut ctx, fail_args.as_ptr(), fail_args.len());
        let fail_show =
            zed_rt_keypath_origin_show(&mut ctx, fail_ori.tag(), fail_ori.payload_bits());
        assert_eq!(
            ctx.heap.rope_to_string(fail_show)?,
            "kp:deadbeef0001@[7] (failure)"
        );

        // Atom passthrough and non-tuple rejection on origin_show:
        let atom_pass =
            zed_rt_keypath_origin_show(&mut ctx, fail_val.tag(), fail_val.payload_bits());
        assert_eq!(atom_pass, fail_val);
        let bad_ori = Word::int(5);
        assert_eq!(
            zed_rt_keypath_origin_show(&mut ctx, bad_ori.tag(), bad_ori.payload_bits()).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );

        for w in [
            anchor, kind, ok_ori, ok_show, fail_val, fail_ori, fail_show, atom_pass,
        ] {
            ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test directly exercises C-ABI zed_rt_keypath_shard and zed_rt_keypath_entries"
)]
fn keypath_shard_and_entries_cover_all_carriers_and_zero_leaks() -> TestRes {
    // SAFETY: Null context checks defensive ABI guards.
    unsafe {
        assert_eq!(
            zed_rt_keypath_shard(std::ptr::null_mut(), 0, 0, 0, 0, 0, 0).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_keypath_entries(std::ptr::null_mut(), 0, 0, 0).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
    }
    let mut ctx = RtContext::default();
    // SAFETY: All heap words belong to `ctx.heap` and are released before live_objects check.
    unsafe {
        let s = ctx.heap.alloc_rope_str("abc")?;
        let bs = ctx.heap.alloc_bytes(b"xy")?;
        let big_p = ctx.heap.alloc_bigint(1, &[0x8000_0000_0000_0000])?;
        let big_n = ctx.heap.alloc_bigint(-1, &[0x8000_0000_0000_0000])?;
        let big_z = ctx.heap.alloc_bigint(0, &[])?;
        let inner_empty = ctx.heap.alloc_pmap(&[])?;
        let inner_non = ctx.heap.alloc_pmap(&[(Word::int(10), Word::int(5))])?;
        let nested = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), inner_non), (Word::int(2), inner_empty)])?;
        let pset = ctx.heap.alloc_pset(&[Word::int(4), Word::int(2)])?;
        let pvec = ctx.heap.alloc_pvec(&[Word::int(10), Word::int(20)])?;
        let arr = ctx
            .heap
            .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let pam = ctx.heap.alloc_pam_seq(&[Word::int(7)])?;
        let rng_fin = ctx.heap.alloc_range(2, 4, 1, true)?;
        let rng_empty = ctx.heap.alloc_range(5, 2, 1, false)?;
        let rng_open = ctx.heap.alloc_range_open(0, 1)?;
        let clo = ctx.heap.alloc_closure(0, 1, &[])?;
        let kp_tup = ctx.heap.alloc_tuple(&[
            Word::unit(),
            Word::bool(true),
            Word::int(-5),
            Word::int(0),
            Word::f64(-0.0),
            Word::atom(7),
            s,
            bs,
            big_p,
            big_n,
            big_z,
            nested,
            pset,
            pvec,
            arr,
            pam,
            rng_fin,
            rng_empty,
            rng_open,
            clo,
        ])?;

        // Shard determinism + prefix truncation + shard_count <= 0 + atom propagation:
        let plen = Word::int(20);
        let sc = Word::int(64);
        let h1 = zed_rt_keypath_shard(
            &mut ctx,
            kp_tup.tag(),
            kp_tup.payload_bits(),
            plen.tag(),
            plen.payload_bits(),
            sc.tag(),
            sc.payload_bits(),
        );
        let h2 = zed_rt_keypath_shard(
            &mut ctx,
            kp_tup.tag(),
            kp_tup.payload_bits(),
            plen.tag(),
            plen.payload_bits(),
            sc.tag(),
            sc.payload_bits(),
        );
        assert_eq!(h1, h2);
        assert!(h1.as_int().is_some_and(|v| (0..64).contains(&v)));
        let zero = Word::int(0);
        assert_eq!(
            zed_rt_keypath_shard(
                &mut ctx,
                Word::int(5).tag(),
                Word::int(5).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                zero.tag(),
                zero.payload_bits(),
            ),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_keypath_shard(
                &mut ctx,
                Word::atom(INVALID_ATOM).tag(),
                Word::atom(INVALID_ATOM).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                sc.tag(),
                sc.payload_bits(),
            )
            .as_atom(),
            Some(INVALID_ATOM)
        );
        assert_eq!(
            zed_rt_keypath_shard(
                &mut ctx,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                Word::bool(false).tag(),
                Word::bool(false).payload_bits(),
                sc.tag(),
                sc.payload_bits(),
            )
            .as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );

        // Entries across nested PMap (with empty inner map), PSet, PVec, Array, PamSeq, Range, open Range, scalar, atom:
        let check_entries = |c: &mut RtContext, w: Word, want: &[&str]| -> TestRes {
            let res = zed_rt_keypath_entries(c, INVALID_ATOM, w.tag(), w.payload_bits());
            let items = c.heap.pvec_to_vec(res)?;
            let got: Vec<String> = items
                .into_iter()
                .map(|x| c.heap.rope_to_string(x))
                .collect::<Result<_, _>>()?;
            assert_eq!(got, want);
            c.heap.dec_rc(res)?;
            Ok(())
        };
        check_entries(&mut ctx, nested, &["[1, 10]", "[2]"])?;
        check_entries(&mut ctx, pset, &["[2]", "[4]"])?;
        check_entries(&mut ctx, pvec, &["[0]", "[1]"])?;
        check_entries(&mut ctx, arr, &["[0]", "[1]", "[2]"])?;
        check_entries(&mut ctx, pam, &["[0]"])?;
        check_entries(&mut ctx, rng_fin, &["[2]", "[3]", "[4]"])?;
        check_entries(&mut ctx, rng_empty, &[])?;

        assert_eq!(
            zed_rt_keypath_entries(
                &mut ctx,
                INVALID_ATOM,
                rng_open.tag(),
                rng_open.payload_bits()
            )
            .as_atom(),
            Some(INVALID_ATOM)
        );
        assert_eq!(
            zed_rt_keypath_entries(&mut ctx, 0, rng_open.tag(), rng_open.payload_bits()).as_atom(),
            Some(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_keypath_entries(
                &mut ctx,
                INVALID_ATOM,
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            )
            .as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_keypath_entries(&mut ctx, INVALID_ATOM, clo.tag(), clo.payload_bits()).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        let atom_w = Word::atom(INVALID_ATOM);
        assert_eq!(
            zed_rt_keypath_entries(&mut ctx, INVALID_ATOM, atom_w.tag(), atom_w.payload_bits())
                .as_atom(),
            Some(INVALID_ATOM)
        );

        for w in [
            s,
            bs,
            big_p,
            big_n,
            big_z,
            inner_empty,
            inner_non,
            nested,
            pset,
            pvec,
            arr,
            pam,
            rng_fin,
            rng_empty,
            rng_open,
            clo,
            kp_tup,
        ] {
            ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
