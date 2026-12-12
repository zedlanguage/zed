//! Comprehensive C-ABI tests for all 10 `zed_rt_par_fold_*` entrypoints (`R3-04/par-fold`).
//!
//! Exercises `1`/`2`/`4` workers, empty/singleton/odd/large collections across
//! `Array`, `PamSeq` (`O(1)` cached `Int +` & general fallback), `PVecRoot`,
//! `Range`, `PMap`, and `PSet`, catastrophic cancellation (`[1e16, 1.0, -1e16, 1.0]`,
//! `[1e308, 1e-308, -1e308, 1e-308]`), `-0.0`/`NaN`/`±Inf`, `i64 -> i128 BigInt`
//! promotion & overflow signal, bare/payload atom propagation, internal-tag isolation,
//! fail-closed validation, and `live_objects() == 0`.

use zed_rt::abi::{
    zed_rt_par_fold_canonical_tree, zed_rt_par_fold_f64_canonical, zed_rt_par_fold_f64_compensated,
    zed_rt_par_fold_f64_exact, zed_rt_par_fold_pam_cached, zed_rt_par_fold_seq_canonical,
    zed_rt_par_fold_seq_f64_canonical, zed_rt_par_fold_seq_f64_compensated,
    zed_rt_par_fold_seq_f64_exact, zed_rt_par_fold_set_workers,
};
use zed_rt::{
    CANON_NAN_BITS, MAX_HEARTBEAT_WORKERS, PAR_FOLD_FLAG_EMPTY_ATOM, PAR_FOLD_MIN_PARALLEL_ELEMS,
    RtContext, RtError, Word, builtin_atom, par_fold_carrier, par_fold_op, par_fold_policy,
    resolve_par_fold_workers,
};

const EMPTY_ATOM: u32 = 41;
const TYPE_ERR_ATOM: u32 = 42;
const USER_ATOM: u32 = 77;

fn mk_flags(policy: u8, carrier: u8, empty_atom: bool, workers: u32) -> u32 {
    (u32::from(policy) << 4)
        | (u32::from(carrier) << 6)
        | if empty_atom {
            PAR_FOLD_FLAG_EMPTY_ATOM
        } else {
            0
        }
        | ((workers & 0x1FF) << 16)
}

#[expect(
    unsafe_code,
    reason = "helper wrapping C-ABI zed_rt_par_fold_canonical_tree"
)]
fn call_words(ctx: &mut RtContext, xs: &[Word], op: u8, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `xs` holds live Words belonging to `ctx.heap`.
    unsafe {
        zed_rt_par_fold_canonical_tree(
            ctx,
            xs.as_ptr(),
            xs.len(),
            op,
            flags,
            EMPTY_ATOM,
            TYPE_ERR_ATOM,
        )
    }
}

#[expect(
    unsafe_code,
    reason = "helper wrapping C-ABI zed_rt_par_fold_seq_canonical"
)]
fn call_seq(ctx: &mut RtContext, coll: Word, op: u8, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `coll` belongs to `ctx.heap`.
    unsafe { zed_rt_par_fold_seq_canonical(ctx, coll, op, flags, EMPTY_ATOM, TYPE_ERR_ATOM) }
}

#[test]
#[expect(unsafe_code, reason = "C-ABI test for zed_rt_par_fold_set_workers")]
fn set_workers_and_resolve_workers_cover_all_tiers() {
    // SAFETY: Null context is explicitly handled by returning 0.
    let null_prev = unsafe { zed_rt_par_fold_set_workers(std::ptr::null_mut(), 4) };
    assert_eq!(null_prev, 0);

    let mut ctx = RtContext::default();
    assert_eq!(ctx.par_fold_workers(), None);
    // SAFETY: `ctx` is exclusively borrowed.
    unsafe {
        assert_eq!(zed_rt_par_fold_set_workers(&mut ctx, 1), 0);
        assert_eq!(ctx.par_fold_workers(), Some(1));
        assert_eq!(zed_rt_par_fold_set_workers(&mut ctx, 4), 1);
        assert_eq!(ctx.par_fold_workers(), Some(4));
        assert!(format!("{ctx:?}").contains("par_fold_workers"));
        assert_eq!(zed_rt_par_fold_set_workers(&mut ctx, 0), 4);
        assert_eq!(ctx.par_fold_workers(), None);
        assert_eq!(zed_rt_par_fold_set_workers(&mut ctx, 0), 0);
    }

    assert_eq!(resolve_par_fold_workers(Some(4), 4, 0), 1);
    assert_eq!(resolve_par_fold_workers(Some(4), 4, 1), 1);
    assert_eq!(resolve_par_fold_workers(Some(2), 4, 100), 4);
    assert_eq!(resolve_par_fold_workers(Some(2), 0, 100), 2);
    assert_eq!(
        resolve_par_fold_workers(None, 999, 100),
        MAX_HEARTBEAT_WORKERS
    );
    assert_eq!(
        resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS - 1),
        1
    );
    let auto = resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS);
    assert!((2..=4).contains(&auto));
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "C-ABI test for raw f64 canonical, compensated, and exact reductions"
)]
fn raw_f64_cabi_parity_across_workers_and_special_values() {
    let mut ctx = RtContext::default();
    let vals = [1.0f64, 2.0];
    let p_null: *const f64 = std::ptr::null();
    let c_null: *mut RtContext = std::ptr::null_mut();

    // SAFETY: Null pointers and invalid ops are validated fail-closed by C-ABI wrappers.
    unsafe {
        let bad_cases = [
            zed_rt_par_fold_f64_canonical(c_null, vals.as_ptr(), 2, par_fold_op::ADD, 1),
            zed_rt_par_fold_f64_canonical(&mut ctx, p_null, 2, par_fold_op::ADD, 1),
            zed_rt_par_fold_f64_canonical(&mut ctx, vals.as_ptr(), 2, 0, 1),
            zed_rt_par_fold_f64_canonical(&mut ctx, vals.as_ptr(), 2, 99, 1),
            zed_rt_par_fold_f64_compensated(c_null, vals.as_ptr(), 2, 1),
            zed_rt_par_fold_f64_compensated(&mut ctx, p_null, 2, 1),
            zed_rt_par_fold_f64_exact(c_null, vals.as_ptr(), 2, 1),
            zed_rt_par_fold_f64_exact(&mut ctx, p_null, 2, 1),
        ];
        for v in bad_cases {
            assert_eq!(v.to_bits(), CANON_NAN_BITS);
        }

        // Empty slices: Add/Compensated/Exact -> -0.0, Mul -> 1.0, Min/Max -> CANON_NAN_BITS.
        let nz = (-0.0f64).to_bits();
        assert_eq!(
            zed_rt_par_fold_f64_canonical(&mut ctx, p_null, 0, par_fold_op::ADD, 1).to_bits(),
            nz
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(&mut ctx, p_null, 0, par_fold_op::MUL, 1).to_bits(),
            1.0f64.to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(&mut ctx, p_null, 0, par_fold_op::MIN, 1).to_bits(),
            CANON_NAN_BITS
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(&mut ctx, p_null, 0, par_fold_op::MAX, 1).to_bits(),
            CANON_NAN_BITS
        );
        assert_eq!(
            zed_rt_par_fold_f64_compensated(&mut ctx, p_null, 0, 1).to_bits(),
            nz
        );
        assert_eq!(
            zed_rt_par_fold_f64_exact(&mut ctx, p_null, 0, 1).to_bits(),
            nz
        );
    }

    let cancel = [1e16f64, 1.0, -1e16, 1.0];
    let extreme = [1e308f64, 1e-308, -1e308, 1e-308];
    let neg_zeros = [-0.0f64, -0.0, -0.0];
    let mixed_zeros = [-0.0f64, 0.0, -0.0];
    let nan_payload = [1.0f64, f64::from_bits(0x7ff8_0000_0000_1234), 2.0];
    let inf_cancel = [f64::INFINITY, 1.0, f64::NEG_INFINITY];
    let large: Vec<f64> = (0..1025)
        .map(|i| match i % 4 {
            0 => 1e12,
            2 => -1e12,
            _ => 0.125 + (i as f64) * 1e-4,
        })
        .collect();

    // SAFETY: All slices are valid initialized `&[f64]` buffers.
    unsafe {
        assert_eq!(
            zed_rt_par_fold_f64_exact(&mut ctx, cancel.as_ptr(), cancel.len(), 2).to_bits(),
            2.0f64.to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_exact(&mut ctx, extreme.as_ptr(), extreme.len(), 4).to_bits(),
            (2e-308f64).to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(
                &mut ctx,
                neg_zeros.as_ptr(),
                neg_zeros.len(),
                par_fold_op::ADD,
                2
            )
            .to_bits(),
            (-0.0f64).to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(
                &mut ctx,
                mixed_zeros.as_ptr(),
                mixed_zeros.len(),
                par_fold_op::MIN,
                2
            )
            .to_bits(),
            (-0.0f64).to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_canonical(
                &mut ctx,
                mixed_zeros.as_ptr(),
                mixed_zeros.len(),
                par_fold_op::MAX,
                2
            )
            .to_bits(),
            0.0f64.to_bits()
        );
        assert_eq!(
            zed_rt_par_fold_f64_exact(&mut ctx, nan_payload.as_ptr(), nan_payload.len(), 2)
                .to_bits(),
            CANON_NAN_BITS
        );
        assert_eq!(
            zed_rt_par_fold_f64_compensated(&mut ctx, inf_cancel.as_ptr(), inf_cancel.len(), 2)
                .to_bits(),
            CANON_NAN_BITS
        );

        for op in [
            par_fold_op::ADD,
            par_fold_op::MUL,
            par_fold_op::MIN,
            par_fold_op::MAX,
        ] {
            let b1 = zed_rt_par_fold_f64_canonical(&mut ctx, large.as_ptr(), large.len(), op, 1)
                .to_bits();
            let b2 = zed_rt_par_fold_f64_canonical(&mut ctx, large.as_ptr(), large.len(), op, 2)
                .to_bits();
            let b4 = zed_rt_par_fold_f64_canonical(&mut ctx, large.as_ptr(), large.len(), op, 4)
                .to_bits();
            assert_eq!(b1, b2, "op={op} 1 vs 2 worker drift");
            assert_eq!(b1, b4, "op={op} 1 vs 4 worker drift");
        }
        let c1 =
            zed_rt_par_fold_f64_compensated(&mut ctx, large.as_ptr(), large.len(), 1).to_bits();
        assert_eq!(
            c1,
            zed_rt_par_fold_f64_compensated(&mut ctx, large.as_ptr(), large.len(), 2).to_bits()
        );
        assert_eq!(
            c1,
            zed_rt_par_fold_f64_compensated(&mut ctx, large.as_ptr(), large.len(), 4).to_bits()
        );

        let e1 = zed_rt_par_fold_f64_exact(&mut ctx, large.as_ptr(), large.len(), 1).to_bits();
        assert_eq!(
            e1,
            zed_rt_par_fold_f64_exact(&mut ctx, large.as_ptr(), large.len(), 2).to_bits()
        );
        assert_eq!(
            e1,
            zed_rt_par_fold_f64_exact(&mut ctx, large.as_ptr(), large.len(), 4).to_bits()
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "C-ABI test for zed_rt_par_fold_canonical_tree over borrowed Word slices"
)]
fn word_slice_cabi_covers_all_ops_identities_atoms_bigint_and_errors() -> Result<(), RtError> {
    let mut ctx = RtContext::default();
    let id_fl = |pol, car| mk_flags(pol, car, false, 2);
    let em_fl = |pol, car| mk_flags(pol, car, true, 2);

    // SAFETY: All pointers and heap words are valid on `ctx.heap` and released below.
    unsafe {
        let one = [Word::int(1)];
        let bad_words = [
            zed_rt_par_fold_canonical_tree(
                std::ptr::null_mut(),
                one.as_ptr(),
                1,
                par_fold_op::ADD,
                0,
                EMPTY_ATOM,
                TYPE_ERR_ATOM,
            ),
            zed_rt_par_fold_canonical_tree(
                &mut ctx,
                std::ptr::null(),
                1,
                par_fold_op::ADD,
                0,
                EMPTY_ATOM,
                TYPE_ERR_ATOM,
            ),
            call_words(&mut ctx, &one, 0, 0),
            call_words(&mut ctx, &one, par_fold_op::ADD, 1 << 12),
            call_words(&mut ctx, &one, par_fold_op::ADD, 3 << 4),
            call_words(
                &mut ctx,
                &[],
                par_fold_op::ADD,
                id_fl(par_fold_policy::CANONICAL_TREE, par_fold_carrier::BOOL),
            ),
            call_words(
                &mut ctx,
                &[Word::bool(true)],
                par_fold_op::ADD,
                id_fl(par_fold_policy::CANONICAL_TREE, par_fold_carrier::INT),
            ),
        ];
        for w in bad_words {
            assert_eq!(w.as_atom(), Some(TYPE_ERR_ATOM));
        }

        // Empty-slice monoid identities, empty_returns_atom, and incompatible-carrier fail-closed.
        let empty: &[Word] = &[];
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_int(),
            Some(0)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::MUL,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_int(),
            Some(1)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::BIT_AND,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_int(),
            Some(-1)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::BIT_OR,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_int(),
            Some(0)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::BIT_XOR,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_int(),
            Some(0)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::MIN,
                id_fl(0, par_fold_carrier::INT)
            )
            .as_atom(),
            Some(EMPTY_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::MAX,
                id_fl(0, par_fold_carrier::F64)
            )
            .as_atom(),
            Some(EMPTY_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                id_fl(0, par_fold_carrier::F64)
            )
            .as_f64()
            .map(f64::to_bits),
            Some((-0.0f64).to_bits())
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                id_fl(par_fold_policy::EXACT_F64, par_fold_carrier::AUTO)
            )
            .as_f64()
            .map(f64::to_bits),
            Some((-0.0f64).to_bits())
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::MUL,
                id_fl(0, par_fold_carrier::F64)
            )
            .as_f64()
            .map(f64::to_bits),
            Some(1.0f64.to_bits())
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::AND,
                id_fl(0, par_fold_carrier::BOOL)
            )
            .as_bool(),
            Some(true)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::OR,
                id_fl(0, par_fold_carrier::BOOL)
            )
            .as_bool(),
            Some(false)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                em_fl(0, par_fold_carrier::INT)
            )
            .as_atom(),
            Some(EMPTY_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::AND,
                em_fl(0, par_fold_carrier::F64)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                em_fl(par_fold_policy::COMPENSATED_F64, par_fold_carrier::INT)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                empty,
                par_fold_op::MUL,
                id_fl(par_fold_policy::EXACT_F64, par_fold_carrier::AUTO)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );

        // Int and Bool ops.
        let ints = [Word::int(12), Word::int(6), Word::int(3), Word::int(10)];
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::ADD, id_fl(0, 0)).as_int(),
            Some(31)
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::MUL, id_fl(0, 0)).as_int(),
            Some(2160)
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::MIN, id_fl(0, 0)).as_int(),
            Some(3)
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::MAX, id_fl(0, 0)).as_int(),
            Some(12)
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::BIT_AND, id_fl(0, 0)).as_int(),
            Some([12_i64, 6, 3, 10].into_iter().fold(12, |a, b| a & b))
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::BIT_OR, id_fl(0, 0)).as_int(),
            Some(12 | 6 | 3 | 10)
        );
        assert_eq!(
            call_words(&mut ctx, &ints, par_fold_op::BIT_XOR, id_fl(0, 0)).as_int(),
            Some(12 ^ 6 ^ 3 ^ 10)
        );

        let b1 = [Word::bool(true), Word::bool(true), Word::bool(false)];
        let b2 = [Word::bool(false), Word::bool(false), Word::bool(true)];
        assert_eq!(
            call_words(&mut ctx, &b1, par_fold_op::AND, id_fl(0, 0)).as_bool(),
            Some(false)
        );
        assert_eq!(
            call_words(&mut ctx, &b2, par_fold_op::OR, id_fl(0, 0)).as_bool(),
            Some(true)
        );

        // i64 -> i128 BigInt allocation (pos & neg) and BigInt / MUL overflow signal.
        let w_pos = call_words(
            &mut ctx,
            &[Word::int(i64::MAX), Word::int(i64::MAX)],
            par_fold_op::ADD,
            id_fl(0, 0),
        );
        assert_eq!(
            ctx.heap.bigint_parts(w_pos)?,
            (1, &[(i64::MAX as u64) * 2][..])
        );
        ctx.heap.dec_rc(w_pos)?;

        let w_neg = call_words(
            &mut ctx,
            &[
                Word::int(i64::MIN),
                Word::int(i64::MIN),
                Word::int(i64::MIN),
            ],
            par_fold_op::ADD,
            id_fl(0, 0),
        );
        let (s_neg, limbs_neg) = ctx.heap.bigint_parts(w_neg)?;
        assert_eq!(s_neg, -1);
        assert_eq!(limbs_neg.len(), 2);
        ctx.heap.dec_rc(w_neg)?;

        assert_eq!(
            call_words(
                &mut ctx,
                &[Word::int(i64::MAX), Word::int(2)],
                par_fold_op::MUL,
                id_fl(0, 0)
            )
            .as_atom(),
            Some(builtin_atom::INT_OVERFLOW)
        );
        let bi_elem = ctx.heap.alloc_bigint(1, &[0, 1])?;
        assert_eq!(
            call_words(
                &mut ctx,
                &[bi_elem, Word::int(5)],
                par_fold_op::ADD,
                id_fl(0, 0)
            )
            .as_atom(),
            Some(builtin_atom::INT_OVERFLOW)
        );
        ctx.heap.dec_rc(bi_elem)?;

        // Atom propagation, payload retain, and internal-tag isolation.
        assert_eq!(
            call_words(
                &mut ctx,
                &[Word::int(1), Word::atom(USER_ATOM), Word::int(2)],
                par_fold_op::ADD,
                id_fl(0, 0)
            )
            .as_atom(),
            Some(USER_ATOM)
        );
        let payload_atom = ctx.heap.alloc_atom_payload(USER_ATOM, Word::int(9))?;
        let ret_atom = call_words(
            &mut ctx,
            &[Word::int(1), payload_atom],
            par_fold_op::ADD,
            id_fl(0, 0),
        );
        assert_eq!(ret_atom, payload_atom);
        ctx.heap.dec_rc(ret_atom)?;
        ctx.heap.dec_rc(payload_atom)?;

        let only_atom = [Word::atom(USER_ATOM)];
        assert_eq!(
            call_words(&mut ctx, &only_atom, par_fold_op::ADD, id_fl(0, 0)).as_atom(),
            Some(USER_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                &only_atom,
                par_fold_op::MUL,
                id_fl(par_fold_policy::EXACT_F64, 0)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );

        for internal_tag in [u32::MAX - 1, u32::MAX - 4] {
            let fake = ctx.heap.alloc_atom_payload(internal_tag, Word::int(1))?;
            assert_eq!(
                call_words(&mut ctx, &[fake], par_fold_op::ADD, id_fl(0, 0)).as_atom(),
                Some(TYPE_ERR_ATOM)
            );
            ctx.heap.dec_rc(fake)?;
        }

        // Mixed carrier & carrier-hint mismatch fail closed.
        assert_eq!(
            call_words(
                &mut ctx,
                &[Word::int(1), Word::f64(2.0)],
                par_fold_op::ADD,
                id_fl(0, 0)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            call_words(
                &mut ctx,
                &ints,
                par_fold_op::ADD,
                id_fl(0, par_fold_carrier::F64)
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "C-ABI test for zed_rt_par_fold_seq_* and zed_rt_par_fold_pam_cached across all collection tags"
)]
fn seq_and_pam_cached_cabi_cover_all_collections_workers_and_fail_closed() -> Result<(), RtError> {
    let mut ctx = RtContext::default();

    // SAFETY: All heap objects belong exclusively to `ctx.heap` and are released before return.
    unsafe {
        assert_eq!(
            zed_rt_par_fold_seq_canonical(
                std::ptr::null_mut(),
                Word::unit(),
                par_fold_op::ADD,
                0,
                EMPTY_ATOM,
                TYPE_ERR_ATOM
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(std::ptr::null(), Word::unit(), EMPTY_ATOM, 0, 0).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(
                std::ptr::null(),
                Word::unit(),
                EMPTY_ATOM,
                TYPE_ERR_ATOM,
                0
            )
            .as_atom(),
            Some(TYPE_ERR_ATOM)
        );

        // 1. PamSeq: O(1) cached Int +, empty (atom vs identity), f64 fallback, non-PamSeq fail-closed.
        let pam_words: Vec<Word> = (1i64..=300).map(Word::int).collect();
        let pam = ctx.heap.alloc_pam_seq(&pam_words)?;
        let pam_empty = ctx.heap.alloc_pam_seq(&[])?;
        let pam_f64 = ctx.heap.alloc_pam_seq(&[
            Word::f64(1e16),
            Word::f64(1.0),
            Word::f64(-1e16),
            Word::f64(1.0),
        ])?;
        assert_eq!(
            zed_rt_par_fold_pam_cached(&ctx, pam, EMPTY_ATOM, TYPE_ERR_ATOM, 0).as_int(),
            Some(300 * 301 / 2)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(&ctx, pam_empty, EMPTY_ATOM, TYPE_ERR_ATOM, 0).as_int(),
            Some(0)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(&ctx, pam_empty, EMPTY_ATOM, TYPE_ERR_ATOM, 1).as_atom(),
            Some(EMPTY_ATOM)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(&ctx, pam_f64, EMPTY_ATOM, TYPE_ERR_ATOM, 0).as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            zed_rt_par_fold_pam_cached(&ctx, Word::int(5), EMPTY_ATOM, TYPE_ERR_ATOM, 0).as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        assert_eq!(
            call_seq(&mut ctx, pam, par_fold_op::ADD, 0).as_int(),
            Some(300 * 301 / 2)
        );
        assert_eq!(
            call_seq(
                &mut ctx,
                pam_empty,
                par_fold_op::ADD,
                PAR_FOLD_FLAG_EMPTY_ATOM
            )
            .as_atom(),
            Some(EMPTY_ATOM)
        );
        assert_eq!(
            zed_rt_par_fold_seq_f64_exact(&mut ctx, pam_f64, 0, EMPTY_ATOM, TYPE_ERR_ATOM)
                .as_f64()
                .map(f64::to_bits),
            Some(2.0f64.to_bits())
        );
        assert_eq!(
            zed_rt_par_fold_seq_f64_compensated(&mut ctx, pam_f64, 0, EMPTY_ATOM, TYPE_ERR_ATOM)
                .as_f64()
                .map(f64::to_bits),
            Some(2.0f64.to_bits())
        );
        for w in [pam, pam_empty, pam_f64] {
            ctx.heap.dec_rc(w)?;
        }

        // 2. Array f64 canonical/compensated/exact bit-exact parity across 1, 2, 4 workers.
        let f_arr_words: Vec<Word> = (0..513)
            .map(|i| {
                Word::f64(if i % 2 == 0 {
                    1e10 + (i as f64) * 0.25
                } else {
                    -1e10 + 0.5
                })
            })
            .collect();
        let f_arr = ctx.heap.alloc_array(&f_arr_words)?;
        let (mut canon_b, mut comp_b, mut exact_b) = ([0u64; 3], [0u64; 3], [0u64; 3]);
        for (idx, w) in [1u32, 2, 4].into_iter().enumerate() {
            let fl = mk_flags(0, 0, false, w);
            canon_b[idx] = zed_rt_par_fold_seq_f64_canonical(
                &mut ctx,
                f_arr,
                par_fold_op::ADD,
                fl,
                EMPTY_ATOM,
                TYPE_ERR_ATOM,
            )
            .as_f64()
            .map_or(0, f64::to_bits);
            comp_b[idx] =
                zed_rt_par_fold_seq_f64_compensated(&mut ctx, f_arr, fl, EMPTY_ATOM, TYPE_ERR_ATOM)
                    .as_f64()
                    .map_or(0, f64::to_bits);
            exact_b[idx] =
                zed_rt_par_fold_seq_f64_exact(&mut ctx, f_arr, fl, EMPTY_ATOM, TYPE_ERR_ATOM)
                    .as_f64()
                    .map_or(0, f64::to_bits);
        }
        assert!(canon_b[0] == canon_b[1] && canon_b[0] == canon_b[2]);
        assert!(comp_b[0] == comp_b[1] && comp_b[0] == comp_b[2]);
        assert!(exact_b[0] == exact_b[1] && exact_b[0] == exact_b[2]);
        ctx.heap.dec_rc(f_arr)?;

        // 3. PVecRoot, PMap (reduces values), PSet.
        let pvec = ctx
            .heap
            .alloc_pvec(&[Word::int(4), Word::int(5), Word::int(6)])?;
        assert_eq!(
            call_seq(&mut ctx, pvec, par_fold_op::MUL, 0).as_int(),
            Some(120)
        );
        let pmap = ctx.heap.alloc_pmap(&[
            (Word::int(1), Word::int(10)),
            (Word::int(2), Word::int(25)),
            (Word::int(3), Word::int(7)),
        ])?;
        assert_eq!(
            call_seq(&mut ctx, pmap, par_fold_op::ADD, 0).as_int(),
            Some(42)
        );
        let pset = ctx
            .heap
            .alloc_pset(&[Word::int(8), Word::int(2), Word::int(5)])?;
        assert_eq!(
            call_seq(&mut ctx, pset, par_fold_op::MAX, 0).as_int(),
            Some(8)
        );
        for w in [pvec, pmap, pset] {
            ctx.heap.dec_rc(w)?;
        }

        // 4. Range: inclusive, exclusive, empty, mul overflow, open fail-closed, bad policy.
        let rng = ctx.heap.alloc_range(1, 513, 1, false)?;
        for w in [1u32, 2, 4] {
            assert_eq!(
                call_seq(
                    &mut ctx,
                    rng,
                    par_fold_op::ADD,
                    mk_flags(0, par_fold_carrier::INT, false, w)
                )
                .as_int(),
                Some(512 * 513 / 2)
            );
        }
        assert_eq!(
            call_seq(&mut ctx, rng, par_fold_op::MIN, 0).as_int(),
            Some(1)
        );
        assert_eq!(
            call_seq(&mut ctx, rng, par_fold_op::MAX, 0).as_int(),
            Some(512)
        );
        assert_eq!(
            call_seq(&mut ctx, rng, par_fold_op::MUL, 0).as_atom(),
            Some(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_par_fold_seq_f64_exact(&mut ctx, rng, 0, EMPTY_ATOM, TYPE_ERR_ATOM).as_atom(),
            Some(TYPE_ERR_ATOM)
        );

        let rng_small = ctx.heap.alloc_range(1, 5, 1, true)?;
        assert_eq!(
            call_seq(&mut ctx, rng_small, par_fold_op::MUL, 0).as_int(),
            Some(120)
        );
        let rng_empty = ctx.heap.alloc_range(5, 1, 1, true)?;
        assert_eq!(
            call_seq(
                &mut ctx,
                rng_empty,
                par_fold_op::ADD,
                PAR_FOLD_FLAG_EMPTY_ATOM
            )
            .as_atom(),
            Some(EMPTY_ATOM)
        );
        let rng_open = ctx.heap.alloc_range_open(0, 1)?;
        assert_eq!(
            call_seq(&mut ctx, rng_open, par_fold_op::ADD, 0).as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        for w in [rng, rng_small, rng_empty, rng_open] {
            ctx.heap.dec_rc(w)?;
        }

        // 5. Unsupported ObjTag (Tuple) and non-heap scalar fail closed.
        let tup = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        assert_eq!(
            call_seq(&mut ctx, tup, par_fold_op::ADD, 0).as_atom(),
            Some(TYPE_ERR_ATOM)
        );
        ctx.heap.dec_rc(tup)?;
        assert_eq!(
            call_seq(&mut ctx, Word::int(7), par_fold_op::ADD, 0).as_atom(),
            Some(TYPE_ERR_ATOM)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
