use super::*;
use zed_num::Int;
use zed_rt::{RtContext, Word, builtin_atom, par_fold_op};

use crate::abi_map::AtomTable;

fn test_atoms() -> AtomTable {
    AtomTable {
        div_by_zero: builtin_atom::DIV_BY_ZERO,
        out_of_bounds: builtin_atom::OUT_OF_BOUNDS,
        not_found: builtin_atom::NOT_FOUND,
        empty: 901,
        type_mismatch: builtin_atom::TYPE_MISMATCH,
        alloc_failed: builtin_atom::ALLOC_FAILED,
        int_overflow: builtin_atom::INT_OVERFLOW,
        ..AtomTable::default()
    }
}

#[test]
#[expect(unsafe_code, reason = "unit test exercises C-ABI BigInt ParFold shim")]
fn rt_par_fold_bigint_covers_all_ops_empty_and_error_paths() {
    let atoms = test_atoms();
    let atoms_ptr: *const AtomTable = &atoms;
    let mut rt = RtContext::new(64);
    let ctx_ptr: *mut RtContext = &mut rt;

    // SAFETY: `rt` is exclusively owned for the entire test and all words belong to `rt.heap`.
    unsafe {
        // 1. Null context fails closed with TYPE_MISMATCH.
        let null_res = zed_jit_par_fold_bigint_fallback(
            std::ptr::null_mut(),
            atoms_ptr,
            0,
            0,
            par_fold_op::ADD,
            0,
        );
        assert_eq!(null_res, Word::atom(builtin_atom::TYPE_MISMATCH));

        // 2. Non-sequence input fails closed with type_mismatch.
        let scalar = Word::int(7);
        let non_seq = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            scalar.tag(),
            scalar.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(non_seq, Word::atom(atoms.type_mismatch));

        // 3. Fast empty paths: Array, PamSeq, Range + all ops + empty_returns_atom=0/1.
        let empty_arr = (*ctx_ptr).heap.alloc_array(&[]).expect("empty arr");
        let empty_pam = (*ctx_ptr).heap.alloc_pam_seq(&[]).expect("empty pam");
        let empty_rng = (*ctx_ptr)
            .heap
            .alloc_range(5, 5, 1, false)
            .expect("empty range");

        for (coll, expected_empty) in [(empty_arr, true), (empty_pam, true), (empty_rng, true)] {
            assert_eq!(is_fast_empty_coll(&*ctx_ptr, coll), expected_empty);
            let r_atom = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                coll.tag(),
                coll.payload_bits(),
                par_fold_op::ADD,
                1,
            );
            assert_eq!(r_atom, Word::atom(atoms.empty));
        }

        for (op, expected) in [
            (par_fold_op::ADD, Word::int(0)),
            (par_fold_op::BIT_OR, Word::int(0)),
            (par_fold_op::BIT_XOR, Word::int(0)),
            (par_fold_op::MUL, Word::int(1)),
            (par_fold_op::BIT_AND, Word::int(-1)),
            (par_fold_op::MIN, Word::atom(atoms.empty)),
            (par_fold_op::MAX, Word::atom(atoms.empty)),
            (99, Word::atom(atoms.type_mismatch)),
        ] {
            let out = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                empty_arr.tag(),
                empty_arr.payload_bits(),
                op,
                0,
            );
            assert_eq!(out, expected, "empty op={op}");
        }

        // 4. Empty Set hits post-extract `words.is_empty()` branch (not fast-empty).
        let empty_set = (*ctx_ptr).heap.alloc_pset(&[]).expect("empty set");
        assert!(!is_fast_empty_coll(&*ctx_ptr, empty_set));
        let r_set = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            empty_set.tag(),
            empty_set.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(r_set, Word::int(0));

        // 5. Non-int element in array fails closed with type_mismatch.
        let bad_arr = (*ctx_ptr)
            .heap
            .alloc_array(&[Word::bool(true)])
            .expect("bad arr");
        let r_bad = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            bad_arr.tag(),
            bad_arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(r_bad, Word::atom(atoms.type_mismatch));

        // 6. Non-empty BigInt array across ALL 7 valid ops + unknown op 99.
        let big_a = Int::pow2(80);
        let big_b = Int::pow2(81);
        let w_a = int_to_word_with_atom(&mut *ctx_ptr, &big_a, builtin_atom::ALLOC_FAILED);
        let w_b = int_to_word_with_atom(&mut *ctx_ptr, &big_b, builtin_atom::ALLOC_FAILED);
        let big_arr = (*ctx_ptr).heap.alloc_array(&[w_a, w_b]).expect("big arr");

        for op in [
            par_fold_op::ADD,
            par_fold_op::MUL,
            par_fold_op::MIN,
            par_fold_op::MAX,
            par_fold_op::BIT_AND,
            par_fold_op::BIT_OR,
            par_fold_op::BIT_XOR,
        ] {
            let out = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                big_arr.tag(),
                big_arr.payload_bits(),
                op,
                0,
            );
            assert!(
                word_to_int(&*ctx_ptr, out).is_some(),
                "op={op} should return Int word"
            );
            let _ = (*ctx_ptr).heap.dec_rc(out);
        }

        let r_inv = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            big_arr.tag(),
            big_arr.payload_bits(),
            99,
            0,
        );
        assert_eq!(r_inv, Word::atom(atoms.type_mismatch));

        for w in [
            empty_arr, empty_pam, empty_rng, empty_set, bad_arr, big_arr, w_a, w_b,
        ] {
            let _ = (*ctx_ptr).heap.dec_rc(w);
        }
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
#[expect(unsafe_code, reason = "unit test exercises pooled BigInt ParFold shim")]
fn rt_par_fold_bigint_pooled_and_serial_super_quantum_parity() {
    let atoms = test_atoms();
    let atoms_ptr: *const AtomTable = &atoms;
    let mut rt = RtContext::new(64);
    rt.set_par_fold_workers(Some(2));
    let ctx_ptr: *mut RtContext = &mut rt;

    let n = 8_200i64;
    let words: Vec<Word> = (1..=n).map(Word::int).collect();
    // SAFETY: `rt` is exclusively owned and `words` holds only scalar integer words.
    unsafe {
        let arr = (*ctx_ptr).heap.alloc_array(&words).expect("8200 arr");
        let pooled = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            arr.tag(),
            arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        let serial = zed_jit_fold_bigint_fallback_serial(
            ctx_ptr,
            atoms_ptr,
            arr.tag(),
            arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        let expected = Word::int(n * (n + 1) / 2);
        assert_eq!(pooled, expected);
        assert_eq!(serial, expected);
        let _ = (*ctx_ptr).heap.dec_rc(arr);
    }
    assert_eq!(rt.heap.live_objects(), 0);
}
