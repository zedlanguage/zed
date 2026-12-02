//! Direct unit coverage for `R3-02b2` C-ABI runtime shims (`rt_join_seq`,
//! `rt_join_seq_ops`, `rt_join_scan`, `rt_join_scan_par`, `rt_join_ops`,
//! `rt_join_nway`) and `abi_map` `UnboxedF32` lowering helpers.

use std::ptr::{null, null_mut};

use cranelift_codegen::Context;
use cranelift_codegen::ir::{AbiParam, InstBuilder, Signature, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_intern::Interner;
use zed_rt::{CANON_NAN_BITS, RtContext, Word, builtin_atom};

use crate::abi_map::{AtomTable, SsaVal, ValRepr, convert_repr};
use crate::rt_join_scan::{ieee_max_f64, ieee_min_f64};
use crate::rt_join_seq::{
    extract_seq_words, extract_sorted_kv, invoke_closure_borrowed, zed_jit_seq_concat_owned,
    zed_jit_seq_make_owned, zed_jit_seq_ordered_values_owned, zed_jit_seq_range_summary_owned,
    zed_jit_seq_slice_owned,
};
use crate::rt_join_seq_ops::{
    zed_jit_seq_chunk_by_owned, zed_jit_seq_slice_by_key_owned, zed_jit_seq_sort_owned,
};

pub(super) fn make_ctx_and_atoms() -> (RtContext, AtomTable) {
    let mut interner = Interner::new();
    let at = AtomTable::from_interner(&mut interner);
    (RtContext::default(), at)
}

#[test]
fn abi_map_unboxed_f32_block_types_and_demote() -> Result<(), Box<dyn std::error::Error>> {
    let mut bt = Vec::new();
    ValRepr::UnboxedF32.push_block_types(&mut bt);
    assert_eq!(bt, vec![types::F32]);

    let isa = crate::host_isa(crate::OptLevel::Fast)?;
    let mut sig = Signature::new(CallConv::SystemV);
    sig.params.push(AbiParam::new(types::F64));
    sig.returns.push(AbiParam::new(types::F32));
    let mut ctx = Context::new();
    ctx.func.signature = sig;
    let mut fbc = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fbc);
    let blk = builder.create_block();
    builder.append_block_params_for_function_params(blk);
    builder.switch_to_block(blk);
    builder.seal_block(blk);
    let p0 = builder.block_params(blk)[0];
    let converted = convert_repr(&mut builder, SsaVal::F64(p0), ValRepr::UnboxedF32);
    let SsaVal::F32(f32_val) = converted else {
        return Err("expected SsaVal::F32".into());
    };
    builder.ins().return_(&[f32_val]);
    builder.finalize(isa.frontend_config());

    // Cover SsaVal::unpack missing-value error paths across all ValReprs.
    for repr in [
        ValRepr::UnboxedBool,
        ValRepr::UnboxedI64,
        ValRepr::UnboxedF32,
        ValRepr::UnboxedF64,
        ValRepr::UnboxedAtom,
        ValRepr::BoxedWord,
    ] {
        let mut pos = 0usize;
        assert!(SsaVal::from_slice(repr, &[], &mut pos).is_err());
    }
    let mut pos1 = 0usize;
    assert!(SsaVal::from_slice(ValRepr::BoxedWord, &[p0], &mut pos1).is_err());
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "test closure trampoline returning a failure atom"
)]
pub(super) unsafe extern "C" fn tramp_boom(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const Word,
    argc: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `argc` owned argument words.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args_ptr.is_null()
        {
            for &w in std::slice::from_raw_parts(args_ptr, argc) {
                let _ = c.heap.dec_rc(w);
            }
        }
        Word::atom(999)
    }
}

#[expect(
    unsafe_code,
    reason = "test 2-arg closure trampoline returning its first argument"
)]
pub(super) unsafe extern "C" fn tramp_first_arg(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const Word,
    argc: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `argc` owned argument words.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args_ptr.is_null()
            && argc >= 1
        {
            let slice = std::slice::from_raw_parts(args_ptr, argc);
            let out = slice[0];
            for &w in &slice[1..] {
                let _ = c.heap.dec_rc(w);
            }
            return out;
        }
        Word::unit()
    }
}

#[expect(
    unsafe_code,
    reason = "test 2-arg predicate trampoline returning Bool(true)"
)]
pub(super) unsafe extern "C" fn tramp_true(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const Word,
    argc: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `argc` owned argument words.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args_ptr.is_null()
        {
            for &w in std::slice::from_raw_parts(args_ptr, argc) {
                let _ = c.heap.dec_rc(w);
            }
        }
        Word::bool(true)
    }
}

#[expect(
    unsafe_code,
    reason = "test 2-arg closure trampoline succeeding when a==0.0 else returning atom"
)]
pub(super) unsafe extern "C" fn tramp_boom_after_zero(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const Word,
    argc: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `argc` owned argument words.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args_ptr.is_null()
            && argc >= 2
        {
            let slice = std::slice::from_raw_parts(args_ptr, argc);
            let a = slice[0].as_f64().unwrap_or(1.0);
            let b = slice[1].as_f64().unwrap_or(0.0);
            for &w in slice {
                let _ = c.heap.dec_rc(w);
            }
            return if a == 0.0 {
                Word::f64(a + b)
            } else {
                Word::atom(999)
            };
        }
        Word::atom(999)
    }
}

#[expect(
    unsafe_code,
    reason = "test 2-arg closure trampoline succeeding when b==2.0 else returning atom"
)]
pub(super) unsafe extern "C" fn tramp_boom_on_three(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const Word,
    argc: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `argc` owned argument words.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args_ptr.is_null()
            && argc >= 2
        {
            let slice = std::slice::from_raw_parts(args_ptr, argc);
            let a = slice[0].as_f64().unwrap_or(0.0);
            let b = slice[1].as_f64().unwrap_or(0.0);
            for &w in slice {
                let _ = c.heap.dec_rc(w);
            }
            return if b == 2.0 {
                Word::f64(a + b)
            } else {
                Word::atom(999)
            };
        }
        Word::atom(999)
    }
}

#[test]
fn ieee_min_and_max_f64_cover_nan_signed_zero_and_ordering() {
    let nan = f64::from_bits(CANON_NAN_BITS);
    assert_eq!(ieee_min_f64(nan, 1.0).to_bits(), CANON_NAN_BITS);
    assert_eq!(ieee_min_f64(1.0, nan).to_bits(), CANON_NAN_BITS);
    assert_eq!(ieee_min_f64(-0.0, 0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(ieee_min_f64(0.0, -0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(ieee_min_f64(0.0, 0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(ieee_min_f64(5.0, 2.0), 2.0);
    assert_eq!(ieee_min_f64(2.0, 5.0), 2.0);

    assert_eq!(ieee_max_f64(nan, 1.0).to_bits(), CANON_NAN_BITS);
    assert_eq!(ieee_max_f64(1.0, nan).to_bits(), CANON_NAN_BITS);
    assert_eq!(ieee_max_f64(-0.0, 0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(ieee_max_f64(0.0, -0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(ieee_max_f64(-0.0, -0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(ieee_max_f64(2.0, 5.0), 5.0);
    assert_eq!(ieee_max_f64(5.0, 2.0), 5.0);
}

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI rt_join_seq and rt_join_seq_ops shims"
)]
#[test]
fn rt_join_seq_and_ops_error_and_edge_branches() -> Result<(), Box<dyn std::error::Error>> {
    let (mut ctx, at) = make_ctx_and_atoms();
    let boom = Word::atom(999);

    // SAFETY: Direct unit tests on C-ABI shims with valid `ctx`/`at` or intentional null guards.
    unsafe {
        // Null ctx guards across seq shims.
        assert_eq!(
            zed_jit_seq_make_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_concat_owned(null_mut(), &raw const at, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_slice_owned(null_mut(), &raw const at, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(null_mut(), &raw const at, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_ordered_values_owned(null_mut(), &raw const at, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_sort_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_chunk_by_owned(null_mut(), &raw const at, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // Closure invocation type mismatch on non-closure.
        assert_eq!(
            invoke_closure_borrowed(&mut ctx, &at, Word::int(1), &[]),
            Word::atom(at.type_mismatch)
        );

        // extract_seq_words & extract_sorted_kv across Array, PSet, finite/empty/open/stepped Range, scalar.
        let arr = ctx.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let pset = ctx.heap.alloc_pset(&[Word::int(3), Word::int(1)])?;
        let r_excl = ctx.heap.alloc_range(1, 4, 1, false)?;
        let r_incl = ctx.heap.alloc_range(1, 3, 1, true)?;
        let r_empty = ctx.heap.alloc_range(5, 2, 1, false)?;
        let r_open = ctx.heap.alloc_range_open(0, 1)?;
        let r_neg = ctx.heap.alloc_range(-3, -1, 1, false)?;
        let bytes = ctx.heap.alloc_bytes(&[9, 8, 7])?;
        let seq = ctx.heap.alloc_pam_seq(&[Word::int(10), Word::int(20)])?;
        let tup = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let f_bad = ctx
            .heap
            .alloc_pam_seq(&[Word::f64(1.0), Word::bool(true)])?;
        let i_bad = ctx.heap.alloc_pam_seq(&[Word::int(1), Word::bool(true)])?;

        assert_eq!(extract_seq_words(&ctx, arr).map(|v| v.len()), Some(2));
        assert_eq!(extract_seq_words(&ctx, pset).map(|v| v.len()), Some(2));
        assert_eq!(extract_seq_words(&ctx, r_excl).map(|v| v.len()), Some(3));
        assert_eq!(extract_seq_words(&ctx, r_incl).map(|v| v.len()), Some(3));
        assert_eq!(extract_seq_words(&ctx, r_empty).map(|v| v.len()), Some(0));
        assert!(extract_seq_words(&ctx, r_open).is_none());
        assert!(extract_seq_words(&ctx, Word::int(5)).is_none());
        assert_eq!(extract_sorted_kv(&ctx, pset).map(|v| v.len()), Some(2));
        assert_eq!(extract_sorted_kv(&ctx, r_excl).map(|v| v.len()), Some(3));
        assert!(extract_sorted_kv(&ctx, Word::int(5)).is_none());

        // Concat atom / non-seq lhs / non-seq rhs (with tmp lhs cleanup).
        assert_eq!(
            zed_jit_seq_concat_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                seq.tag(),
                seq.payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_concat_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                seq.tag(),
                seq.payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_concat_owned(
                &raw mut ctx,
                &raw const at,
                arr.tag(),
                arr.payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        // Slice atom, bad tag, OOB bounds, negative/open Range bounds, Bytes, Range, Tuple.
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                0,
                0,
                0,
                0
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                0,
                0,
                0,
                0
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                seq.tag(),
                seq.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.out_of_bounds)
        );
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                bytes.tag(),
                bytes.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.out_of_bounds)
        );
        let sl_open = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            seq.tag(),
            seq.payload_bits(),
            r_open.tag(),
            r_open.payload_bits(),
            Word::unit().tag(),
            Word::unit().payload_bits(),
        );
        assert!(ctx.heap.pam_seq_len(sl_open).is_ok());
        ctx.heap.dec_rc(sl_open)?;
        let sl_neg = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            seq.tag(),
            seq.payload_bits(),
            r_neg.tag(),
            r_neg.payload_bits(),
            Word::unit().tag(),
            Word::unit().payload_bits(),
        );
        assert_eq!(ctx.heap.pam_seq_len(sl_neg)?, 0);
        ctx.heap.dec_rc(sl_neg)?;
        let sl_tup = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            tup.tag(),
            tup.payload_bits(),
            Word::int(0).tag(),
            Word::int(0).payload_bits(),
            Word::int(1).tag(),
            Word::int(1).payload_bits(),
        );
        assert_eq!(ctx.heap.pam_seq_len(sl_tup)?, 1);
        ctx.heap.dec_rc(sl_tup)?;
        assert_eq!(
            zed_jit_seq_slice_owned(
                &raw mut ctx,
                &raw const at,
                tup.tag(),
                tup.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.out_of_bounds)
        );
        let rsl_p = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            r_open.tag(),
            r_open.payload_bits(),
            Word::int(0).tag(),
            Word::int(0).payload_bits(),
            Word::int(1).tag(),
            Word::int(1).payload_bits(),
        );
        ctx.heap.dec_rc(rsl_p)?;
        let rsl_open = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            r_excl.tag(),
            r_excl.payload_bits(),
            r_open.tag(),
            r_open.payload_bits(),
            Word::unit().tag(),
            Word::unit().payload_bits(),
        );
        ctx.heap.dec_rc(rsl_open)?;
        let rsl_ex = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            r_excl.tag(),
            r_excl.payload_bits(),
            r_excl.tag(),
            r_excl.payload_bits(),
            Word::unit().tag(),
            Word::unit().payload_bits(),
        );
        ctx.heap.dec_rc(rsl_ex)?;
        let rsl_pos = zed_jit_seq_slice_owned(
            &raw mut ctx,
            &raw const at,
            r_excl.tag(),
            r_excl.payload_bits(),
            Word::int(0).tag(),
            Word::int(0).payload_bits(),
            Word::int(1).tag(),
            Word::int(1).payload_bits(),
        );
        ctx.heap.dec_rc(rsl_pos)?;

        // RangeSummary atom, bad bounds, bad type, float/int mixed type mismatch, empty slice, atom elem.
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                0,
                0,
                0,
                0
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                seq.tag(),
                seq.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.out_of_bounds)
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                tup.tag(),
                tup.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.out_of_bounds)
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                f_bad.tag(),
                f_bad.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(2).tag(),
                Word::int(2).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                i_bad.tag(),
                i_bad.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(2).tag(),
                Word::int(2).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        let atom_seq = ctx.heap.alloc_pam_seq(&[boom])?;
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                atom_seq.tag(),
                atom_seq.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_range_summary_owned(
                &raw mut ctx,
                &raw const at,
                tup.tag(),
                tup.payload_bits(),
                Word::int(2).tag(),
                Word::int(2).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::int(0)
        );

        // OrderedValues atom, PamSeq fast path, non-seq type mismatch.
        assert_eq!(
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits()
            ),
            boom
        );
        let ov_fast = zed_jit_seq_ordered_values_owned(
            &raw mut ctx,
            &raw const at,
            seq.tag(),
            seq.payload_bits(),
        );
        assert_eq!(ov_fast, seq);
        ctx.heap.dec_rc(ov_fast)?;
        assert_eq!(
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        // SeqSort / ChunkBy / SliceByKey arity, atom, bad-type, empty, open bounds.
        assert_eq!(
            zed_jit_seq_sort_owned(&raw mut ctx, &raw const at, [seq].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(4), boom].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), Word::int(0)].as_ptr(),
                2
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_sort_owned(&raw mut ctx, &raw const at, [seq, Word::int(4)].as_ptr(), 2),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_seq_sort_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), Word::int(2)].as_ptr(),
                2
            ),
            Word::atom(at.type_mismatch)
        );

        assert_eq!(
            zed_jit_seq_chunk_by_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_chunk_by_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        assert_eq!(
            zed_jit_seq_slice_by_key_owned(&raw mut ctx, &raw const at, [seq].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [boom, Word::int(0), Word::int(0), Word::int(1)].as_ptr(),
                4
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(4), Word::int(1)].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), Word::int(0), Word::int(0), Word::int(1)].as_ptr(),
                4
            ),
            Word::atom(at.type_mismatch)
        );
        let empty_s = ctx.heap.alloc_pam_seq(&[])?;
        let sbk_empty = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [empty_s, Word::int(0), Word::int(0), Word::int(1)].as_ptr(),
            4,
        );
        assert_eq!(ctx.heap.pam_seq_len(sbk_empty)?, 0);
        ctx.heap.dec_rc(sbk_empty)?;
        let sbk_open = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [seq, Word::int(4), r_open].as_ptr(),
            3,
        );
        assert_eq!(ctx.heap.pam_seq_len(sbk_open)?, 2);
        ctx.heap.dec_rc(sbk_open)?;
        let sbk_desc_open = zed_jit_seq_slice_by_key_owned(
            &raw mut ctx,
            &raw const at,
            [seq, Word::int(1 | 4), r_open].as_ptr(),
            3,
        );
        ctx.heap.dec_rc(sbk_desc_open)?;

        // Malformed bound_slice arity combinations must return #arityMismatch without panicking.
        // 1) has_kf (flag 2) with 3 args -> rest has 1 elem (key_fn only), bound_slice is empty.
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(2), Word::unit()].as_ptr(),
                3,
            ),
            Word::atom(at.arity_mismatch)
        );
        // 2) !is_range (flag 0) with 3 args -> bound_slice has 1 elem instead of 2 (lo, hi).
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(0), Word::int(10)].as_ptr(),
                3,
            ),
            Word::atom(at.arity_mismatch)
        );
        // 3) is_range (flag 4) with 4 args -> bound_slice has 2 elems instead of 1 (range).
        assert_eq!(
            zed_jit_seq_slice_by_key_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(4), r_excl, Word::int(10)].as_ptr(),
                4,
            ),
            Word::atom(at.arity_mismatch)
        );

        for w in [
            arr, pset, r_excl, r_incl, r_empty, r_open, r_neg, bytes, seq, tup, f_bad, i_bad,
            atom_seq, empty_s,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
