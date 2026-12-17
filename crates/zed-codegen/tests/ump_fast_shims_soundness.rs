//! Soundness, poisoned-heap oracle, and symbol-wiring tests for `UMP-1B-SHIMS`
//! (`crates/zed-codegen/src/rt_ump_fast.rs` and `rt_ump_fast_shims.rs`).

#![expect(
    clippy::undocumented_unsafe_blocks,
    reason = "Direct C-ABI tests of unsafe UMP-1B shims on controlled test heaps"
)]
#![expect(
    unsafe_code,
    reason = "directly testing C-ABI extern \"C\" UMP-1B-SHIMS runtime bridges"
)]
#![expect(
    clippy::expect_used,
    reason = "soundness test fixtures are pre-validated"
)]

use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::default_libcall_names;
use zed_codegen::abi_map::AtomTable;
use zed_codegen::rt_symbols;
use zed_codegen::rt_ump_fast::{
    declare_ump_rt_symbols, register_ump_rt_symbols, zed_jit_atom_wrap_reuse_unique_owned,
    zed_jit_drop_residual_unique_owned, zed_jit_record_make_reuse_unique_owned,
    zed_jit_record_take_unique_owned, zed_jit_tuple_reuse_unique_owned,
    zed_jit_tuple_take_unique_owned,
};
use zed_intern::Interner;
use zed_rt::abi::{zed_rt_assert_unique, zed_rt_drop_unique};
use zed_rt::{RtContext, Word, builtin_atom};

fn make_ctx() -> (RtContext, AtomTable) {
    let mut interner = Interner::new();
    (RtContext::new(256), AtomTable::from_interner(&mut interner))
}

fn heap_str(ctx: &mut RtContext, s: &str) -> Word {
    ctx.heap.alloc_rope_str(s).expect("alloc heap str")
}

fn call_tup_reuse(ctx: &mut RtContext, at: &AtomTable, old: Word, items: &[Word]) -> Word {
    unsafe {
        zed_jit_tuple_reuse_unique_owned(
            ctx,
            at,
            old.tag(),
            old.payload(),
            items.as_ptr(),
            items.len(),
        )
    }
}

fn call_rec_reuse(ctx: &mut RtContext, at: &AtomTable, old: Word, items: &[Word]) -> Word {
    unsafe {
        zed_jit_record_make_reuse_unique_owned(
            ctx,
            at,
            old.tag(),
            old.payload(),
            items.as_ptr(),
            items.len(),
        )
    }
}

fn call_atom_reuse(
    ctx: &mut RtContext,
    at: &AtomTable,
    old: Word,
    id: u32,
    items: &[Word],
) -> Word {
    unsafe {
        zed_jit_atom_wrap_reuse_unique_owned(
            ctx,
            at,
            old.tag(),
            old.payload(),
            id,
            items.as_ptr(),
            items.len(),
        )
    }
}

fn call_tup_take(ctx: &mut RtContext, at: &AtomTable, tup: Word, idx: usize) -> Word {
    unsafe { zed_jit_tuple_take_unique_owned(ctx, at, tup.tag(), tup.payload(), idx) }
}

fn call_rec_take(ctx: &mut RtContext, at: &AtomTable, rec: Word, fid: u32) -> Word {
    unsafe { zed_jit_record_take_unique_owned(ctx, at, rec.tag(), rec.payload(), fid) }
}

fn call_drop_res(ctx: &mut RtContext, agg: Word, mask: u64) {
    unsafe { zed_jit_drop_residual_unique_owned(ctx, agg.tag(), agg.payload(), mask) };
}

#[test]
fn ump_rt_symbols_declare_and_register_cleanly() {
    let mut builder = JITBuilder::new(default_libcall_names()).expect("jit builder");
    rt_symbols::register_rt_symbols(&mut builder);
    register_ump_rt_symbols(&mut builder);
    let mut module = JITModule::new(builder);
    let all = rt_symbols::declare_rt_symbols(&mut module).expect("declare all rt symbols");
    let direct = declare_ump_rt_symbols(&mut module).expect("declare ump symbols");
    assert_eq!(all.ump.drop_unique, direct.drop_unique);
    assert_eq!(all.ump.assert_unique, direct.assert_unique);
    assert_eq!(all.ump.tuple_reuse_unique, direct.tuple_reuse_unique);
    assert_eq!(
        all.ump.record_make_reuse_unique,
        direct.record_make_reuse_unique
    );
    assert_eq!(
        all.ump.atom_wrap_reuse_unique,
        direct.atom_wrap_reuse_unique
    );
    assert_eq!(all.ump.tuple_take_unique, direct.tuple_take_unique);
    assert_eq!(all.ump.record_take_unique, direct.record_take_unique);
    assert_eq!(all.ump.drop_residual_unique, direct.drop_residual_unique);
}

#[test]
fn tuple_reuse_unique_inplace_and_fallbacks_preserve_rc() {
    let (mut ctx, at) = make_ctx();
    ctx.heap.set_assert_unique_poison(true);

    let s1 = heap_str(&mut ctx, "alpha_heap_string_01");
    let s2 = heap_str(&mut ctx, "beta_heap_string_002");
    let tup = unsafe { ctx.heap.alloc_tuple_moving(&[s1, s2]).expect("alloc tup") };
    let old_addr = tup.payload();

    let s3 = heap_str(&mut ctx, "gamma_heap_string_03");
    unsafe { ctx.heap.inc_rc(s2).expect("inc s2") };
    let reused = call_tup_reuse(&mut ctx, &at, tup, &[s3, s2]);
    assert_eq!(reused.payload(), old_addr, "must reuse tuple in place");
    assert_eq!(
        unsafe { ctx.heap.tuple_items(reused).expect("items") },
        &[s3, s2]
    );

    let s4 = heap_str(&mut ctx, "delta_heap_string_04");
    let grown = call_tup_reuse(&mut ctx, &at, reused, &[Word::int(10), s4, Word::int(30)]);
    assert_ne!(grown.payload(), old_addr);
    assert_eq!(
        unsafe { ctx.heap.tuple_items(grown).expect("grown").len() },
        3
    );

    let empty = call_tup_reuse(&mut ctx, &at, Word::unit(), &[]);
    assert_eq!(
        unsafe { ctx.heap.tuple_items(empty).expect("empty").len() },
        0
    );

    unsafe {
        zed_rt_drop_unique(&raw mut ctx, grown);
        zed_rt_drop_unique(&raw mut ctx, empty);
    }
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn record_make_reuse_unique_inplace_unsorted_and_large_fallbacks() {
    let (mut ctx, at) = make_ctx();
    ctx.heap.set_assert_unique_poison(true);

    let v0 = heap_str(&mut ctx, "field_val_zero_00001");
    let v1 = heap_str(&mut ctx, "field_val_one_000002");
    let rec = unsafe {
        ctx.heap
            .alloc_record(&[(10, v0), (20, v1)])
            .expect("alloc rec")
    };
    unsafe {
        ctx.heap.dec_rc(v0).expect("dec v0");
        ctx.heap.dec_rc(v1).expect("dec v1");
    }
    let old_addr = rec.payload();

    let v2 = heap_str(&mut ctx, "field_val_two_000003");
    let reused = call_rec_reuse(
        &mut ctx,
        &at,
        rec,
        &[Word::atom(10), v2, Word::atom(20), Word::int(99)],
    );
    assert_eq!(reused.payload(), old_addr, "must reuse record in place");
    assert_eq!(unsafe { ctx.heap.record_get(reused, 10).expect("f10") }, v2);
    assert_eq!(
        unsafe { ctx.heap.record_get(reused, 20).expect("f20") },
        Word::int(99)
    );

    let rec2 = call_rec_reuse(
        &mut ctx,
        &at,
        reused,
        &[Word::atom(30), Word::int(3), Word::atom(5), Word::int(5)],
    );
    assert_eq!(
        unsafe { ctx.heap.record_get(rec2, 5).expect("f5") },
        Word::int(5)
    );
    assert_eq!(
        unsafe { ctx.heap.record_get(rec2, 30).expect("f30") },
        Word::int(3)
    );

    let mut big = Vec::new();
    for i in 0u32..18 {
        big.push(Word::atom(100 + i));
        big.push(Word::int(i64::from(i)));
    }
    let rec_big = call_rec_reuse(&mut ctx, &at, rec2, &big);
    assert_eq!(
        unsafe { ctx.heap.record_get(rec_big, 117).expect("f117") },
        Word::int(17)
    );

    let err1 = call_rec_reuse(&mut ctx, &at, rec_big, &[Word::int(1), Word::int(2)]);
    assert_eq!(err1, Word::atom(at.type_mismatch));
    let err2 = call_rec_reuse(
        &mut ctx,
        &at,
        Word::unit(),
        &[Word::atom(1), Word::int(2), Word::atom(3)],
    );
    assert_eq!(err2, Word::atom(at.type_mismatch));
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn atom_wrap_reuse_unique_inplace_and_fallbacks() {
    let (mut ctx, at) = make_ctx();
    ctx.heap.set_assert_unique_poison(true);

    let p1 = heap_str(&mut ctx, "atom_payload_one_001");
    let w1 = unsafe { ctx.heap.alloc_atom_payload(77, p1).expect("alloc atom") };
    unsafe { ctx.heap.dec_rc(p1).expect("dec p1") };
    let old_addr = w1.payload();

    let p2 = heap_str(&mut ctx, "atom_payload_two_002");
    let w2 = call_atom_reuse(&mut ctx, &at, w1, 88, &[p2]);
    assert_eq!(w2.payload(), old_addr, "must reuse AtomPayload in place");
    assert_eq!(
        unsafe { ctx.heap.atom_payload_parts(w2).expect("parts") },
        (88, p2)
    );

    let w3 = call_atom_reuse(&mut ctx, &at, w2, 99, &[Word::int(1), Word::int(2)]);
    assert_ne!(w3.payload(), old_addr);
    let w4 = call_atom_reuse(&mut ctx, &at, w3, 42, &[]);
    assert_eq!(w4, Word::atom(42));
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn dismantle_take_unique_and_drop_residual_unique_full_matrix() {
    let (mut ctx, at) = make_ctx();
    ctx.heap.set_assert_unique_poison(true);

    let a = heap_str(&mut ctx, "tuple_take_elem_0001");
    let b = heap_str(&mut ctx, "tuple_drop_elem_0002");
    let c_w = heap_str(&mut ctx, "tuple_take_elem_0003");
    let tup = unsafe { ctx.heap.alloc_tuple_moving(&[a, b, c_w]).expect("tup") };
    assert_eq!(call_tup_take(&mut ctx, &at, tup, 0), a);
    assert_eq!(
        unsafe { ctx.heap.tuple_get(tup, 0).expect("g0") },
        Word::unit()
    );
    assert_eq!(
        call_tup_take(&mut ctx, &at, tup, 9),
        Word::atom(at.out_of_bounds)
    );
    assert_eq!(call_tup_take(&mut ctx, &at, tup, 2), c_w);
    call_drop_res(&mut ctx, tup, 0b010);
    assert_eq!(ctx.heap.live_objects(), 2);
    unsafe {
        zed_rt_drop_unique(&raw mut ctx, a);
        zed_rt_drop_unique(&raw mut ctx, c_w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Small <= 8 record linear scan take + residual drop.
    let s_val = heap_str(&mut ctx, "small_rec_val_000001");
    let small_rec = unsafe {
        ctx.heap
            .alloc_record(&[(1, s_val), (2, Word::int(2))])
            .expect("small rec")
    };
    unsafe { ctx.heap.dec_rc(s_val).expect("dec s_val") };
    assert_eq!(call_rec_take(&mut ctx, &at, small_rec, 1), s_val);
    call_drop_res(&mut ctx, small_rec, 0b10);
    unsafe { zed_rt_drop_unique(&raw mut ctx, s_val) };

    // Large > 8 record binary-search take + residual drop.
    let mut big_fields = Vec::new();
    for i in 0u32..10 {
        big_fields.push((
            i * 10,
            heap_str(&mut ctx, &format!("record_field_val_{i:04}")),
        ));
    }
    let rec = unsafe { ctx.heap.alloc_record(&big_fields).expect("big rec") };
    for &(_, w) in &big_fields {
        unsafe { ctx.heap.dec_rc(w).expect("dec tmp") };
    }
    let taken_70 = call_rec_take(&mut ctx, &at, rec, 70);
    assert_eq!(taken_70, big_fields[7].1);
    assert_eq!(
        call_rec_take(&mut ctx, &at, rec, 999),
        Word::atom(at.type_mismatch)
    );
    call_drop_res(&mut ctx, rec, ((1u64 << 10) - 1) & !(1u64 << 7));
    assert_eq!(ctx.heap.live_objects(), 1);
    unsafe { zed_rt_drop_unique(&raw mut ctx, taken_70) };

    let ap_val = heap_str(&mut ctx, "atom_residual_pay_01");
    let ap = unsafe { ctx.heap.alloc_atom_payload(55, ap_val).expect("ap") };
    unsafe { ctx.heap.dec_rc(ap_val).expect("dec ap_val") };
    call_drop_res(&mut ctx, ap, 1);

    let arr = unsafe { ctx.heap.alloc_array(&[Word::int(1)]).expect("arr") };
    assert_eq!(
        call_tup_take(&mut ctx, &at, arr, 0),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(
        call_rec_take(&mut ctx, &at, arr, 1),
        Word::atom(at.type_mismatch)
    );
    let bare = Word::atom(7);
    assert_eq!(call_tup_take(&mut ctx, &at, bare, 0), bare);
    assert_eq!(call_rec_take(&mut ctx, &at, bare, 0), bare);
    assert_eq!(
        call_tup_take(&mut ctx, &at, Word::int(5), 0),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(
        call_rec_take(&mut ctx, &at, Word::int(5), 0),
        Word::atom(at.type_mismatch)
    );
    call_drop_res(&mut ctx, Word::int(5), 0);
    call_drop_res(&mut ctx, arr, 1);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn null_pointers_and_poisoned_heap_rc2_and_atomic_trip_deterministically() {
    let (mut ctx, at) = make_ctx();
    ctx.heap.set_assert_unique_poison(true);

    let u = Word::unit();
    unsafe {
        assert_eq!(
            zed_jit_tuple_reuse_unique_owned(
                std::ptr::null_mut(),
                &raw const at,
                u.tag(),
                u.payload(),
                std::ptr::null(),
                0
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_record_make_reuse_unique_owned(
                std::ptr::null_mut(),
                &raw const at,
                u.tag(),
                u.payload(),
                std::ptr::null(),
                0
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_atom_wrap_reuse_unique_owned(
                std::ptr::null_mut(),
                &raw const at,
                u.tag(),
                u.payload(),
                1,
                std::ptr::null(),
                0
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_tuple_take_unique_owned(
                std::ptr::null_mut(),
                &raw const at,
                u.tag(),
                u.payload(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_record_take_unique_owned(
                std::ptr::null_mut(),
                &raw const at,
                u.tag(),
                u.payload(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        zed_jit_drop_residual_unique_owned(std::ptr::null_mut(), u.tag(), u.payload(), 0);
        assert_eq!(
            zed_jit_tuple_reuse_unique_owned(
                &raw mut ctx,
                &raw const at,
                u.tag(),
                u.payload(),
                std::ptr::null(),
                1
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_record_make_reuse_unique_owned(
                &raw mut ctx,
                &raw const at,
                u.tag(),
                u.payload(),
                std::ptr::null(),
                2
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_atom_wrap_reuse_unique_owned(
                &raw mut ctx,
                &raw const at,
                u.tag(),
                u.payload(),
                1,
                std::ptr::null(),
                1
            ),
            Word::atom(at.type_mismatch)
        );
    }
    assert_eq!(ctx.heap.unique_poison_trips(), 0);

    let tup = unsafe {
        ctx.heap
            .alloc_tuple(&[Word::int(1), Word::int(2)])
            .expect("tup")
    };
    let rec = unsafe { ctx.heap.alloc_record(&[(1, Word::int(10))]).expect("rec") };
    let ap = unsafe { ctx.heap.alloc_atom_payload(9, Word::int(5)).expect("ap") };
    unsafe {
        ctx.heap.inc_rc(tup).expect("rc=2 tup");
        ctx.heap.inc_rc(rec).expect("rc=2 rec");
        ctx.heap.inc_rc(ap).expect("rc=2 ap");
    }

    assert_eq!(unsafe { zed_rt_assert_unique(&raw mut ctx, tup) }, 0);
    assert_eq!(
        call_tup_take(&mut ctx, &at, tup, 0),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(
        call_rec_take(&mut ctx, &at, rec, 1),
        Word::atom(at.type_mismatch)
    );
    call_drop_res(&mut ctx, tup, 0b11);
    assert_eq!(
        call_tup_reuse(&mut ctx, &at, tup, &[Word::int(7)]),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(
        call_rec_reuse(&mut ctx, &at, rec, &[Word::atom(1), Word::int(2)]),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(
        call_atom_reuse(&mut ctx, &at, ap, 9, &[Word::int(7)]),
        Word::atom(at.type_mismatch)
    );
    assert_eq!(ctx.heap.unique_poison_trips(), 7);

    unsafe {
        ctx.heap.promote_rc_atomic(tup).expect("atomic tup");
        assert_eq!(zed_rt_assert_unique(&raw mut ctx, tup), 0);
    }
    call_drop_res(&mut ctx, tup, 0b11);
    assert_eq!(ctx.heap.unique_poison_trips(), 9);
    unsafe {
        ctx.heap.dec_rc_atomic(tup).expect("dec atomic tup");
        ctx.heap.dec_rc(rec).expect("dec rec");
        ctx.heap.dec_rc(ap).expect("dec ap");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
