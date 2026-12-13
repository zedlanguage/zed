//! Exhaustive W4 + W8 `ObjTag` & `Word` tag completeness regression tests:
//! `ObjTag::FlatI64`, `ObjTag::FlatF64`, `ObjTag::FlatMap`, `SmallString`, and `SmallBytes`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, compile_source_with_mode, format_word_canonical, format_word_surface,
    word_to_kernel,
};
use zed_intern::StringInterner;
use zed_rt::ffi_arena::{DLDataType, DLDevice, DlPackError, HeldTensorRegistry};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};

type Res<T> = Result<T, Box<dyn Error>>;

#[test]
fn surface_and_canonical_format_cover_flat_vecs_flat_map_and_small_words() -> Res<()> {
    let src = r#"
make_i64() -> [int] = [10, -20, 30];
make_f64() -> [f64] = [1.5, -2.25];
"#;
    let unit = compile_source_with_mode("w4_w8_tags", src, CompileConfig::default(), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let interner = StringInterner::new();

    // 1. FlatI64: previously fell through to `"<fn>"` in `format_word_surface`.
    let sym_i64 = unit.interner.get("make_i64").ok_or("missing make_i64")?;
    let flat_i64 = jit.call_by_name_owned(sym_i64, &mut ctx, &[])?;
    let flat_i64_tag = ctx.heap.inspect_obj_tag(flat_i64.as_ref(&ctx.heap)?)?;
    assert_eq!(flat_i64_tag, ObjTag::FlatI64);
    let pvec_i64 = ctx.heap.alloc_pvec_owned(&[
        &OwnedWord::int(10),
        &OwnedWord::int(-20),
        &OwnedWord::int(30),
    ])?;
    assert_eq!(
        format_word_surface(&ctx, flat_i64.as_ref(&ctx.heap)?, &interner),
        "[10, -20, 30]"
    );
    assert_eq!(
        format_word_surface(&ctx, flat_i64.as_ref(&ctx.heap)?, &interner),
        format_word_surface(&ctx, pvec_i64.as_ref(&ctx.heap)?, &interner)
    );
    assert_eq!(
        format_word_canonical(&ctx, flat_i64.as_ref(&ctx.heap)?),
        format_word_canonical(&ctx, pvec_i64.as_ref(&ctx.heap)?)
    );
    assert_eq!(
        word_to_kernel(&ctx, flat_i64.as_ref(&ctx.heap)?)?,
        word_to_kernel(&ctx, pvec_i64.as_ref(&ctx.heap)?)?
    );

    // 2. FlatF64: previously fell through to `"<fn>"` in `format_word_surface`.
    let sym_f64 = unit.interner.get("make_f64").ok_or("missing make_f64")?;
    let flat_f64 = jit.call_by_name_owned(sym_f64, &mut ctx, &[])?;
    let flat_f64_tag = ctx.heap.inspect_obj_tag(flat_f64.as_ref(&ctx.heap)?)?;
    assert_eq!(flat_f64_tag, ObjTag::FlatF64);
    let pvec_f64 = ctx
        .heap
        .alloc_pvec_owned(&[&OwnedWord::f64(1.5), &OwnedWord::f64(-2.25)])?;
    assert_eq!(
        format_word_surface(&ctx, flat_f64.as_ref(&ctx.heap)?, &interner),
        format_word_surface(&ctx, pvec_f64.as_ref(&ctx.heap)?, &interner)
    );
    assert_eq!(
        format_word_canonical(&ctx, flat_f64.as_ref(&ctx.heap)?),
        format_word_canonical(&ctx, pvec_f64.as_ref(&ctx.heap)?)
    );

    // 3. SmallString (<= 14 UTF-8 bytes) & SmallBytes (<= 14 raw bytes).
    let small_str = ctx.heap.alloc_rope_str_owned("hello")?;
    assert!(small_str.as_ref(&ctx.heap)?.as_word().is_small_str());
    assert_eq!(
        format_word_surface(&ctx, small_str.as_ref(&ctx.heap)?, &interner),
        "\"hello\""
    );
    assert_eq!(
        format_word_canonical(&ctx, small_str.as_ref(&ctx.heap)?),
        "str:\"hello\""
    );

    let small_bytes = ctx.heap.alloc_bytes_owned(&[0xDE, 0xAD, 0xBE, 0xEF])?;
    assert!(small_bytes.as_ref(&ctx.heap)?.as_word().is_small_bytes());
    assert_eq!(
        format_word_canonical(&ctx, small_bytes.as_ref(&ctx.heap)?),
        "bytes:[222,173,190,239]"
    );
    assert_eq!(
        format_word_surface(&ctx, small_bytes.as_ref(&ctx.heap)?, &interner),
        "Bytes(222, 173, 190, 239)"
    );

    // 4. FlatMap: verify canonical & surface formatting match PMap.
    let k1 = OwnedWord::int(1);
    let v1 = OwnedWord::int(100);
    let k2 = OwnedWord::int(2);
    let v2 = OwnedWord::int(200);
    let flat_map = ctx.heap.alloc_flat_map_owned(&[(&k1, &v1), (&k2, &v2)])?;
    assert_eq!(
        ctx.heap.inspect_obj_tag(flat_map.as_ref(&ctx.heap)?)?,
        ObjTag::FlatMap
    );
    assert_eq!(
        format_word_surface(&ctx, flat_map.as_ref(&ctx.heap)?, &interner),
        "Map((1, 100), (2, 200))"
    );
    assert_eq!(
        format_word_canonical(&ctx, flat_map.as_ref(&ctx.heap)?),
        "map:{int:1=>int:100,int:2=>int:200}"
    );

    ctx.heap.release(flat_i64)?;
    ctx.heap.release(pvec_i64)?;
    ctx.heap.release(flat_f64)?;
    ctx.heap.release(pvec_f64)?;
    ctx.heap.release(small_str)?;
    ctx.heap.release(small_bytes)?;
    ctx.heap.release(flat_map)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn dlpack_export_accepts_inline_small_bytes_tensors() -> Res<()> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut reg = HeldTensorRegistry::new();

    // 8-byte tensor (1 x i64) is stored inline as SmallBytes (<= 14 bytes).
    let raw = 42_i64.to_le_bytes();
    let small_tensor = ctx.heap.alloc_bytes_owned(&raw)?;
    assert!(small_tensor.as_ref(&ctx.heap)?.as_word().is_small_bytes());

    let capsule = reg.export_tensor(
        &mut ctx.heap,
        &small_tensor,
        7,
        DLDevice::CPU,
        DLDataType::I64,
        &[1],
        None,
        0,
    )?;
    assert_eq!(capsule.tensor.required_bytes, 8);
    assert_eq!(reg.active_for_holder(7), 1);
    reg.invoke_deleter(&mut ctx.heap, capsule.capsule_id)?;
    assert_eq!(reg.active_count(), 0);

    // Too-small inline SmallBytes returns BufferTooSmall (not NotHeapPtr).
    let tiny = ctx.heap.alloc_bytes_owned(&[1, 2])?;
    assert!(matches!(
        reg.export_tensor(
            &mut ctx.heap,
            &tiny,
            7,
            DLDevice::CPU,
            DLDataType::I64,
            &[1],
            None,
            0,
        ),
        Err(DlPackError::BufferTooSmall {
            needed: 8,
            actual: 2
        })
    ));

    ctx.heap.release(small_tensor)?;
    ctx.heap.release(tiny)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
