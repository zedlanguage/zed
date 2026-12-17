//! Unit tests for SIMD (`I8X16`) and SWAR (`I64`) byte-scan and vector-copy lowering.

#![forbid(unsafe_code)]

#[expect(
    clippy::panic,
    reason = "test helper unwraps setup Result without per-call ? branches"
)]
fn ok<T, E: std::fmt::Display>(r: Result<T, E>) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("unexpected test error: {e}"),
    }
}

use cranelift_codegen::Context;
use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::{
    ByteScanPred, emit_simd_byte_scan, emit_simd_copy_bytes, emit_swar_byte_scan,
    scan_first_special_ref,
};

fn build_host_isa() -> std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa> {
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "speed")
        .expect("set opt_level");
    let isa_builder = cranelift_native::builder().expect("host ISA builder");
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .expect("finish host ISA")
}

fn compile_scan_fn(pred: ByteScanPred, use_simd: bool) -> (String, usize) {
    let isa = build_host_isa();
    let mut ctx = Context::new();
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.returns.push(AbiParam::new(types::I64));

    let mut fb_ctx = FunctionBuilderContext::new();
    let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = fb.create_block();
    fb.append_block_params_for_function_params(entry);
    fb.switch_to_block(entry);
    fb.seal_block(entry);
    let params = fb.block_params(entry).to_vec();
    let res = if use_simd {
        emit_simd_byte_scan(&mut fb, params[0], params[1], params[2], pred)
    } else {
        emit_swar_byte_scan(&mut fb, params[0], params[1], params[2], pred)
    };
    fb.ins().return_(&[res]);
    fb.finalize(isa.frontend_config());

    let ir_text = ctx.func.display().to_string();
    let compiled = ctx
        .compile(&*isa, &mut Default::default())
        .expect("compile");
    (ir_text, compiled.code_buffer().len())
}

#[test]
fn simd_and_swar_scan_emit_verified_host_code_for_all_predicates() {
    let preds = [
        ByteScanPred::JsonPlain,
        ByteScanPred::AsciiPrintable,
        ByteScanPred::NotByte(b','),
        ByteScanPred::NotAny3(b',', b'"', b'\n'),
    ];
    for pred in preds {
        let (simd_ir, simd_bytes) = compile_scan_fn(pred, true);
        assert!(
            simd_ir.contains("i8x16"),
            "expected SIMD I8X16 IR: {pred:?}"
        );
        assert!(
            simd_ir.contains("vhigh_bits"),
            "expected vhigh_bits IR: {pred:?}"
        );
        assert!(simd_bytes > 0, "empty SIMD machine code for {pred:?}");

        let (swar_ir, swar_bytes) = compile_scan_fn(pred, false);
        assert!(swar_ir.contains("ctz"), "expected SWAR ctz IR: {pred:?}");
        assert!(swar_bytes > 0, "empty SWAR machine code for {pred:?}");
    }
}

#[test]
fn simd_copy_bytes_emits_verified_host_code() {
    let isa = build_host_isa();
    let mut ctx = Context::new();
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.params.push(AbiParam::new(types::I64));

    let mut fb_ctx = FunctionBuilderContext::new();
    let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = fb.create_block();
    fb.append_block_params_for_function_params(entry);
    fb.switch_to_block(entry);
    fb.seal_block(entry);
    let params = fb.block_params(entry).to_vec();
    emit_simd_copy_bytes(&mut fb, params[0], params[1], params[2]);
    fb.ins().return_(&[]);
    fb.finalize(isa.frontend_config());

    let ir_text = ctx.func.display().to_string();
    assert!(ir_text.contains("load.i8x16"));
    let compiled = ctx
        .compile(&*isa, &mut Default::default())
        .expect("compile");
    assert!(!compiled.code_buffer().is_empty());
}

#[test]
fn scan_first_special_ref_handles_all_predicates_and_boundaries() {
    let sample = b"hello world 0123456789 \"escaped\" \\ \x1f \x7f \x80 end";
    assert_eq!(
        scan_first_special_ref(sample, 0, ByteScanPred::JsonPlain),
        23
    );
    assert_eq!(
        scan_first_special_ref(sample, 24, ByteScanPred::JsonPlain),
        31
    );
    assert_eq!(
        scan_first_special_ref(sample, 32, ByteScanPred::JsonPlain),
        33
    );
    assert_eq!(
        scan_first_special_ref(sample, 34, ByteScanPred::JsonPlain),
        35
    );
    assert_eq!(
        scan_first_special_ref(b"plain ascii!", 0, ByteScanPred::JsonPlain),
        12
    );
    assert_eq!(
        scan_first_special_ref(sample, 36, ByteScanPred::AsciiPrintable),
        37
    );
    assert_eq!(
        scan_first_special_ref(sample, 38, ByteScanPred::AsciiPrintable),
        39
    );
    assert_eq!(
        scan_first_special_ref(b"abc,def", 0, ByteScanPred::NotByte(b',')),
        3
    );
    assert_eq!(
        scan_first_special_ref(b"abc", 10, ByteScanPred::NotByte(b',')),
        3
    );
    assert_eq!(
        scan_first_special_ref(b"abc\ndef", 0, ByteScanPred::NotAny3(b',', b'"', b'\n')),
        3
    );
    assert_eq!(
        scan_first_special_ref(b"abcdef", 0, ByteScanPred::NotAny3(b',', b'"', b'\n')),
        6
    );
}

#[test]
fn hoisted_bytes_view_covers_small_bytes_slice_and_oob_fallback() {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
        RegionKind, ZirType, plan_module_rc,
    };

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let int_f = |hi: i64| {
        let iv = IntInterval::closed(Int::from(0), Int::from(hi));
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
    };
    let (k_f, acc_f, bool_f) = (
        int_f(128),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let ps = |f: &EdgeFact| ParamSpec::new(f.clone());
    let name = it.intern("bytes_loop");
    let (fid, rid, fp) = ok(b.begin_function(name, &[ps(&bytes_f), ps(&k_f)], true, sp));
    b.set_entry(fid);
    let (bs, k) = (fp[0], fp[1]);
    let (_, z0) = ok(b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(0), sp));
    let (tb, tp) =
        ok(b.create_region(RegionKind::ThetaBody, &[ps(&bytes_f), ps(&k_f), ps(&acc_f)]));
    let (_, bv) = ok(b.emit_prim(
        tb,
        PrimOp::BytesGet,
        &[tp[0], tp[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    ));
    let (_, acc1) = ok(b.emit_prim(tb, PrimOp::Add, &[tp[2], bv], acc_f.clone(), sp));
    let (_, one) = ok(b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(1), sp));
    let (_, i1) = ok(b.emit_prim(tb, PrimOp::Add, &[tp[1], one], k_f.clone(), sp));
    let (_, go) = ok(b.emit_prim(tb, PrimOp::Lt, &[i1, k], bool_f, sp));
    ok(b.set_region_results(tb, &[go, tp[0], i1, acc1]));
    let (_, outs) = ok(b.emit_theta(rid, tb, &[bs, z0, z0], &[bytes_f, k_f, acc_f], sp));
    ok(b.set_region_results(rid, &[outs[2]]));
    let m = b.finish();
    let rc = ok(plan_module_rc(&m));
    let jit = ok(crate::JitModule::compile(
        &m,
        &rc,
        crate::JitConfig::default(),
    ));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small = ok(ctx.heap.alloc_bytes_owned(b"hello"));
    let k5 = OwnedWord::int(5);
    let r_small = ok(jit.call_by_name_owned(name, &mut ctx, &[&small, &k5]));
    assert_eq!(
        r_small.as_int(),
        Some(b"hello".iter().map(|&c| i64::from(c)).sum())
    );
    for w in [r_small, small, k5] {
        let _ = ctx.heap.release(w);
    }
    let big_data: Vec<u8> = (1..=64).collect();
    let big = ok(ctx.heap.alloc_bytes_owned(&big_data));
    let k64 = OwnedWord::int(64);
    let r_big = ok(jit.call_by_name_owned(name, &mut ctx, &[&big, &k64]));
    assert_eq!(r_big.as_int(), Some((1..=64).sum()));
    let k65 = OwnedWord::int(65);
    let r_oob = ok(jit.call_by_name_owned(name, &mut ctx, &[&big, &k65]));
    assert!(r_oob.as_int().is_none());
    for w in [r_big, r_oob, big, k64, k65] {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
