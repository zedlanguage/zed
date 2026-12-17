use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

fn compile_check(mb: ModuleBuilder) {
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let _jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
}

#[test]
fn str_ops_covers_cast_prims() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (str_f, f64_f, f32_f, i_f) = (
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::Int),
    );
    let (_, r, p) = mb
        .begin_function(
            interner.intern("f"),
            &[ParamSpec {
                name: Some(interner.intern("s")),
                fact: str_f.clone(),
            }],
            true,
            sp,
        )
        .expect("fn");
    let (_, k7) = mb
        .emit_const(r, ConstVal::Int(7i64.into()), i_f.clone(), sp)
        .expect("k7");
    let (_, di) = mb
        .emit_prim(r, PrimOp::StrLen, &[p[0]], i_f, sp)
        .expect("len");
    let (_, dd) = mb
        .emit_prim(r, PrimOp::CastToF64, &[k7], f64_f.clone(), sp)
        .expect("i2d");
    let (_, df) = mb
        .emit_prim(r, PrimOp::CastToF32, &[dd], f32_f.clone(), sp)
        .expect("d2f");
    let (_, d1) = mb
        .emit_prim(r, PrimOp::CastToF64, &[dd], f64_f.clone(), sp)
        .expect("d2d");
    let (_, d2) = mb
        .emit_prim(r, PrimOp::CastToF64, &[df], f64_f, sp)
        .expect("f2d");
    let (_, f1) = mb
        .emit_prim(r, PrimOp::CastToF32, &[df], f32_f.clone(), sp)
        .expect("f2f");
    let (_, f2) = mb
        .emit_prim(r, PrimOp::CastToF32, &[k7], f32_f.clone(), sp)
        .expect("i2f");
    let (_, f3) = mb
        .emit_prim(r, PrimOp::CastToF32, &[p[0]], f32_f, sp)
        .expect("s2f");
    let (_, s1) = mb
        .emit_prim(r, PrimOp::CastToStr, &[di], str_f.clone(), sp)
        .expect("c2s");
    let (_, s2) = mb
        .emit_prim(r, PrimOp::CastF32ToStr, &[f1], str_f, sp)
        .expect("cf2s");
    let (_, cf) = mb
        .emit_prim(
            r,
            PrimOp::CastFloatFormat,
            &[dd, k7],
            EdgeFact::default(),
            sp,
        )
        .expect("cf");
    let (_, tup) = mb
        .emit_prim(
            r,
            PrimOp::TupleMake,
            &[d1, d2, f2, f3, s1, s2, cf],
            EdgeFact::default(),
            sp,
        )
        .expect("tup");
    mb.set_region_results(r, &[tup]).expect("res");
    compile_check(mb);
}

#[test]
fn str_ops_covers_text_and_codec_prims() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (str_f, i_f, any) = (
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::default(),
    );
    let (_, r, p) = mb
        .begin_function(
            interner.intern("g"),
            &[ParamSpec {
                name: Some(interner.intern("s")),
                fact: str_f.clone(),
            }],
            true,
            sp,
        )
        .expect("fn");
    let (_, k7) = mb
        .emit_const(r, ConstVal::Int(7i64.into()), i_f, sp)
        .expect("k7");
    let (_, s3) = mb
        .emit_prim(r, PrimOp::StrFromCodepoint, &[k7], str_f.clone(), sp)
        .expect("fcp");
    let (_, s4) = mb
        .emit_prim(r, PrimOp::StrCharAt, &[p[0], k7], any.clone(), sp)
        .expect("ca");
    let (_, s5) = mb
        .emit_prim(r, PrimOp::StrSlice, &[p[0], k7, k7], str_f.clone(), sp)
        .expect("sl");
    let (_, s6) = mb
        .emit_prim(r, PrimOp::StrBytes, &[p[0]], any.clone(), sp)
        .expect("sb");
    let (_, s7) = mb
        .emit_prim(r, PrimOp::StrFromBytes, &[s6], str_f.clone(), sp)
        .expect("sfb");
    let (_, s8) = mb
        .emit_prim(r, PrimOp::StrSplit, &[p[0], s3], any.clone(), sp)
        .expect("sp");
    let (_, sj) = mb
        .emit_prim(r, PrimOp::StrJoin, &[s8, s3], str_f.clone(), sp)
        .expect("sj");
    let (_, nfc) = mb
        .emit_prim(r, PrimOp::StrNfc, &[p[0]], str_f.clone(), sp)
        .expect("nfc");
    let (_, nfd) = mb
        .emit_prim(r, PrimOp::StrNfd, &[p[0]], str_f.clone(), sp)
        .expect("nfd");
    let (_, s9) = mb
        .emit_prim(r, PrimOp::StrTrim, &[p[0]], str_f.clone(), sp)
        .expect("tr");
    let (_, co) = mb
        .emit_prim(r, PrimOp::CodecApply, &[p[0], p[0], p[0]], any.clone(), sp)
        .expect("co");
    let (_, cp) = mb
        .emit_prim(r, PrimOp::StrCodepoints, &[p[0]], any.clone(), sp)
        .expect("cp");
    let (_, lo) = mb
        .emit_prim(r, PrimOp::StrLower, &[p[0]], str_f.clone(), sp)
        .expect("lo");
    let (_, up) = mb
        .emit_prim(r, PrimOp::StrUpper, &[p[0]], str_f, sp)
        .expect("up");
    let (_, tup) = mb
        .emit_prim(
            r,
            PrimOp::TupleMake,
            &[s4, s5, s7, s8, sj, nfc, nfd, s9, co, cp, lo, up],
            any,
            sp,
        )
        .expect("tup");
    mb.set_region_results(r, &[tup]).expect("res");
    compile_check(mb);
}

#[test]
fn declare_str_rt_symbols_propagates_signature_conflict() {
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let ob = cranelift_object::ObjectBuilder::new(
        isa,
        "str_err",
        cranelift_module::default_libcall_names(),
    )
    .expect("ob");
    let mut om = cranelift_object::ObjectModule::new(ob);
    let bad_sig = om.make_signature();
    let _ = om.declare_function(
        "zed_jit_str_from_codepoint_owned",
        Linkage::Import,
        &bad_sig,
    );
    assert!(declare_str_rt_symbols(&mut om).is_err());
}
