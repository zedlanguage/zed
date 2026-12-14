//! Wave O9 end-to-end verification tests:
//! 1. Part 3: AD kernel oracle scoping (`module.entry` + `module.ad_sites`) & Str/Bytes PrimOp mapping
//!    in 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`),
//!    plus negative control rejecting unsupported PrimOps inside the differentiated lambda.
//! 2. Part 4: Direct unboxed Cranelift SSA lowering for `f64`/`f32` `floor`/`ceil`/`trunc`/`round_even`
//!    and direct unboxed `f64 -> f64` fast-call lowering for `exp`/`sin`/`cos`/`log`, including NaN,
//!    `±Inf`, `-0.0`, subnormals, CLIF verification, F32/boxed-Word/@cryptosafe coverage, and
//!    user-shadowing negative control.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::zir_module_to_kernel_oracle;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirAdKind, ZirAdSite,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn part4_fast_math_f32_boxed_word_and_cryptosafe_coverage() -> TestRes {
    let src = r#"
@cryptosafe
local secret_exp(x: f64) -> f64 = exp(x);

local boxed_exp(flag: bool) -> f64 {
  v = if flag { 1.0 } else { 0.0 };
  exp(v)
}

main() -> int {
  a = secret_exp(0.0);
  b = boxed_exp(true);
  if a == 1.0 && b > 2.71 && b < 2.72 { 1 } else { 0 }
}
"#;
    let unit = compile_source_with_mode(
        "o9_fast_math_edge_cov",
        src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for proof_opts in [false, true] {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: proof_opts,
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let sym = unit.interner.get("main").ok_or("missing main")?;
        let args: [&OwnedWord; 0] = [];
        let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
        let v = out.as_ref(&ctx.heap)?.as_word().as_int();
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(v, Some(1));
    }
    Ok(())
}

#[test]
fn part3_ad_kernel_oracle_scoping_and_str_bytes_4way_parity() -> TestRes {
    let src = r#"
local poly(x: f64) -> f64 = x * x * x + 2.0 * x;

unused_helper(n: int) -> int = n + 1;

main() -> (f64, Utf8String, int, int, int) {
  g = grad(poly)(3.0);
  ch = from_codepoint(65);
  s = ch ++ "bc";
  b1 = s.byte_at(1) else #outOfBounds -> -1;
  bs = Bytes(10, 20, 30);
  b_len = bs.len;
  s_len = s.len;
  (g, s, b1, b_len, s_len)
}
"#;
    let rep =
        verify_differential_with_mode("o9_ad_str_bytes", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert!(rep.kernel_canonical.contains("str:\"Abc\""));
    assert!(rep.kernel_canonical.contains("int:98"));
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn part3_ad_kernel_oracle_skips_unreachable_and_rejects_reachable_unsupported() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let i_fact = EdgeFact::typed(ZirType::Int);
    let s_fact = EdgeFact::typed(ZirType::Str);
    let b_fact = EdgeFact::typed(ZirType::Bytes);

    let mut mb = ModuleBuilder::new();
    let (f_bad, r_bad, _) = mb.begin_function(interner.intern("dead_bad"), &[], false, sp)?;
    let (_, c0) = mb.emit_const(r_bad, ConstVal::Int(1.into()), i_fact.clone(), sp)?;
    let (_, pf) = mb.emit_prim(r_bad, PrimOp::ParFold, &[c0], i_fact.clone(), sp)?;
    mb.set_region_results(r_bad, &[pf])?;

    let (f_entry, r_entry, _) = mb.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, cp) = mb.emit_const(r_entry, ConstVal::Int(65.into()), i_fact.clone(), sp)?;
    let (_, i0) = mb.emit_const(r_entry, ConstVal::Int(0.into()), i_fact.clone(), sp)?;
    let (_, i1) = mb.emit_const(r_entry, ConstVal::Int(1.into()), i_fact.clone(), sp)?;
    let (_, s1) = mb.emit_prim(r_entry, PrimOp::StrFromCodepoint, &[cp], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrCharAt, &[s1, i0], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrSlice, &[s1, i0, i1], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrByteAt, &[s1, i0], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrLen, &[s1], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrByteLen, &[s1], i_fact.clone(), sp)?;
    let (_, sb) = mb.emit_prim(r_entry, PrimOp::StrBytes, &[s1], b_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrFromBytes, &[sb], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrCodepoints, &[s1], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrSplit, &[s1, s1], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrLower, &[s1], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrUpper, &[s1], s_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::StrTrim, &[s1], s_fact.clone(), sp)?;
    let (_, bm) = mb.emit_prim(r_entry, PrimOp::BytesMake, &[cp], b_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::BytesLen, &[bm], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(r_entry, PrimOp::BytesGet, &[bm, i0], i_fact.clone(), sp)?;
    let (_, _) = mb.emit_prim(
        r_entry,
        PrimOp::BytesSlice,
        &[bm, i0, i1],
        b_fact.clone(),
        sp,
    )?;
    let (_, bc) = mb.emit_prim(r_entry, PrimOp::BytesConcat, &[bm, sb], b_fact, sp)?;
    let (_, cf) = mb.emit_const(
        r_entry,
        ConstVal::F64(zed_num::CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_entry,
        PrimOp::CastFloatFormat,
        &[cf, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(r_entry, &[bc])?;
    mb.set_entry(f_entry);
    let mut m = mb.finish();

    // Unreachable `dead_bad` is skipped -> succeeds!
    let oracle = zir_module_to_kernel_oracle(&m, &interner)?;
    assert_eq!(oracle.functions.len(), 1);

    // Negative control: making `dead_bad` an AD site root MUST fail cleanly!
    m.ad_sites.push(ZirAdSite {
        func: f_bad,
        primal_func: f_bad,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    assert!(zir_module_to_kernel_oracle(&m, &interner).is_err());

    // Empty-roots fallback (neither entry nor ad_sites): lowers all functions and rejects `dead_bad`.
    m.entry = None;
    m.ad_sites.clear();
    assert!(zir_module_to_kernel_oracle(&m, &interner).is_err());
    Ok(())
}

#[test]
fn part4_fast_math_and_rounding_4way_parity_and_clif_verification() -> TestRes {
    let src = r#"
main() -> (
  (f64, f64, f64, f64),
  (f64, f64, f64, f64),
  (f64, f64, f64, f64),
  (f64, f64, f64, f64),
  (f64, f64, f64, f64)
) {
  nan = 0.0 / 0.0;
  pinf = 1.0 / 0.0;
  ninf = -1.0 / 0.0;
  sub = 5.0e-324;

  r_norm = (floor_f64(-2.3), ceil_f64(-2.3), trunc_f64(-2.9), round_even(2.5));
  r_edge = (floor_f64(-0.0), ceil_f64(sub), trunc_f64(pinf), round_even(nan));

  e_vals = (exp(0.0), exp(-0.0), exp(1.5), exp(-715.0));
  t_vals = (sin(0.5), sin(-2.4), cos(1.2), cos(-2.9));
  l_vals = (log(1.0), log(2.718281828459045), log(sub), log(-1.0) + exp(nan) + sin(pinf) + cos(ninf));
  (r_norm, r_edge, e_vals, t_vals, l_vals)
}
"#;
    let rep =
        verify_differential_with_mode("o9_math_4way", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Verify CLIF emits direct `zed_rt_math_{exp,sin,cos,ln}_f64` calls for dynamic prelude calls
    // (non-constant parameter so PE cannot constant-fold them away).
    let dyn_src = r#"
dyn_math(x: f64) -> (f64, f64, f64, f64, f64, f64, f64, f64) = (
  exp(x),
  sin(x),
  cos(x),
  log(x),
  floor_f64(x),
  ceil_f64(x),
  trunc_f64(x),
  round_even(x),
);

main() -> (f64, f64, f64, f64, f64, f64, f64, f64) = dyn_math(1.25);
"#;
    let unit = compile_source_with_mode(
        "o9_math_clif.zed",
        dyn_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        false,
    )?;
    let fn0 = clif.split("; zed_fn_1").next().unwrap_or("");
    let f64_sig_count = fn0.matches("= (f64) -> f64 ").count();
    assert_eq!(
        f64_sig_count, 4,
        "expected 4 direct (f64) -> f64 fast-math calls in dyn_math CLIF:\n{fn0}"
    );
    assert!(clif.contains("floor"), "expected native f64 floor in CLIF");
    assert!(clif.contains("ceil"), "expected native f64 ceil in CLIF");
    assert!(clif.contains("trunc"), "expected native f64 trunc in CLIF");
    assert!(
        clif.contains("nearest"),
        "expected native f64 nearest in CLIF"
    );

    // Negative control: user-shadowed `exp` MUST NOT be hijacked by `math_fast`.
    let shadow_src = r#"
exp(x: f64) -> f64 = x + 42.0;
main() -> f64 = exp(3.0);
"#;
    let rep_sh = verify_differential_with_mode(
        "o9_math_shadow",
        shadow_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep_sh.aot_canonical, rep_sh.kernel_canonical);
    assert_eq!(
        rep_sh.kernel_canonical,
        format!("f64:0x{:016x}", 45.0_f64.to_bits())
    );
    Ok(())
}

#[test]
fn part4_unboxed_f32_rounding_and_math_intrinsics_lower_to_native_clif() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let mut mb = ModuleBuilder::new();

    let mut mk_u1 =
        |name: &str, id: zed_zir::IntrinsicId| -> Result<zed_zir::FuncId, Box<dyn Error>> {
            let (fid, rid, ps) = mb.begin_function(
                interner.intern(name),
                &[ParamSpec::new(f32_f.clone())],
                false,
                sp,
            )?;
            mb.set_region_results(rid, &[ps[0]])?;
            mb.record_intrinsic(fid, id);
            Ok(fid)
        };
    let f_fl = mk_u1("fl32", zed_zir::IntrinsicId::MathFloor)?;
    let f_ce = mk_u1("ce32", zed_zir::IntrinsicId::MathCeil)?;
    let f_tr = mk_u1("tr32", zed_zir::IntrinsicId::MathTrunc)?;
    let f_rn = mk_u1("rn32", zed_zir::IntrinsicId::MathRoundEven)?;

    let f64_f = EdgeFact::typed(ZirType::F64);
    let (f_exp_h, r_exp_h, p_exp_h) = mb.begin_function(
        interner.intern("exp_h"),
        &[ParamSpec::new(f64_f.clone())],
        false,
        sp,
    )?;
    let (_, _) = mb.emit_const(
        r_exp_h,
        ConstVal::F64(zed_num::CanonF64::new(11.090_354_888_959_125)),
        f64_f.clone(),
        sp,
    )?;
    let (_, _) = mb.emit_const(
        r_exp_h,
        ConstVal::F64(zed_num::CanonF64::new(0.346_573_590_279_972_64)),
        f64_f.clone(),
        sp,
    )?;
    mb.set_region_results(r_exp_h, &[p_exp_h[0]])?;

    let (f_exp, r_exp, p_exp) = mb.begin_function(
        interner.intern("exp"),
        &[ParamSpec::new(f64_f.clone())],
        false,
        sp,
    )?;
    let (_, _) = mb.emit_const(
        r_exp,
        ConstVal::F64(zed_num::CanonF64::new(709.782_712_893_384)),
        f64_f.clone(),
        sp,
    )?;
    let (_, _) = mb.emit_const(
        r_exp,
        ConstVal::F64(zed_num::CanonF64::new(-745.133_219_101_941_2)),
        f64_f.clone(),
        sp,
    )?;
    let (_, eh_res) = mb.emit_apply(
        r_exp,
        ApplyTarget::Direct(f_exp_h),
        &[p_exp[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    mb.set_region_results(r_exp, &[eh_res[0]])?;

    let (f_cs, r_cs, pcs) = mb.begin_function(
        interner.intern("cs32"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(r_cs, &[pcs[0]])?;
    mb.record_intrinsic(f_cs, zed_zir::IntrinsicId::MathCopysign);

    let (f_main, r_main, p_main) = mb.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, a) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_fl),
        &[p_main[0]],
        std::slice::from_ref(&f32_f),
        sp,
    )?;
    let (_, b) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_ce),
        &[a[0]],
        std::slice::from_ref(&f32_f),
        sp,
    )?;
    let (_, c) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_tr),
        &[b[0]],
        std::slice::from_ref(&f32_f),
        sp,
    )?;
    let (_, d) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_rn),
        &[c[0]],
        std::slice::from_ref(&f32_f),
        sp,
    )?;
    let (_, e) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_cs),
        &[d[0], p_main[1]],
        &[f32_f],
        sp,
    )?;
    let (_, _f_exp_res) =
        mb.emit_apply(r_main, ApplyTarget::Direct(f_exp), &[e[0]], &[f64_f], sp)?;
    let (_, i_zero) = mb.emit_const(
        r_main,
        ConstVal::Int(0.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _i_exp_res) = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_exp),
        &[i_zero],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (f_cs_skip, r_cs_skip, p_cs_skip) = mb.begin_function(
        interner.intern("cs_skip"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        true,
        sp,
    )?;
    let (_, cs_exp) = mb.emit_apply(
        r_cs_skip,
        ApplyTarget::Direct(f_exp),
        &[p_cs_skip[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(r_cs_skip, &[cs_exp[0]])?;
    mb.set_region_results(r_main, &[e[0]])?;
    mb.set_entry(f_main);
    let mut zir = mb.finish();
    zir.cryptosafe_funcs.push(f_cs_skip);
    let rc = zed_zir::plan_module_rc(&zir)?;
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, false)?;
    let clif_opt = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        clif_opt.contains("fpromote"),
        "expected f32 fpromote fast-math in CLIF:\n{clif_opt}"
    );
    let _ = JitModule::compile(&zir, &rc, JitConfig::default())?;
    assert!(
        clif.contains("floor"),
        "expected native f32 floor in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("ceil"),
        "expected native f32 ceil in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("trunc"),
        "expected native f32 trunc in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("nearest"),
        "expected native f32 nearest in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("fcopysign"),
        "expected native f32 fcopysign in CLIF:\n{clif}"
    );
    Ok(())
}
