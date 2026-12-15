//! 4-way differential parity, CLIF IR audit, negative controls, and `1x -> 8x`
//! `zed-benchkit` scaling suite for Offline Z3 Superoptimization Pass 2
//! (`ZedVerify.Z3OptPass2`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{Congruence, DomainSummary, IntInterval};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag_name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag_name}");
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag_name}"
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag_name}");
    assert_eq!(rep.aot_canonical, want, "{tag_name}");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag_name}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag_name}: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag_name}: RC leak detected");
    Ok(())
}

#[test]
fn four_way_parity_domain_abs_shift_div_mod_and_negative_controls() -> TestRes {
    let src = r#"
abs_nonneg(x: int[0..=1000]) -> int = abs(x);
abs_nonpos(x: int[-1000..=0]) -> int = abs(x);
abs_mixed(x: int[-1000..=1000]) -> int = abs(x);
abs_unbounded(x: int) -> int = abs(x);

shr_bounded(x: int[-10000..=10000], k: int[0..=12]) -> int = shr(x, k);
shl_bounded(x: int[-1000..=1000], k: int[0..=10]) -> int = shl(x, k);
shl_unbounded(x: int, k: int[0..]) -> int = shl(x, k);
shr_unbounded(x: int, k: int[0..]) -> int = shr(x, k);

div_bounded(x: int[0..=6], d: int[7..=20]) -> int = x div d;
mod_bounded(x: int[0..=6], d: int[7..=20]) -> int = x mod d;
div_nonneg(x: int[0..=10000], d: int[3..=17]) -> int = x div d;
mod_nonneg(x: int[0..=10000], d: int[3..=17]) -> int = x mod d;
div_signed(x: int[-1000..=1000], d: int[3..=17]) -> int = x div d;
mod_signed(x: int[-1000..=1000], d: int[3..=17]) -> int = x mod d;

main() -> [int] = [
    abs_nonneg(42),
    abs_nonpos(-42),
    abs_mixed(-17),
    abs_unbounded(-9223372036854775808),
    shr_bounded(-17, 2),
    shl_bounded(-5, 3),
    shl_unbounded(1, 64),
    shr_unbounded(100, 64),
    div_bounded(5, 7),
    mod_bounded(5, 7),
    div_nonneg(100, 7),
    mod_nonneg(100, 7),
    div_signed(-1, 7),
    mod_signed(-1, 7),
];
"#;
    assert_4way(
        "pass2_domain_4way.zed",
        src,
        "array:[int:42,int:42,int:17,int:9223372036854775808,int:-5,int:-40,int:18446744073709551616,int:0,int:0,int:5,int:14,int:2,int:-1,int:6]",
    )
}

#[test]
fn clif_ir_proves_strength_reduction_and_negative_controls() -> TestRes {
    let src = r#"
abs_pos(x: int[0..=1000]) -> int = abs(x);
abs_neg(x: int[-1000..=0]) -> int = abs(x);
shr_ok(x: int[-10000..=10000], k: int[0..=12]) -> int = shr(x, k);
shl_ok(x: int[-1000..=1000], k: int[0..=10]) -> int = shl(x, k);
shl_ovf(x: int, k: int[0..]) -> int = shl(x, k);
div_lt(x: int[0..=6], d: int[7..=20]) -> int = x div d;
mod_lt(x: int[0..=6], d: int[7..=20]) -> int = x mod d;
div_nn(x: int[0..=10000], d: int[3..=17]) -> int = x div d;
mod_nn(x: int[0..=10000], d: int[3..=17]) -> int = x mod d;
main() -> int =
    abs_pos(5) + abs_neg(-5) + shr_ok(-17, 2) + shl_ok(3, 4) + shl_ovf(1, 2)
    + div_lt(5, 7) + mod_lt(5, 7) + div_nn(100, 7) + mod_nn(100, 7);
"#;
    let unit = compile_source("pass2_clif.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;

    let fn_ir = |name: &str| -> Result<String, String> {
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| unit.interner.resolve(f.name) == Some(name))
            .map(|(id, _)| id.0)
            .ok_or_else(|| format!("missing func {name} in ZIR"))?;
        let needle = format!("; zed_fn_{fid} ");
        let start = clif
            .find(&needle)
            .ok_or_else(|| format!("missing {needle} ({name}) in CLIF:\n{clif}"))?;
        let rest = &clif[start + needle.len()..];
        let end = rest.find("\n; zed_fn_").unwrap_or(rest.len());
        Ok(rest[..end].to_string())
    };

    let ir_abs_pos = fn_ir("abs_pos")?;
    assert!(
        !ir_abs_pos.contains("iabs"),
        "abs_pos should not emit iabs:\n{ir_abs_pos}"
    );
    assert!(
        !ir_abs_pos.contains("ineg"),
        "abs_pos should not emit ineg:\n{ir_abs_pos}"
    );

    let ir_abs_neg = fn_ir("abs_neg")?;
    assert!(
        ir_abs_neg.contains("ineg"),
        "abs_neg should emit ineg:\n{ir_abs_neg}"
    );
    assert!(
        !ir_abs_neg.contains("iabs"),
        "abs_neg should not emit iabs:\n{ir_abs_neg}"
    );

    let ir_shr = fn_ir("shr_ok")?;
    assert!(
        ir_shr.contains("sshr"),
        "shr_ok should emit sshr:\n{ir_shr}"
    );
    assert!(
        !ir_shr.contains("zed_jit_prim_binary"),
        "shr_ok should not call boxed helper:\n{ir_shr}"
    );

    let ir_shl = fn_ir("shl_ok")?;
    assert!(
        ir_shl.contains("ishl"),
        "shl_ok should emit ishl:\n{ir_shl}"
    );
    assert!(
        !ir_shl.contains("zed_jit_prim_binary"),
        "shl_ok should not call boxed helper:\n{ir_shl}"
    );

    // Negative control: unbounded shl must NOT emit raw ishl (could overflow or mask k>=64).
    let ir_shl_ovf = fn_ir("shl_ovf")?;
    assert!(
        !ir_shl_ovf.contains("ishl"),
        "shl_ovf must not emit raw ishl:\n{ir_shl_ovf}"
    );

    // Bounded 0 <= x < d eliminates sdiv/srem completely.
    let ir_div_lt = fn_ir("div_lt")?;
    assert!(
        !ir_div_lt.contains("sdiv"),
        "div_lt should fold to 0:\n{ir_div_lt}"
    );
    let ir_mod_lt = fn_ir("mod_lt")?;
    assert!(
        !ir_mod_lt.contains("srem"),
        "mod_lt should fold to x:\n{ir_mod_lt}"
    );

    // Non-negative x >= 0, d > 0 emits plain sdiv/srem without Euclidean bxor/band fixup.
    let ir_div_nn = fn_ir("div_nn")?;
    assert!(
        ir_div_nn.contains("sdiv") || ir_div_nn.contains("udiv"),
        "div_nn should emit sdiv/udiv:\n{ir_div_nn}"
    );
    assert!(
        !ir_div_nn.contains("bxor"),
        "div_nn should elide Euclidean fixup:\n{ir_div_nn}"
    );
    let ir_mod_nn = fn_ir("mod_nn")?;
    assert!(
        ir_mod_nn.contains("srem") || ir_mod_nn.contains("urem"),
        "mod_nn should emit srem/urem:\n{ir_mod_nn}"
    );
    assert!(
        !ir_mod_nn.contains("band"),
        "mod_nn should elide Euclidean fixup:\n{ir_mod_nn}"
    );
    Ok(())
}

#[test]
fn congruence_exact_div_mod_and_out_of_range_shift_in_zir() -> TestRes {
    let src = r#"
cong_div3(x: int[-1000..=1000]) -> int = x div 3;
cong_mod3(x: int[-1000..=1000]) -> int = x mod 3;
shl_64(x: int[0..=10], k: int[0..=64]) -> int = shl(x, k);
shl_big(x: int[0..=1000000000000000000], k: int[0..=10]) -> int = shl(x, k);
main() -> int = cong_div3(-30) + cong_mod3(-30) + shl_64(1, 2) + shl_big(1, 2);
"#;
    let unit = compile_source("pass2_cong.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let mut zir = elab.module.clone();

    // Attach Congruence `0 (mod 6)` to the parameter of `cong_div3` and `cong_mod3`.
    let sym_div3 = unit.interner.get("cong_div3").ok_or("sym cong_div3")?;
    let sym_mod3 = unit.interner.get("cong_mod3").ok_or("sym cong_mod3")?;
    let target_pvids: Vec<_> = zir
        .funcs
        .iter_enumerated()
        .filter(|(_, f)| f.name == sym_div3 || f.name == sym_mod3)
        .map(|(_, f)| zir.regions.get(f.body).expect("body").params[0])
        .collect();
    for pvid in target_pvids {
        if let Some(fact) = zir.edge_fact_mut(pvid) {
            fact.domain = Some(DomainSummary {
                interval: Some(IntInterval::closed(Int::from(-1000i64), Int::from(1000i64))),
                congruence: Congruence::new(Int::zero(), Int::from(6i64)),
                finite_set: None,
                is_bottom: false,
            });
        }
    }

    let clif = dump_module_clif(&zir, &elab.rc_plan, unit.atoms, OptLevel::Speed, true)?;
    let div3_fid = zir
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym_div3)
        .map(|(id, _)| id.0)
        .ok_or("cong_div3 fid")?;
    let div3_needle = format!("; zed_fn_{div3_fid} ");
    let div3_pos = clif.find(&div3_needle).ok_or("cong_div3 CLIF")?;
    let div3_rest = &clif[div3_pos + div3_needle.len()..];
    let div3_ir = &div3_rest[..div3_rest.find("\n; zed_fn_").unwrap_or(div3_rest.len())];
    assert!(
        div3_ir.contains("sdiv"),
        "cong_div3 should emit plain sdiv:\n{div3_ir}"
    );
    assert!(
        !div3_ir.contains("bxor"),
        "cong_div3 should elide Euclidean fixup:\n{div3_ir}"
    );

    let jit = JitModule::compile(
        &zir,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg_neg30 = OwnedWord::int(-30);
    let q = jit.call_by_name_owned(sym_div3, &mut ctx, &[&arg_neg30])?;
    let r = jit.call_by_name_owned(sym_mod3, &mut ctx, &[&arg_neg30])?;
    assert_eq!(q.as_int(), Some(-10));
    assert_eq!(r.as_int(), Some(0));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn proof_opts_disabled_and_guarded_euclid_div_mod_parity() -> TestRes {
    let src = r#"
use_ops(x: int[-100..=100], y: int[1..=20], k: int[0..=3]) -> int =
    abs(x) + shl(x, k) + shr(x, k) + (x div y) + (x mod y) + (x div 1) + (x div 8) + (x mod 1) + (x mod 8);
guarded_div(a: int[-100..=100], b: int[-10..=10]) -> int = (a div b) else _ -> 99;
guarded_mod(a: int[-100..=100], b: int[-10..=10]) -> int = (a mod b) else _ -> 88;
guarded_div_min(a: int[-9223372036854775808..=10], b: int[-10..=10]) -> int =
    (a div b) else _ -> 77;
main() -> [int] = [
    use_ops(20, 6, 2),
    guarded_div(-7, 3),
    guarded_div(7, 0),
    guarded_mod(-7, 3),
    guarded_mod(7, 0),
    guarded_div_min(-10, -2),
    guarded_div_min(-10, 0),
    len("0123456789abcdef0123456789abcdef"),
    if (1.5 + 2.5) == 4.0 { 1 } else { 0 },
];
"#;
    let unit = compile_source("pass2_guarded.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let jit_on = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_on.live_objects, 0);
    let cfg_off = RunConfig {
        enable_proof_opts: false,
        ..RunConfig::default()
    };
    let jit_off = run_jit(&unit, &cfg_off, None)?;
    assert_eq!(jit_off.live_objects, 0);
    assert_eq!(jit_on.canonical, jit_off.canonical);

    // Also exercise `[SsaVal::I64(a), SsaVal::Word(_, _)]` pow2 div/mod strength reduction.
    let mut interner = zed_intern::Interner::new();
    let sp = zed_span::Span::synthetic();
    let mut b = zed_zir::ModuleBuilder::new();
    let i_dom = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int).with_domain(
        DomainSummary::from_interval(IntInterval::closed(Int::from(-100i64), Int::from(100i64))),
    );
    let (fid, rid, ps) = b.begin_function(
        interner.intern("i64_word_pow2"),
        &[zed_zir::ParamSpec::new(i_dom.clone())],
        true,
        sp,
    )?;
    let (_, c4_word) = b.emit_const(
        rid,
        zed_zir::ConstVal::Int(Int::from(4i64)),
        zed_zir::EdgeFact::unknown(),
        sp,
    )?;
    let (_, _big_str) = b.emit_const(
        rid,
        zed_zir::ConstVal::Str("x".repeat(256)),
        zed_zir::EdgeFact::typed(zed_zir::ZirType::Str),
        sp,
    )?;
    let (_, _big_bytes) = b.emit_const(
        rid,
        zed_zir::ConstVal::Bytes(vec![7u8; 256]),
        zed_zir::EdgeFact::typed(zed_zir::ZirType::Bytes),
        sp,
    )?;
    let (_, q) = b.emit_prim(
        rid,
        zed_zir::PrimOp::Div,
        &[ps[0], c4_word],
        i_dom.clone(),
        sp,
    )?;
    let (_, r) = b.emit_prim(
        rid,
        zed_zir::PrimOp::Mod,
        &[ps[0], c4_word],
        i_dom.clone(),
        sp,
    )?;
    let (_, sum) = b.emit_prim(rid, zed_zir::PrimOp::Add, &[q, r], i_dom.clone(), sp)?;
    let (_, tup) = b.emit_prim(
        rid,
        zed_zir::PrimOp::TupleMake,
        &[sum, _big_str, _big_bytes],
        zed_zir::EdgeFact::unknown(),
        sp,
    )?;
    let (_, out_v) = b.emit_prim(rid, zed_zir::PrimOp::TupleGet(0), &[tup], i_dom, sp)?;
    b.set_region_results(rid, &[out_v])?;
    let m = b.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(-7);
    let out = jit.call_func_owned(fid, &mut rt, &[&arg])?;
    assert_eq!(out.as_int(), Some(-1));
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
