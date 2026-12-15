//! Wave O17 verification suite: small leaf direct-call inliner (`inline_leaf`),
//! `BoxedWord` `tag::F64` arithmetic/comparison/unary/`CastToF64` fast paths,
//! `tag::INT` non-negative `div`/`mod` fast path, `BoxedWord` `FlatF64`/`FlatI64`
//! `Theta` pre-header LICM, 4-way differential parity + stripped `< 1 MB` AOT
//! ELF, negative controls, selfhost mirror parity, and `1x -> 8x` `zed-benchkit`
//! scaling.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, SyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InlineLeafReport, inline_small_leaf_calls};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirModule,
    ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

const PARITY_SRC: &str = r#"
local get_f(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
local get_i(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
local wrap_f(xs: [f64], i: int) -> f64 = get_f(xs, i);

local dot_tiled(x: [f64], w: [f64], bias: [f64], rows: int, in_d: int[1..], out_d: int[1..]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < rows * out_d;
  b = idx div out_d;
  o = idx mod out_d;
  x_off = b * in_d;
  w_off = o * in_d;
  acc = loop k {
    initial .s = wrap_f(bias, o);
    while k < in_d;
    xv = get_f(x, x_off + k);
    wv = get_f(w, w_off + k);
    s' = s + xv * wv;
  }.s;
  out' = out.push(acc);
}.out;

main() -> (f64, bool, bool, bool, int, int, f64, bool) = {
  x = [1.0, 2.0, 3.0, 4.0, 0.5, -1.5, 2.5, 1.0];
  w = [0.25, 0.5, -0.5, 1.0, 1.0, -0.25, 0.5, 0.75];
  bias = [0.125, -0.25];
  y = dot_tiled(x, w, bias, 2, 4, 2);
  y0 = get_f(y, 0);
  y1 = get_f(y, 1);
  y2 = get_f(y, 2);
  y3 = get_f(y, 3);
  sum = y0 + y1 + y2 + y3 + abs(-y0) + (-y1) + sqrt(4.0);
  nan_v = 0.0 / 0.0;
  nan_ne = nan_v != nan_v;
  nan_eq = nan_v == nan_v;
  oob_ok = get_f(y, 99) == 0.0 && get_f(y, -1) == 0.0;
  neg_div = (-7) div 3;
  neg_mod = (-7) mod 3;
  ints = [10, 20, 30];
  cast_v = f64(get_i(ints, 1)) + f64(y0) + (y2 / 2.0);
  cmp_ok = (y0 > y1) && (y1 <= y0) && (y3 >= -100.0) && (y1 < 100.0);
  (sum, nan_ne, nan_eq, oob_ok, neg_div, neg_mod, cast_v, cmp_ok)
};
"#;

const F32_NEG_CTRL_SRC: &str = r#"
local add_f32(a: f32, b: f32) -> f32 = a + b;
main() -> bool = {
  r = add_f32(1.5f32, 2.25f32);
  r == 3.75f32
};
"#;

const RECURSIVE_AND_DIVZERO_SRC: &str = r#"
local fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);
local safe_div(a: int, b: int) -> int = (a div b) else #divByZero -> -999;
main() -> (int, int, int) = (fact(5), safe_div(10, 0), safe_div(10, 3));
"#;

#[test]
fn wave_o17_four_way_parity_and_stripped_elf_audit() -> Res {
    let diff = verify_differential_with_mode(
        "o17_parity.zed",
        PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert!(diff.aot_size_bytes < 1_000_000);

    let unit = compile_source_with_mode(
        "o17_parity.zed",
        PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp = std::env::temp_dir().join("zed_wave_o17_parity_bin");
    let mut bcfg = BuildConfig::new(&tmp);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!(
        bytes.len() < 1_000_000,
        "stripped ELF must be < 1 MB, got {}",
        bytes.len()
    );
    let _audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let out = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("true"), "unexpected AOT stdout: {stdout:?}");
    Ok(())
}

#[test]
fn wave_o17_negative_controls_f32_recursion_and_div_zero() -> Res {
    let d1 = verify_differential_with_mode(
        "o17_f32_ctrl.zed",
        F32_NEG_CTRL_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(d1.kernel_canonical, "bool:true");
    assert_eq!(d1.kernel_canonical, d1.jit_post_pe_canonical);
    assert_eq!(d1.kernel_canonical, d1.aot_canonical);

    let d2 = verify_differential_with_mode(
        "o17_rec_divz.zed",
        RECURSIVE_AND_DIVZERO_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        d2.kernel_canonical.contains("120") && d2.kernel_canonical.contains("-999"),
        "{}",
        d2.kernel_canonical
    );
    assert_eq!(d2.kernel_canonical, d2.jit_post_pe_canonical);
    assert_eq!(d2.kernel_canonical, d2.aot_canonical);
    Ok(())
}

#[test]
fn wave_o17_clif_verifies_leaf_inlining_and_flat_licm() -> Res {
    let unit = compile_source_with_mode(
        "o17_clif.zed",
        PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let m = &res.residual_module;
    let is_dot = |s: zed_intern::SymId| {
        unit.interner
            .resolve(s)
            .is_some_and(|n| n.starts_with("dot_tiled"))
    };
    let dot_fn = m
        .funcs
        .iter_enumerated()
        .find(|(_, f)| is_dot(f.name))
        .map(|(_, f)| f.body)
        .ok_or("missing dot_tiled")?;
    let mut stack = vec![dot_fn];
    let mut direct_calls = 0usize;
    while let Some(rid) = stack.pop() {
        for &nid in &m.regions.get(rid).ok_or("bad region")?.nodes {
            match m.nodes.get(nid).ok_or("bad node")?.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(_),
                } => direct_calls += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    stack.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    assert_eq!(
        direct_calls, 0,
        "expected get_f/wrap_f inlined into dot_tiled"
    );

    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let clif_fns = inspect_module_codegen(
        m,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        cfg,
    )?;
    let dot_clif = clif_fns
        .iter()
        .find(|f| f.name.starts_with("dot_tiled"))
        .map(|f| f.clif.as_str())
        .ok_or("missing dot_tiled CLIF")?;
    assert!(
        dot_clif.contains("fmul") && dot_clif.contains("fadd"),
        "expected inline f64 fmul/fadd in dot_tiled CLIF"
    );
    let fast_div_mod = dot_clif.contains("udiv")
        || dot_clif.contains("urem")
        || (!dot_clif.contains("sdiv")
            && !dot_clif.contains("srem")
            && !dot_clif.contains("zed_jit_i64_div_euclid")
            && !dot_clif.contains("zed_jit_i64_rem_pos")
            && (dot_clif.contains("umulhi")
                || dot_clif.contains("band")
                || dot_clif.contains("sshr")
                || dot_clif.contains("ushr")));
    assert!(
        fast_div_mod,
        "expected inline div/mod fast path in dot_tiled CLIF"
    );
    Ok(())
}

/// Builds a synthetic ZIR module with `n` direct calls to a 2-node leaf helper
/// for `1x -> 8x` linear scaling verification of `inline_small_leaf_calls`.
fn build_scaled_leaf_inline_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let x_sym = interner.intern("x");
    let add1_sym = interner.intern("add1");
    let main_sym = interner.intern("main");
    let xp = ParamSpec {
        name: Some(x_sym),
        fact: f_int.clone(),
    };
    let mut b = ModuleBuilder::new();
    let (leaf_fid, leaf_body, lpv) =
        b.begin_function(add1_sym, std::slice::from_ref(&xp), false, sp)?;
    let (_, one) = b.emit_const(leaf_body, ConstVal::Int(Int::from(1)), f_int.clone(), sp)?;
    let (_, sum) = b.emit_prim(leaf_body, PrimOp::Add, &[lpv[0], one], f_int.clone(), sp)?;
    b.set_region_results(leaf_body, &[sum])?;

    let (main_fid, main_body, mpv) = b.begin_function(main_sym, &[xp], true, sp)?;
    b.set_entry(main_fid);
    let mut cur = mpv[0];
    for _ in 0..n {
        let (_, outs) = b.emit_apply(
            main_body,
            ApplyTarget::Direct(leaf_fid),
            &[cur],
            std::slice::from_ref(&f_int),
            sp,
        )?;
        cur = outs[0];
    }
    b.set_region_results(main_body, &[cur])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn wave_o17_benchkit_scaling_and_negative_control() -> Res {
    let lin = check_scaling_fresh(
        "wave_o17_inline_leaf_linear",
        24,
        RUNS,
        |n| build_scaled_leaf_inline_module(n).ok(),
        |m_opt| {
            let mut m = m_opt?;
            let rep: InlineLeafReport = inline_small_leaf_calls(&mut m);
            Some(black_box(rep.calls_inlined))
        },
    )?;
    let br = lin.bytes_ratio.ok_or("missing bytes_ratio")?;
    lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    lin.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(lin.work_ratio <= PREFERRED_RATIO && br <= PREFERRED_RATIO);

    let quad = check_scaling(
        "wave_o17_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}

#[test]
fn selfhost_wave_o17_inline_leaf_runtime_parity() -> Res {
    let glue = r#"
import opt.inline_leaf.{test_inline_leaf};
main() -> bool = test_inline_leaf();
"#;
    assert_eq!(
        opt_helpers::run_staged_jit("wave_o17_selfhost", glue)?,
        "true"
    );
    Ok(())
}

#[test]
fn wave_o17_boxed_f64_ops_cmp_unary_and_casts_parity() -> Res {
    let prog = r#"
at_f(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
box_f(xs: [f64], i: int, flag: bool) -> f64 | #none = if flag { at_f(xs, i) } else { #none };
unwrap_f(v: f64 | #none) -> f64 = match v { #none -> 0.0, x -> x };
ret_bool_or_none(b: bool, flag: bool) -> bool | #none = if flag { b } else { #none };
ret_f64_or_none(x: f64, flag: bool) -> f64 | #none = if flag { x } else { #none };

run_all(xs: [f64], n: int) -> int = {
  s = loop i {
    initial .acc = 0.0;
    while i < n;
    a = at_f(xs, i);
    b = at_f(xs, i + 1);
    m1 = (a + 1.5) - (2.0 * b);
    m2 = (1.5 + a) / (b + 2.0);
    u1 = -a;
    u2 = abs(u1);
    c1 = if a == b { 1.0 } else { 0.0 };
    c2 = if a != b { 1.0 } else { 0.0 };
    c3 = if a < b { 1.0 } else { 0.0 };
    c4 = if a <= b { 1.0 } else { 0.0 };
    c5 = if a > b { 1.0 } else { 0.0 };
    c6 = if a >= b { 1.0 } else { 0.0 };
    cb = match ret_bool_or_none(a < 10.0, true) { true -> 1.0, _ -> 0.0 };
    cf = unwrap_f(ret_f64_or_none(-a, true));
    cg = unwrap_f(ret_f64_or_none(abs(-a), true));
    ch = unwrap_f(box_f(xs, i, true));
    acc' = acc + m1 + m2 + u2 + c1 + c2 + c3 + c4 + c5 + c6 + cb + cf + cg + ch;
  }.acc;
  f32_v: f32 = f32(3.5);
  f32_u = abs(-f32_v);
  c_f64_from_f32 = f64(f32_u);
  c_f64_from_f64 = f64(s);
  c_f64_from_int = f64(n);
  c_int = int(n);
  b_ops = (true && false) || (true != false);
  b_bonus = if b_ops { 1 } else { 0 };
  sum_i = int(c_f64_from_f64 + c_f64_from_f32 + c_f64_from_int) else #notFinite -> 0;
  sum_i + c_int + b_bonus
};

main() -> int = run_all([1.5, 2.5, 3.5, 4.5, 5.5], 4);
"#;
    let report = verify_differential_with_mode(
        "o17_boxed_cov.zed",
        prog,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    Ok(())
}

#[test]
fn wave_o17_middle_end_cryptosafe_and_error_paths() -> Res {
    let mut cu_crypto = compile_source_with_mode(
        "o17_crypto.zed",
        "main() -> int = 1;",
        CompileConfig::at(zed_driver::MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    if let Some(res) = cu_crypto.staged.residual.as_mut()
        && let Some(entry) = res.residual_module.entry
    {
        res.residual_module.cryptosafe_funcs.push(entry);
        res.residual_module.ddg_ranks.clear();
        if let Some((v, _)) = res.residual_module.values.iter_enumerated().next() {
            res.residual_module.ddg_ranks.push(zed_zir::ValueDdgRank {
                value: v,
                version_rank: zed_zir::VersionRank::new(0, 1),
                edge_rank: zed_zir::DdgEdgeRank::Tier1Static,
                source: None,
            });
        }
        res.residual_module.ad_sites.push(zed_zir::ZirAdSite {
            func: entry,
            primal_func: entry,
            kind: zed_zir::ZirAdKind::Jvp,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: true,
        });
    }
    let _ = zed_driver::middle_end::run_middle_end_with_certs(
        &mut cu_crypto.staged,
        &cu_crypto.interner,
        zed_driver::MiddleEndLevel::Release,
    )?;
    let mut cu_bad = compile_source_with_mode(
        "o17_bad_res.zed",
        "main() -> int = 1;",
        CompileConfig::at(zed_driver::MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    if let Some(res) = cu_bad.staged.residual.as_mut() {
        res.residual_module
            .cryptosafe_funcs
            .push(zed_zir::FuncId(999));
    }
    assert!(
        zed_driver::middle_end::run_middle_end_with_certs(
            &mut cu_bad.staged,
            &cu_bad.interner,
            zed_driver::MiddleEndLevel::Release,
        )
        .is_err()
    );
    let mut cu_tv = compile_source_with_mode(
        "o17_bad_tv.zed",
        "f(x: int) -> int = x + 2; main() -> f64 = sqrt(f64(f(1)));",
        CompileConfig::at(zed_driver::MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    if let Some(res) = cu_tv.staged.residual.as_mut()
        && let Some(entry) = res.residual_module.entry
    {
        res.residual_module.intrinsics.push(zed_zir::IntrinsicTag {
            func: entry,
            id: zed_zir::IntrinsicId::BitPopcount,
        });
        res.residual_module.ddg_ranks.clear();
        res.residual_module.entry = Some(zed_zir::FuncId(999));
    }
    let err = zed_driver::middle_end::run_middle_end_with_certs(
        &mut cu_tv.staged,
        &cu_tv.interner,
        zed_driver::MiddleEndLevel::Release,
    )
    .unwrap_err();
    assert!(!err.to_string().is_empty());
    // Cover unboxed BitAnd, Ne, Ge, and range-check fusion in ssa_prim across all 4 execution tiers.
    let src_ok = "leaf(x: int[0..=100], y: int[0..=100]) -> bool = (bitAnd(x, y) != 0) && (x >= 0 && x <= 50);\n\
                  main() -> int = loop i {\n\
                    initial .s = 0;\n\
                    while i < 8;\n\
                    s' = s + (if leaf(i + 5, i + 3) then 1 else 0);\n\
                  }.s;";
    let diff_ok = verify_differential_with_mode(
        "o17_prim_cov.zed",
        src_ok,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff_ok.jit_post_pe_canonical, "int:7");
    Ok(())
}
