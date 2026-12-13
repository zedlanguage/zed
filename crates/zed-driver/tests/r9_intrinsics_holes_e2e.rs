//! End-to-end verification suite for:
//! - `R9-04b/target-intrinsics-rust` (`X86_V4` SHA decoupling, AArch64 `sve2`,
//!   live middle-end `plan_multi_tier_vectorization` wiring, `@cryptosafe`
//!   DOIT/`ct_dit_active` isolation, and 4-way differential parity `< 1 MB`).
//! - `R9-04c` Typed `?` expression & type holes (parsing, canonical formatting
//!   idempotence, `Legacy` + `DotAssign` bidirectional checking, sorted in-scope
//!   subtype candidate filtering, verified repair application, fail-closed
//!   `E_TYPED_HOLE` rejection, and `query_typed_holes` JSON/plain output).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_check::{E_TYPED_HOLE, MAX_HOLE_CANDIDATES, TypedHoleKind};
use zed_diag::{RepairOption, Severity};
use zed_driver::{
    CompileConfig, MiddleEndLevel, OracleConfig, SyntaxMode, compile_source,
    compile_source_with_cpu_tiers, compile_source_with_mode, format_source_with_mode,
    parse_cpu_tiers_flag, query_typed_holes, query_typed_holes_file, render_typed_holes,
    render_typed_holes_json, render_typed_holes_plain, verify_differential_with_mode,
    verify_multi_tier_differential,
};
use zed_opt::{
    SimdElemKind, SimdIsaKind, SimdTargetSpec, plan_multi_tier_vectorization,
    plan_tier_vectorization, simd_target_for_tier, tier_wrapper_tile_and_unroll,
};
use zed_rt::cpu_feat as rt_feat;
use zed_span::FileId;
use zed_syntax::{format_module_with_mode, parse_module_with_mode};
use zed_zir::{CpuTierSpec, IntrinsicId, ModuleBuilder, TargetArch, cpu_feat};

type TestRes = Result<(), Box<dyn Error>>;

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed-r9-intrinsics-holes-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn t1_x86_v4_sha_decoupling_and_aarch64_sve2_spec_alignment() -> TestRes {
    // 1. X86_V4 decouples SHA; SHA stays in X86_CRYPTO; zed-rt mirrors zed-zir verbatim.
    assert_eq!(
        cpu_feat::X86_V4,
        cpu_feat::X86_V3 | cpu_feat::AVX512F | cpu_feat::AES | cpu_feat::PCLMULQDQ
    );
    assert_eq!(cpu_feat::X86_V4 & cpu_feat::SHA, 0);
    assert_ne!(cpu_feat::X86_CRYPTO & cpu_feat::SHA, 0);
    assert_eq!(rt_feat::X86_V4, cpu_feat::X86_V4);
    assert_eq!(rt_feat::X86_CRYPTO, cpu_feat::X86_CRYPTO);

    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    assert_eq!(v4.req_mask, cpu_feat::X86_V4);
    assert_eq!(v4.vector_width_bits, 256);
    assert!(v4.supports_intrinsic(IntrinsicId::CryptoAesEncRound));
    assert!(v4.supports_intrinsic(IntrinsicId::CryptoClmul));
    assert!(!v4.supports_intrinsic(IntrinsicId::CryptoSha256Compress));

    let crypto = CpuTierSpec::from_name("crypto", TargetArch::X86_64)?;
    assert!(crypto.supports_intrinsic(IntrinsicId::CryptoSha256Compress));

    // 2. AArch64 SVE2 tier, bitmask parity, host-mask width, and SIMD target mapping.
    assert_eq!(
        cpu_feat::AARCH64_SVE2,
        cpu_feat::AARCH64_CRYPTO | cpu_feat::ARM_SVE2
    );
    assert_eq!(rt_feat::ARM_SVE2, cpu_feat::ARM_SVE2);
    assert_eq!(rt_feat::AARCH64_SVE2, cpu_feat::AARCH64_SVE2);

    let sve2 = CpuTierSpec::from_name("sve2", TargetArch::Aarch64)?;
    assert_eq!(sve2.name, "sve2");
    assert_eq!(sve2.arch, TargetArch::Aarch64);
    assert_eq!(sve2.req_mask, cpu_feat::AARCH64_SVE2);
    assert_eq!(sve2.vector_width_bits, 256);
    assert_eq!(simd_target_for_tier(&sve2), SimdTargetSpec::sve_evl());
    assert_eq!(simd_target_for_tier(&sve2).isa, SimdIsaKind::SveEvl);
    assert_eq!(tier_wrapper_tile_and_unroll(&sve2), (32, 8));

    let arm_base = CpuTierSpec::baseline(TargetArch::Aarch64);
    assert_eq!(simd_target_for_tier(&arm_base), SimdTargetSpec::neon());
    assert_eq!(
        CpuTierSpec::from_host_mask(TargetArch::Aarch64, cpu_feat::NEON).vector_width_bits,
        128
    );
    assert_eq!(
        CpuTierSpec::from_host_mask(TargetArch::Aarch64, cpu_feat::AARCH64_SVE2).vector_width_bits,
        256
    );
    Ok(())
}

#[test]
fn t2_middle_end_intrinsic_vec_wiring_cryptosafe_dit_and_4way_parity() -> TestRes {
    // 1. Multi-tier `--cpu-tiers baseline,v3,v4,v4+` runs middle-end `plan_multi_tier_vectorization`
    //    and records `tier_vector_plans` + `intrinsic_vec_rewrites` on `MiddleEndReport`.
    let src = r#"
compute_pop(x: i64) -> int = @equivalent if target::has_intrinsic("bit.popcount") {
    popcount(x) + 1
} else {
    popcount(x) + 1
};

main() -> (int, int) = (compute_pop(255), compute_pop(4095));
"#;
    let tiers = parse_cpu_tiers_flag("baseline,v3,v4,v4+")?;
    assert_eq!(tiers.len(), 4);
    let compiled =
        compile_source_with_cpu_tiers("mt_vec.zed", src, &tiers, CompileConfig::default())?;
    assert!(!compiled.unit.has_errors());
    let me = compiled
        .unit
        .middle_end
        .ok_or("missing middle_end report")?;
    assert_eq!(me.tier_vector_plans, 4);
    assert!(me.intrinsic_vec_rewrites >= 1);
    assert!(me.to_string().contains("tier_vector_plans=4"));

    // 4-way differential parity + cross-tier JIT/AOT parity + < 1 MB ELF + 0 live objects.
    let dir = temp_dir("mt_4way")?;
    let oracle = verify_multi_tier_differential("mt_vec.zed", src, &tiers, &dir)?;
    assert_eq!(oracle.kernel_canonical, oracle.pre_pe_jit_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.post_pe_jit_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    assert!(oracle.aot_elf_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    assert!(oracle.tier_results.len() >= 2);
    for tr in &oracle.tier_results {
        assert_eq!(tr.jit_canonical, oracle.kernel_canonical);
        assert_eq!(tr.aot_canonical, oracle.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }

    // 2. `@cryptosafe` DOIT / `ct_dit_active` isolation across tiers in `plan_multi_tier_vectorization`.
    let mut no_dit_v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    no_dit_v4.ct_dit_active = false;
    let mut dit_v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    dit_v4.ct_dit_active = true;
    let mut cs_mod = ModuleBuilder::new().finish();
    cs_mod.cpu_tiers = vec![no_dit_v4.clone(), dit_v4.clone()];
    let cs_plans = plan_multi_tier_vectorization(&cs_mod, None, SimdElemKind::I64, true)?;
    assert_eq!(cs_plans.len(), 2);
    assert!(cs_plans[0].active_intrinsics.is_empty());
    assert!(cs_plans[0].loop_plan.is_none());
    assert!(cs_plans[0].slp_plan.is_none());
    assert!(cs_plans[0].target_spec.is_cryptosafe_target);

    assert!(
        cs_plans[1]
            .active_intrinsics
            .contains(&IntrinsicId::BitPopcount)
    );
    assert!(
        !cs_plans[1]
            .active_intrinsics
            .contains(&IntrinsicId::MathSqrt)
    );
    assert!(cs_plans[1].loop_plan.is_some());
    assert!(cs_plans[1].slp_plan.is_some());
    assert!(cs_plans[1].target_spec.is_cryptosafe_target);

    // Direct single-tier cryptosafe module compiles cleanly through Release middle-end.
    let cs_src = "@cryptosafe\ncs_pop(x: i64) -> int = popcount(x);\nmain() -> int = cs_pop(15);\n";
    let cs_unit = compile_source("cs_me.zed", cs_src, CompileConfig::default())?;
    assert!(!cs_unit.has_errors());
    let cs_me = cs_unit.middle_end.ok_or("missing cryptosafe middle_end")?;
    assert!(cs_me.tier_vector_plans >= 1);

    let sve2_plan = plan_tier_vectorization(
        &cs_mod,
        &CpuTierSpec::from_name("sve2", TargetArch::Aarch64)?,
        None,
        SimdElemKind::I64,
        true,
    )?;
    assert_eq!(sve2_plan.target_spec.isa, SimdIsaKind::SveEvl);
    assert!(
        sve2_plan
            .active_intrinsics
            .contains(&IntrinsicId::CryptoAesEncRound)
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn t3_typed_holes_syntax_format_roundtrip_and_non_interference() -> TestRes {
    // Verify `?` expr & type holes parse and round-trip idempotently in BOTH Legacy & DotAssign
    // without breaking `?.` safe field access, `->?` partial arrow, or grammar `?` optional.
    let legacy_src = r#"
safe_read(r: { x: int }) -> int | #notFound = r?.x;
lookup_map(m: int ->? int, k: int) -> int | #notFound = m[k];
f(x: int) -> ? = x + 1;
g(x: int) -> ? { x + 2 }
h(flag: bool) -> int = if ? { 1 } else { 2 };
top_b: ? = 42;
"#;
    let dot_src = r#"
safe_read(r: { x: int }) -> int | #notFound = r?.x;
f(x: int) -> ? {
  y: ? = x + 1;
  y
}
g(x: int) -> int {
  z = x + 1;
  ?
}
"#;
    for (mode, src) in [
        (SyntaxMode::Legacy, legacy_src),
        (SyntaxMode::DotAssign, dot_src),
    ] {
        let mut interner = zed_intern::Interner::new();
        let p = parse_module_with_mode(FileId(0), src, &mut interner, mode);
        assert!(
            p.errors.is_empty(),
            "parse errors in {mode:?}: {:?}",
            p.errors
        );
        let formatted_once = format_source_with_mode("holes.zed", src, mode)?;
        let formatted_twice =
            format_source_with_mode("holes.zed", &formatted_once.formatted, mode)?;
        assert_eq!(formatted_once.formatted, formatted_twice.formatted);
        assert!(formatted_once.formatted.contains("-> ?"));
        assert!(formatted_once.formatted.contains("?.x"));
        let plain_fmt = format_module_with_mode(&p.arena, &interner, &p.top_decls, mode);
        let p2 = parse_module_with_mode(FileId(1), &plain_fmt, &mut interner, mode);
        assert!(
            p2.errors.is_empty(),
            "plain fmt re-parse errors: {:?}",
            p2.errors
        );
    }

    // Grammar-block `?` optional quantifier must stay completely unaffected.
    let gram_src =
        "type OptWord = Utf8String matching grammar { \"a\" \"b\"? };\nmain() -> int = 0;\n";
    let mut g_int = zed_intern::Interner::new();
    let gp = parse_module_with_mode(FileId(0), gram_src, &mut g_int, SyntaxMode::Legacy);
    assert!(gp.errors.is_empty(), "grammar `?` broke: {:?}", gp.errors);
    Ok(())
}

#[test]
fn t4_bidirectional_expr_and_type_holes_candidates_and_verified_repairs() -> TestRes {
    // 1. Expression hole in Legacy mode: bidirectional expectation, sorted subtype filtering
    //    (excludes non-subtype `s: Utf8String` and self-recursion), includes locals + params +
    //    top-level binding + zero-arg fn, and applying verified repair compiles & runs 4-way!
    let expr_src = r#"
global_n: int = 10;
zero_arg_val() -> int = 5;
wrong_global: Utf8String = "nope";
choose(b_num: int, a_num: int, label: Utf8String) -> int = {
    local c_local: int = a_num + b_num;
    ?
};
main() -> int = choose(3, 4, "hi");
"#;
    let unit = compile_source_with_mode(
        "expr_hole.zed",
        expr_src,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::Legacy,
    )?;
    assert!(
        unit.has_errors(),
        "typed hole MUST fail closed with Severity::Error"
    );
    let hole_diags: Vec<_> = unit
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_TYPED_HOLE)
        .collect();
    assert_eq!(hole_diags.len(), 1);
    assert_eq!(hole_diags[0].severity, Severity::Error);
    assert!(hole_diags[0].headline.contains("int"));

    let holes = &unit.staged.typed.typed_holes;
    assert_eq!(holes.len(), 1);
    assert_eq!(holes[0].kind, TypedHoleKind::Expr);
    assert_eq!(holes[0].enclosing_fn, "choose");
    assert_eq!(holes[0].expected_type, "int");
    let cand_names: Vec<&str> = holes[0]
        .in_scope_candidates
        .iter()
        .map(|c| c.name.as_str())
        .collect();
    assert_eq!(
        cand_names,
        vec!["a_num", "b_num", "c_local", "global_n", "zero_arg_val()"]
    );
    assert!(!cand_names.contains(&"label"));
    assert!(!cand_names.contains(&"wrong_global"));
    assert!(!cand_names.contains(&"main()"));

    // Applying the verified `c_local` repair yields a clean compiling executable!
    let c_repair = holes[0]
        .repairs
        .iter()
        .find(|r| r.edits.first().is_some_and(|e| e.replacement == "c_local"))
        .ok_or("missing `c_local` expr hole repair")?;
    let repaired_src = c_repair.apply(expr_src, unit.file_id)?;
    let clean = verify_differential_with_mode(
        "repaired_expr",
        &repaired_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(clean.kernel_canonical, "int:7");
    assert_eq!(clean.kernel_canonical, clean.aot_canonical);

    // 2. Type-annotation holes in DotAssign mode: `f(x: int) -> ? = x + 1;` and `k: ? = 42;`
    //    and block-local `y: ? = x + 10;` + local fn return hole + Form 2 closed record.
    let type_src = r#"
top_k: ? = 42;
inc(x: int) -> ? {
  y: ? = x + 10;
  helper(z: int) -> ? = z * 2;
  helper(y)
}
rec_val: ? = {
  .a = 1;
};
main() -> int = inc(top_k) + rec_val.a;
"#;
    let t_unit = compile_source_with_mode(
        "type_holes.zed",
        type_src,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    assert!(t_unit.has_errors());
    assert_eq!(t_unit.staged.typed.typed_holes.len(), 5);
    assert!(
        t_unit
            .staged
            .typed
            .typed_holes
            .iter()
            .all(|h| h.kind == TypedHoleKind::Type)
    );
    // Apply ALL 5 primary repairs simultaneously -> clean compiling DotAssign program!
    let all_edits: Vec<_> = t_unit
        .staged
        .typed
        .typed_holes
        .iter()
        .filter_map(|h| h.repairs.first().and_then(|r| r.edits.first().cloned()))
        .collect();
    assert_eq!(all_edits.len(), 5);
    let repaired_ty_src =
        RepairOption::multi("fill all type holes", all_edits).apply(type_src, t_unit.file_id)?;
    let check_repaired = compile_source_with_mode(
        "repaired_types.zed",
        &repaired_ty_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !check_repaired.has_errors(),
        "repaired type-hole program failed:\n{repaired_ty_src}\n{}",
        check_repaired.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn t5_all_literal_templates_unrecorded_type_holes_cap_and_query_json() -> TestRes {
    // Cover all canonical literal templates (bool/true/false, int[5..=10], int[..=-3],
    // f64, f32, rat, Utf8String, (), [int], #ok, Synth -> any), candidate cap (16),
    // and unrecorded type holes across parameter/alias/struct/is/initial/arrow/diff/tuple/record.
    let templates_src = r#"
h_bool() -> bool = ?;
h_true() -> true = ?;
h_pos() -> int[5..=10] = ?;
h_neg() -> int[..=-3] = ?;
h_f64() -> f64 = ?;
h_f32() -> f32 = ?;
h_rat() -> rat = ?;
h_str() -> Utf8String = ?;
h_unit() -> () = ?;
h_arr() -> [int] = ?;
h_atom() -> #ok = ?;
h_synth() = ?;
h_call(x: int) -> int = x;
call_hole() -> int = h_call(?);
unrec_param(p: ?) -> int = 1;
type UnrecAlias = (? | (? & [?]));
type UnrecDiff = int \ (!?);
struct UnrecStruct { f: (?, { a: ? }) }
unrec_arrow(fn_v: ? -> ?) -> bool = 1 is ?;
unrec_loop() -> int = loop {
    initial v: ? = 0;
    while false;
    v' = v;
}.v;
"#;
    let out = query_typed_holes("templates.zed", templates_src, SyntaxMode::Legacy)?;
    assert!(out.holes.len() >= 18);

    let find_hole = |enc: &str| {
        out.holes
            .iter()
            .find(|h| h.enclosing == enc)
            .ok_or_else(|| format!("missing hole in `{enc}`"))
    };
    let has_rep = |enc: &str, rep: &str| -> Result<bool, String> {
        Ok(find_hole(enc)?.repairs.iter().any(|r| r.replacement == rep))
    };
    assert!(has_rep("h_bool", "false")?);
    assert!(has_rep("h_true", "true")?);
    assert!(has_rep("h_pos", "5")?);
    assert!(has_rep("h_neg", "-3")?);
    assert!(has_rep("h_f64", "0.0")?);
    assert!(has_rep("h_f32", "0.0f32")?);
    assert!(has_rep("h_rat", "0r")?);
    assert!(has_rep("h_str", "\"\"")?);
    assert!(has_rep("h_unit", "()")?);
    assert!(has_rep("h_arr", "[]")?);
    assert!(has_rep("h_atom", "#ok")?);
    assert!(has_rep("h_synth", "0")?);
    assert_eq!(find_hole("call_hole")?.expected_type, "int");

    // Candidate cap (`MAX_HOLE_CANDIDATES = 16`) with 24 matching locals.
    let mut cap_src = String::from("many() -> int {\n");
    for i in 0..24 {
        cap_src.push_str(&format!("  v_{i:02}: int = {i};\n"));
    }
    cap_src.push_str("  ?\n}\n");
    let cap_out = query_typed_holes("cap.zed", &cap_src, SyntaxMode::DotAssign)?;
    assert_eq!(cap_out.holes.len(), 1);
    assert_eq!(cap_out.holes[0].candidates.len(), MAX_HOLE_CANDIDATES);
    assert_eq!(cap_out.holes[0].candidates[0].name, "v_00");
    assert_eq!(cap_out.holes[0].candidates[15].name, "v_15");

    // JSON & plain renderers + file-based query + empty-holes file.
    let json = render_typed_holes_json(&cap_out);
    assert!(json.contains("\"holes\":[{\"file\":\"cap.zed\""));
    assert!(json.contains("\"kind\":\"expr\""));
    assert!(json.contains("\"enclosing\":\"many\""));
    assert!(json.contains("\"expected_type\":\"int\""));
    assert!(json.contains("\"candidates\":["));
    assert!(json.contains("\"repairs\":["));
    let plain = render_typed_holes_plain(&cap_out);
    assert!(plain.contains("holes: 1 (cap.zed)"));
    assert!(plain.contains("candidates:"));
    assert!(plain.contains("repairs:"));
    assert_eq!(render_typed_holes(&cap_out, true), json);
    assert_eq!(render_typed_holes(&cap_out, false), plain);

    let dir = temp_dir("query_file")?;
    let clean_path = dir.join("clean.zed");
    fs::write(&clean_path, "main() -> int = 1;\n")?;
    let clean_out = query_typed_holes_file(&clean_path, SyntaxMode::Legacy)?;
    assert!(clean_out.holes.is_empty());
    assert!(render_typed_holes_plain(&clean_out).contains("holes: 0"));
    assert!(query_typed_holes_file(&dir.join("missing.zed"), SyntaxMode::Legacy).is_err());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn t6_direct_check_unit_and_edge_coverage() -> TestRes {
    // 1. Direct `zed_check::check_unit` exercising `infer_decl` (`resolve_callable_ret_ann`,
    //    `resolve_top_bind_ann`), `source = None`, all `widened_carrier_name` arms,
    //    local annotated `Decl::Bind`, shadowed locals, top-level candidate cap + multi-carrier
    //    + self-recursion skip, and every AST container in `typed_holes/scan.rs`.
    let mut direct_src = String::from(
        r#"
b_hole: ? = true;
f64_hole: ? = 1.5;
f32_hole: ? = 1.5f32;
rat_hole: ? = 1r;
str_hole: ? = "abc";
int_hole: ? = 42;
typed_ok: int = 7;
_ = 9;
multi_top: int | Utf8String = 1;
type Bounded = (0..10 -> ?) | #tag(?) | Vec(?) | int[0..=1];
sig_hole: ?;
@pure
ret_hole(x: int) -> ? = x + 1;
ret_ok(x: int) -> int = x;
self_zero() -> int = ?;
struct BoxT { v: int }
struct SubBox { import BoxT }
interface HasV { v: int }
BoxT.m(p: ?) -> int = this.v;
untyped_p(u) = u;
rich_containers(x: int) -> int {
  @pure
  local a: int = x;
  local sh: int = 1;
  local sh: int = 2;
  local _ = sh;
  local lam = (k: ?) -> k;
  local lam2 = z -> z;
  local m_res = match a { 1 where (a is ?) -> 1, _ -> 2 };
  local e_res = (if a > 0 { 1 } else { #err }) else #err -> (if 1 is ? { 0 } else { 1 });
  local _f_res = for i in [1, 2] { if i is ? { i } else { 0 } };
  local lp = loop {
    initial w = 0;
    while w < 1;
    w' = w + 1;
    if w > 5 { break; };
    until w' >= 1;
  };
  return m_res + e_res + lp.w + (if lam(1) is int { 0 } else { 0 }) + (if lam2(1) is int { 0 } else { 0 });
}
never_int() -> int[1..=2] & !1 & !2 = ?;
?;
"#,
    );
    for i in 0..20 {
        direct_src.push_str(&format!("top_i_{i:02}: int = {i};\n"));
    }
    direct_src.push_str("fill_top_cap() -> int = ?;\n");

    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &direct_src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty(), "parse errs: {:?}", parsed.errors);
    let prel = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    // Run with `source = None` (exercises `span_editable(..., None) == true`).
    let typed_none = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    assert!(typed_none.has_errors());
    assert!(typed_none.typed_holes.len() >= 15);
    assert!(
        typed_none
            .typed_holes
            .iter()
            .any(|h| h.enclosing_fn == "fill_top_cap"
                && h.in_scope_candidates.len() == MAX_HOLE_CANDIDATES)
    );
    assert!(typed_none.typed_holes.iter().any(|h| {
        h.enclosing_fn == "self_zero"
            && !h
                .in_scope_candidates
                .iter()
                .any(|c| c.name == "self_zero()")
    }));

    // 2. Prelude-linked query with top-level unnamed expr hole (`<top>` in plain renderer)
    //    and prelude `popcount` so `trusted_prelude_start` filtering executes.
    let prel_src = "use_pop(x: i64) -> int = popcount(x);\n?;";
    let prel_out = query_typed_holes("prel_hole.zed", prel_src, SyntaxMode::Legacy)?;
    assert_eq!(prel_out.holes.len(), 1);
    assert!(prel_out.holes[0].enclosing.is_empty());
    let plain = render_typed_holes_plain(&prel_out);
    assert!(plain.contains("in `<top>`"));

    // 3. Synthetic span hole exercises `span_editable(Span::synthetic(), Some(...)) == false`.
    let mut syn_int = zed_intern::Interner::new();
    let mut arena = zed_syntax::ast::AstArena::new();
    let sp = zed_span::Span::synthetic();
    let h_expr = arena.alloc_expr(zed_syntax::ast::Expr::Hole, sp);
    let d_expr = arena.alloc_decl(zed_syntax::ast::Decl::Expr(h_expr), sp);
    let syn_prel = zed_check::standard_prelude_with_collections(&mut syn_int);
    let syn_res = zed_resolve::resolve_unit(&arena, &[d_expr], &syn_int, &syn_prel);
    let syn_typed = zed_check::check_unit(&arena, &[d_expr], &syn_res, &mut syn_int, Some("?;"));
    assert_eq!(syn_typed.typed_holes.len(), 1);
    assert!(syn_typed.typed_holes[0].repairs.is_empty());

    // 4. Wildcard-leading tuple bind type hole `(_, tup_y): ? = (1, 2);` via staged query.
    let wild_out = query_typed_holes(
        "wild_tup.zed",
        "(_, tup_y): ? = (1, 2);\nmain() -> int = tup_y;\n",
        SyntaxMode::Legacy,
    )?;
    assert_eq!(wild_out.holes.len(), 1);
    assert!(wild_out.holes[0].enclosing.is_empty());

    // 5. A `@cryptosafe` module takes the `O(1)` Release skip path, which computes no tier
    // vector plan; the same broken module under a `cpu_tiers` table still fails closed through
    // `run_tier_vector_plan_only`.
    let mut broken_cs = ModuleBuilder::new().finish();
    let mut b_int = zed_intern::Interner::new();
    broken_cs.funcs.push(zed_zir::FuncDef {
        name: b_int.intern("bad_cs"),
        body: zed_zir::RegionId(999),
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    let mut broken_tiers = broken_cs.clone();
    broken_cs.cryptosafe_funcs.push(zed_zir::FuncId(0));
    let (cs_opt, cs_rep) =
        zed_driver::middle_end::optimize_residual(&broken_cs, &b_int, MiddleEndLevel::Release)?;
    assert!(cs_opt.is_none());
    assert_eq!(cs_rep.skipped, Some("cryptosafe_funcs"));
    assert_eq!(cs_rep.tier_vector_plans, 0);
    broken_tiers
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::host()));
    assert!(
        zed_driver::middle_end::optimize_residual(&broken_tiers, &b_int, MiddleEndLevel::Release)
            .is_err()
    );
    Ok(())
}
