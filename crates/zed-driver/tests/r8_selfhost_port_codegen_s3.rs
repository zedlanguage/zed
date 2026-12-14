//! Pure-Zed self-host port verification for `zed/selfhost/codegen/` Shard 3 (`rt_coll .. wasm/simd`):
//! per-file hygiene, `CanonFmt(DotAssign)` stability, 100% 68-file `Mirrors:` coverage, 100%
//! transitive reachability, zero-diagnostic typechecks, Rust-vs-Zed differential parity against
//! `zed_codegen::*`, live `.zed` mutation negative control, and 4-way `< 1 MB` stripped AOT ELF audit.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_codegen_s3/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;

use helpers::{
    Oracle, StagedWorkspace, TestRes, bytes_val, codegen_dir, codegen_module, dot_pkg_config, hex,
    zed_files,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::simd::{
    FastDivParams, SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, SimdVecBinOp,
    eval_canonical_tree_reduce_ref_i64, eval_map_affine_ref_i64, eval_slp_ref_i64,
    eval_stencil_1d_ref_i64, inspect_simd_kernel_codegen,
};
use zed_codegen::static_syscall_elf::{
    MinimalStaticPlan, StaticElfArch, StaticWrite, emit_minimal_static_elf,
};
use zed_codegen::strategy::{
    NumericCarrier, SpeculativeSelectCandidate, TargetKind, catalog_digest,
    cranelift_default_pipeline, evaluate_speculative_select, manifest_digest,
    mlir_default_pipeline, target_profile, validate_carrier_on_target, validate_lowering_plan,
    validate_pure_zed_plan,
};
use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, analyze_func_tail_calls,
    analyze_module_opts, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, encode_binary, plan_module_rc,
};

/// Exact 68 non-test Rust production files belonging to `zed-codegen` Shard 3.
const SHARD3_RUST_FILES: [&str; 68] = [
    "rt_coll.rs",
    "rt_coll_map.rs",
    "rt_coll_seq.rs",
    "rt_discard.rs",
    "rt_join_nway.rs",
    "rt_join_ops.rs",
    "rt_join_scan.rs",
    "rt_join_scan_par.rs",
    "rt_join_scan_par_tuple.rs",
    "rt_join_seq.rs",
    "rt_join_seq_ops.rs",
    "rt_join_seq_slice.rs",
    "rt_join_summary.rs",
    "rt_owned.rs",
    "rt_remap.rs",
    "rt_restitute.rs",
    "rt_shims.rs",
    "rt_str.rs",
    "rt_symbols.rs",
    "simd.rs",
    "simd/emit.rs",
    "simd/exec.rs",
    "simd/ir_fastdiv_bounds.rs",
    "simd/ir_reduce_evl.rs",
    "simd/ir_vec.rs",
    "simd/plan.rs",
    "simd/reference.rs",
    "simd/types.rs",
    "ssa_coll.rs",
    "ssa_ctrl.rs",
    "ssa_ctrl_branch.rs",
    "ssa_entry.rs",
    "ssa_lower.rs",
    "ssa_lower_ext.rs",
    "ssa_lower_frame.rs",
    "ssa_lower_fuel.rs",
    "ssa_lower_fuel/cleanup.rs",
    "ssa_lower_fuel/ledger.rs",
    "ssa_lower_fuel/scc.rs",
    "ssa_lower_fuel/trampoline.rs",
    "ssa_lower_par_bool.rs",
    "ssa_lower_par_bool_inline.rs",
    "ssa_ports.rs",
    "ssa_prim.rs",
    "ssa_restitute.rs",
    "ssa_restitute_ops.rs",
    "ssa_share.rs",
    "static_syscall_elf.rs",
    "str_ops.rs",
    "strategy.rs",
    "strategy/catalog.rs",
    "strategy/catalog_data.rs",
    "strategy/profiles.rs",
    "strategy/pure_zed.rs",
    "strategy/spec_policy.rs",
    "strategy/targets.rs",
    "strategy/validate.rs",
    "tail_call.rs",
    "tail_lower.rs",
    "tree_shake_cg.rs",
    "trmc_validate.rs",
    "trmc_validate/flow.rs",
    "wasm.rs",
    "wasm/control.rs",
    "wasm/lower.rs",
    "wasm/module.rs",
    "wasm/prim.rs",
    "wasm/simd.rs",
];

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_decl = |i: usize| -> bool {
        let l = lines[i];
        if l.is_empty() || l.starts_with([' ', '/', ')', '}', ']']) || l.starts_with("import ") {
            return false;
        }
        let prev = i.checked_sub(1).map_or("", |p| lines[p]);
        !(prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{'))
    };
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        let kw = matches!(first, Some("import" | "struct" | "type"));
        !kw && l.contains('(') && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let pad = |l: &str| l.trim().is_empty() || l.starts_with("///");
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        assert!(
            end - start <= 80,
            "{rel}:{}: fn LOC {} > 80",
            start + 1,
            end - start
        );
    }
}

fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(
        canon.formatted, again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &int1,
        &p1.top_decls,
        &p2.arena,
        &int2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
}

fn extract_codegen_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches('"');
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("codegen.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("codegen.{raw}"));
        }
    }
}

fn build_arith_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(it.intern("main"), &[], true, sp)?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(19)), int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(23)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[c1, c2], int_f, sp)?;
    b.set_region_results(body, &[sum])?;
    b.set_entry(fid);
    Ok((b.finish(), it))
}

fn build_mutual_scc_and_tail_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        it.intern("even"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (f1, r1, p1) = b.begin_function(
        it.intern("odd"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (f2, r2, p2) = b.begin_function(
        it.intern("countdown"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_f3, r3, _) = b.begin_function(it.intern("dead_fn"), &[], false, sp)?;

    for (rid, pv, callee, cmp_op, base_val) in [
        (r0, p0[0], f1, PrimOp::Eq, 1),
        (r1, p1[0], f0, PrimOp::Eq, 0),
        (r2, p2[0], f2, PrimOp::Le, 0),
    ] {
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(rid, cmp_op, &[pv, z], bool_f.clone(), sp)?;
        let (rf, rfp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, one) = b.emit_const(rf, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, dec) = b.emit_prim(rf, PrimOp::Sub, &[rfp[0], one], int_f.clone(), sp)?;
        let (_, call) = b.emit_apply(
            rf,
            ApplyTarget::Direct(callee),
            &[dec],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rf, &[call[0]])?;
        let (rt, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, tv) = b.emit_const(rt, ConstVal::Int(Int::from(base_val)), int_f.clone(), sp)?;
        b.set_region_results(rt, &[tv])?;
        let (_, g) = b.emit_gamma(
            rid,
            cond,
            &[pv],
            &[rf, rt],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rid, &[g[0]])?;
    }
    let (_, dc) = b.emit_const(r3, ConstVal::Int(Int::from(99)), int_f, sp)?;
    b.set_region_results(r3, &[dc])?;
    b.set_entry(f0);
    Ok((b.finish(), it))
}

#[test]
fn shard3_hygiene_canon_fmt_mirrors_and_reachability() -> TestRes {
    let base = codegen_dir();
    let files = zed_files(&base)?;
    assert!(files.len() >= 67, "found only {} .zed files", files.len());
    assert!(
        !base.join("lib.zed").exists(),
        "Shard 3 must NOT create zed/selfhost/codegen/lib.zed"
    );

    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();

    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        assert!(src.starts_with("//!"), "{rel}: missing //! header");
        assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: over 110 cols",
                idx + 1
            );
            assert!(
                !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel}:{}: in-block local",
                idx + 1
            );
            assert!(
                !line.contains("else _ ->"),
                "{rel}:{}: banned else _ ->",
                idx + 1
            );
        }
        check_max_fn_loc(&rel, &src);
        check_canon_fmt(&rel, &src)?;

        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(r) = tok.strip_prefix("crates/zed-codegen/src/") {
                    mirrored.insert(r.trim_end_matches('.').to_owned());
                }
            }
        }
        let m = codegen_module(path)?;
        let mut imps = BTreeSet::new();
        extract_codegen_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }

    let expected: BTreeSet<String> = SHARD3_RUST_FILES.iter().map(|s| (*s).to_owned()).collect();
    let missing: Vec<_> = expected.difference(&mirrored).collect();
    assert!(missing.is_empty(), "missing Shard 3 Mirrors: {missing:?}");

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for m in &all_mods {
        if (m.starts_with("codegen.tests_s1.")
            || m.starts_with("codegen.tests_s2.")
            || m.starts_with("codegen.tests_s3.")
            || matches!(
                m.as_str(),
                "codegen.shard1" | "codegen.shard2" | "codegen.shard3" | "codegen.delta_sync"
            ))
            && visited.insert(m.clone())
        {
            queue.push_back(m.clone());
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<_> = all_mods.difference(&visited).collect();
    assert!(
        unreached.is_empty(),
        "unreached Shard 3 modules: {unreached:?}"
    );
    Ok(())
}

#[test]
fn shard3_all_modules_typecheck_with_zero_diagnostics() -> TestRes {
    let files = zed_files(&codegen_dir())?;
    let ws = StagedWorkspace::new("tc_all")?;
    let mut src = String::from("//! Typecheck entry importing every Shard 3 module.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", codegen_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_s3.zed", &src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw("tc_all", &linked);
        return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
    }
    Ok(())
}

#[test]
fn differential_parity_strategy_and_mutation_negative_control() -> TestRes {
    let glue = r#"//! Strategy differential parity glue.
import codegen.tests_s3.probe_strategy as ps;

/// Forwarding wrapper for strategy digests.
probe_strategy_digests() -> Utf8String = ps.probe_strategy_digests();

/// Forwarding wrapper for strategy lowering validation.
probe_strategy_validate_lowering(t: int, m: bool, ct: bool) -> Utf8String = ps.probe_strategy_validate_lowering(t, m, ct);

/// Forwarding wrapper for pure-Zed strategy validation.
probe_strategy_validate_pure_zed(t: int, ct: bool) -> Utf8String = ps.probe_strategy_validate_pure_zed(t, ct);

/// Forwarding wrapper for carrier validation.
probe_strategy_carrier(t: int, c: int) -> Utf8String = ps.probe_strategy_carrier(t, c);

/// Forwarding wrapper for speculation policy.
probe_strategy_speculation(t: int, cu: int, au: int, ct: bool) -> Utf8String = ps.probe_strategy_speculation(t, cu, au, ct);

/// Entry point.
main() -> int {
  1
}
"#;
    let sh = Oracle::compile(
        "diff_strategy",
        glue,
        &[
            "probe_strategy_digests",
            "probe_strategy_validate_lowering",
            "probe_strategy_validate_pure_zed",
            "probe_strategy_carrier",
            "probe_strategy_speculation",
        ],
    )?;

    let expected_digests = format!("{}|{}", hex(&manifest_digest()), hex(&catalog_digest()));
    assert_eq!(
        sh.call_str("probe_strategy_digests", &[])?,
        expected_digests
    );

    let targets = [
        (0, TargetKind::X86_64Avx2),
        (1, TargetKind::X86_64Avx512),
        (4, TargetKind::WasmSimd128),
        (6, TargetKind::McuCortexM),
        (8, TargetKind::HdlVerilog),
        (11, TargetKind::GpuMetal),
    ];
    for &(code, tk) in &targets {
        let prof = target_profile(tk);
        for use_mlir in [false, true] {
            for is_ct in [false, true] {
                let passes = if use_mlir {
                    mlir_default_pipeline()
                } else {
                    cranelift_default_pipeline()
                };
                let rust = match validate_lowering_plan(&prof, passes, is_ct) {
                    Ok(p) => format!("ok:{}", hex(&p.plan_digest)),
                    Err(_) => "err".to_owned(),
                };
                let zed = sh.call_str(
                    "probe_strategy_validate_lowering",
                    &[
                        Value::Int(Int::from(code)),
                        Value::Bool(use_mlir),
                        Value::Bool(is_ct),
                    ],
                )?;
                assert_eq!(zed, rust, "lowering mismatch for {tk:?}");
            }
        }
        for is_ct in [false, true] {
            let rust = match validate_pure_zed_plan(tk, is_ct) {
                Ok(p) => format!("ok:{}", hex(&p.plan_digest)),
                Err(_) => "err".to_owned(),
            };
            let zed = sh.call_str(
                "probe_strategy_validate_pure_zed",
                &[Value::Int(Int::from(code)), Value::Bool(is_ct)],
            )?;
            assert_eq!(zed, rust, "pure_zed mismatch for {tk:?}");
        }
        for (cc, carrier) in [
            (0, NumericCarrier::I64),
            (1, NumericCarrier::F64),
            (4, NumericCarrier::FixedPoint),
        ] {
            let rust = match validate_carrier_on_target(&prof, carrier) {
                Ok(zed_codegen::strategy::LowerSupport::Native) => "native",
                Ok(zed_codegen::strategy::LowerSupport::VerifiedEmulation) => "emu",
                _ => "blocked",
            };
            let zed = sh.call_str(
                "probe_strategy_carrier",
                &[Value::Int(Int::from(code)), Value::Int(Int::from(cc))],
            )?;
            assert_eq!(zed, rust, "carrier mismatch for {tk:?} / {carrier:?}");
        }
    }

    let cand = SpeculativeSelectCandidate {
        is_cryptosafe_or_secret: false,
        has_external_side_effect: false,
        guard_independent_trap_free: true,
        disabled_by_flag: false,
        cond_est_us: 40,
        arm_est_us: 40,
        arm_count: 2,
        mem_headroom_pct_needed: 10,
    };
    assert!(evaluate_speculative_select(&target_profile(TargetKind::X86_64Avx2), cand).is_ok());
    assert_eq!(
        sh.call_str(
            "probe_strategy_speculation",
            &[
                Value::Int(Int::from(0)),
                Value::Int(Int::from(40)),
                Value::Int(Int::from(40)),
                Value::Bool(false),
            ],
        )?,
        "ok"
    );
    assert_eq!(
        sh.call_str(
            "probe_strategy_speculation",
            &[
                Value::Int(Int::from(0)),
                Value::Int(Int::from(40)),
                Value::Int(Int::from(40)),
                Value::Bool(true),
            ],
        )?,
        "ct"
    );

    let ws_mut = StagedWorkspace::new("mut_strategy")?;
    ws_mut.mutate(
        "strategy/profiles.zed",
        "\"x86_64-avx2\"",
        "\"x86_64-avx2-mut\"",
    )?;
    let sh_mut =
        Oracle::compile_with_ws("mut_strategy", ws_mut, glue, &["probe_strategy_digests"])?;
    assert_ne!(
        sh_mut.call_str("probe_strategy_digests", &[])?,
        expected_digests,
        "mutating live strategy/profiles.zed must alter manifest_digest"
    );
    Ok(())
}

#[test]
fn differential_parity_simd_fastdiv_plans_and_reference() -> TestRes {
    let glue = r#"//! SIMD differential parity glue.
import codegen.tests_s3.probe_simd as ps;

/// Forwarding wrapper for FastDiv probe.
probe_simd_fast_div(d: int, n: int) -> Utf8String = ps.probe_simd_fast_div(d, n);

/// Forwarding wrapper for SIMD plan digest probe.
probe_simd_plan_digest(k: int) -> Utf8String = ps.probe_simd_plan_digest(k);

/// Forwarding wrapper for SIMD reference + exec probe.
probe_simd_ref_and_exec(n: int) -> int = ps.probe_simd_ref_and_exec(n);

/// Entry point.
main() -> int {
  1
}
"#;
    let sh = Oracle::compile(
        "diff_simd",
        glue,
        &[
            "probe_simd_fast_div",
            "probe_simd_plan_digest",
            "probe_simd_ref_and_exec",
        ],
    )?;

    for &(div, num) in &[(1, -17), (8, -17), (7, -10), (7, 100), (13, -1000), (0, 5)] {
        let rust = match FastDivParams::compute(div) {
            Err(_) => "err".to_owned(),
            Ok(p) => {
                let (q, r) = p.eval_ref(num);
                format!(
                    "{},{},{},{},{},{}|{q},{r}",
                    u8::from(p.is_power_of_two),
                    p.pow2_shift,
                    p.magic_mul,
                    p.post_shift,
                    p.bias_quot,
                    p.bias_rem
                )
            }
        };
        let zed = sh.call_str(
            "probe_simd_fast_div",
            &[Value::Int(Int::from(div)), Value::Int(Int::from(num))],
        )?;
        assert_eq!(zed, rust, "FastDiv mismatch for div={div} num={num}");
    }

    let plan_cases = [
        (
            0,
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 2.0_f64.to_bits(),
                bias_bits: 1.0_f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
        ),
        (
            1,
            SimdKernelOp::FastDivLoop {
                params: FastDivParams::compute(7)?,
            },
        ),
        (2, SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true }),
        (
            3,
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 2.0_f64.to_bits(),
                bias_bits: 0,
                tail: SimdTailMode::EvlPredicated,
            },
        ),
        (
            4,
            SimdKernelOp::SlpPackedBinOp {
                elem: SimdElem::I64,
                op: SimdVecBinOp::Add,
                lanes: 4,
            },
        ),
    ];
    for (code, op) in plan_cases {
        let rust =
            match SimdKernelPlan::new(format!("k_{code}"), TargetKind::X86_64Avx2, op, false, true)
            {
                Err(zed_codegen::simd::SimdLowerError::TargetBlocker { feature, .. }) => {
                    format!("err:blocker:{feature}")
                }
                Err(_) => "err:other".to_owned(),
                Ok(plan) => {
                    let rep = inspect_simd_kernel_codegen(&plan, zed_codegen::OptLevel::Speed)?;
                    format!(
                        "ok:{}:{}:{}:{}",
                        hex(&plan.plan_digest),
                        u8::from(rep.uses_simd_types),
                        u8::from(rep.has_hw_div_op),
                        u8::from(rep.has_unsigned_bounds_cmp),
                    )
                }
            };
        let zed = sh.call_str("probe_simd_plan_digest", &[Value::Int(Int::from(code))])?;
        assert_eq!(zed, rust, "SimdKernelPlan mismatch for kind {code}");
    }

    let n = 12usize;
    let xs: Vec<i64> = (0..n).map(|i| (i as i64) - 3).collect();
    let mut aff = vec![0i64; n];
    eval_map_affine_ref_i64(&xs, 3, 5, &mut aff);
    let red = eval_canonical_tree_reduce_ref_i64(&aff);
    let mut st = vec![0i64; n];
    eval_stencil_1d_ref_i64(&xs, 1, 2, 1, &mut st);
    let mut slp = vec![0i64; 4];
    eval_slp_ref_i64(
        SimdVecBinOp::Add,
        &[1, 2, 3, 4],
        &[10, 20, 30, 40],
        &mut slp,
    );
    assert_eq!(
        sh.call_int(
            "probe_simd_ref_and_exec",
            &[Value::Int(Int::from(n as i64))]
        )?,
        red + st[0] + slp[3]
    );
    Ok(())
}

#[test]
fn differential_parity_wasm_tail_fuel_trmc_ssa_and_rt() -> TestRes {
    let glue = r#"//! Wasm, tail-call, fuel SCC, TRMC, tree-shake, SSA, and runtime parity glue.
import codegen.tests_s3.probe_rt_ops as pr;
import codegen.tests_s3.probe_wasm_ssa as pw;

/// Forwarding wrapper for Wasm WAT lowering.
probe_wasm_lower_wat(bs: [int], is_wasi: bool) -> Utf8String = pw.probe_wasm_lower_wat(bs, is_wasi);

/// Forwarding wrapper for tail-call counts.
probe_tail_call_counts(bs: [int]) -> Utf8String = pw.probe_tail_call_counts(bs);

/// Forwarding wrapper for fuel SCC plan.
probe_fuel_scc(bs: [int], limit: int) -> Utf8String = pw.probe_fuel_scc(bs, limit);

/// Forwarding wrapper for TRMC validation.
probe_trmc_validate(bs: [int]) -> Utf8String = pw.probe_trmc_validate(bs);

/// Forwarding wrapper for tree-shake and SSA lowering.
probe_tree_shake_and_ssa(bs: [int]) -> Utf8String = pw.probe_tree_shake_and_ssa(bs);

/// Forwarding wrapper for static-syscall ELF64 emission.
probe_static_syscall_elf(is_aarch64: bool, exit_code: int, payload: [int]) -> Utf8String =
  pw.probe_static_syscall_elf(is_aarch64, exit_code, payload);

/// Forwarding wrapper for runtime helper smoke check.
probe_rt_helpers_smoke() -> int = pr.probe_rt_helpers_smoke();

/// Entry point.
main() -> int {
  1
}
"#;
    let sh = Oracle::compile(
        "diff_wasm_ssa_rt",
        glue,
        &[
            "probe_wasm_lower_wat",
            "probe_tail_call_counts",
            "probe_fuel_scc",
            "probe_trmc_validate",
            "probe_tree_shake_and_ssa",
            "probe_static_syscall_elf",
            "probe_rt_helpers_smoke",
        ],
    )?;

    let (arith_zir, arith_it) = build_arith_zir()?;
    let arith_bytes = encode_binary(&arith_zir, &arith_it)?;
    let mut dec_it = Interner::new();
    let dec_atoms = AtomTable::from_interner(&mut dec_it);
    let decoded_arith = zed_zir::decode_binary(&arith_bytes, &mut dec_it)?;
    for (is_wasi, host) in [(false, WasmHost::Standalone), (true, WasmHost::Wasi)] {
        let rust_wat = format!(
            "ok:{}",
            lower_wat(&decoded_arith, &dec_it, dec_atoms, host)?
        );
        let zed_wat = sh.call_str(
            "probe_wasm_lower_wat",
            &[bytes_val(&arith_bytes), Value::Bool(is_wasi)],
        )?;
        assert_eq!(zed_wat, rust_wat, "WAT mismatch for {host:?}");
    }

    let (scc_zir, scc_it) = build_mutual_scc_and_tail_zir()?;
    let scc_bytes = encode_binary(&scc_zir, &scc_it)?;
    let rc_plan = plan_module_rc(&scc_zir)?;
    let opt = analyze_module_opts(&scc_zir, &rc_plan, false);
    let rust_tails: Vec<String> = scc_zir
        .funcs
        .iter_enumerated()
        .map(|(fid, fd)| {
            analyze_func_tail_calls(&scc_zir, &rc_plan, &opt, fid, fd.body)
                .tail_call_count()
                .to_string()
        })
        .collect();
    assert_eq!(
        sh.call_str("probe_tail_call_counts", &[bytes_val(&scc_bytes)])?,
        rust_tails.join(",")
    );

    let fuel = FuelLimits::new().with_limit(FuncId(0), 25);
    let rust_scc = FuelSccPlan::build(&scc_zir, &fuel);
    let rust_scc_str: Vec<String> = (0..scc_zir.funcs.len())
        .map(|i| {
            let fid = FuncId(i as u32);
            let eff = rust_scc
                .effective_limit(fid)
                .map_or_else(|| "-".to_owned(), |v| v.to_string());
            let same = i32::from(
                rust_scc.effective_limit(fid).is_some()
                    && rust_scc.scc_id_of(FuncId(0)) == rust_scc.scc_id_of(fid),
            );
            format!("{eff}:{same}:{}", rust_scc.scc_id_of(fid))
        })
        .collect();
    assert_eq!(
        sh.call_str(
            "probe_fuel_scc",
            &[bytes_val(&scc_bytes), Value::Int(Int::from(25))],
        )?,
        rust_scc_str.join(";")
    );
    assert_eq!(
        sh.call_str("probe_trmc_validate", &[bytes_val(&scc_bytes)])?,
        "ok"
    );
    let ssa_out = sh.call_str("probe_tree_shake_and_ssa", &[bytes_val(&scc_bytes)])?;
    assert!(
        ssa_out.starts_with("3:6:"),
        "expected defensive tree-shake 4->3 funcs & 6 lowered IR defs, got `{ssa_out}`"
    );
    let static_plan = MinimalStaticPlan {
        writes: vec![StaticWrite {
            fd: 1,
            bytes: b"Hi\n".to_vec(),
        }],
        exit_code: 0,
    };
    for (is_a64, arch) in [
        (false, StaticElfArch::X86_64),
        (true, StaticElfArch::Aarch64),
    ] {
        let rust_elf: Vec<String> = emit_minimal_static_elf(&static_plan, arch)
            .into_iter()
            .map(|b| b.to_string())
            .collect();
        let zed_elf = sh.call_str(
            "probe_static_syscall_elf",
            &[
                Value::Bool(is_a64),
                Value::Int(Int::from(0)),
                bytes_val(b"Hi"),
            ],
        )?;
        assert_eq!(
            zed_elf,
            rust_elf.join(","),
            "static_syscall_elf mismatch for {arch:?}"
        );
    }
    assert_eq!(sh.call_int("probe_rt_helpers_smoke", &[])?, 399);
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_audit_for_shard3() -> TestRes {
    let entry_src = r#"//! 4-way differential + stripped AOT ELF probe for Shard 3.
import codegen.tests_s3.probe_simd.{probe_simd_ref_and_exec};
import codegen.tests_s3.probe_strategy.{probe_strategy_profile_bits};

/// Entry point returning deterministic combined SIMD + strategy checksum.
main() -> int {
  probe_simd_ref_and_exec(8) + probe_strategy_profile_bits(0)
}
"#;
    let ws = StagedWorkspace::new("four_way_s3")?;
    let entry = ws.write_entry("four_way_entry.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "s3_four_way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "s3_four_way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in 4-way JIT");
    assert_eq!(jit_out.canonical, rep.aot_canonical);

    let bin_path = ws.root.join("codegen_s3_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "leaked compiler symbols: {bad_syms:?}");
    Ok(())
}
