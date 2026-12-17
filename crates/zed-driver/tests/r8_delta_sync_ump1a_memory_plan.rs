//! UMP-1A-SELFHOST (`zed/selfhost/zir/memory_plan*.zed`) & `hoist_zip` (`zed/selfhost/opt/hoist_zip*.zed`)
//! Rust-to-Zed bit-for-bit differential parity, 4-way `< 1 MB` stripped AOT ELF audit, and
//! Core-0 hardware-PMU `1x -> 8x` linear-scaling suite.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use std::collections::BTreeMap;

use corpus::{lower_zed_to_zir_wire, wrap_glue};
use helpers::{StagedWorkspace, TestRes, dot_pkg_config};
use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Term, Value, eval_with_interner};
use zed_num::Int;
use zed_opt::cross_fn_fuse::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, StaticCard, StaticMemoryPlan,
    ZirModule, ZirType, encode_binary, plan_module_rc, plan_static_memory,
    verify_param_seeds_inductive,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const UMP1A_GLUE_IMPORTS: &str = "import intern.interner.{interner_new};\n\
import num.error.{int_dec_str};\n\
import opt.tests.hoist_zip_test.{test_deforest_indexable_producer_positive, \
test_deforest_rejects_escaping_mid, test_deforest_rejects_failable_elem_op, \
test_deforest_rejects_unsupported_read};\n\
import zir.codec_bin.{decode_binary};\n\
import zir.memory_plan.{StaticCard, StaticMemoryPlan, static_memory_plan_digest};\n\
import zir.memory_plan_eval.{plan_static_memory, verify_param_seeds_inductive};\n\
import zir.rc_insert.{plan_module_rc};\n";

const UMP1A_GLUE_DEFS: &str = r#"
local fmt_plan(p: StaticMemoryPlan) -> Utf8String {
  nmask = loop i {
    initial .acc = 0;
    while i < p.node_elisions.len;
    acc' = match p.node_elisions[i] {
      #outOfBounds -> acc,
      ne -> acc
        + (if ne.elide_cow_check then 1 else 0)
        + (if ne.unconditional_reuse then 2 else 0)
        + (if ne.unconditional_dismantle then 4 else 0)
        + ne.unique_pre_drop_mask
        + ne.shared_pre_drop_mask,
    };
  }.acc;
  s = p.stats;
  static_memory_plan_digest(p).to_hex ++ "|" ++ int_dec_str(s.unique_values)
    ++ "|" ++ int_dec_str(s.known_shared_values) ++ "|" ++ int_dec_str(s.borrowed_values)
    ++ "|" ++ int_dec_str(s.stack_local_values) ++ "|" ++ int_dec_str(s.elided_cow_checks)
    ++ "|" ++ int_dec_str(s.unconditional_reuses) ++ "|" ++ int_dec_str(s.unconditional_dismantles)
    ++ "|" ++ int_dec_str(s.unique_drops) ++ "|" ++ int_dec_str(s.shared_drops)
    ++ "|" ++ int_dec_str(nmask)
}

probe_memory_plan(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> match plan_module_rc(fx[1]) {
    #err(_) -> "rc_err",
    #ok(rc) -> match plan_static_memory(fx[1], rc) {
      #err(_) -> "plan_err",
      #ok(plan) -> fmt_plan(plan),
    },
  },
};

probe_forged_seed_rejected(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> match plan_module_rc(fx[1]) {
    #err(_) -> "rc_err",
    #ok(rc) -> {
      seeds: [[StaticCard]] = [[#unique]];
      match verify_param_seeds_inductive(fx[1], rc, seeds) {
        #ok(_) -> "accepted",
        #err(v) -> "rejected:" ++ int_dec_str(v.func) ++ ":" ++ int_dec_str(v.param_index),
      }
    },
  },
};

probe_hoist_zip_suite() -> Utf8String {
  b0 = if test_deforest_indexable_producer_positive() then 1 else 0;
  b1 = if test_deforest_rejects_escaping_mid() then 2 else 0;
  b2 = if test_deforest_rejects_unsupported_read() then 4 else 0;
  b3 = if test_deforest_rejects_failable_elem_op() then 8 else 0;
  int_dec_str(b0 + b1 + b2 + b3)
}

"#;

struct KernelOracle {
    unit: zed_driver::CompiledUnit,
    _ws: StagedWorkspace,
}

impl KernelOracle {
    fn compile(tag: &str, glue: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("oracle_glue.zed", glue)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut cfg = CompileConfig::at(MiddleEndLevel::Off);
        cfg.use_prelude = false;
        let unit = compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        Ok(Self { unit, _ws: ws })
    }

    fn call_str(
        &mut self,
        fn_name: &str,
        bytes_arg: Option<&[u8]>,
    ) -> Result<String, Box<dyn std::error::Error>> {
        let target_sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let elab = self.unit.elaborated().ok_or("missing elaborated unit")?;
        let fn_sym = elab
            .kernel
            .functions
            .iter()
            .find_map(|&(n, _, s)| (n == target_sym).then_some(s))
            .ok_or_else(|| format!("missing kernel fn `{fn_name}`"))?;
        let mut arena = elab.kernel.arena.clone();
        let callee = arena.alloc(Term::Var(fn_sym));
        let args = if let Some(bs) = bytes_arg {
            let tup = Value::Tuple(bs.iter().map(|&b| Value::Int(Int::from(b))).collect());
            vec![arena.alloc(Term::Lit(tup))]
        } else {
            Vec::new()
        };
        let mut body = arena.alloc(Term::App { callee, args });
        for &(sym, val_term) in elab.kernel.preamble.iter().rev() {
            body = arena.alloc(Term::Let {
                name: sym,
                value: val_term,
                body,
            });
        }
        let atoms = BuiltinAtoms::from_interner(&mut self.unit.interner);
        let mut env = BTreeMap::new();
        let val = eval_with_interner(&arena, body, &mut env, atoms, &self.unit.interner)?;
        match val {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("expected string from `{fn_name}`, got {other:?}").into()),
        }
    }
}

fn format_rust_plan(p: &StaticMemoryPlan) -> String {
    let mut nmask: u64 = 0;
    for (_, ne) in p.node_elisions.iter() {
        nmask = nmask
            .wrapping_add(u64::from(ne.elide_cow_check))
            .wrapping_add(u64::from(ne.unconditional_reuse) * 2)
            .wrapping_add(u64::from(ne.unconditional_dismantle) * 4)
            .wrapping_add(ne.unique_pre_drop_mask)
            .wrapping_add(ne.shared_pre_drop_mask);
    }
    let s = &p.stats;
    format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{nmask}",
        p.digest().to_hex(),
        s.unique_values,
        s.known_shared_values,
        s.borrowed_values,
        s.stack_local_values,
        s.elided_cow_checks,
        s.unconditional_reuses,
        s.unconditional_dismantles,
        s.unique_drops,
        s.shared_drops,
    )
}

fn build_linear_scale_module(n_steps: usize) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, body, _) = b.begin_function(interner.intern("scale_main"), &[], true, sp)?;
    let (_, mut acc) = b.emit_prim(body, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    for i in 0..n_steps {
        let (_, pushed) = b.emit_prim(body, PrimOp::ArrayPush, &[acc, c1], arr_f.clone(), sp)?;
        acc = pushed;
        if (i & 7) == 7 {
            let (_, tmp) = b.emit_prim(body, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
            let (_, _l) = b.emit_prim(body, PrimOp::ArrayLen, &[tmp], int_f.clone(), sp)?;
        }
    }
    let (_, out_len) = b.emit_prim(body, PrimOp::ArrayLen, &[acc], int_f, sp)?;
    b.set_region_results(body, &[out_len])?;
    b.set_entry(fid);
    Ok(b.finish())
}

fn build_exported_param_module() -> Result<(ZirModule, Interner), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, body, ps) = b.begin_function(
        interner.intern("exp_arr"),
        &[ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, pushed) = b.emit_prim(body, PrimOp::ArrayPush, &[ps[0], c1], arr_f, sp)?;
    let (_, len_v) = b.emit_prim(body, PrimOp::ArrayLen, &[pushed], int_f, sp)?;
    b.set_region_results(body, &[len_v])?;
    b.set_entry(fid);
    Ok((b.finish(), interner))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r8_ump1a_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_rust_vs_zed_memory_plan_bit_parity_and_forged_seed_guard() -> TestRes {
    let glue = wrap_glue(UMP1A_GLUE_IMPORTS, UMP1A_GLUE_DEFS);
    let mut oracle = KernelOracle::compile("r8_ump1a_parity", &glue)?;
    let fixtures: [(&str, &str); 7] = [
        (
            "cow_unique_chain",
            "main() -> int { xs = [1, 2, 3].push(4).push(5); xs.len }\n",
        ),
        (
            "stack_local_box",
            "main() -> int { t = (10, 20); t[0] + t[1] }\n",
        ),
        (
            "gamma_branch_join",
            "pick(b: bool) -> int { a = [1, 2]; c = if b then a.push(3) else [9]; c.len }\n\
             main() -> int = pick(true);\n",
        ),
        (
            "theta_loop_acc",
            "main() -> int =\n\
             loop i { initial .xs: [int] = []; while i < 5; xs' = xs.push(i); }.xs.len;\n",
        ),
        (
            "else_handle_read",
            "main() -> int { xs = [7, 8, 9]; xs[1] else #outOfBounds -> 0 }\n",
        ),
        (
            "known_shared_dup",
            "pair_len(xs: [int], ys: [int]) -> int = xs.len + ys.len;\n\
             main() -> int { a = [1, 2, 3]; pair_len(a, a) }\n",
        ),
        (
            "cryptosafe_fail_closed",
            "@cryptosafe\nsecret_len() -> int { xs = [1, 2].push(3); xs.len }\n\
             main() -> int = secret_len();\n",
        ),
    ];

    for (label, src) in fixtures {
        let (module, _, wire) = lower_zed_to_zir_wire(src)?;
        let rc = plan_module_rc(&module)?;
        let expected = format_rust_plan(&plan_static_memory(&module, &rc)?);
        let got = oracle.call_str("probe_memory_plan", Some(&wire))?;
        assert_eq!(
            got, expected,
            "UMP-1A Rust vs pure-Zed mismatch on `{label}`"
        );
    }

    // Memoized function guard parity.
    let (mut memo_mod, memo_int, _) =
        lower_zed_to_zir_wire("main() -> int { xs = [1, 2].push(3); xs.len }\n")?;
    memo_mod.memoized_funcs.push(FuncId(0));
    let memo_rust = plan_static_memory(&memo_mod, &plan_module_rc(&memo_mod)?)?;
    assert_eq!(memo_rust.stats.stack_local_values, 0);
    assert_eq!(
        oracle.call_str(
            "probe_memory_plan",
            Some(&encode_binary(&memo_mod, &memo_int)?)
        )?,
        format_rust_plan(&memo_rust),
    );

    // Forged `#unique` exported-param seed negative control.
    let (exp_mod, exp_int) = build_exported_param_module()?;
    let mut forged = DenseMap::new();
    forged.insert(FuncId(0), vec![StaticCard::Unique]);
    assert!(verify_param_seeds_inductive(&exp_mod, &plan_module_rc(&exp_mod)?, &forged).is_err());
    assert_eq!(
        oracle.call_str(
            "probe_forged_seed_rejected",
            Some(&encode_binary(&exp_mod, &exp_int)?)
        )?,
        "rejected:0:0"
    );

    // Hoist-zip pure-Zed self-test suite + Rust cross_fn_fuse parity.
    assert_eq!(oracle.call_str("probe_hoist_zip_suite", None)?, "15");
    let hz_unit = compile_source_with_mode(
        "r8_ump1a_hz",
        "gen_squares(n: int) -> [int] =\n\
           loop i { initial .out: [int] = []; while i < n; out' = out.push(i * i); }.out;\n\
         sum_all(zs: [int]) -> int =\n\
           loop i { initial .acc = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); }.acc;\n\
         pipeline_range(n: int) -> int = sum_all(gen_squares(n));\n\
         main() -> int = pipeline_range(8);\n",
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    let hz_mod = &hz_unit
        .residual()
        .ok_or("missing off residual")?
        .residual_module;
    let hz_res =
        fuse_cross_function_collections(hz_mod, &hz_unit.interner, &CrossFnFuseConfig::release())?;
    assert!(
        hz_res.stats.cross_fn_intermediate_arrays_eliminated >= 1
            || hz_res.stats.inlined_calls >= 1
    );
    Ok(())
}

#[test]
fn test_02_four_way_stripped_aot_elf_under_1mb_and_zero_leaks() -> TestRes {
    let four_way_entry = "//! 4-way stripped ELF parity entry.\n\
         import opt.tests.hoist_zip_test.{test_deforest_indexable_producer_positive, \
         test_deforest_rejects_escaping_mid};\n\
         import zir.memory_plan.{static_card_join};\n\
         main() -> int {\n\
           ok = (static_card_join(#unique, #unique) is #unique)\n\
             && (static_card_join(#unique, #knownShared) is #dynamic)\n\
             && test_deforest_indexable_producer_positive()\n\
             && test_deforest_rejects_escaping_mid();\n\
           if ok then 1 else 0\n\
         }\n";
    let ws = StagedWorkspace::new("r8_ump1a_4way")?;
    let entry = ws.write_entry("four_way_entry.zed", four_way_entry)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "r8_ump1a_4way: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let oracle = OracleConfig {
        middle_end: MiddleEndLevel::Debug,
        ..OracleConfig::default()
    };
    let r =
        verify_differential_with_mode("r8_ump1a_4way", &linked, &oracle, SyntaxMode::DotAssign)?;
    assert_eq!(
        (&r.kernel_canonical, &r.jit_pre_pe_canonical),
        (&"int:1".to_string(), &r.jit_post_pe_canonical)
    );
    assert_eq!(r.jit_post_pe_canonical, r.aot_canonical);
    assert!(r.max_check_executions <= 1 && r.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let rep = r;
    eprintln!(
        "[r8_ump1a_4way] canon={} stripped_elf={} B",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn test_03_core0_hardware_pmu_linear_scaling_and_negative_controls() -> TestRes {
    let rep_plan = check_scaling_allocating(
        "ump1a_plan_static_memory_ov_e",
        256,
        5,
        |n| {
            let m = build_linear_scale_module(n).ok();
            let rc = m.as_ref().and_then(|mm| plan_module_rc(mm).ok());
            (m, rc)
        },
        |(mo, ro)| match (mo, ro) {
            (Some(m), Some(rc)) => plan_static_memory(m, rc).map_or_else(
                |_| black_box((0, zed_hash::Digest::ZERO)),
                |p| black_box((p.stats.elided_cow_checks, p.digest())),
            ),
            _ => black_box((0, zed_hash::Digest::ZERO)),
        },
    )?;
    assert_scaling_report(&rep_plan, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    // Fail-closed negative controls: O(N^2) work & unexpected allocation.
    if let Ok(rep) = check_scaling(
        "ump1a_neg_ctrl_quadratic",
        128,
        5,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    ) {
        assert!(
            rep.work_ratio > HARD_LIMIT_RATIO,
            "quadratic {:.2}x <= {HARD_LIMIT_RATIO:.1}x",
            rep.work_ratio
        );
    }
    let alloc_rep = check_scaling_allocating(
        "ump1a_neg_ctrl_expect_zero",
        1_024,
        5,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
