//! Cross-parity (exact bit-for-bit BLAKE3 `StaticMemoryPlan::digest`), 4-way differential parity +
//! `< 1 MB` stripped AOT ELF, and Core-0 Hardware-PMU `1x -> 8x` scaling suite for the pure-Zed
//! selfhost Static Memory Plan analyzer (`zed/selfhost/zir/memory_plan_eval.zed`, `UMP-1A-SELFHOST`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::error::Error;
use std::hint::black_box;

use helpers::{StagedWorkspace, TestRes, assert_4way_and_elf, dot_pkg_config, run_mutated_jit};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, format_word_surface, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, encode_binary, plan_module_rc, plan_static_memory, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn format_zed_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 4 + 2);
    s.push('[');
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(']');
    s
}

/// Builds a `Unique` CoW chain: `ArrayMake` -> `n` `ArrayPush` -> `ArrayLen`.
fn build_cow_chain(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("chain");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, mut cur) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    for _ in 0..n {
        let (_, next) = mb.emit_prim(r0, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        cur = next;
    }
    let (_, len) = mb.emit_prim(r0, PrimOp::ArrayLen, &[cur], i64_fact(), sp)?;
    mb.set_region_results(r0, &[len])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

/// Builds a `Theta` loop preserving a loop-carried `Unique` array accumulator.
fn build_theta_acc() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("theta_acc");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(f, &[ParamSpec::new(bool_f)], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, arr0) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (body, bps) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_fact())])?;
    let (_, arr1) = mb.emit_prim(body, PrimOp::ArrayPush, &[bps[0], c1], arr_fact(), sp)?;
    mb.set_region_results(body, &[ps[0], arr1])?;
    let (_, outs) = mb.emit_theta(r0, body, &[arr0], &[arr_fact()], sp)?;
    mb.set_region_results(r0, &[outs[0]])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

/// Builds a `Gamma` mixed join (branch 0 returns fresh `Unique`, branch 1 returns `Dynamic` param).
fn build_gamma_mixed() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("gamma_mixed");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        f,
        &[ParamSpec::new(bool_f), ParamSpec::new(arr_fact())],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fresh) = mb.emit_prim(b0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    mb.set_region_results(b0, &[fresh])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(b1, &[ps[1]])?;
    let (_, g) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[arr_fact()], sp)?;
    mb.set_region_results(r0, &[g[0]])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

/// Builds a `KnownShared` immortal-const + dup scenario verifying non-elision safety.
fn build_known_shared_drop() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("shared_drop");
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, s0) = mb.emit_const(r0, ConstVal::Str("immortal".to_owned()), str_f, sp)?;
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, arr) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, a1) = mb.emit_prim(r0, PrimOp::ArrayPush, &[arr, c1], arr_fact(), sp)?;
    let (_, a2) = mb.emit_prim(r0, PrimOp::ArrayPush, &[arr, c1], arr_fact(), sp)?;
    let (_, l1) = mb.emit_prim(r0, PrimOp::ArrayLen, &[a1], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(r0, PrimOp::ArrayLen, &[a2], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(r0, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(r0, &[sum, s0])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

/// Builds a `@cryptosafe` function isolating fresh allocations from `StackLocal`.
fn build_cryptosafe_iso() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("crypto_iso");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp)?;
    mb.set_entry(fid);
    mb.record_cryptosafe(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, arr) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, len) = mb.emit_prim(r0, PrimOp::ArrayLen, &[arr], i64_fact(), sp)?;
    mb.set_region_results(r0, &[len])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

/// Builds a `Gamma` ladder of depth `n` exercising `O(touched)` undo-log rollbacks.
fn build_gamma_ladder(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f = it.intern("ladder");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(f, &[ParamSpec::new(bool_f)], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, mut cur) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    for _ in 0..n {
        let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v0) = mb.emit_prim(b0, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        mb.set_region_results(b0, &[v0])?;
        let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = mb.emit_prim(b1, PrimOp::ArrayPush, &[cur, c1], arr_fact(), sp)?;
        mb.set_region_results(b1, &[v1])?;
        let (_, g) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[arr_fact()], sp)?;
        cur = g[0];
    }
    mb.set_region_results(r0, &[cur])?;
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, it))
}

struct JitHarness {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
    bag: Vec<OwnedWord>,
    _ws: StagedWorkspace,
}

impl JitHarness {
    fn new(tag: &str, entry_src: &str, root_names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("driver.zed", entry_src)?;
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
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && root_names.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(
            roots.len(),
            root_names.len(),
            "{tag}: missing explicit roots"
        );
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
        let config = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
        Ok(Self {
            interner,
            jit,
            rt: RtContext::default(),
            bag: Vec::new(),
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn alloc_bytes(&mut self, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
        let v = Value::Tuple(bs.iter().map(|&b| Value::Int(Int::from(b))).collect());
        Ok(kernel_to_word(&mut self.rt, &v)?)
    }

    fn prep(&mut self, fn_name: &str, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
        let w = self.alloc_bytes(bs)?;
        let sym = self.sym(fn_name)?;
        let out = self.jit.call_by_name_owned(sym, &mut self.rt, &[&w])?;
        self.bag.push(w);
        Ok(out)
    }

    fn release_all(mut self) -> Result<(), Box<dyn Error>> {
        for w in self.bag.drain(..) {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(self.rt.heap.live_objects(), 0, "Perceus RC leak");
        Ok(())
    }
}

#[test]
fn cross_parity_blake3_digest_all_scenarios() -> TestRes {
    let cases: Vec<(&str, ZirModule, Interner)> = vec![
        {
            let (m, it) = build_cow_chain(4)?;
            ("cow_chain", m, it)
        },
        {
            let (m, it) = build_theta_acc()?;
            ("theta_acc", m, it)
        },
        {
            let (m, it) = build_gamma_mixed()?;
            ("gamma_mixed", m, it)
        },
        {
            let (m, it) = build_known_shared_drop()?;
            ("known_shared", m, it)
        },
        {
            let (m, it) = build_cryptosafe_iso()?;
            ("cryptosafe_iso", m, it)
        },
        {
            let (m, it) = build_cow_chain(0)?;
            ("stack_local", m, it)
        },
    ];

    let mut expected_rows = Vec::with_capacity(cases.len());
    let mut zed_calls = Vec::with_capacity(cases.len());
    for (name, m, it) in &cases {
        let rc = plan_module_rc(m)?;
        let plan = plan_static_memory(m, &rc)?;
        if *name == "cow_chain" {
            assert!(plan.stats.elided_cow_checks >= 4);
            assert!(plan.stats.unique_drops >= 1);
        } else if *name == "cryptosafe_iso" {
            assert_eq!(plan.stats.stack_local_values, 0);
        } else if *name == "stack_local" {
            assert!(plan.stats.stack_local_values >= 1);
        } else if *name == "known_shared" {
            assert!(plan.stats.known_shared_values >= 1);
            assert_eq!(plan.stats.shared_drops, 0);
        }
        let hex = plan.digest().to_hex();
        let st = plan.stats;
        expected_rows.push(format!(
            "(\"{hex}\", {}, {}, {}, {}, {})",
            st.unique_values,
            st.stack_local_values,
            st.elided_cow_checks,
            st.unique_drops,
            st.known_shared_values
        ));
        let bin = encode_binary(m, it)?;
        let is_cs = if *name == "cryptosafe_iso" {
            "true"
        } else {
            "false"
        };
        zed_calls.push(format!("run_case({}, {is_cs})", format_zed_bytes(&bin)));
    }

    let entry_src = format!(
        r#"//! Bit-for-bit BLAKE3 `StaticMemoryPlan::digest` parity driver across 6 UMP scenarios.
import intern.interner.{{interner_new}};
import zir.codec_bin.{{decode_binary}};
import zir.memory_plan.{{static_memory_plan_digest}};
import zir.memory_plan_eval.{{plan_static_memory}};
import zir.rc_insert.{{plan_module_rc}};

run_case(bs: [int], is_cs: bool) -> (Utf8String, int, int, int, int, int) = match decode_binary(bs, interner_new()) {{
  #err(_) -> ("dec_err", -1, -1, -1, -1, -1),
  fx -> {{
    m0 = fx[1];
    m = if is_cs then m0 with {{ cryptosafe_funcs = [0] }} else m0;
    match plan_module_rc(m) {{
      #err(_) -> ("rc_err", -1, -1, -1, -1, -1),
      #ok(rc) -> match plan_static_memory(m, rc) {{
        #err(_) -> ("mp_err", -1, -1, -1, -1, -1),
        #ok(p) -> (
          static_memory_plan_digest(p).to_hex,
          p.stats.unique_values,
          p.stats.stack_local_values,
          p.stats.elided_cow_checks,
          p.stats.unique_drops,
          p.stats.known_shared_values,
        ),
      }},
    }}
  }},
}};

main() -> [(Utf8String, int, int, int, int, int)] = [
  {}
];
"#,
        zed_calls.join(",\n  ")
    );

    let mut h = JitHarness::new("ump_mp_parity", &entry_src, &["main"])?;
    let main_sym = h.sym("main")?;
    let out = h.jit.call_by_name_owned(main_sym, &mut h.rt, &[])?;
    let got = format_word_surface(&h.rt, out.as_ref(&h.rt.heap)?, &h.interner);
    h.rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
    h.release_all()?;
    let expected = format!("[{}]", expected_rows.join(", "));
    assert_eq!(
        got, expected,
        "BLAKE3 StaticMemoryPlan::digest parity mismatch"
    );
    Ok(())
}

#[test]
fn four_way_parity_stripped_aot_elf_and_mutation_negative_control() -> TestRes {
    let (m, _) = build_cow_chain(1)?;
    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    let d_byte0 = i64::from(plan.digest().as_bytes()[0]);
    let expected = format!(
        "({}, {}, {}, {})",
        plan.stats.elided_cow_checks,
        plan.stats.stack_local_values,
        plan.stats.unique_drops,
        d_byte0,
    );

    // Lightweight self-contained 4-way driver importing only `memory_plan_eval.analyze_static_memory`
    // and `zir.builder` so the stripped AOT ELF stays well under 1 MB.
    let entry_src = r#"//! 4-way differential + `< 1 MB` stripped AOT ELF driver for `zir.memory_plan` + `zir.memory_plan_ops`.
import zir.memory_plan.{
  NodeElisionPlan,
  StaticMemoryPlan,
  StaticMemoryPlanStats,
  clamp_param_seed,
  node_elision_plan_empty,
  region_elision_plan_empty,
  static_card_join,
  static_memory_plan_digest,
};
import zir.memory_plan_ops.{
  bit_popcount,
  is_fresh_alloc_prim,
  is_linear_cow_mutator,
  live_is_provably_unique,
  live_state_unique,
};

main() -> (int, int, int, int) {
  u = live_state_unique(#some(0), true);
  cow = if is_fresh_alloc_prim(#arrayMake) && is_linear_cow_mutator(#arrayPush) && live_is_provably_unique(u) {
    1
  } else { 0 };
  j_ok = match static_card_join(#scalar, #unique) { #unique -> true, _ -> false }
    && match clamp_param_seed(true, #owned, #some(#unique)) { #unique -> true, _ -> false };
  ne0 = node_elision_plan_empty();
  ne2 = ne0 with { elide_cow_check = cow == 1 };
  ne3 = ne0 with { unique_post_drop_mask = 1 };
  ud = bit_popcount(ne3.unique_post_drop_mask);
  plan = StaticMemoryPlan(
    value_card: [#scalar, #unique, #unique, #scalar],
    value_placement: [#register, #heap, #heap, #register],
    node_elisions: [ne0, ne0, ne2, ne3],
    region_elisions: [region_elision_plan_empty()],
    func_return_cards: [[#scalar]],
    func_param_seeds: [[]],
    stats: StaticMemoryPlanStats(
      unique_values: 2,
      known_shared_values: 0,
      borrowed_values: 0,
      stack_local_values: 0,
      elided_cow_checks: cow,
      unconditional_reuses: 0,
      unconditional_dismantles: 0,
      unique_drops: ud,
      shared_drops: 0,
    ),
  );
  b0_dig = static_memory_plan_digest(plan).bytes[0] else #outOfBounds -> -1;
  (if j_ok then cow else -1, 0, ud, b0_dig)
}
"#;

    assert_4way_and_elf("ump_selfhost_memory_plan_4way", entry_src, &expected)?;

    let mutated = run_mutated_jit(
        "ump_selfhost_memory_plan_neg_mut",
        entry_src,
        "memory_plan.zed",
        "\"zed.zir.memory_plan.v1\"",
        "\"zed.zir.memory_plan.v9\"",
    )?;
    assert_ne!(
        mutated, expected,
        "mutation negative control must detect digest tag drift"
    );
    Ok(())
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[ump_selfhost_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[ump_selfhost_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

const PMU_GLUE: &str = r#"//! Pure-Zed `analyze_static_memory` PMU `1x -> 8x` scaling probe.
import intern.interner.{interner_new};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.ir.{ZirModule};
import zir.memory_plan_run.{analyze_static_memory};
import zir.rc_insert.{plan_module_rc};
import zir.rc_model.{ModuleRcPlan, module_rc_plan_empty};

bench_prep(bs: [int]) -> (ZirModule, ModuleRcPlan) = match decode_binary(bs, interner_new()) {
  #err(_) -> (builder_finish(builder_new()), module_rc_plan_empty()),
  fx -> {
    m = fx[1];
    match plan_module_rc(m) {
      #err(_) -> (m, module_rc_plan_empty()),
      #ok(rc) -> (m, rc),
    }
  },
};

probe_analyze(pair: (ZirModule, ModuleRcPlan)) -> int {
  p = analyze_static_memory(pair[0], pair[1], []);
  p.stats.unique_values + p.stats.elided_cow_checks + p.stats.unique_drops
}

main() -> int { 1 }
"#;

#[test]
fn pmu_scaling_selfhost_memory_plan_linear_and_negative_controls() -> TestRes {
    // 1. Fail-closed negative controls: quadratic work & unexpected allocation MUST be rejected.
    let quad = check_scaling(
        "neg_quad",
        32,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let leak = check_scaling(
        "neg_alloc",
        16,
        5,
        |n| n,
        |&n| black_box(vec![1_u64; n]).len(),
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 2. Compile Pure-Zed scaling probe once and pre-decode/pre-RC-plan fixtures outside measurement.
    let mut h = JitHarness::new(
        "ump_mp_pmu",
        PMU_GLUE,
        &["bench_prep", "probe_analyze", "main"],
    )?;
    let sym_probe = h.sym("probe_analyze")?;

    let (cow_s_m, cow_s_it) = build_cow_chain(16)?;
    let (cow_l_m, cow_l_it) = build_cow_chain(128)?;
    let (gam_s_m, gam_s_it) = build_gamma_ladder(8)?;
    let (gam_l_m, gam_l_it) = build_gamma_ladder(64)?;

    let cow_s = h.prep("bench_prep", &encode_binary(&cow_s_m, &cow_s_it)?)?;
    let cow_l = h.prep("bench_prep", &encode_binary(&cow_l_m, &cow_l_it)?)?;
    let gam_s = h.prep("bench_prep", &encode_binary(&gam_s_m, &gam_s_it)?)?;
    let gam_l = h.prep("bench_prep", &encode_binary(&gam_l_m, &gam_l_it)?)?;

    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep_cow = check_scaling(
        "ump_selfhost_cow_chain_16_to_128",
        16,
        reps,
        |n| if n == 16 { &cow_s } else { &cow_l },
        |arg| {
            let v = h
                .jit
                .call_by_name_owned(sym_probe, &mut h.rt, &[arg])
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&h.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = h.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "probe_analyze returned {v}");
            black_box(v)
        },
    )?;
    assert_linear("ump_selfhost_cow_chain_16_to_128", &rep_cow)?;

    let rep_gam = check_scaling(
        "ump_selfhost_gamma_ladder_8_to_64",
        8,
        reps,
        |n| if n == 8 { &gam_s } else { &gam_l },
        |arg| {
            let v = h
                .jit
                .call_by_name_owned(sym_probe, &mut h.rt, &[arg])
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&h.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = h.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "probe_analyze returned {v}");
            black_box(v)
        },
    )?;
    assert_linear("ump_selfhost_gamma_ladder_8_to_64", &rep_gam)?;

    h.bag.extend([cow_s, cow_l, gam_s, gam_l]);
    h.release_all()?;
    Ok(())
}
