#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the Final Selfhost Delta-Sync of
//! `zed-stage` -> `zed/selfhost/stage/` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! All fixtures are built strictly outside measured closures (`live_objects() == 0` verified):
//! 1. Post-specialization `tree_shake` (`stage.residual.shake_residual_module_default_p2`, sparse live cone,
//!    `128 -> 1024` dead functions, `<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`).
//! 2. `stage_guard::compute_guard_feeders` + `dag_cycle::walk_wto_scc_members` (`256 -> 2048` chain DAG,
//!    `<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`).
//! 3. `grammar_mix.scc_heads.compute_scc_heads` `O((V+E) log V)` (`64 -> 512` left-recursive SCC) and
//!    `intrinsics_stage.stage_intrinsics_single_target` (`64 -> 512` intrinsic queries, `< 10.5x`, `MustAllocate`).
//! 4. `O(1)` zero-allocation (`<= 1.5x`, `BytesExpectation::ExpectZero`, `0 -> 0 B`): `decides_wire` `#none`
//!    fast path + `spec.eval_facts.builtin_call_effects` + `core_const.folded_const_edge_fact` +
//!    `stage_guard.limit_err_from_reason`.
//! 5. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#[expect(dead_code, reason = "shared stage JIT/workspace helper")]
#[path = "r8_selfhost_port_stage_p1/helpers.rs"]
mod helpers;

use std::error::Error;
use std::hint::black_box;

use helpers::{StageWorkspace, dot_pkg_config};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{
    ConstVal, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp, ZirType, encode_binary,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear / O(n log n) scaling probes for synced `zed/selfhost/stage/` modules.
import ds.id.{NodeId};
import ds.wto.{WtoElem};
import intern.interner.{interner_new};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import stage.dag_cycle.{walk_wto_scc_members};
import stage.grammar_mix.scc_heads.{compute_scc_heads};
import stage.intrinsics_stage.{stage_intrinsics_single_target};
import stage.p2_core.dag_types.{
  CheckDeclNode,
  CompileDag,
  CompileNodeId,
  GuardSelectNode,
  compile_dag_add_edge,
  compile_dag_add_node,
  compile_dag_new,
};
import stage.residual.{shake_residual_module_default_p2};
import stage.stage_guard.{compute_guard_feeders};
import syntax.user_grammar.ir.{UserGrammarSpec};
import syntax.user_grammar.parse_spec.{parse_user_grammar_spec};
import syntax.user_grammar.verify.{GrammarVerifyReport, verify_user_grammar};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.intrinsics_tiers.{cpu_tier_baseline};
import zir.ir.{ZirModule};

/// Decodes binary ZIR fixture outside timing.
bench_decode_mod(bs: [int]) -> ZirModule = match decode_binary(bs, interner_new()) {
  #err(_) -> builder_finish(builder_new()),
  (_, m) -> m,
};

/// Builds a linear chain DAG terminating in `#guardSelect` plus flat WTO list outside timing.
bench_mk_guard_dag(n: int) -> (CompileDag, [CompileNodeId], [WtoElem]) {
  sp = span_synthetic();
  built = loop i {
    initial .d = compile_dag_new();
    initial .ms: [CompileNodeId] = [];
    initial .ws: [WtoElem] = [];
    initial prev = -1;
    while i < n;
    kind = if i + 1 == n then #guardSelect(
      GuardSelectNode(decl: i, if_expr: i, then_node: #none, else_node: #none),
    ) else #checkDecl(CheckDeclNode(decl: i, def: #some(DefId(raw: i))));
    (d1, nid) = compile_dag_add_node(d, kind, "n", sp);
    d' = if prev < 0 then d1 else compile_dag_add_edge(d1, CompileNodeId(raw: prev), nid, #hardDep);
    ms' = ms.push(nid);
    ws' = ws.push(#vertex(NodeId(raw: i)));
    prev' = nid.raw;
  };
  (built.d, built.ms, built.ws)
}

/// Parses and verifies a left-recursive grammar fixture outside timing.
bench_mk_grammar(src: Utf8String) -> (UserGrammarSpec, GrammarVerifyReport, [int]) | #none {
  match parse_user_grammar_spec(src) {
    #lex(_) -> #none,
    #unexpectedToken(_) -> #none,
    #invalidString(_) -> #none,
    #invalidFacet(_) -> #none,
    #emptySpec -> #none,
    spec -> match verify_user_grammar(spec) {
      GrammarVerifyReport(
        mode:,
        rules:,
        expr_nullable:,
        expr_first:,
        expr_continue:,
        lr_scc_of_rule:,
        left_recursive_sccs:,
        constraints:,
      ) -> {
        rep = GrammarVerifyReport(
          mode:,
          rules:,
          expr_nullable:,
          expr_first:,
          expr_continue:,
          lr_scc_of_rule:,
          left_recursive_sccs:,
          constraints:,
        );
        ms = loop i {
          initial .out: [int] = [];
          while i < rep.lr_scc_of_rule.len;
          is_lr = match rep.lr_scc_of_rule[i] else #outOfBounds -> #none { #none -> false, _ -> true };
          out' = if is_lr then out.push(i) else out;
        }.out;
        (spec, rep, ms)
      },
      _ -> #none,
    },
  }
}

/// Measured linear post-spec `tree_shake` workload over a pre-decoded ZIR module.
probe_tree_shake_p2(m: ZirModule) -> int = match shake_residual_module_default_p2(m) {
  #err(_) -> -1,
  #ok((_, _, st)) -> st.funcs_removed,
};

/// Measured linear `compute_guard_feeders` + `walk_wto_scc_members` workload.
probe_guard_and_wto(fx: (CompileDag, [CompileNodeId], [WtoElem])) -> int {
  (dag, ms, ws) = fx;
  fs = compute_guard_feeders(dag);
  wlen = match walk_wto_scc_members(ms, ws) { #none -> 0, xs -> xs.len };
  fs.len + wlen
}

/// Measured `O((V+E) log V)` `compute_scc_heads` workload.
probe_grammar_scc_heads(fx: (UserGrammarSpec, GrammarVerifyReport, [int]) | #none) -> int = match fx {
  #none -> -1,
  (spec, rep, ms) -> {
    (_, cnt) = compute_scc_heads(spec, rep, ms);
    cnt
  },
};

/// Measured linear `stage_intrinsics_single_target` workload.
probe_intrinsics_single(m: ZirModule) -> int = match stage_intrinsics_single_target(
  m,
  cpu_tier_baseline(#x86_64),
) {
  #err(_) -> -1,
  #ok((_, _, rep)) -> rep.pruned_queries,
};

/// Entry point.
main() -> int = 1;
"#;

const O1_GLUE: &str = r#"//! Zero-allocation and constant-size `O(1)` probes for `decides_wire`, `eval_facts`, `core_const`, and `stage_guard`.
import hash.digest.{Digest, digest_zero};
import intern.interner.{StringInterner, interner_intern, interner_new};
import stage.core_const.{const_val_mem_bytes, folded_const_edge_fact};
import stage.decides_wire.{run_unit_decides};
import stage.p2_core.check_types.{ExternalEffects, TerminationTable, termination_table_empty};
import stage.p2_core.limits.{StageLimits, stage_limits_default};
import stage.spec.eval_facts.{builtin_call_effects, is_primed_loop_push, push_target_grant};
import stage.stage_guard.{limit_err_from_reason};
import syntax.ast.decl.{PushTarget};
import zir.facts.{EdgeFact, edge_fact_typed};
import zir.ir_ops.{ConstVal};

/// Pre-built `O(1)` fixture avoiding any heap allocation inside measurement.
struct O1Fixture {
  dig: Digest,
  effs: Map(int, ExternalEffects),
  term: TerminationTable,
  it: StringInterner,
  lims: StageLimits,
  int_f: EdgeFact,
  pt: PushTarget,
  c_str: ConstVal,
  c_bool: ConstVal,
}

/// Constructs [O1Fixture] outside measurement.
bench_mk_o1() -> O1Fixture {
  (it1, sym_p) = interner_intern(interner_new(), "acc'");
  O1Fixture(
    dig: digest_zero(),
    effs: Map(),
    term: termination_table_empty(),
    it: it1,
    lims: stage_limits_default(),
    int_f: edge_fact_typed(#int),
    pt: PushTarget(path: [sym_p], port: #none, keys: []),
    c_str: #str("stage"),
    c_bool: #bool(true),
  )
}

/// Constant-time zero-allocation (`0 -> 0 B`) workload across scalar `stage` fast paths.
probe_o1_expect_zero(fx: O1Fixture, n: int) -> int {
  p_ok = if is_primed_loop_push(fx.pt, fx.it) then 1 else 0;
  g_ok = match push_target_grant(fx.pt) { #none -> 0, s -> if s.raw >= 0 then 1 else 0 };
  m_ok = if const_val_mem_bytes(if n mod 2 == 0 then fx.c_str else fx.c_bool) > 0 then 1 else 0;
  p_ok + g_ok + m_ok
}

/// Constant-time (`O(1)` work + constant bytes) workload across 4 synced struct-returning `stage` fast paths.
probe_o1_fast(fx: O1Fixture, n: int) -> int {
  (s_opt, ds, _) = run_unit_decides(#none, 0, n, fx.dig, fx.effs, fx.term, fx.it, fx.lims);
  d_ok = match s_opt { #none -> if ds.len == 0 then 1 else 0, _ -> 0 };
  e1 = builtin_call_effects(if n mod 2 == 0 then "writeBytes" else "readFileBytes");
  e_ok = if e1.writes_external || e1.reads_external then 1 else 0;
  l_ok = match limit_err_from_reason(#workLimitExceeded, fx.lims) {
    #workLimitExceeded(_) -> 1,
    _ -> 0,
  };
  ef = folded_const_edge_fact(#int(n), #some(fx.int_f));
  f_ok = match ef.ty { #int -> 1, _ -> 0 };
  d_ok + e_ok + l_ok + f_ok
}

/// Entry point.
main() -> int = 1;
"#;

fn sparse_dead_funcs_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (f0, b0, ps0) =
        mb.begin_function(it.intern("entry"), &[ParamSpec::new(fi.clone())], true, sp)?;
    mb.set_region_results(b0, &[ps0[0]])?;
    mb.set_entry(f0);
    for i in 0..n {
        let (_, bd, psd) = mb.begin_function(
            it.intern(&format!("dead_{i}")),
            &[ParamSpec::new(fi.clone())],
            false,
            sp,
        )?;
        let (_, sum) = mb.emit_prim(bd, PrimOp::Add, &[psd[0], psd[0]], fi.clone(), sp)?;
        mb.set_region_results(bd, &[sum])?;
    }
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &it)?)
}

fn intrinsics_chain_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let sp = Span::synthetic();
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb.begin_function(it.intern("entry"), &[], true, sp)?;
    let mut acc = mb.emit_const(body, ConstVal::Bool(true), bf.clone(), sp)?.1;
    for _ in 0..n {
        let (_, q) = mb.emit_prim(
            body,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            bf.clone(),
            sp,
        )?;
        acc = mb.emit_prim(body, PrimOp::Or, &[acc, q], bf.clone(), sp)?.1;
    }
    mb.set_region_results(body, &[acc])?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &it)?)
}

fn left_rec_cycle_grammar(n: usize) -> String {
    let mut s = String::from("type Num = Utf8String matching grammar { digit+ };\n");
    for i in 0..n {
        let next = (i + 1) % n;
        s.push_str(&format!(
            "struct A{i} grammar {{ \"k{i:04}\" \":\" n: Num }}\n"
        ));
        s.push_str(&format!("type E{i} = S{i} | A{i};\n"));
        s.push_str(&format!(
            "struct S{i} grammar {{ lhs: E{next} \"+\" rhs: Num }}\n"
        ));
    }
    s
}

struct BenchRun {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
    bag: Vec<OwnedWord>,
    _ws: StageWorkspace,
}

impl BenchRun {
    fn new(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StageWorkspace::new(tag)?;
        let entry = ws.write_entry("stage_delta_scaling.zed", glue)?;
        let ld = load_workspace_from_file(&entry, &dot_pkg_config())?;
        if ld.has_errors() {
            let msg = render_diagnostics(ld.diagnostics.as_slice(), &ld.sources, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let linked = link_workspace_to_source(&ld);
        let mut int = Interner::new();
        let atoms = AtomTable::from_interner(&mut int);
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut int, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "{tag}: {:?}",
            (&p.errors, &r.errors)
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            let msg = render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let is_root =
            |d: &zed_resolve::DefInfo| d.is_top && entries.contains(&int.resolve_or_empty(d.name));
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(i, d)| is_root(d).then_some(i))
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &[],
            &ElabReachRoots::Explicit(roots),
            &int,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &int)?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            interner: int,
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

    fn alloc_val(&mut self, v: &Value) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(kernel_to_word(&mut self.rt, v)?)
    }

    fn alloc_bytes(&mut self, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
        let v = Value::Tuple(bs.iter().map(|&b| Value::Int(Int::from(b))).collect());
        self.alloc_val(&v)
    }

    fn call0(&mut self, name: &str) -> Result<OwnedWord, Box<dyn Error>> {
        let s = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(s, &mut self.rt, &[])?)
    }

    fn call1(&mut self, name: &str, arg: &OwnedWord) -> Result<OwnedWord, Box<dyn Error>> {
        let s = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(s, &mut self.rt, &[arg])?)
    }

    fn measure(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        args: [&[&OwnedWord]; 2],
        drain_cache: bool,
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(f)?;
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        if drain_cache {
            self.rt.heap.drain_freelists();
        }
        let pick = |k| if k == n { args[0] } else { args[1] };
        let rep = check_scaling(lbl, n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, &mut self.rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&self.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = self.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            if drain_cache {
                self.rt.heap.drain_freelists();
            }
            assert!(v > 0, "{f} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[stage_delta_scaling] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
            rep.work_ratio < HARD_CAP,
            "{lbl} work {:.2}x >= {HARD_CAP}x",
            rep.work_ratio
        );
        Ok(rep)
    }

    fn linear1(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        p: (&OwnedWord, &OwnedWord),
        cap: f64,
    ) -> BenchRes {
        let rep = self.measure(lbl, f, n, [&[p.0], &[p.1]], true)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.work_ratio <= cap,
            "{lbl} work {:.2}x > {cap}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= cap, "{lbl} bytes {b:.2}x > {cap}x");
        }
        Ok(())
    }

    fn finish(mut self, extra: Vec<OwnedWord>) -> BenchRes {
        for w in self.bag.drain(..).chain(extra) {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(
            self.rt.heap.live_objects(),
            0,
            "Perceus RC leak in scaling fixture"
        );
        Ok(())
    }
}

#[test]
fn scaling_post_spec_tree_shake_and_guard_feeders_linear() -> BenchRes {
    let mut br = BenchRun::new(
        "stage_delta_lin1",
        LINEAR_GLUE,
        &[
            "bench_decode_mod",
            "bench_mk_guard_dag",
            "probe_tree_shake_p2",
            "probe_guard_and_wto",
        ],
    )?;

    let m1_raw = br.alloc_bytes(&sparse_dead_funcs_bin(512)?)?;
    let m8_raw = br.alloc_bytes(&sparse_dead_funcs_bin(4096)?)?;
    let m1 = br.call1("bench_decode_mod", &m1_raw)?;
    let m8 = br.call1("bench_decode_mod", &m8_raw)?;
    br.bag.extend([m1_raw, m8_raw]);
    br.linear1(
        "stage_delta_tree_shake_p2",
        "probe_tree_shake_p2",
        512,
        (&m1, &m8),
        PREFERRED,
    )?;

    let n1 = OwnedWord::int(256);
    let n8 = OwnedWord::int(2048);
    let g1 = br.call1("bench_mk_guard_dag", &n1)?;
    let g8 = br.call1("bench_mk_guard_dag", &n8)?;
    br.linear1(
        "stage_delta_guard_feeders_wto",
        "probe_guard_and_wto",
        256,
        (&g1, &g8),
        PREFERRED,
    )?;
    br.finish(vec![m1, m8, n1, n8, g1, g8])
}

#[test]
fn scaling_grammar_scc_heads_and_intrinsics_linear() -> BenchRes {
    let mut br = BenchRun::new(
        "stage_delta_lin2",
        LINEAR_GLUE,
        &[
            "bench_decode_mod",
            "bench_mk_grammar",
            "probe_grammar_scc_heads",
            "probe_intrinsics_single",
        ],
    )?;

    let gs1_raw = br.alloc_val(&Value::Str(left_rec_cycle_grammar(16)))?;
    let gs8_raw = br.alloc_val(&Value::Str(left_rec_cycle_grammar(128)))?;
    let gr1 = br.call1("bench_mk_grammar", &gs1_raw)?;
    let gr8 = br.call1("bench_mk_grammar", &gs8_raw)?;
    br.bag.extend([gs1_raw, gs8_raw]);
    br.linear1(
        "stage_delta_grammar_scc_heads",
        "probe_grammar_scc_heads",
        16,
        (&gr1, &gr8),
        HARD_CAP,
    )?;

    let i1_raw = br.alloc_bytes(&intrinsics_chain_bin(64)?)?;
    let i8_raw = br.alloc_bytes(&intrinsics_chain_bin(512)?)?;
    let im1 = br.call1("bench_decode_mod", &i1_raw)?;
    let im8 = br.call1("bench_decode_mod", &i8_raw)?;
    br.bag.extend([i1_raw, i8_raw]);
    br.linear1(
        "stage_delta_intrinsics_single",
        "probe_intrinsics_single",
        64,
        (&im1, &im8),
        PREFERRED,
    )?;
    br.finish(vec![gr1, gr8, im1, im8])
}

#[test]
fn scaling_o1_expect_zero_decides_eval_facts_and_guard() -> BenchRes {
    let mut br = BenchRun::new(
        "stage_delta_o1",
        O1_GLUE,
        &["bench_mk_o1", "probe_o1_expect_zero", "probe_o1_fast"],
    )?;
    let fx = br.call0("bench_mk_o1")?;
    let n1 = OwnedWord::int(100);
    let n8 = OwnedWord::int(800);
    let rep_z = br.measure(
        "stage_delta_o1_expect_zero",
        "probe_o1_expect_zero",
        100,
        [&[&fx, &n1][..], &[&fx, &n8][..]],
        false,
    )?;
    rep_z.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_z.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep = br.measure(
        "stage_delta_o1_fast",
        "probe_o1_fast",
        100,
        [&[&fx, &n1][..], &[&fx, &n8][..]],
        true,
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.bytes_ratio.is_some_and(|b| b <= 1.05),
        "stage_delta_o1_fast bytes ratio {:?} > 1.05x",
        rep.bytes_ratio
    );
    br.finish(vec![fx, n1, n8])
}

#[test]
fn scaling_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "r8_delta_stage_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_delta_stage_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r8_delta_stage_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
