#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for synced `resolve`, `verify`, and `opt` passes
//! (`ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver --test r8_delta_sync_res_ver_opt_scaling --all-features -- --test-threads=1 --nocapture`).

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CompiledProbe {
    jit: JitModule,
    syms: BTreeMap<String, SymId>,
}

impl CompiledProbe {
    fn compile(tag: &str, pkgs: &[&str], glue: &str, fns: &[&str]) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("zed-ds-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for &pkg in pkgs {
            copy_zed_tree(&selfhost.join(pkg), &selfhost, &root)?;
        }
        let entry = root.join("bench_driver.zed");
        fs::write(&entry, glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        let _ = fs::remove_dir_all(&root);
        assert!(
            !loaded.has_errors(),
            "[{tag}] {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut syms = BTreeMap::new();
        for &name in fns {
            syms.insert(name.to_owned(), unit.interner.get(name).ok_or(name)?);
        }
        Ok(Self { jit, syms })
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.syms[name], rt, args)?)
    }

    fn call_int(&self, rt: &mut RtContext, name: &str, args: &[&OwnedWord]) -> i64 {
        let Ok(out) = self.jit.call_by_name_owned(self.syms[name], rt, args) else {
            return -1;
        };
        let v = out.as_int().unwrap_or(-1);
        let released = rt.heap.release(out).is_ok();
        if released { v } else { -1 }
    }
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> BenchRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, ws: Vec<OwnedWord>) -> BenchRes {
    for w in ws {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

fn measure_pair(
    probe: &CompiledProbe,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling(
        label,
        small_n,
        3,
        |n| usize::from(n != small_n),
        |&slot| black_box(probe.call_int(rt, fn_name, args[slot])),
    )?;
    Ok(rep)
}

fn check_report(lbl: &str, r: &ScalingReport, pref: bool) -> BenchRes {
    eprintln!(
        "[r8_delta_sync_scaling] {lbl}: work={:.2}x bytes={:?}",
        r.work_ratio, r.bytes_ratio
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = r.bytes_ratio.ok_or("missing bytes_ratio")?;
    let wlim = if pref { PREFERRED } else { HARD_CAP };
    assert!(
        (!pref || !r.above_preferred) && r.work_ratio <= wlim,
        "{lbl}: work {:.2}x",
        r.work_ratio
    );
    assert!(br <= HARD_CAP, "{lbl}: bytes {br:.2}x");
    Ok(())
}

fn run_scaled(
    sh: &CompiledProbe,
    rt: &mut RtContext,
    lbl: &str,
    f: &str,
    n: usize,
    a: [&[&OwnedWord]; 2],
    pref: bool,
) -> BenchRes {
    let r = measure_pair(sh, rt, lbl, f, n, a)?;
    check_report(lbl, &r, pref)
}

fn build_pair(
    sh: &CompiledProbe,
    rt: &mut RtContext,
    f: &str,
    s: i64,
    l: i64,
) -> Result<(OwnedWord, OwnedWord), Box<dyn Error>> {
    Ok((
        sh.call_owned(rt, f, &[&OwnedWord::int(s)])?,
        sh.call_owned(rt, f, &[&OwnedWord::int(l)])?,
    ))
}

struct Case(&'static str, &'static str, &'static str, usize, bool);

struct ScopedCase(RtContext, Option<OwnedWord>);

impl Drop for ScopedCase {
    fn drop(&mut self) {
        if let Some(w) = self.1.take() {
            assert!(self.0.heap.release(w).is_ok(), "release case input");
        }
        assert_eq!(self.0.heap.live_objects(), 0, "Perceus RC leak");
    }
}

fn run_cases(sh: &CompiledProbe, _rt: &mut RtContext, cases: &[Case]) -> BenchRes {
    for &Case(lbl, bfn, pfn, n, pref) in cases {
        let r = check_scaling_fresh(
            lbl,
            n,
            3,
            |sz| {
                let mut rt = RtContext::default();
                let w = sh
                    .call_owned(&mut rt, bfn, &[&OwnedWord::int(sz as i64)])
                    .ok();
                assert!(w.is_some(), "build case input");
                ScopedCase(rt, w)
            },
            |mut sc| {
                let out =
                    sc.1.as_ref()
                        .map_or(0, |a| sh.call_int(&mut sc.0, pfn, &[a]));
                (sc, black_box(out))
            },
        )?;
        check_report(lbl, &r, pref)?;
    }
    Ok(())
}

const RESOLVE_SCALE_GLUE: &str = r#"//! Scaling probes for synced `resolve`.
import hash.digest.{digest_zero};
import resolve.deps.intern.{StringInterner, SymId, interner_intern, interner_new};
import resolve.deps.spelling.{spelling_index_insert, spelling_index_new};
import resolve.deps.text.{int_to_str};
import resolve.prelude_interface.{prelude_interface_contains_public_export, prelude_interface_decode_binary, prelude_interface_encode_binary};
import resolve.prelude_interface_types.{PreludeDeclInterface, PreludeInterface, PreludeUnitInterface, prelude_interface_assemble};
import resolve.prelude_scan.{collect_code_ident_tokens};
bench_build_src(n: int) -> Utf8String = loop i { initial .out = ""; while i < n; out' = out ++ "// cmt\nfoo_a + \"s " ++ "$" ++ "{bar_b}\" + baz_c;\n"; }.out;
p_scan(src: Utf8String) -> int = collect_code_ident_tokens(src).len;
struct SpellIn { it: StringInterner, syms: [SymId] }
mk_sp(n: int) -> SpellIn {
  st = loop i { initial .it = interner_new(); initial .syms: [SymId] = []; while i < n; (it1, s) = interner_intern(it, "a" ++ int_to_str(10000 + i)); it' = it1; syms' = syms.push(s); };
  SpellIn(it: st.it, syms: st.syms)
}
p_sp(inp: SpellIn) -> int {
  n = inp.syms.len;
  loop i { initial .idx = spelling_index_new(); while i < n; idx' = spelling_index_insert(idx, inp.it, inp.syms[n - 1 - i] else #outOfBounds -> SymId(raw: 0)); }.idx.indexed.len
}
mk_if(n: int) -> PreludeInterface {
  st = loop i { initial .names: [Utf8String] = []; initial .decls: [PreludeDeclInterface] = []; while i < n; nm = "fn_" ++ int_to_str(100000 + i); names' = names.push(nm); decls' = decls.push(PreludeDeclInterface(unit_idx: 0, name: nm, kind: #pdkValue, is_local: false, is_unary: true, span_start: 0, span_end: 4, deps: if i > 0 then [i - 1] else [])); };
  u = PreludeUnitInterface(path: ["prelude", "scale"], dotted: "prelude.scale", source_hash: digest_zero(), export_address: digest_zero(), public_values: st.names, public_types: [], public_structs: [], unary_funcs: st.names, local_values: [], local_types: []);
  prelude_interface_assemble(1, digest_zero(), [u], st.decls)
}
p_if(iface: PreludeInterface) -> int { bin = prelude_interface_encode_binary(iface); match prelude_interface_decode_binary(bin) { #err(_) -> -1, #ok(dec) -> dec.decls.len } }
p_o1(iface: PreludeInterface, name: Utf8String) -> int = if prelude_interface_contains_public_export(iface, name) then 1 else 0;
main() -> int { 1 }
"#;

const VERIFY_SCALE_GLUE: &str = r#"//! Scaling probes for synced `verify`.
import intern.interner.{sym_id}; import span.types.{span_synthetic};
import verify.egraph_verify.term.{CertNode, CertOpNode, CertSort, SecretTaint, TotalityFact};
import verify.egraph_verify.uf.{TermAnalysis, ec_uf_class_secret, ec_uf_from_analysis, ec_uf_union_checked};
import verify.linear.{LinearIneq, LinearProblem, LinearTerm, VarDomain};
import verify.tactics.omega_state.{SolverState, TrackedRow, solver_state_new};
import verify.tactics.omega_witness.{extract_witness_or_resolve_gray};
import verify.tactics.types.{omega_work_budget_default};
import verify.termination_error.{int_map_new};
import verify.termination_zir_site_index.{bucket_sites, find_bucket};
import verify.termination_zir_walk.{extract_member_facts};
import verify.termination_zir_walk_types.{ZirCallSite, ZirMemberFacts, zir_member_facts_empty};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_entry, builder_set_region_results, param_spec_new};
import zir.builder_emit.{builder_emit_prim}; import zir.facts.{edge_fact_typed}; import zir.ir.{ZirModule};
mk_tm(n: int) -> ZirModule {
  sp = span_synthetic(); int_f = edge_fact_typed(#int); ep: [int] = [];
  (b0, fid, rid, ps) = builder_begin_function(builder_new(), sym_id(0), [param_spec_new(int_f)], true, sp) else #err(_) -> (builder_new(), 0, 0, ep);
  p0 = ps[0] else #outOfBounds -> 0;
  st = loop i { initial .b = b0; initial .c = p0; while i < n; (b1, _, nv) = builder_emit_prim(b, rid, #add, [c, p0], int_f, sp) else #err(_) -> (b, 0, c); b' = b1; c' = nv; };
  builder_finish(builder_set_entry(builder_set_region_results(st.b, rid, [st.c]) else #err(_) -> st.b, fid))
}
p_tm(m: ZirModule) -> int = extract_member_facts(m, 0, int_map_new()).return_vals.len;
mk_cf(n: int) -> [ZirMemberFacts] {
  cs = loop i { initial .out: [ZirCallSite] = []; while i < n; out' = out.push(ZirCallSite(callee: i, is_tail_call: false, explicit_guards: [], raw_neq_guards: [], guards: [], args: [])); }.out;
  [zir_member_facts_empty() with { intra_calls = cs }]
}
p_cf(fs: [ZirMemberFacts]) -> int { bk = bucket_sites(fs); bk.total + find_bucket(bk.by_pair, 0, bk.total - 1) }
struct UfBenchIn { terms: [CertNode], ta: TermAnalysis, root: int }
mk_uf(n: int) -> UfBenchIn {
  st = loop i {
    initial .terms: [CertNode] = [#cnVar(0), #cnVar(1)]; initial .sort: [CertSort] = [#csInt, #csInt]; initial .tot: [TotalityFact] = [#tfTotal, #tfTotal];
    initial .sec: [SecretTaint] = [#stPublic, #stSecret]; initial .flt: [bool] = [false, false]; initial .nan: [bool] = [false, false]; initial .wp: [bool] = [false, false];
    while i < n; parent = if i == 0 then 0 else i + 1;
    terms' = terms.push(#cnOp(CertOpNode(tag: 7, args: [parent]))); sort' = sort.push(#csInt); tot' = tot.push(#tfTotal); sec' = sec.push(#stPublic); flt' = flt.push(false); nan' = nan.push(false); wp' = wp.push(false);
  };
  UfBenchIn(terms: st.terms, ta: TermAnalysis(sort: st.sort, totality: st.tot, secret: st.sec, float_tainted: st.flt, may_be_nan_or_inf: st.nan, has_wipe: st.wp), root: st.terms.len - 1)
}
p_uf(inp: UfBenchIn) -> int { uf0 = ec_uf_from_analysis(inp.terms, inp.ta); match ec_uf_union_checked(uf0, 0, 0, 1) { #err(_) -> -1, #ok(uf1) -> match ec_uf_class_secret(uf1, inp.root) { #stSecret -> inp.terms.len, #stPublic -> 0 } } }
mk_om(n: int) -> SolverState {
  st = loop i {
    initial .doms: [VarDomain] = []; initial .ineqs: [LinearIneq] = []; initial .order: [int] = []; while i < n;
    doms' = doms.push(#intDom); order' = order.push(i);
    if i + 1 < n { ineqs' = ineqs.push(LinearIneq(terms: [LinearTerm(var: i, coeff: 1), LinearTerm(var: i + 1, coeff: -1)], bound: 1)); } else { ineqs' = ineqs.push(LinearIneq(terms: [LinearTerm(var: i, coeff: 1)], bound: 10)); };
  };
  base = solver_state_new(LinearProblem(domains: st.doms, premises: st.ineqs, goal: #none), omega_work_budget_default());
  rows = loop i { initial .out: [TrackedRow] = []; while i < st.ineqs.len; out' = out.push(TrackedRow(ineq: st.ineqs[i] else #outOfBounds -> LinearIneq(terms: [], bound: 0), step_id: i, alive: true)); }.out;
  base with { rows = rows, elim_order = st.order }
}
p_om(state: SolverState) -> int = match extract_witness_or_resolve_gray(state) { #ok(env) -> env.len, #err(_) -> -1 };
main() -> int { 1 }
"#;

const OPT_SCALE_GLUE: &str = r#"//! Scaling probes for synced `opt`.
import intern.interner.{sym_id}; import span.types.{span_synthetic};
import opt.egraph.cert.emit_core.{CertEmitter, em_chain_steps_capped, em_new, em_push_step};
import opt.egraph.cert.policy.{cj_refl}; import opt.egraph.cert.types.{cert_emit_config_default}; import opt.egraph.core.{eg_new};
import opt.fold_plan_flags.{ParFoldFlags, par_fold_flags_encode}; import opt.laws.boundary_repr.{build_boundary_repr_reqs};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_entry, builder_set_region_results, param_spec_new};
import zir.builder_emit.{builder_emit_prim}; import zir.facts.{edge_fact_typed}; import zir.ir.{ZirModule};
mk_z(n: int) -> ZirModule {
  sp = span_synthetic(); int_f = edge_fact_typed(#int); empty_ps: [int] = [];
  (b0, fid, rid, ps) = builder_begin_function(builder_new(), sym_id(0), [param_spec_new(int_f)], true, sp) else #err(_) -> (builder_new(), 0, 0, empty_ps);
  p0 = ps[0] else #outOfBounds -> 0;
  st = loop i { initial .b = b0; initial .cur = p0; while i < n; (b1, _, nv) = builder_emit_prim(b, rid, #add, [cur, p0], int_f, sp) else #err(_) -> (b, 0, cur); b' = b1; cur' = nv; };
  builder_finish(builder_set_entry(builder_set_region_results(st.b, rid, [st.cur]) else #err(_) -> st.b, fid))
}
p_br(m: ZirModule) -> int = build_boundary_repr_reqs(m).len;
struct ChainBenchIn { em: CertEmitter, sids: [int], end_t: int }
mk_ch(n: int) -> ChainBenchIn {
  em0 = em_new(eg_new(), [], Map(), cert_emit_config_default());
  st = loop i { initial .em = em0; initial .sids: [int] = []; while i < n; (em1, sid, _) = em_push_step(em, i, i + 1, cj_refl()); em' = em1; sids' = sids.push(sid); };
  ChainBenchIn(em: st.em, sids: st.sids, end_t: n)
}
p_ch(inp: ChainBenchIn) -> int { (em1, _, _) = em_chain_steps_capped(inp.em, 0, inp.end_t, inp.sids, 8); em1.steps.len }
mk_fl(seed: int) -> ParFoldFlags = ParFoldFlags(op: seed mod 9 + 1, policy: 0, carrier: 1, empty_returns_atom: true);
p_fl(flags: ParFoldFlags) -> int = par_fold_flags_encode(flags);
struct VarSortIn { ids: [int], vals: [int] }
mk_vs(n: int) -> VarSortIn { st = loop i { initial .ids: [int] = []; initial .vals: [int] = []; while i < n; ids' = ids.push(n - i); vals' = vals.push(i); }; VarSortIn(ids: st.ids, vals: st.vals) }
p_vs(inp: VarSortIn) -> int = em_new(eg_new(), [], Map(), cert_emit_config_default() with { var_sort_ids = inp.ids, var_sort_vals = inp.vals }).var_sort_ids.len;
main() -> int { 1 }
"#;

#[test]
fn scaling_resolve_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let fns = [
        "bench_build_src",
        "p_scan",
        "mk_sp",
        "p_sp",
        "mk_if",
        "p_if",
        "p_o1",
    ];
    let sh = CompiledProbe::compile(
        "resolve_delta",
        &["resolve", "span", "hash"],
        RESOLVE_SCALE_GLUE,
        &fns,
    )?;
    let mut rt = RtContext::default();
    run_cases(
        &sh,
        &mut rt,
        &[
            Case("res_scan", "bench_build_src", "p_scan", 64, true),
            Case("res_spell_rev", "mk_sp", "p_sp", 64, false),
        ],
    )?;
    let (s_if, l_if) = build_pair(&sh, &mut rt, "mk_if", 32, 256)?;
    run_scaled(
        &sh,
        &mut rt,
        "res_iface",
        "p_if",
        32,
        [&[&s_if][..], &[&l_if][..]],
        true,
    )?;
    let k_s = kernel_to_word(&mut rt, &Value::Str("fn_100010".to_owned()))?;
    let k_l = kernel_to_word(&mut rt, &Value::Str("fn_100200".to_owned()))?;
    let r = measure_pair(
        &sh,
        &mut rt,
        "res_o1",
        "p_o1",
        32,
        [&[&s_if, &k_s][..], &[&l_if, &k_l][..]],
    )?;
    r.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    release_all(&mut rt, vec![s_if, l_if, k_s, k_l])
}

#[test]
fn scaling_verify_delta_sync_uf_and_omega_linear() -> BenchRes {
    let fns = [
        "mk_uf", "p_uf", "mk_om", "p_om", "mk_tm", "p_tm", "mk_cf", "p_cf",
    ];
    let pkgs = ["verify", "zir", "span", "hash", "ds", "intern", "num"];
    let sh = CompiledProbe::compile("verify_delta", &pkgs, VERIFY_SCALE_GLUE, &fns)?;
    let mut rt = RtContext::default();
    run_cases(
        &sh,
        &mut rt,
        &[
            Case("ver_uf_secret", "mk_uf", "p_uf", 64, true),
            Case("ver_omega_wit", "mk_om", "p_om", 32, true),
            Case("ver_term_walk", "mk_tm", "p_tm", 32, false),
            Case("ver_bucket_sites", "mk_cf", "p_cf", 64, false),
        ],
    )
}

#[test]
fn scaling_opt_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let fns = [
        "mk_z", "p_br", "mk_ch", "p_ch", "mk_fl", "p_fl", "mk_vs", "p_vs",
    ];
    let pkgs = [
        "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
    ];
    let sh = CompiledProbe::compile("opt_delta", &pkgs, OPT_SCALE_GLUE, &fns)?;
    let mut rt = RtContext::default();
    run_cases(
        &sh,
        &mut rt,
        &[
            Case("opt_boundary_repr", "mk_z", "p_br", 64, true),
            Case("opt_chain_chunked", "mk_ch", "p_ch", 64, true),
            Case("opt_var_sorts", "mk_vs", "p_vs", 64, false),
        ],
    )?;
    let (f_s, f_l) = build_pair(&sh, &mut rt, "mk_fl", 32, 256)?;
    let r = measure_pair(
        &sh,
        &mut rt,
        "opt_flags_o1",
        "p_fl",
        32,
        [&[&f_s][..], &[&f_l][..]],
    )?;
    r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![f_s, f_l])
}

#[test]
fn scaling_delta_sync_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_delta_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let acc = (0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add((i * 31 + j) as u64))
            });
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_delta_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_delta_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 7).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |a, &x| a.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
