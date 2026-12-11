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
    eprintln!(
        "[r8_delta_sync_scaling] {label}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(rep)
}

fn run_lin(
    sh: &CompiledProbe,
    rt: &mut RtContext,
    lbl: &str,
    f: &str,
    n: usize,
    a: [&[&OwnedWord]; 2],
) -> BenchRes {
    let r = measure_pair(sh, rt, lbl, f, n, a)?;
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = r.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        !r.above_preferred && r.work_ratio <= PREFERRED,
        "{lbl}: {:.2}x",
        r.work_ratio
    );
    assert!(br <= HARD_CAP, "{lbl}: bytes {br:.2}x");
    Ok(())
}

const RESOLVE_SCALE_GLUE: &str = r#"//! Scaling probes for synced `resolve`.
import hash.digest.{digest_zero};
import resolve.deps.text.{int_to_str};
import resolve.prelude_interface.{prelude_interface_contains_public_export, prelude_interface_decode_binary, prelude_interface_encode_binary};
import resolve.prelude_interface_types.{PreludeDeclInterface, PreludeInterface, PreludeUnitInterface, prelude_interface_assemble};
import resolve.prelude_scan.{collect_code_ident_tokens};
bench_build_src(n: int) -> Utf8String = loop i {
  initial .out = ""; while i < n;
  out' = out ++ "// cmt\nfoo_a + \"s " ++ "$" ++ "{bar_b}\" + baz_c;\n";
}.out;
probe_scan_idents(src: Utf8String) -> int = collect_code_ident_tokens(src).len;
bench_build_iface(n: int) -> PreludeInterface {
  st = loop i {
    initial .names: [Utf8String] = []; initial .decls: [PreludeDeclInterface] = []; while i < n;
    nm = "fn_" ++ int_to_str(100000 + i);
    names' = names.push(nm);
    decls' = decls.push(PreludeDeclInterface(unit_idx: 0, name: nm, kind: #pdkValue, is_local: false, is_unary: true, span_start: 0, span_end: 4, deps: if i > 0 then [i - 1] else []));
  };
  u = PreludeUnitInterface(path: ["prelude", "scale"], dotted: "prelude.scale", source_hash: digest_zero(), export_address: digest_zero(), public_values: st.names, public_types: [], public_structs: [], unary_funcs: st.names, local_values: [], local_types: []);
  prelude_interface_assemble(1, digest_zero(), [u], st.decls)
}
probe_iface_roundtrip(iface: PreludeInterface) -> int {
  bin = prelude_interface_encode_binary(iface);
  match prelude_interface_decode_binary(bin) { #err(_) -> -1, #ok(dec) -> dec.decls.len }
}
probe_iface_o1_lookup(iface: PreludeInterface, name: Utf8String) -> int = if prelude_interface_contains_public_export(iface, name) then 1 else 0;
main() -> int { 1 }
"#;

const VERIFY_SCALE_GLUE: &str = r#"//! Scaling probes for synced `verify`.
import verify.egraph_verify.term.{CertNode, CertOpNode, CertSort, SecretTaint, TotalityFact};
import verify.egraph_verify.uf.{TermAnalysis, ec_uf_class_secret, ec_uf_from_analysis, ec_uf_union_checked};
import verify.linear.{LinearIneq, LinearProblem, LinearTerm, VarDomain};
import verify.tactics.omega_state.{SolverState, TrackedRow, solver_state_new};
import verify.tactics.omega_witness.{extract_witness_or_resolve_gray};
import verify.tactics.types.{omega_work_budget_default};
struct UfBenchIn { terms: [CertNode], ta: TermAnalysis, root: int }
bench_build_uf_chain(n: int) -> UfBenchIn {
  st = loop i {
    initial .terms: [CertNode] = [#cnVar(0), #cnVar(1)];
    initial .sort: [CertSort] = [#csInt, #csInt]; initial .tot: [TotalityFact] = [#tfTotal, #tfTotal];
    initial .sec: [SecretTaint] = [#stPublic, #stSecret]; initial .flt: [bool] = [false, false];
    initial .nan: [bool] = [false, false]; initial .wp: [bool] = [false, false];
    while i < n;
    parent = if i == 0 then 0 else i + 1;
    terms' = terms.push(#cnOp(CertOpNode(tag: 7, args: [parent])));
    sort' = sort.push(#csInt); tot' = tot.push(#tfTotal); sec' = sec.push(#stPublic);
    flt' = flt.push(false); nan' = nan.push(false); wp' = wp.push(false);
  };
  UfBenchIn(terms: st.terms, ta: TermAnalysis(sort: st.sort, totality: st.tot, secret: st.sec, float_tainted: st.flt, may_be_nan_or_inf: st.nan, has_wipe: st.wp), root: st.terms.len - 1)
}
probe_uf_secret_prop(inp: UfBenchIn) -> int {
  uf0 = ec_uf_from_analysis(inp.terms, inp.ta);
  match ec_uf_union_checked(uf0, 0, 0, 1) { #err(_) -> -1, #ok(uf1) -> match ec_uf_class_secret(uf1, inp.root) { #stSecret -> inp.terms.len, #stPublic -> 0 } }
}
bench_build_omega(n: int) -> SolverState {
  st = loop i {
    initial .doms: [VarDomain] = []; initial .ineqs: [LinearIneq] = []; initial .order: [int] = [];
    while i < n;
    doms' = doms.push(#intDom); order' = order.push(i);
    if i + 1 < n { ineqs' = ineqs.push(LinearIneq(terms: [LinearTerm(var: i, coeff: 1), LinearTerm(var: i + 1, coeff: -1)], bound: 1)); }
    else { ineqs' = ineqs.push(LinearIneq(terms: [LinearTerm(var: i, coeff: 1)], bound: 10)); };
  };
  base = solver_state_new(LinearProblem(domains: st.doms, premises: st.ineqs, goal: #none), omega_work_budget_default());
  rows = loop i {
    initial .out: [TrackedRow] = []; while i < st.ineqs.len;
    out' = out.push(TrackedRow(ineq: st.ineqs[i] else #outOfBounds -> LinearIneq(terms: [], bound: 0), step_id: i, alive: true));
  }.out;
  base with { rows = rows, elim_order = st.order }
}
probe_omega_witness(state: SolverState) -> int = match extract_witness_or_resolve_gray(state) { #ok(env) -> env.len, #err(_) -> -1 };
main() -> int { 1 }
"#;

const OPT_SCALE_GLUE: &str = r#"//! Scaling probes for synced `opt`.
import intern.interner.{sym_id};
import opt.egraph.cert.emit_core.{CertEmitter, em_chain_steps_capped, em_new, em_push_step};
import opt.egraph.cert.policy.{cj_refl};
import opt.egraph.cert.types.{cert_emit_config_default};
import opt.egraph.core.{eg_new};
import opt.fold_plan_flags.{ParFoldFlags, par_fold_flags_encode};
import opt.laws.boundary_repr.{build_boundary_repr_reqs};
import span.types.{span_synthetic};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_entry, builder_set_region_results, param_spec_new};
import zir.builder_emit.{builder_emit_prim};
import zir.facts.{edge_fact_typed};
import zir.ir.{ZirModule};
bench_build_zir(n: int) -> ZirModule {
  sp = span_synthetic(); int_f = edge_fact_typed(#int); empty_ps: [int] = [];
  (b0, fid, rid, ps) = builder_begin_function(builder_new(), sym_id(0), [param_spec_new(int_f)], true, sp) else #err(_) -> (builder_new(), 0, 0, empty_ps);
  p0 = ps[0] else #outOfBounds -> 0;
  st = loop i {
    initial .b = b0; initial .cur = p0; while i < n;
    (b1, _, nv) = builder_emit_prim(b, rid, #add, [cur, p0], int_f, sp) else #err(_) -> (b, 0, cur);
    b' = b1; cur' = nv;
  };
  b2 = builder_set_region_results(st.b, rid, [st.cur]) else #err(_) -> st.b;
  builder_finish(builder_set_entry(b2, fid))
}
probe_boundary_repr(m: ZirModule) -> int = build_boundary_repr_reqs(m).len;
struct ChainBenchIn { em: CertEmitter, sids: [int], end_t: int }
bench_build_chain(n: int) -> ChainBenchIn {
  em0 = em_new(eg_new(), [], Map(), cert_emit_config_default());
  st = loop i {
    initial .em = em0; initial .sids: [int] = []; while i < n;
    (em1, sid, _) = em_push_step(em, i, i + 1, cj_refl());
    em' = em1; sids' = sids.push(sid);
  };
  ChainBenchIn(em: st.em, sids: st.sids, end_t: n)
}
probe_chain_chunked(inp: ChainBenchIn) -> int { (em1, _, _) = em_chain_steps_capped(inp.em, 0, inp.end_t, inp.sids, 8); em1.steps.len }
bench_make_flags(seed: int) -> ParFoldFlags = ParFoldFlags(op: seed mod 9 + 1, policy: 0, carrier: 1, empty_returns_atom: true);
probe_par_fold_flags_o1(flags: ParFoldFlags) -> int = par_fold_flags_encode(flags);
main() -> int { 1 }
"#;

#[test]
fn scaling_resolve_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let fns = [
        "bench_build_src",
        "probe_scan_idents",
        "bench_build_iface",
        "probe_iface_roundtrip",
        "probe_iface_o1_lookup",
    ];
    let sh = CompiledProbe::compile(
        "resolve_delta",
        &["resolve", "span", "hash"],
        RESOLVE_SCALE_GLUE,
        &fns,
    )?;
    let mut rt = RtContext::default();
    let s_src = sh.call_owned(&mut rt, "bench_build_src", &[&OwnedWord::int(64)])?;
    let l_src = sh.call_owned(&mut rt, "bench_build_src", &[&OwnedWord::int(512)])?;
    run_lin(
        &sh,
        &mut rt,
        "resolve_prelude_scan_64_to_512",
        "probe_scan_idents",
        64,
        [&[&s_src][..], &[&l_src][..]],
    )?;
    let s_if = sh.call_owned(&mut rt, "bench_build_iface", &[&OwnedWord::int(32)])?;
    let l_if = sh.call_owned(&mut rt, "bench_build_iface", &[&OwnedWord::int(256)])?;
    run_lin(
        &sh,
        &mut rt,
        "resolve_prelude_iface_codec_32_to_256",
        "probe_iface_roundtrip",
        32,
        [&[&s_if][..], &[&l_if][..]],
    )?;
    let k_s = kernel_to_word(&mut rt, &Value::Str("fn_100010".to_owned()))?;
    let k_l = kernel_to_word(&mut rt, &Value::Str("fn_100200".to_owned()))?;
    let rep_o1 = measure_pair(
        &sh,
        &mut rt,
        "resolve_prelude_iface_lookup_logn_32_to_256",
        "probe_iface_o1_lookup",
        32,
        [&[&s_if, &k_s][..], &[&l_if, &k_l][..]],
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    release_all(&mut rt, vec![s_src, l_src, s_if, l_if, k_s, k_l])
}

#[test]
fn scaling_verify_delta_sync_uf_and_omega_linear() -> BenchRes {
    let fns = [
        "bench_build_uf_chain",
        "probe_uf_secret_prop",
        "bench_build_omega",
        "probe_omega_witness",
    ];
    let sh = CompiledProbe::compile(
        "verify_delta",
        &["verify", "zir", "span", "hash", "ds", "intern", "num"],
        VERIFY_SCALE_GLUE,
        &fns,
    )?;
    let mut rt = RtContext::default();
    let s_uf = sh.call_owned(&mut rt, "bench_build_uf_chain", &[&OwnedWord::int(64)])?;
    let l_uf = sh.call_owned(&mut rt, "bench_build_uf_chain", &[&OwnedWord::int(512)])?;
    run_lin(
        &sh,
        &mut rt,
        "verify_egraph_uf_secret_prop_64_to_512",
        "probe_uf_secret_prop",
        64,
        [&[&s_uf][..], &[&l_uf][..]],
    )?;
    let s_om = sh.call_owned(&mut rt, "bench_build_omega", &[&OwnedWord::int(32)])?;
    let l_om = sh.call_owned(&mut rt, "bench_build_omega", &[&OwnedWord::int(256)])?;
    run_lin(
        &sh,
        &mut rt,
        "verify_omega_witness_indexed_32_to_256",
        "probe_omega_witness",
        32,
        [&[&s_om][..], &[&l_om][..]],
    )?;
    release_all(&mut rt, vec![s_uf, l_uf, s_om, l_om])
}

#[test]
fn scaling_opt_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let fns = [
        "bench_build_zir",
        "probe_boundary_repr",
        "bench_build_chain",
        "probe_chain_chunked",
        "bench_make_flags",
        "probe_par_fold_flags_o1",
    ];
    let pkgs = [
        "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
    ];
    let sh = CompiledProbe::compile("opt_delta", &pkgs, OPT_SCALE_GLUE, &fns)?;
    let mut rt = RtContext::default();
    let s_z = sh.call_owned(&mut rt, "bench_build_zir", &[&OwnedWord::int(64)])?;
    let l_z = sh.call_owned(&mut rt, "bench_build_zir", &[&OwnedWord::int(512)])?;
    run_lin(
        &sh,
        &mut rt,
        "opt_boundary_repr_64_to_512",
        "probe_boundary_repr",
        64,
        [&[&s_z][..], &[&l_z][..]],
    )?;
    let s_ch = sh.call_owned(&mut rt, "bench_build_chain", &[&OwnedWord::int(64)])?;
    let l_ch = sh.call_owned(&mut rt, "bench_build_chain", &[&OwnedWord::int(512)])?;
    run_lin(
        &sh,
        &mut rt,
        "opt_egraph_chain_chunked_64_to_512",
        "probe_chain_chunked",
        64,
        [&[&s_ch][..], &[&l_ch][..]],
    )?;
    let f_s = sh.call_owned(&mut rt, "bench_make_flags", &[&OwnedWord::int(32)])?;
    let f_l = sh.call_owned(&mut rt, "bench_make_flags", &[&OwnedWord::int(256)])?;
    let rep_fl = measure_pair(
        &sh,
        &mut rt,
        "opt_par_fold_flags_o1_32_to_256",
        "probe_par_fold_flags_o1",
        32,
        [&[&f_s][..], &[&f_l][..]],
    )?;
    rep_fl.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_fl.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![s_z, l_z, s_ch, l_ch, f_s, f_l])
}

#[test]
fn scaling_delta_sync_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_delta_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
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
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
