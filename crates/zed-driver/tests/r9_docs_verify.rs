//! End-to-end automated doc-site and reactive-playground verification suite
//! (`R9-01c/docs-verify`, closing `R9-01c` 8/8):
//! 1. Pure-Zed `docs/site/tests/doc_verify.zed` standalone AND composed with
//!    `zed/tooling/doc_cover/doc_gen.zed`: parse, idempotent `format_source`,
//!    `CheckConfig::UNIFORM_BLOCKS`, and 4-way differential parity (`zed-kernel ==
//!    Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols
//!    defined & undefined, `0` host rpaths, `live_objects() == 0`).
//! 2. Full `26/26` `docs/site/pages/*.json` + `toc.json` + `59/59` interactive
//!    snippets (`53` executable Pre-PE/Post-PE JIT + `6` `expected_error` + `6/6`
//!    4-way stripped ELFs) + live Node 22 V8 execution of `verify_site.mjs`,
//!    `test_visualizers.mjs`, and `test_reactive_runner.mjs`.
//! 3. Cross-layer 4-profile oracle parity (`#tiny`, `#balanced`, `#throughput`,
//!    `#playground`) unifying `zed-stage::reactive` + `zed-opt::hoist` +
//!    `zed-rt::reactive_dag` + `zed-rt::retained_port` (DOM + GPU + SQL) +
//!    `zed-kernel` + Cranelift JIT + stripped AOT ELF + Node V8 Wasm Browser Shim.
//! 4. Comprehensive fail-closed adversarial tamper suite (corrupt anchors, broken
//!    `{@link}`/`{@sig}`/`{@eval}`, broken colspan sum, tampered cache digest,
//!    profile mismatch, `@cryptosafe`/`#secret` retention & memo refusal).

#![forbid(unsafe_code)]

#[path = "docs_support/jit.rs"]
mod jit;
#[path = "docs_support/json.rs"]
mod json;

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use self::json::{JVal, parse_json};

use zed_check::CheckConfig;
use zed_check::erased::check_unit_erased;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, check_standalone_elf, find_disallowed_symbols,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, emit_aot_object, inspect_elf64, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum,
};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction, PortRetentionProfile,
    PortSafety, RetainedHandlePool, RetainedPortAdapter, RetainedPortError, SqlFilterParams,
    SqlHotCursor, SqlPortAdapter, SqlQueryAst, WaveDispatchKind,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};
use zed_span::{FileId, Span};
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_syntax::{SyntaxMode, format::format_source_canonical_with_mode, parse_module_with_mode};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const SHARED_WAVES: [i64; 5] = [42, 45, 73, 79, 12];
const SHARED_EXPECTED: [i64; 5] = [767, 767, 800, 800, 752];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("zed_r9_docs_verify_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn read_repo(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main_decl(src: &str) -> String {
    let (mut out, mut skipping, mut depth) = (Vec::new(), false, 0i32);
    for line in src.lines() {
        if !skipping && line.trim_start().starts_with("main()") {
            skipping = true;
            depth = 0;
        }
        if skipping {
            for ch in line.chars() {
                depth += i32::from(ch == '{') - i32::from(ch == '}');
            }
            if depth <= 0 && line.contains(';') {
                skipping = false;
            }
            continue;
        }
        out.push(line);
    }
    out.join("\n")
}

fn verify_4way_and_elf(
    tag: &str,
    src: &str,
    exp: Option<&str>,
    strict_warnings: bool,
    mode: SyntaxMode,
) -> Result<String, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    let f1 = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, mode)?;
    assert_eq!(f1.formatted, f2.formatted, "[{tag}] fmt not idempotent");

    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    let ok_diags =
        !unit.has_errors() && (!strict_warnings || unit.diagnostics.as_slice().is_empty());
    assert!(
        ok_diags,
        "[{tag}] diags:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if let Some(want) = exp {
        assert_eq!(rep.kernel_canonical, want, "[{tag}] canonical mismatch");
    }
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        (jit_run.live_objects, jit_run.canonical.as_str()),
        (0, rep.kernel_canonical.as_str())
    );

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.0.join(tag);
    let obj = emit_aot_object(&unit, &BuildConfig::new(&bin))?;
    assert!(find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf = fs::read(&built.binary.path)?;
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] rpath leak");
    let cap = MAX_STANDALONE_AOT_BYTES;
    let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(cap))?;
    assert!(audit.total_bytes < cap);
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|d| sym.contains(d)),
            "[{tag}] leaked `{sym}`"
        );
    }
    eprintln!(
        "[r9_docs_verify] {tag}: 4-way PASS ({}), ELF = {} B (< {cap})",
        rep.kernel_canonical, audit.total_bytes
    );
    Ok(rep.kernel_canonical)
}

fn run_node_script(rel: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").arg(repo_root().join(rel)).output()?;
    assert!(
        out.status.success(),
        "node {rel} failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}

fn parse_verify_site_json(stdout: &str) -> Result<JVal, Box<dyn Error>> {
    let line = stdout
        .lines()
        .find_map(|l| l.strip_prefix("ZED_DOCS_VERIFY_JSON="))
        .ok_or("missing ZED_DOCS_VERIFY_JSON=")?;
    Ok(parse_json(line)?)
}

#[test]
fn docs_verify_zed_module_and_doc_cover_4way_parity_and_elf_audit() -> TestRes {
    let dv_src = read_repo("docs/site/tests/doc_verify.zed")?;
    assert!(dv_src.lines().count() <= 500);
    let out = verify_4way_and_elf(
        "r9_dv_standalone",
        &dv_src,
        None,
        true,
        SyntaxMode::DotAssign,
    )?;
    assert!(out.starts_with("int:") && out != "int:-999");

    let doc_gen = read_repo("zed/tooling/doc_cover/doc_gen.zed")?;
    let dg = format!(
        "{doc_gen}\n\nmain() -> int = {{\n\
         local decls: [DocDecl] = [\
           DocDecl(name: \"showcase-overview\", signature: \"main() -> int\", source_text: \"main() -> int = 38;\", summary: \"Overview\", public: true, doc_hidden: false),\
           DocDecl(name: \"secret-helper\", signature: \"h() -> int\", source_text: \"h() = 1;\", summary: \"Hidden\", public: true, doc_hidden: true)];\n\
         local dirs: [DocDirective] = [\
           DocDirective(kind: #link, target: \"showcase-overview\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #type, target: \"int\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #sig, target: \"showcase-overview\", expected: \"main() -> int\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #source, target: \"showcase-overview\", expected: \"main() -> int = 38;\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #eval, target: \"overview\", expected: \"int:38\", actual_eval: \"int:38\", is_pure: true, eval_failed: false)];\n\
         local r_ok = doc_verify_directives(decls, [\"int\", \"bool\"], dirs, false);\n\
         local bad_dirs: [DocDirective] = [\
           DocDirective(kind: #link, target: \"secret-helper\", expected: \"\", actual_eval: \"\", is_pure: true, eval_failed: false),\
           DocDirective(kind: #eval, target: \"io\", expected: \"int:1\", actual_eval: \"int:1\", is_pure: false, eval_failed: false)];\n\
         local r_bad = doc_verify_directives(decls, [\"int\"], bad_dirs, false);\n\
         if r_ok.passed == 5 && r_ok.errors.len == 0 && r_bad.errors.len == 2 {{ 1 }} else {{ 0 }}\n}};\n"
    );
    verify_4way_and_elf(
        "r9_dv_doc_gen",
        &dg,
        Some("int:1"),
        true,
        SyntaxMode::Legacy,
    )?;
    let dv = format!(
        "{}\n\nmain() -> int = {{\n\
         dv_d = dv_verify_directives(\
           [\"showcase-overview\"], [\"main() -> int\"], [\"main() -> int = 38;\"], [1], [\"int\"],\
           [0, 1, 2, 3, 4], [\"showcase-overview\", \"int\", \"showcase-overview\", \"showcase-overview\", \"overview\"],\
           [\"\", \"\", \"main() -> int\", \"main() -> int = 38;\", \"int:38\"],\
           [\"\", \"\", \"\", \"\", \"int:38\"], [1, 1, 1, 1, 1]);\n\
         if dv_d.status == 0 && dv_d.passed == 5 {{ 1 }} else {{ 0 }}\n}};\n",
        strip_main_decl(&dv_src)
    );
    verify_4way_and_elf(
        "r9_dv_directives",
        &dv,
        Some("int:1"),
        true,
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn docs_verify_all_26_pages_59_snippets_and_live_node_v8_suite() -> TestRes {
    let js_rep = parse_verify_site_json(&run_node_script("docs/site/tests/verify_site.mjs")?)?;
    assert_eq!(
        (
            js_rep.get("pageCount")?.i64()?,
            js_rep.get("exampleCount")?.i64()?,
            js_rep.get("experimentCount")?.i64()?,
            js_rep.get("snippetCount")?.i64()?,
            js_rep.get("vizPages")?.i64()?,
            js_rep.get("renderedVisualizers")?.i64()?,
            js_rep.get("directivesChecked")?.i64()?,
            js_rep.get("wasmModules")?.i64()?,
        ),
        (26, 28, 32, 60, 12, 12, 130, 29)
    );
    assert!(js_rep.get("wasmBytes")?.i64()? > 50_000);
    assert!(
        run_node_script("docs/site/visualizers/test_visualizers.mjs")?
            .contains("ALL_DOCS_VISUALIZER_TESTS_PASS")
    );
    assert!(
        run_node_script("docs/site/runtime/test_reactive_runner.mjs")?
            .contains("REACTIVE_RUNNER_TESTS_OK")
    );

    let toc = parse_json(&read_repo("docs/site/toc.json")?)?;
    let idx = parse_json(&read_repo("docs/site/pages/index.json")?)?;
    let idx_pages = idx.get("pages")?.arr()?;
    assert_eq!(idx_pages.len(), 26);

    let (mut toc_ids, mut id_set, mut prev_lvl) = (Vec::new(), BTreeSet::new(), 0i64);
    for tier in toc.get("tiers")?.arr()? {
        let tl = tier.get("bfsLevel")?.i64()?;
        assert!(tl >= prev_lvl, "BFS level regressed");
        prev_lvl = tl;
        for t in tier.get("topics")?.arr()? {
            let id = t.s("id")?.to_owned();
            assert_eq!(t.get("bfsLevel")?.i64()?, tl);
            assert!(id_set.insert(id.clone()), "duplicate topic id {id}");
            toc_ids.push((id, tl));
        }
    }
    assert_eq!(toc_ids.len(), 26);

    let (mut exec_ok, mut err_ok, mut parity_ok, mut file_idx) = (0usize, 0usize, 0usize, 1u32);
    for (i, (tid, tl)) in toc_ids.iter().enumerate() {
        assert_eq!(idx_pages[i].s("id")?, tid);
        let page = parse_json(&read_repo(&format!("docs/site/pages/{tid}.json"))?)?;
        let anchor = format!("#{tid}");
        assert_eq!(page.s("id")?, tid);
        assert_eq!(page.s("anchor")?, anchor);
        assert_eq!(page.get("bfsLevel")?.i64()?, *tl);
        for key in ["prerequisites", "seeAlso"] {
            for r in page.get(key)?.arr()? {
                let t = r.str()?;
                assert!(id_set.contains(t) && t != tid, "{tid}: bad link {t}");
            }
        }
        for ex in page.get("examples")?.arr()? {
            let (sid, code, exp) = (ex.s("id")?, ex.s("code")?, ex.s("expectedOutput")?);
            check_snippet(
                (tid, sid),
                (ex.s("mode")?, code),
                (Some(exp), None, ex.opt_s("expectedStdout")?),
                file_idx,
            )?;
            file_idx += 1;
            exec_ok += 1;
            if ex.opt_b("parityCheck")? {
                verify_4way_and_elf(
                    &format!("page_{sid}"),
                    code,
                    Some(exp),
                    false,
                    SyntaxMode::DotAssign,
                )?;
                parity_ok += 1;
            }
        }
        for exp in page.get("experiments")?.arr()? {
            let (sid, code, mode) = (exp.s("id")?, exp.s("tryCode")?, exp.s("mode")?);
            assert!(!exp.s("prompt")?.trim().is_empty() && !exp.s("hint")?.trim().is_empty());
            let want = (
                exp.opt_s("expectedOutput")?,
                exp.opt_s("expectedErrorCode")?,
                exp.opt_s("expectedStdout")?,
            );
            if check_snippet((tid, sid), (mode, code), want, file_idx)? {
                exec_ok += 1;
            } else {
                err_ok += 1;
            }
            file_idx += 1;
        }
    }
    assert_eq!((exec_ok, err_ok, parity_ok), (54, 6, 6));
    Ok(())
}

fn check_snippet(
    ids: (&str, &str),
    src: (&str, &str),
    want: (Option<&str>, Option<&str>, Option<&str>),
    file_idx: u32,
) -> Result<bool, Box<dyn Error>> {
    let ((tid, sid), (mode, code), (want_out, want_err, stdout)) = (ids, src, want);
    let mut interner = Interner::new();
    let parsed =
        parse_module_with_mode(FileId(file_idx), code, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{tid}/{sid}] parse: {:?}",
        parsed.errors
    );
    let unit = compile_source_with_mode(
        &format!("{sid}.zed"),
        code,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if mode == "expected_error" {
        let code_str = want_err.ok_or("missing expectedErrorCode")?;
        let diags = unit.diagnostics.as_slice();
        assert!(
            unit.has_errors() && diags.iter().any(|d| d.code == code_str),
            "[{tid}/{sid}] want `{code_str}`"
        );
        return Ok(false);
    }
    assert!(
        !unit.has_errors(),
        "[{tid}/{sid}] check:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    if code.contains("@erased") {
        assert!(check_unit_erased(&parsed.arena, &parsed.top_decls, &interner).is_ok());
    }
    let exp = want_out.ok_or("missing expectedOutput")?;
    for use_residual in [false, true] {
        let out = jit::run_example(&unit, use_residual, stdout)?;
        assert_eq!(out.live_objects, 0, "[{tid}/{sid}] heap leak");
        assert_eq!(
            out.canonical, exp,
            "[{tid}/{sid}] mismatch (res={use_residual})"
        );
    }
    Ok(true)
}

fn build_playground_rt_specs(cp: RtAction) -> Vec<RtNodeSpec> {
    use RtAction::{FoldStatic as F, HoistInitOnce as H, InlineRecompute as I};
    use RtOp::{Add, BucketMod, ConstInt, Div, InputSlot, Mul};
    use RtStratum::{HotTransient as Ht, InitOnce as Io, Static as St, WaveReactive as Wr};
    type RtRow<'a> = (u32, RtStratum, RtAction, RtOp, &'a [u32], bool);
    let rows: [RtRow<'_>; 12] = [
        (0, St, F, ConstInt(7), &[], false),
        (1, Io, H, InputSlot(0), &[], false),
        (2, Io, H, Mul, &[1, 0], false),
        (3, Wr, I, InputSlot(1), &[], false),
        (4, St, F, ConstInt(10), &[], false),
        (5, Wr, cp, Div, &[3, 4], false),
        (6, Wr, I, Mul, &[5, 5], false),
        (7, St, F, ConstInt(51), &[], false),
        (8, Wr, I, Add, &[6, 7], false),
        (9, Wr, cp, BucketMod(997), &[8], false),
        (10, Wr, I, Add, &[9, 2], false),
        (11, Ht, I, Add, &[3, 10], true),
    ];
    rows.into_iter()
        .map(|(id, stratum, action, op, ins, is_secret)| RtNodeSpec {
            id: RtNodeId(id),
            stratum,
            action,
            op,
            inputs: ins.iter().copied().map(RtNodeId).collect(),
            is_secret,
            is_untrusted: false,
        })
        .collect()
}

fn verify_hoist_pipeline_across_4_profiles() -> TestRes {
    let (mut interner, mut b, s) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, body, fp) = b.begin_function(
        interner.intern("pg_hoist_bridge"),
        &[pi.clone(), pi.clone()],
        true,
        s,
    )?;
    let (_, c0_f) = b.emit_const(body, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (_, c7) = b.emit_const(tbody, ConstVal::Int(Int::from(7)), fi.clone(), s)?;
    let (_, c1) = b.emit_const(tbody, ConstVal::Int(Int::from(1)), fi.clone(), s)?;
    let (_, c0) = b.emit_const(tbody, ConstVal::Int(Int::from(0)), fi.clone(), s)?;
    let (n_pre, v_pre) = b.emit_prim(tbody, PrimOp::Mul, &[tp[2], c7], fi.clone(), s)?;
    let (_, v_acc) = b.emit_prim(tbody, PrimOp::Add, &[tp[1], v_pre], fi.clone(), s)?;
    let (_, v_i) = b.emit_prim(tbody, PrimOp::Sub, &[tp[0], c1], fi.clone(), s)?;
    let (_, v_cond) = b.emit_prim(tbody, PrimOp::Gt, &[v_i, c0], fb, s)?;
    b.set_region_results(tbody, &[v_cond, v_i, v_acc, tp[2]])?;
    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[fp[0], c0_f, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        s,
    )?;
    b.emit_return(body, &[t_outs[1]], s)?;
    b.set_region_results(body, &[t_outs[1]])?;
    let zir = b.finish();

    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
    ] {
        let rplan = plan_reactivity(&zir, &WaveRootSpec::default(), &prof)?;
        assert_eq!(rplan.stratum_of(n_pre), Some(ChangeStratum::InitOnce));
        let mut hplan = HoistPlan::default();
        for (idx, &act) in rplan.node_actions.iter().enumerate() {
            let nid = NodeId(idx as u32);
            if matches!(act, ReactiveAction::HoistInitOnce)
                || (matches!(act, ReactiveAction::FoldStatic)
                    && zir.nodes.get(nid).is_some_and(|n| n.region == tbody))
            {
                hplan.directives.push(HoistDirective {
                    node: nid,
                    kind: HoistKind::InitOnce,
                });
            }
        }
        let outcome = hoist_invariant_subgraphs(&zir, &hplan)?;
        assert!(outcome.report.hoisted_init_once >= 1 && outcome.report.refused_unsafe_count == 0);
        for m in [&zir, &outcome.module] {
            validate_module(m)?;
            let rc = plan_module_rc(m)?;
            verify_rc_balance(m, &rc)?;
            let jit = JitModule::compile(m, &rc, JitConfig::default())?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let (w_n, w_cfg) = (OwnedWord::int(5), OwnedWord::int(100));
            let res = jit.call_func_owned(fid, &mut ctx, &[&w_n, &w_cfg])?;
            assert_eq!(res.as_int(), Some(3500));
            for w in [res, w_n, w_cfg] {
                ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
    Ok(())
}

fn assert_port_commutes<A: RetainedPortAdapter>(
    pool: &mut RetainedHandlePool<A>,
    s: &A::StaticPayload,
    d: &A::DynamicPayload,
    h: &A::HotPayload,
    label: &str,
) -> Result<WaveDispatchKind, Box<dyn Error>> {
    let imm = pool.submit_immediate_oracle(s, d, h)?;
    let ret = pool.dispatch_wave(
        s,
        d,
        h,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(ret.output, imm, "{label} retained != immediate");
    Ok(ret.kind)
}

fn eval_batch_oracle(slider: i64) -> Result<i64, Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        build_playground_rt_specs(RtAction::InlineRecompute),
        vec![RtNodeId(10)],
        ReactiveDagConfig::tiny(),
    )?;
    dag.set_input(&mut heap, 0, OwnedWord::int(100))?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(slider))])?;
    let val = outs[0].as_int().ok_or("batch int")?;
    for w in outs {
        heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(val)
}

#[test]
fn docs_verify_4profile_full_stack_oracle_and_retained_port_commutation() -> TestRes {
    let js_rep = parse_verify_site_json(&run_node_script("docs/site/tests/verify_site.mjs")?)?;
    let js_vals: Vec<i64> = js_rep
        .get("outputs")?
        .arr()?
        .iter()
        .map(JVal::i64)
        .collect::<Result<_, _>>()?;
    assert_eq!(js_vals, SHARED_EXPECTED);

    let kernel_src = "\
eval_pg(slider: int) -> int = {\n\
  pre = 100 * 7;\n\
  band = slider div 10;\n\
  mapped = (band * band + 51) mod 997;\n\
  mapped + pre\n\
};\n\
main() -> (int, int, int, int, int) = (eval_pg(42), eval_pg(45), eval_pg(73), eval_pg(79), eval_pg(12));\n";
    let exp_pg = Some("tuple:(int:767,int:767,int:800,int:800,int:752)");
    verify_4way_and_elf(
        "r9_dv_pg_kernel",
        kernel_src,
        exp_pg,
        true,
        SyntaxMode::DotAssign,
    )?;
    verify_hoist_pipeline_across_4_profiles()?;

    let dom_tpl = DomTemplate {
        template_id: 7,
        static_nodes: (0..32)
            .map(|i| DomStaticNode {
                tag_id: (i % 4) + 1,
                base_width: 20 + i as i64,
                base_height: 10,
                style_hash: 99 + i as u64,
            })
            .collect(),
    };
    let gpu_mesh = GpuShaderMesh {
        shader_id: 3,
        vertices: (0..32).map(|i| [i, i * 2, i * 3]).collect(),
    };
    let sql_ast = SqlQueryAst {
        table_id: 5,
        column_weights: (1..=32).collect(),
        base_offset: 700,
    };
    let (mc64, mc128) = (
        RtAction::MemoCheckpoint { max_entries: 64 },
        RtAction::MemoCheckpoint { max_entries: 128 },
    );
    let rt_profiles = [
        (
            ReactiveDagConfig::tiny(),
            RtAction::InlineRecompute,
            PortRetentionProfile::tiny(),
            false,
        ),
        (
            ReactiveDagConfig::balanced(),
            mc64,
            PortRetentionProfile::balanced(),
            true,
        ),
        (
            ReactiveDagConfig::throughput(),
            mc128,
            PortRetentionProfile::throughput(),
            true,
        ),
        (
            ReactiveDagConfig::playground(),
            mc64,
            PortRetentionProfile::playground(),
            true,
        ),
    ];

    for (dag_cfg, cp_act, port_prof, expect_cutoffs) in rt_profiles {
        let mut heap = RtHeap::new();
        let mut dag = ReactiveDag::compile(
            &mut heap,
            build_playground_rt_specs(cp_act),
            vec![RtNodeId(5), RtNodeId(9), RtNodeId(10)],
            dag_cfg,
        )?;
        dag.set_input(&mut heap, 0, OwnedWord::int(100))?;
        let mut dom = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), port_prof);
        let mut gpu = RetainedHandlePool::new(GpuPortAdapter::new(PortId(2)), port_prof);
        let mut sql = RetainedHandlePool::new(SqlPortAdapter::new(PortId(3)), port_prof);
        let (mut dag_cutoffs, mut dom_cutoffs) = (0usize, 0usize);

        for (step, (&slider, &want)) in SHARED_WAVES.iter().zip(SHARED_EXPECTED.iter()).enumerate()
        {
            let (outs, tel) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(slider))])?;
            let (band, mapped, total) = (
                outs[0].as_int().ok_or("b")?,
                outs[1].as_int().ok_or("m")?,
                outs[2].as_int().ok_or("t")?,
            );
            assert_eq!((total, eval_batch_oracle(slider)?), (want, total));
            dag_cutoffs += tel.early_cutoffs;
            for w in outs {
                heap.release(w).map_err(|e| format!("{e:?}"))?;
            }
            let d_dyn = DomDynamicAttrs {
                theme_scale: 2,
                scroll_offset: band * 10,
                visible_flags: (total as u64) & 0xff,
            };
            let d_hot = DomHotCursor {
                cursor_x: slider,
                cursor_y: mapped,
                hover_slot: step as u32,
            };
            if assert_port_commutes(&mut dom, &dom_tpl, &d_dyn, &d_hot, "DOM")?
                == WaveDispatchKind::RetainedHitEarlyCutoff
            {
                dom_cutoffs += 1;
            }
            let g_dyn = GpuUniforms {
                scale_xyz: [1, 2, 3],
                translate_xyz: [band, mapped, total],
                material_id: 1,
            };
            let g_hot = GpuHotParticles {
                particle_seed: slider,
                particle_count: 16,
                frame_tick: step as u64,
            };
            assert_port_commutes(&mut gpu, &gpu_mesh, &g_dyn, &g_hot, "GPU")?;
            let s_dyn = SqlFilterParams {
                min_key: band,
                max_key: band + 50,
                multiplier: 2,
            };
            let s_hot = SqlHotCursor {
                limit: 10,
                offset: step as u32,
                page_token: slider as u64,
            };
            assert_port_commutes(&mut sql, &sql_ast, &s_dyn, &s_hot, "SQL")?;
        }
        if expect_cutoffs {
            assert_eq!(dag_cutoffs, 2, "expected narrow-waist cutoffs");
        }
        assert_eq!(dom_cutoffs, 2, "expected DOM retained cutoffs");
        dag.release_all(&mut heap)?;
        assert_eq!(heap.live_objects(), 0);
        dom.release_all()?;
        gpu.release_all()?;
        sql.release_all()?;
        assert_eq!(
            (dom.live_handles(), gpu.live_handles(), sql.live_handles()),
            (0, 0, 0)
        );
    }
    Ok(())
}

#[test]
fn docs_verify_adversarial_tamper_suite_fails_closed() -> TestRes {
    let dv_lib = strip_main_decl(&read_repo("docs/site/tests/doc_verify.zed")?);
    let tamper_src = format!(
        "{dv_lib}\n\nmain() -> int = {{\n\
         bad_bfs = dv_verify_toc_curriculum([0, 1], [2, 1], [11, 22], [0, 1], [1, 1], [-1, -1], [], []);\n\
         bad_anc = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 11], [0, 1], [1, 1], [-1, -1], [], []);\n\
         bad_orp = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 99], [1, 1], [-1, -1], [], []);\n\
         bad_lnk = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 1], [1, 1], [-1, -1], [0], [77]);\n\
         bad_prm = dv_verify_toc_curriculum([0, 1], [0, 1], [11, 22], [0, 1], [1, 0], [-1, -1], [], []);\n\
         bad_dir = dv_verify_directives([\"a\"], [\"sigA\"], [\"srcA\"], [1], [\"int\"], [0, 1, 2, 3, 4], [\"missing\", \"BadT\", \"a\", \"a\", \"e\"], [\"\", \"\", \"stale\", \"stale\", \"1\"], [\"\", \"\", \"\", \"\", \"2\"], [1, 1, 1, 1, 1]);\n\
         bad_col = dv_verify_colspan_grid(2, 4, [0, 2, 5], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1]);\n\
         bad_dig = dv_verify_profile_commutation([42, 45], [767, 767, 767, 767, 767, 767, 767, 767], 12345, [0, 1, 1, 1]);\n\
         bad_prf = dv_verify_profile_commutation([42, 45], [767, 767, 767, 768, 767, 767, 767, 767], 0, [0, 1, 1, 1]);\n\
         bad_msk = dv_lookup_anchor_o1([1, 2, 3], [1, 2, 3], 2, 1);\n\
         if bad_bfs.status == -2 && bad_anc.status == -3 && bad_orp.status == -4 && bad_lnk.status == -5\n\
            && bad_prm.status == -6 && bad_dir.failed == 5 && bad_col == -7\n\
            && bad_dig.status == -8 && bad_prf.status == -8 && bad_msk == -2 {{ 1 }} else {{ 0 }}\n\
         }};\n"
    );
    verify_4way_and_elf(
        "r9_dv_adversarial_tamper",
        &tamper_src,
        Some("int:1"),
        true,
        SyntaxMode::DotAssign,
    )?;

    let (mut heap, bal) = (RtHeap::new(), ReactiveDagConfig::balanced());
    let bad_specs = [
        (
            RtAction::MemoCheckpoint { max_entries: 4 },
            RtOp::ConstInt(1),
        ),
        (
            RtAction::InlineRecompute,
            RtOp::StaticLutLookup { table: vec![1, 2] },
        ),
    ];
    for (action, op) in bad_specs {
        let sec = RtNodeSpec {
            id: RtNodeId(0),
            stratum: RtStratum::HotTransient,
            action,
            op,
            inputs: vec![],
            is_secret: true,
            is_untrusted: false,
        };
        assert!(matches!(
            ReactiveDag::compile(&mut heap, vec![sec], vec![RtNodeId(0)], bal),
            Err(ReactiveDagError::SecurityViolation { node: 0, .. })
        ));
    }
    assert_eq!(heap.live_objects(), 0);
    let tpl = DomTemplate {
        template_id: 1,
        static_nodes: vec![DomStaticNode {
            tag_id: 1,
            base_width: 10,
            base_height: 10,
            style_hash: 1,
        }],
    };
    let attrs = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let cur = DomHotCursor {
        cursor_x: 1,
        cursor_y: 2,
        hover_slot: 0,
    };
    let prof = PortRetentionProfile::balanced();
    let mut dom = RetainedHandlePool::new(DomPortAdapter::new(PortId(1)), prof);
    assert!(matches!(
        dom.retain_init_once(&tpl, PortSafety::SecretOrCryptosafe),
        Err(RetainedPortError::SecretRetentionForbidden)
    ));
    let mut unv = RetainedHandlePool::new(DomPortAdapter::with_verified(PortId(2), false), prof);
    assert_eq!(unv.retain_init_once(&tpl, PortSafety::Clean)?, None);
    let out = unv.dispatch_wave(
        &tpl,
        &attrs,
        &cur,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(
        (out.kind, dom.live_handles(), unv.live_handles()),
        (WaveDispatchKind::Immediate, 0, 0)
    );
    Ok(())
}
