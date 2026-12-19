//! Pure-Zed selfhost mirror audit for the 7 remaining `crates/zedc/src/` modules (10 `.zed` files):
//! hygiene, bit-for-bit Rust oracle parity, 4-way `< 1 MB` stripped ELF parity, and Core-0 PMU scaling.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell,
    error::Error,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

const PORTED_NAMES: &str = "cli_args commands_wasm lsp_framing hardening_faults mcp_resources_prompts_data mcp_resources_prompts mcp_lsp_bridge mcp_lsp_bridge_rpc mcp_lsp_queries_util mcp_lsp_queries";
const CORE_LIBS: &[&str] = &[
    "check", "codegen", "diag", "domains", "driver", "ds", "hash", "intern", "kernel", "num",
    "opt", "resolve", "span", "stage", "syntax", "types", "verify", "zedc", "zir",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_mc_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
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

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost(tag: &str, entry_src: &str, libs: &[&str]) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let sh = repo_root().join("zed/selfhost");
    for lib in libs {
        copy_zed_tree(&sh.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    libs: &[&str],
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost(tag, src, libs)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut fids = Vec::with_capacity(names.len());
    for &n in names {
        let sym = unit
            .interner
            .get(n)
            .ok_or_else(|| format!("missing `{n}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{n}`"))?,
        );
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let base = ctx.heap.live_objects();
    let out = jit
        .call_func_owned(fid, ctx, &[&OwnedWord::int(n)])
        .unwrap_or_else(|_| OwnedWord::int(0));
    let v = out.as_int().unwrap_or(0);
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (base, 0)
    );
    let _ = black_box(v);
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    let br = rep.bytes_ratio.unwrap_or(0.0);
    if matches!(bytes, BytesExpectation::MustAllocate) {
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    eprintln!(
        "[pmu] {}: work={:.2}x bytes={:.2}x",
        rep.name, rep.work_ratio, br
    );
    Ok(())
}

const FOURWAY_ENTRY_SRC: &str = r#"
import zedc.cli_args.{TargetSpecArgs, target_spec_args_resolve};
import zedc.commands_wasm.{wasm_host_for_flag, wasm_nonzero_exit_code, wasm_syntax_mode_flag};
import zedc.core.json_writer.{jw_finish, jw_new};
import zedc.core.text.{str_contains};
import zedc.lsp_framing.{read_bounded_utf8_file_pure, read_lsp_frame_bytes, write_lsp_frame_bytes};
import zedc.mcp_resources_prompts.{default_mcp_doc_bundle, get_mcp_prompt, read_mcp_resource, write_mcp_prompts_list, write_mcp_resources_list_result};
main() -> int {
  spec = target_spec_args_resolve(TargetSpecArgs(single_core: true, no_threads: true, freestanding: true));
  b1 = if match (spec.cores, spec.threads, spec.env) { (#max(1), #forbidden, #freestanding) -> true, _ -> false } then 1 else 0;
  b2 = match (wasm_host_for_flag(true), wasm_syntax_mode_flag(false)) { (#standalone, #dotAssign) -> if wasm_nonzero_exit_code(0).code == 1 && wasm_nonzero_exit_code(42).code == 42 then 2 else 0, _ -> 0 };
  frame = write_lsp_frame_bytes("{\"jsonrpc\":\"2.0\"}");
  b3 = match read_lsp_frame_bytes(frame.bytes(), 0) { #ok((body, _)) -> if body == "{\"jsonrpc\":\"2.0\"}" then 4 else 0, _ -> 0 };
  b4 = match read_bounded_utf8_file_pure(true, "ok".bytes(), 64) { #ok(s) -> if s == "ok" then 8 else 0, _ -> 0 };
  bundle = default_mcp_doc_bundle();
  rlist = jw_finish(write_mcp_resources_list_result(jw_new(), bundle));
  plist = jw_finish(write_mcp_prompts_list(jw_new()));
  b6 = if str_contains(rlist, "zed://grammar/full") && str_contains(plist, "zed-engineering") && match read_mcp_resource(bundle, "zed://grammar/full") { #ok(_) -> true, _ -> false } && match get_mcp_prompt(bundle, "zed-engineering", #none, #none) { #ok(_) -> true, _ -> false } then 32 else 0;
  b1 + b2 + b3 + b4 + b6
}
"#;

const HEAVY_ENTRY_SRC: &str = r#"
import intern.interner.{SymId};
import zedc.hardening_faults.{HandlerCtx, handler_ctx_covers, handler_ctx_default, handler_ctx_merged_with};
import zedc.mcp_lsp_bridge.{mcp_lsp_bridge_invalidate_file, mcp_lsp_bridge_new, mcp_lsp_bridge_put_file, mcp_lsp_bridge_resolve_confined_file};
import zedc.mcp_lsp_queries_util.{ident_at_lsp_pos, insert_sorted_unique};
main() -> int {
  ctx = handler_ctx_merged_with(handler_ctx_default(), HandlerCtx(catches_all: false, atoms: Set().insert(7)));
  b5 = if handler_ctx_covers(ctx, [SymId(raw: 7)]) && !handler_ctx_covers(ctx, [SymId(raw: 9)]) then 16 else 0;
  br = mcp_lsp_bridge_invalidate_file(mcp_lsp_bridge_put_file(mcp_lsp_bridge_new("/ws"), "/ws/a.zed", 1, "foo() -> int = 1;\n"), "/ws/a.zed");
  b7 = match mcp_lsp_bridge_resolve_confined_file(br, "../escape.zed") { #err(_) -> match ident_at_lsp_pos("alpha + beta", 0, 1) { "alpha" -> if insert_sorted_unique(["b"], "a").len == 2 then 64 else 0, _ -> 0 }, #ok(_) -> 0 };
  b5 + b7
}
"#;

const ORACLE_ENTRY_SRC: &str = r#"
import driver.skills.{embedded_skills};
import zedc.commands.{zedc_version};
import zedc.mcp_resources_prompts_data.{McpDocBundle};
import zedc.mcp_resources_prompts.{get_mcp_prompt, read_mcp_resource};
mk_bundle(a: Utf8String, c: Utf8String, n: Utf8String, l: Utf8String, s: Utf8String) -> McpDocBundle =
  McpDocBundle(version: zedc_version(), authoring_prompt: a, cli_reference: c, grammar_notation: n, grammar_lexical: l, grammar_syntax: s, skills: embedded_skills(), prelude_hex: "0000000000000000000000000000000000000000000000000000000000000000");
oracle_read_resource(a: Utf8String, c: Utf8String, n: Utf8String, l: Utf8String, s: Utf8String, uri: Utf8String) -> Utf8String =
  match read_mcp_resource(mk_bundle(a, c, n, l, s), uri) { #ok((_, text)) -> text, #err((code, msg)) -> if code == -32002 then "ERR_NOT_FOUND:" ++ msg else "ERR_OTHER:" ++ msg };
oracle_get_prompt(a: Utf8String, c: Utf8String, n: Utf8String, l: Utf8String, s: Utf8String, name: Utf8String) -> Utf8String =
  match get_mcp_prompt(mk_bundle(a, c, n, l, s), name, #none, #none) { #ok((_, text)) -> text, #err((_, msg)) -> "ERR:" ++ msg };
"#;

const PMU_ENTRY_SRC: &str = r#"
import zedc.commands_wasm.{wasm_nonzero_exit_code};
import zedc.core.json_writer.{jw_finish, jw_new};
import zedc.lsp_framing.{read_lsp_frame_bytes, write_lsp_frame_bytes};
import zedc.mcp_resources_prompts.{default_mcp_doc_bundle, write_mcp_prompts_list, write_mcp_resources_list_result};
bench_cli_wasm_zero_alloc(n: int) -> int { loop i { initial .acc = 0; while i < n; acc' = acc + wasm_nonzero_exit_code(i).code; }.acc }
prep_lsp_stream(n: int) -> Utf8String {
  unit = write_lsp_frame_bytes("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}");
  loop i { initial .out = ""; while i < n; out' = out ++ unit; }.out
}
bench_lsp_framing_linear(stream: Utf8String) -> int {
  bs = stream.bytes();
  loop { initial .off = 0; initial .acc = 0; initial .done = false; while !done; (off', acc', done') = match read_lsp_frame_bytes(bs, off) { #ok((body, next)) -> (next, acc + body.byte_len, false), _ -> (off, acc, true) }; }.acc
}
bench_mcp_resources_linear(n: int) -> int {
  bundle = default_mcp_doc_bundle();
  loop i { initial .acc = 0; while i < n; r = jw_finish(write_mcp_resources_list_result(jw_new(), bundle)); p = jw_finish(write_mcp_prompts_list(jw_new())); acc' = acc + r.byte_len + p.byte_len; }.acc
}
"#;

#[test]
fn selfhost_zedc_mcp_cli_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let (root, bad_home, bad_brand) = (repo_root(), concat!("/", "home/"), concat!("zed", "lang"));
    for name in PORTED_NAMES.split_whitespace() {
        let rel = format!("zed/selfhost/zedc/{name}.zed");
        let src = fs::read_to_string(root.join(&rel))?;
        assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
        assert!(
            !src.contains(".filter(") && !src.contains(bad_home) && !src.contains(bad_brand),
            "{rel}"
        );
        for (idx, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{}", idx + 1);
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: CanonFmt failed: {e:?}"))?;
        assert!(
            !fmt.changed && fmt.formatted == src,
            "{rel}: CanonFmt drift"
        );
    }
    Ok(())
}

#[test]
fn selfhost_zedc_mcp_cli_oracle_parity_and_4way_elf() -> TestRes {
    let root = repo_root();
    let rd = |p: &str| fs::read_to_string(root.join(p));
    let (auth, cli, notat, lex, syn) = (
        rd("design/ZED_AUTHORING_PROMPT.md")?,
        rd("docs/CLI_REFERENCE.md")?,
        rd("zed/grammar/notation.peg")?,
        rd("zed/grammar/lexical.peg")?,
        rd("zed/grammar/syntax.peg")?,
    );
    let expected_full = format!(
        "# === zed/grammar/notation.peg ===\n{notat}\n# === zed/grammar/lexical.peg ===\n{lex}\n# === zed/grammar/syntax.peg ===\n{syn}"
    );
    let (ojit, ofids) = compile_jit_fns(
        "zedc_mcp_oracle",
        ORACLE_ENTRY_SRC,
        &[
            "diag", "driver", "ds", "hash", "intern", "num", "resolve", "span", "syntax", "zedc",
            "zir",
        ],
        &["oracle_read_resource", "oracle_get_prompt"],
    )?;
    let mut octx = RtContext::new(DEFAULT_STACK_LIMIT);
    let ws5: Vec<OwnedWord> = [&auth, &cli, &notat, &lex, &syn]
        .iter()
        .map(|t| octx.heap.alloc_rope_str_owned(t))
        .collect::<Result<_, _>>()?;
    let [wa, wc, wn, wl, ws] = ws5.try_into().map_err(|_| "len")?;
    let cases = [
        ("zed://prompt/authoring", &auth),
        ("zed://docs/cli-reference", &cli),
        ("zed://grammar/full", &expected_full),
        ("zed://grammar/syntax", &syn),
        ("zed://grammar/lexical", &lex),
        ("zed://grammar/notation", &notat),
    ];
    for (uri, exp) in cases {
        let wu = octx.heap.alloc_rope_str_owned(uri)?;
        let out = ojit.call_func_owned(ofids[0], &mut octx, &[&wa, &wc, &wn, &wl, &ws, &wu])?;
        assert_eq!(
            octx.heap.inspect_rope_to_string(out.as_ref(&octx.heap)?)?,
            *exp,
            "{uri}"
        );
        octx.heap.release(out)?;
        octx.heap.release(wu)?;
    }
    let w_eng = octx.heap.alloc_rope_str_owned("zed-engineering")?;
    let out_eng = ojit.call_func_owned(ofids[1], &mut octx, &[&wa, &wc, &wn, &wl, &ws, &w_eng])?;
    let eng_text = octx
        .heap
        .inspect_rope_to_string(out_eng.as_ref(&octx.heap)?)?;
    assert!(eng_text.contains("500") && eng_text.contains("O(n log n)"));
    for w in [out_eng, w_eng, wa, wc, wn, wl, ws] {
        octx.heap.release(w)?;
    }
    assert_eq!(
        (octx.heap.live_objects(), octx.heap.unique_poison_trips()),
        (0, 0)
    );
    let linked = link_selfhost("zedc_mcp_cli_4way", FOURWAY_ENTRY_SRC, CORE_LIBS)?;
    let mut unit = compile_source_with_mode(
        "zedc_mcp_cli_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("zedc_mcp_cli_4way", &mut unit, &OracleConfig::default())?;
    assert!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ]
        .iter()
        .all(|o| *o == "int:47")
    );
    let h_link = link_selfhost("zedc_heavy_off", HEAVY_ENTRY_SRC, CORE_LIBS)?;
    let h_unit = compile_source_with_mode(
        "zedc_heavy_off",
        &h_link,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    let h_elab = h_unit.elaborated().ok_or("missing heavy elab")?;
    let h_jit = JitModule::compile(
        &h_elab.module,
        &h_elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: h_unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut h_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let h_out = h_jit.call_entry_owned(&mut h_ctx)?;
    assert_eq!(h_out.as_int(), Some(80));
    h_ctx.heap.release(h_out)?;
    assert_eq!(
        (h_ctx.heap.live_objects(), h_ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let tmp = TempDirGuard::new("zedc_mcp_cli_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("zedc_mcp_cli_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES
            && audit.debug_bytes == 0
            && extract_elf_rpaths(&elf)?.is_empty()
    );
    eprintln!(
        "[4way+elf] canonical={} stripped={} B, live=0, poison=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_zedc_mcp_cli_pmu_scaling_and_negative_controls() -> TestRes {
    let pmu_libs = &[
        "codegen", "diag", "driver", "ds", "hash", "intern", "num", "resolve", "span", "syntax",
        "zedc", "zir",
    ];
    let (jit, fids) = compile_jit_fns(
        "zedc_mcp_cli_pmu",
        PMU_ENTRY_SRC,
        pmu_libs,
        &[
            "bench_cli_wasm_zero_alloc",
            "prep_lsp_stream",
            "bench_lsp_framing_linear",
            "bench_mcp_resources_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "zedc_cli_wasm_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n),
    )?;
    assert_pmu(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    let r_framing = check_scaling_fresh(
        "zedc_lsp_framing_linear",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let s = jit
                .call_func_owned(fids[1], &mut ctx, &[&OwnedWord::int(n as i64)])
                .unwrap_or_else(|_| OwnedWord::int(0));
            (ctx, s)
        },
        |(mut rt, s)| {
            let base = rt.heap.live_objects();
            let out = jit
                .call_func_owned(fids[2], &mut rt, &[&s])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = (
                rt.heap.release(out),
                assert_eq!(rt.heap.live_objects(), base),
                rt.heap.release(s),
            );
            assert_eq!(
                (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
                (0, 0)
            );
            let _ = black_box(v);
        },
    )?;
    let (ma, hl) = (BytesExpectation::MustAllocate, HARD_LIMIT_RATIO);
    assert_pmu(&r_framing, ma, hl, hl)?;
    let r_mcp = check_scaling_fresh(
        "zedc_mcp_resources_linear",
        16,
        3,
        |n| (n as i64, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| call_jit_i64(&jit, fids[3], &mut ctx, n),
    )?;
    assert_pmu(&r_mcp, ma, hl, hl)?;
    let nq = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(a);
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let ns = check_scaling(
        "neg_ctrl_sublinear_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..(n as u64).min(64) {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1);
            }
            black_box(s);
        },
    )?;
    let lin_min = WorkExpectation::Linear { min_ratio: 4.0 };
    assert!(ns.assert_work(lin_min).is_err());
    assert!(
        r_framing
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
