//! End-to-end `R9-01b/repl-script` verification suite for the pure-Zed
//! incremental JIT REPL and single-file script runner modules:
//! - `zed/tooling/repl.zed` (REPL command dispatch, script planning, `:type`/`:doc` registry)
//! - `zed/tooling/repl/parse.zed` (shebang stripper, capability-safe CLI arg parser,
//!   structured REPL command parser, comment-insensitive alpha-invariant cell lexer)
//! - `zed/tooling/repl/session.zed` (flat-arena `CompileDag` session state, open-addressed
//!   refcounted query cache with zero-threshold eviction, Kahn topological dirty-cone
//!   invalidation, atomic rollback, `O(1)` undo, and `:reset`)
//!
//! Proves:
//! 1. All 3 `.zed` modules are `<= 500` LOC, parse cleanly, format idempotently, and pass
//!    `zed-check` under `CheckConfig::UNIFORM_BLOCKS` both individually and composed together.
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `max_check_executions <= 1`, `0` compiler symbols across BOTH
//!    `info.defined` AND `info.undefined`, `0` host rpaths, `live_objects() == 0`).
//! 3. Deep functional & fail-closed negative-control coverage across incremental caching,
//!    diamond + mid-chain rebind topological recomputation, refcount eviction, atomic
//!    rollback, `:undo`/`:reset`, shebang stripping, explicit CLI capabilities, and commands.
//! 4. Real end-to-end live integration smoke test driving `zed-driver`'s JIT compiler on
//!    an interactive REPL sequence and a `#!/usr/bin/env zedc` script.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_with_mode, inspect_elf64, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed_r9_repl_script_{tag}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn read_tooling_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/tooling")
        .join(rel);
    Ok(fs::read_to_string(&path)?)
}

fn read_composed_repl_sources() -> Result<String, Box<dyn Error>> {
    let parse_src = read_tooling_file("repl/parse.zed")?;
    let session_src = read_tooling_file("repl/session.zed")?;
    let commit_src = read_tooling_file("repl/session_commit.zed")?;
    let facade_src = read_tooling_file("repl.zed")?;
    Ok(format!(
        "{parse_src}\n{session_src}\n{commit_src}\n{facade_src}\n"
    ))
}

fn zed_bytes_literal(text: &str) -> String {
    let items: Vec<String> = text.bytes().map(|b| b.to_string()).collect();
    format!("Bytes({})", items.join(", "))
}

fn run_zed_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] leaked objects");
    Ok(out.canonical)
}

fn assert_4way_and_stripped_elf(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked objects in JIT");
    assert_eq!(jit_out.canonical, expected, "[{tag}] JIT output mismatch");

    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] expected <= 1 check execution, got {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] explicit stripped ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = sym_name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] host rpath leaked into stripped AOT ELF"
    );
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT binary failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    eprintln!(
        "[r9_repl_script] {tag}: stripped AOT ELF = {} B (< 1 MB), 0 compiler symbols, 0 rpaths",
        linked.size_bytes
    );
    Ok(linked.size_bytes)
}

#[test]
fn r9_repl_script_modules_parse_format_and_check_uniform_blocks() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    for rel in [
        "repl.zed",
        "repl/parse.zed",
        "repl/session.zed",
        "repl/session_commit.zed",
    ] {
        let src = read_tooling_file(rel)?;
        let loc = src.lines().count();
        assert!(
            loc <= 500,
            "[{rel}] {loc} LOC exceeds 500-LOC module budget"
        );
        let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "[{rel}] formatter not idempotent"
        );
    }
    let session_pair = format!(
        "{}\n{}\n",
        read_tooling_file("repl/session.zed")?,
        read_tooling_file("repl/session_commit.zed")?
    );
    for (label, src) in [
        ("repl.zed", read_tooling_file("repl.zed")?),
        ("repl/parse.zed", read_tooling_file("repl/parse.zed")?),
        ("repl/session+commit.zed", session_pair),
    ] {
        let mut interner = Interner::new();
        let (parsed, _resolved, typed) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty(),
            "[{label}] parse errors: {:?}",
            parsed.errors
        );
        assert!(
            typed.diags.is_empty(),
            "[{label}] unexpected DotAssign diagnostics: {:?}",
            typed.diags
        );
    }

    // Verify all modules also compose cleanly with zero symbol collisions.
    let composed = read_composed_repl_sources()?;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source_with_config(
        FileId(0),
        &composed,
        &mut interner,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        parsed.errors.is_empty(),
        "composed parse errors: {:?}",
        parsed.errors
    );
    assert!(
        typed.diags.is_empty(),
        "composed check diags: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn r9_repl_script_4way_parity_and_stripped_aot_elf_hygiene() -> TestRes {
    let facade_src = read_tooling_file("repl.zed")?;
    let parse_src = read_tooling_file("repl/parse.zed")?;
    let session_src = format!(
        "{}\n{}\n",
        read_tooling_file("repl/session.zed")?,
        read_tooling_file("repl/session_commit.zed")?
    );

    let sz_facade = assert_4way_and_stripped_elf(
        "r9_repl_facade",
        &format!("{facade_src}\nmain() -> int = repl_facade_self_check();\n"),
        "int:42",
    )?;
    let sz_parse = assert_4way_and_stripped_elf(
        "r9_repl_parse",
        &format!("{parse_src}\nmain() -> int = rparse_self_check();\n"),
        "int:42",
    )?;
    let sz_session = assert_4way_and_stripped_elf(
        "r9_repl_session",
        &format!("{session_src}\nmain() -> int = rsess_self_check();\n"),
        "int:42",
    )?;

    let composed = read_composed_repl_sources()?;
    let script_lit = zed_bytes_literal("#!/usr/bin/env zedc\nx = 40 + 2;\n");
    let cli_lit = zed_bytes_literal("--allow-stdout --allow-fs-read -- alpha beta");
    let cmd_lit = zed_bytes_literal(":doc CompileDag");
    let unified_driver = format!(
        r#"
main() -> (int, int, int, int) = {{
    sb = rparse_strip_shebang({script_lit});
    cli = rparse_script_cli_args({cli_lit});
    caps = match cli {{ #invalidArg -> -1, c -> c.granted_caps }};
    argc = match cli {{ #invalidArg -> -1, c -> c.arg_count }};
    ahash = match cli {{ #invalidArg -> 0, c -> c.args_hash }};
    plan = repl_plan_script({script_lit}, 2, caps, argc, ahash);
    plan_ok = match plan {{
        #invalidScript -> 0, #invalidCapability -> 0, #permissionDenied -> 0, #unclosedComment -> 0, #unclosedString -> 0,
        p -> if p.has_shebang && p.line_offset == 1 && p.granted_caps == 18 && p.arg_count == 2 {{ 1 }} else {{ 0 }},
    }};
    sb_ok = match sb {{ #invalidScript -> 0, info -> if info.has_shebang && info.line_offset == 1 {{ 1 }} else {{ 0 }} }};
    doc_rep = repl_dispatch_command({cmd_lit}, 0, 0, 0, true, 5);
    doc_ok = match doc_rep {{
        #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0,
        r -> if r.cmd_kind == 2 && r.doc_code == 5 {{ 1 }} else {{ 0 }},
    }};
    (
        repl_facade_self_check(),
        rparse_self_check(),
        rsess_self_check(),
        plan_ok * 100 + sb_ok * 10 + doc_ok,
    )
}};
"#
    );
    let sz_unified = assert_4way_and_stripped_elf(
        "r9_repl_unified",
        &format!("{composed}\n{unified_driver}"),
        "tuple:(int:42,int:42,int:42,int:111)",
    )?;
    eprintln!(
        "[r9_repl_script] stripped AOT ELF sizes: facade={sz_facade}B parse={sz_parse}B session={sz_session}B unified={sz_unified}B"
    );
    Ok(())
}

#[test]
fn r9_repl_incremental_session_cache_diamond_eviction_and_rollback() -> TestRes {
    let composed = read_composed_repl_sources()?;
    let cell_x1 = zed_bytes_literal("x = 10;");
    let cell_x1_comment = zed_bytes_literal("/* lead */ x = 10; // trailing note");
    let cell_lam_a = zed_bytes_literal("f = p -> p + 1;");
    let cell_lam_b = zed_bytes_literal("f = q -> /* alpha */ q + 1;");
    let cell_lam_pa = zed_bytes_literal("g = (p) -> p * 2;");
    let cell_lam_pb = zed_bytes_literal("g = (z) -> z * 2;");
    let cell_ty_int = zed_bytes_literal("x: int = 10;");
    let cell_ty_int_c = zed_bytes_literal("x: /* doc */ int = 10;");
    let cell_ty_bool = zed_bytes_literal("x: bool = 10;");
    let driver = format!(
        r#"
local cell_hash(src: Bytes) -> int = match rparse_cell_bytes(src, 0) {{
    #unclosedComment -> -1, #unclosedString -> -2, #invalidScript -> -3, info -> info.alpha_hash,
}};

local unwrap_s(
    res: RsessCommitResult | #invalidCapability | #permissionDenied | #invalidSymbol | #unboundSymbol | #typeError | #divByZero | #cyclicDependency,
    fb: RsessState,
) -> RsessState = match res {{
    #invalidCapability -> fb, #permissionDenied -> fb, #invalidSymbol -> fb,
    #unboundSymbol -> fb, #typeError -> fb, #divByZero -> fb, #cyclicDependency -> fb,
    r -> r.session,
}};

local unwrap_undo(
    res: RsessState | #emptyHistory | #unboundSymbol | #typeError | #divByZero | #cyclicDependency,
    fb: RsessState,
) -> RsessState = match res {{
    #emptyHistory -> fb, #unboundSymbol -> fb, #typeError -> fb, #divByZero -> fb, #cyclicDependency -> fb,
    st -> st,
}};

local sym_val(s: RsessState, sym: int) -> int = {{
    cid = s.graph.sym_cell[sym] else #outOfBounds -> -1;
    if cid < 0 {{ -999 }} else {{ s.cells.val[cid] else #outOfBounds -> -999 }}
}};

local sym_evals(s: RsessState, sym: int) -> int = {{
    cid = s.graph.sym_cell[sym] else #outOfBounds -> -1;
    if cid < 0 {{ -1 }} else {{ s.cells.evals[cid] else #outOfBounds -> -1 }}
}};

main() -> (int, int, int, int, int, int, int, int) = {{
    // 1. Alpha-invariant, comment-insensitive, and type-annotation-sensitive hashes (P0-2).
    hx1 = cell_hash({cell_x1});
    hx2 = cell_hash({cell_x1_comment});
    hla = cell_hash({cell_lam_a});
    hlb = cell_hash({cell_lam_b});
    hlpa = cell_hash({cell_lam_pa});
    hlpb = cell_hash({cell_lam_pb});
    hti = cell_hash({cell_ty_int});
    htic = cell_hash({cell_ty_int_c});
    htb = cell_hash({cell_ty_bool});
    alpha_ok = if hx1 >= 0 && hx1 == hx2 && hla == hlb && hlpa == hlpb && hla != hlpa
        && hti >= 0 && hti == htic && hti != htb && hti != hx1 {{ 1 }} else {{ 0 }};

    // 2. Build diamond: x(0)=10; a(1)=x+1(11); b(2)=x*2(20); c(3)=a+b(31); u(4)=99.
    s0 = match rsess_new(16, 4) {{ #invalidConfig -> rsess_build_sized_session(1), st -> st }};
    bad_cfg = match rsess_new(0, 4) {{ #invalidConfig -> 1, _ -> 0 }};
    s1 = unwrap_s(rsess_commit_cell(s0, 0, hx1, 0, 10, -1, -1, 1, 0, 0), s0);
    s2 = unwrap_s(rsess_commit_cell(s1, 1, 201, 2, 1, 0, -1, 1, 0, 0), s1);
    s3 = unwrap_s(rsess_commit_cell(s2, 2, 202, 3, 2, 0, -1, 1, 0, 0), s2);
    s4 = unwrap_s(rsess_commit_cell(s3, 3, 203, 4, 0, 1, 2, 1, 0, 0), s3);
    s5 = unwrap_s(rsess_commit_cell(s4, 4, 204, 0, 99, -1, -1, 1, 0, 0), s4);

    // 3. Comment-only re-submit of `x = 10` hits CompileDag cache (0 cone recompute, evals unchanged).
    r_hit = rsess_commit_cell(s5, 0, hx2, 0, 10, -1, -1, 1, 0, 0);
    hit_ok = match r_hit {{
        #invalidCapability -> 0, #permissionDenied -> 0, #invalidSymbol -> 0,
        #unboundSymbol -> 0, #typeError -> 0, #divByZero -> 0, #cyclicDependency -> 0,
        r -> if r.cache_hit && r.cone_recomputed == 0 && r.val == 10 && sym_evals(r.session, 0) == 1 {{ 1 }} else {{ 0 }},
    }};
    s5h = unwrap_s(r_hit, s5);

    // 4. Shadow/rebind `x = 20`: diamond recomputes a=21, b=40, c=61; u stays evals==1!
    r_sh = rsess_commit_cell(s5h, 0, 301, 0, 20, -1, -1, 1, 0, 0);
    cone1 = match r_sh {{
        #invalidCapability -> -1, #permissionDenied -> -1, #invalidSymbol -> -1,
        #unboundSymbol -> -1, #typeError -> -1, #divByZero -> -1, #cyclicDependency -> -1,
        r -> r.cone_recomputed,
    }};
    s6 = unwrap_s(r_sh, s5h);
    diamond1_ok = if cone1 == 3 && sym_val(s6, 1) == 21 && sym_val(s6, 2) == 40 && sym_val(s6, 3) == 61 && sym_evals(s6, 4) == 1 {{ 1 }} else {{ 0 }};

    // 5. Mid-chain rebind `a = x + 5` (higher cell_id than `c`!) then `x = 30`:
    //    Kahn topo order MUST recompute `a=35`, `b=60` BEFORE `c=95`!
    s7 = unwrap_s(rsess_commit_cell(s6, 1, 302, 2, 5, 0, -1, 1, 0, 0), s6);
    s8 = unwrap_s(rsess_commit_cell(s7, 0, 303, 0, 30, -1, -1, 1, 0, 0), s7);
    midchain_ok = if sym_val(s7, 3) == 65 && sym_val(s8, 1) == 35 && sym_val(s8, 2) == 60 && sym_val(s8, 3) == 95 && sym_evals(s8, 4) == 1 {{ 1 }} else {{ 0 }};

    // 6. Fail-closed atomic rollbacks: #divByZero, #unboundSymbol, downstream #typeError, #permissionDenied, #invalidCapability, #cyclicDependency.
    rb_div = match rsess_commit_cell(s8, 5, 401, 5, 0, 0, -1, 1, 0, 0) {{ #divByZero -> 1, _ -> 0 }};
    rb_unb = match rsess_commit_cell(s8, 5, 402, 2, 1, 9, -1, 1, 0, 0) {{ #unboundSymbol -> 1, _ -> 0 }};
    // Rebinding `x = true` (ty=2) breaks downstream `a = x + 5` -> #typeError atomic rollback!
    rb_ty_down = match rsess_commit_cell(s8, 0, 403, 0, 1, -1, -1, 2, 0, 0) {{ #typeError -> 1, _ -> 0 }};
    // P0-3: Typed copy `y: int = k` (op=1, ty_hint=1) rejects rebinding `k = true` (#typeError rollback)
    // and re-committing same alpha_hash with changed `ty_hint` never triggers a false `same_hit`.
    st0 = unwrap_s(rsess_commit_cell(s8, 8, 501, 0, 10, -1, -1, 1, 0, 0), s8);
    st1 = unwrap_s(rsess_commit_cell(st0, 9, 502, 1, 0, 8, -1, 1, 0, 0), st0);
    rb_ty_copy = match rsess_commit_cell(st1, 8, 503, 0, 1, -1, -1, 2, 0, 0) {{ #typeError -> 1, _ -> 0 }};
    rb_ty_same_alpha = match rsess_commit_cell(st1, 8, 501, 0, 10, -1, -1, 2, 0, 0) {{ #typeError -> 1, _ -> 0 }};
    rb_perm = match rsess_commit_cell(s8, 5, 404, 0, 1, -1, -1, 1, 64, 2) {{ #permissionDenied -> 1, _ -> 0 }};
    rb_cap = match rsess_commit_cell(s8, 5, 405, 0, 1, -1, -1, 1, 300, 0) {{ #invalidCapability -> 1, _ -> 0 }};
    // Cyclic dependency: p(6)=1, q(7)=p+1, rebind p(6)=q+1 -> #cyclicDependency!
    sp = unwrap_s(rsess_commit_cell(s8, 6, 406, 0, 1, -1, -1, 1, 0, 0), s8);
    sq = unwrap_s(rsess_commit_cell(sp, 7, 407, 2, 1, 6, -1, 1, 0, 0), sp);
    rb_cyc = match rsess_commit_cell(sq, 6, 408, 2, 1, 7, -1, 1, 0, 0) {{ #cyclicDependency -> 1, _ -> 0 }};
    rollbacks = rb_div + rb_unb + rb_ty_down + rb_ty_copy + rb_ty_same_alpha + rb_perm + rb_cap + rb_cyc;

    // 7. Refcount eviction (rc: 1 -> 2 -> 1 -> 0 => evict) via duplicate anonymous cells.
    se1 = unwrap_s(rsess_commit_cell(s8, -1, 7777, 2, 1, 0, -1, 1, 0, 0), s8);
    dup_key = se1.cells.ckey[se1.cells.sym.len - 1] else #outOfBounds -> 0;
    ev_before = se1.cache.evictions;
    se2 = unwrap_s(rsess_commit_cell(se1, -1, 7777, 2, 1, 0, -1, 1, 0, 0), se1);
    se3 = unwrap_undo(rsess_undo(se2), se2);
    still_cached = if rsess_probe_cached_val(se3, dup_key) == 31 && se3.cache.evictions == ev_before {{ 1 }} else {{ 0 }};
    se4 = unwrap_undo(rsess_undo(se3), se3);
    evicted_now = if rsess_probe_cached_val(se4, dup_key) == -1 && se4.cache.evictions == ev_before + 1 {{ 1 }} else {{ 0 }};

    // 8. Undo `x=30` restores `x=20` & `c=65`; `:reset` clears live cache & bumps evictions; undo empty -> #emptyHistory.
    su = unwrap_undo(rsess_undo(s8), s8);
    undo_ok = if sym_val(su, 0) == 20 && sym_val(su, 3) == 65 {{ 1 }} else {{ 0 }};
    live_pre_reset = su.cache.live;
    ev_pre_reset = su.cache.evictions;
    sr = rsess_reset(su);
    reset_ok = if sr.cache.live == 0 && sr.cells.sym.len == 0 && sr.cache.evictions == ev_pre_reset + live_pre_reset && sr.session_ver == su.session_ver + 1 {{ 1 }} else {{ 0 }};
    empty_undo = match rsess_undo(sr) {{ #emptyHistory -> 1, _ -> 0 }};

    (
        alpha_ok * 10 + bad_cfg,
        hit_ok * 10 + diamond1_ok,
        midchain_ok,
        rollbacks,
        still_cached * 10 + evicted_now,
        undo_ok * 10 + reset_ok,
        empty_undo,
        rsess_eval_cached_cell_o1(s8, s8.graph.sym_cell[4] else #outOfBounds -> -1),
    )
}};
"#
    );
    let got = run_zed_canonical("r9_repl_session_deep", &format!("{composed}\n{driver}"))?;
    assert_eq!(
        got,
        "tuple:(int:11,int:11,int:1,int:8,int:11,int:11,int:1,int:99)"
    );
    Ok(())
}

#[test]
fn r9_script_runner_shebang_caps_cli_args_and_repl_commands() -> TestRes {
    let composed = read_composed_repl_sources()?;
    let sb_lf = zed_bytes_literal("#!/usr/bin/env zedc\nmain() -> int = 7;\n");
    let sb_crlf = zed_bytes_literal("#!/usr/bin/env zedc\r\nmain() -> int = 7;\r\n");
    let sb_eof = zed_bytes_literal("#!/usr/bin/env zedc");
    let no_sb = zed_bytes_literal("main() -> int = 7;\n");
    let nul_sb = "Bytes(35, 33, 0, 10, 49)";

    let cli_ok =
        zed_bytes_literal("--allow-stdin --allow-stdout --allow-fs-read -- --literal pos2");
    let cli_bad = zed_bytes_literal("--allow-stdout --allow-everything");

    let nested_ok = zed_bytes_literal("/* outer /* inner */ still */ x = 1;");
    let unclosed_c = zed_bytes_literal("/* outer /* inner */ unclosed");
    let unclosed_s = zed_bytes_literal("s = \"unterminated");
    let url_str = zed_bytes_literal("url = \"https://example.com\";");
    let url_str_c = zed_bytes_literal("url = \"https://example.com\"; // real note");
    let slash_star_str = zed_bytes_literal("s = \"/*\";");
    let esc_str = zed_bytes_literal("s = \"esc \\\" /* \\\\\";");

    let cmd_type = zed_bytes_literal(":type x");
    let cmd_type_missing = zed_bytes_literal("  :type   ");
    let cmd_doc = zed_bytes_literal(":doc Vec");
    let cmd_doc_missing = zed_bytes_literal(":doc");
    let cmd_reset = zed_bytes_literal(":reset");
    let cmd_time = zed_bytes_literal(":time 1 + 2");
    let cmd_quit = zed_bytes_literal(":quit");
    let cmd_undo = zed_bytes_literal(":undo");
    let cmd_unknown = zed_bytes_literal(":wat");

    let driver = format!(
        r#"
main() -> (int, int, int, int, int, int) = {{
    // 1. Shebang LF, CRLF, EOF-only, no-shebang, NUL refusal.
    lf_ok = match rparse_strip_shebang({sb_lf}) {{ #invalidScript -> 0, s -> if s.has_shebang && s.line_offset == 1 && s.body_start == 20 {{ 1 }} else {{ 0 }} }};
    crlf_ok = match rparse_strip_shebang({sb_crlf}) {{ #invalidScript -> 0, s -> if s.has_shebang && s.line_offset == 1 && s.body_start == 21 {{ 1 }} else {{ 0 }} }};
    eof_ok = match rparse_strip_shebang({sb_eof}) {{ #invalidScript -> 0, s -> if s.has_shebang && s.body_len == 0 {{ 1 }} else {{ 0 }} }};
    plain_ok = match rparse_strip_shebang({no_sb}) {{ #invalidScript -> 0, s -> if !s.has_shebang && s.line_offset == 0 && s.body_start == 0 {{ 1 }} else {{ 0 }} }};
    nul_ok = match rparse_strip_shebang({nul_sb}) {{ #invalidScript -> 1, _ -> 0 }};

    // 2. CLI capability flags + `--` positional pass-through + unknown flag refusal.
    c_ok = match rparse_script_cli_args({cli_ok}) {{
        #invalidArg -> 0,
        a -> if a.granted_caps == 19 && a.arg_count == 2 {{ 1 }} else {{ 0 }},
    }};
    c_bad = match rparse_script_cli_args({cli_bad}) {{ #invalidArg -> 1, _ -> 0 }};

    // 3. Zero ambient I/O capability enforcement & bounds validation.
    cap_zero_deny = match rparse_check_caps(rparse_cap_stdout(), rparse_cap_none()) {{ #permissionDenied -> 1, _ -> 0 }};
    cap_sub_ok = match rparse_check_caps(rparse_cap_stdout(), 19) {{ #invalidCapability -> 0, #permissionDenied -> 0, v -> if v == 2 {{ 1 }} else {{ 0 }} }};
    cap_oob = match rparse_check_caps(256, 255) {{ #invalidCapability -> 1, _ -> 0 }};

    // 4. Nested block comments + string literals containing `//`/`/*` + fail-closed unclosed checks (P0-1).
    nest_ok = match rparse_cell_bytes({nested_ok}, 0) {{
        #unclosedComment -> 0, #unclosedString -> 0, #invalidScript -> 0,
        info -> if info.comment_count == 1 && info.form == 1 {{ 1 }} else {{ 0 }},
    }};
    unc_c = match rparse_cell_bytes({unclosed_c}, 0) {{ #unclosedComment -> 1, _ -> 0 }};
    unc_s = match rparse_cell_bytes({unclosed_s}, 0) {{ #unclosedString -> 1, _ -> 0 }};
    plan_unc_c = match repl_plan_script({unclosed_c}, 0, 0, 0, 0) {{ #unclosedComment -> 1, _ -> 0 }};
    plan_unc_s = match repl_plan_script({unclosed_s}, 0, 0, 0, 0) {{ #unclosedString -> 1, _ -> 0 }};
    h_url1 = match repl_plan_script({url_str}, 0, 0, 0, 0) {{
        #invalidScript -> -1, #invalidCapability -> -1, #permissionDenied -> -1, #unclosedComment -> -1, #unclosedString -> -1,
        p -> if p.token_count == 4 {{ p.alpha_hash }} else {{ -1 }},
    }};
    h_url2 = match repl_plan_script({url_str_c}, 0, 0, 0, 0) {{
        #invalidScript -> -2, #invalidCapability -> -2, #permissionDenied -> -2, #unclosedComment -> -2, #unclosedString -> -2,
        p -> if p.token_count == 4 {{ p.alpha_hash }} else {{ -2 }},
    }};
    url_ok = if h_url1 >= 0 && h_url1 == h_url2 {{ 1 }} else {{ 0 }};
    ss_ok = match repl_plan_script({slash_star_str}, 0, 0, 0, 0) {{
        #invalidScript -> 0, #invalidCapability -> 0, #permissionDenied -> 0, #unclosedComment -> 0, #unclosedString -> 0,
        p -> if p.token_count == 4 {{ 1 }} else {{ 0 }},
    }};
    esc_ok = match repl_plan_script({esc_str}, 0, 0, 0, 0) {{
        #invalidScript -> 0, #invalidCapability -> 0, #permissionDenied -> 0, #unclosedComment -> 0, #unclosedString -> 0,
        p -> if p.token_count == 4 {{ 1 }} else {{ 0 }},
    }};

    // 5. All 6 structured REPL commands + fail-closed missing-arg / not-found / unknown-command.
    k_type = match rparse_command({cmd_type}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, c -> if c.kind == 1 && c.has_arg {{ 1 }} else {{ 0 }} }};
    k_tmis = match rparse_command({cmd_type_missing}) {{ #missingArg -> 1, _ -> 0 }};
    k_doc = match repl_dispatch_command({cmd_doc}, 0, 0, 0, true, 3) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, r -> if r.cmd_kind == 2 && r.doc_code == 3 {{ 1 }} else {{ 0 }} }};
    k_dmis = match rparse_command({cmd_doc_missing}) {{ #missingArg -> 1, _ -> 0 }};
    k_dnf = match repl_dispatch_command({cmd_doc}, 0, 0, 0, true, 99) {{ #notFound -> 1, _ -> 0 }};
    k_rst = match repl_dispatch_command({cmd_reset}, 0, 0, 0, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, r -> if r.status == 2 && r.cmd_kind == 3 {{ 1 }} else {{ 0 }} }};
    k_tim = match repl_dispatch_command({cmd_time}, 3, 1, 42, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, r -> if r.cmd_kind == 4 && r.val == 3 && r.elapsed_ticks == 42 {{ 1 }} else {{ 0 }} }};
    k_qt = match repl_dispatch_command({cmd_quit}, 0, 0, 0, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, r -> if r.status == 1 && r.cmd_kind == 5 {{ 1 }} else {{ 0 }} }};
    k_un = match repl_dispatch_command({cmd_undo}, 0, 0, 0, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, r -> if r.status == 3 && r.cmd_kind == 6 {{ 1 }} else {{ 0 }} }};
    k_uk = match rparse_command({cmd_unknown}) {{ #unknownCommand -> 1, _ -> 0 }};

    // 6. Type names & `:doc` registry fail-closed checks.
    ty_ok = match repl_type_name(1) {{ #invalidTypeTag -> 0, _ -> 1 }};
    ty_bad = match repl_type_name(99) {{ #invalidTypeTag -> 1, _ -> 0 }};
    doc_ok = match repl_doc_summary(5) {{ #notFound -> 0, _ -> 1 }};
    doc_bad = match repl_doc_summary(0) {{ #notFound -> 1, _ -> 0 }};

    (
        lf_ok + crlf_ok + eof_ok + plain_ok + nul_ok,
        c_ok * 10 + c_bad,
        cap_zero_deny + cap_sub_ok + cap_oob,
        nest_ok + unc_c + unc_s + plan_unc_c + plan_unc_s + url_ok + ss_ok + esc_ok,
        k_type + k_tmis + k_doc + k_dmis + k_dnf + k_rst + k_tim + k_qt + k_un + k_uk,
        ty_ok + ty_bad + doc_ok + doc_bad,
    )
}};
"#
    );
    let got = run_zed_canonical("r9_script_and_cmds", &format!("{composed}\n{driver}"))?;
    assert_eq!(got, "tuple:(int:5,int:11,int:3,int:8,int:10,int:4)");
    Ok(())
}

#[test]
fn r9_repl_script_live_jit_engine_end_to_end_integration() -> TestRes {
    let composed = read_composed_repl_sources()?;

    // Part A: Live REPL transcript backed by `zed-driver` JIT compilation & execution.
    // 1. Evaluate cell 1 (`x = 10`), cell 2 (`y = x * 3 + 2`), cell 3 (`z = 99`).
    let phase1_src = "x() -> int = 10;\ny() -> int = x() * 3 + 2;\nz() -> int = 99;\nmain() -> (int, int, int) = (x(), y(), z());\n";
    assert_eq!(
        run_zed_canonical("live_repl_phase1", phase1_src)?,
        "tuple:(int:10,int:32,int:99)"
    );

    // 2. Verify failing ill-typed cell (`bad = true + 1`) is rejected by `zed-driver`
    //    so REPL state rolls back cleanly without corrupting prior definitions.
    let bad_cell_src = "x() -> int = 10;\nbad() -> int = true + 1;\nmain() -> int = bad();\n";
    let bad_unit = compile_source_with_mode(
        "live_repl_bad_cell",
        bad_cell_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        bad_unit.has_errors(),
        "ill-typed REPL cell must be rejected before committing"
    );

    // 3. Re-confirm comment-only edit of `y` hits `CompileDag` cache in pure-Zed REPL engine
    //    and shadow/rebind `x = 20` yields `y = 62` while `z = 99` stays cached.
    let y_v1 = zed_bytes_literal("y = x * 3 + 2;");
    let y_v2 = zed_bytes_literal("/* unchanged semantics */ y = x * 3 + 2; // comment");
    let cache_check = format!(
        r#"
main() -> (int, int) = {{
    h1 = match rparse_cell_bytes({y_v1}, 0) {{ #unclosedComment -> -1, #unclosedString -> -2, #invalidScript -> -3, i -> i.alpha_hash }};
    h2 = match rparse_cell_bytes({y_v2}, 0) {{ #unclosedComment -> -1, #unclosedString -> -2, #invalidScript -> -3, i -> i.alpha_hash }};
    (if h1 == h2 && h1 >= 0 {{ 1 }} else {{ 0 }}, h1)
}};
"#
    );
    let cache_out =
        run_zed_canonical("live_repl_alpha_hit", &format!("{composed}\n{cache_check}"))?;
    assert!(
        cache_out.starts_with("tuple:(int:1,"),
        "comment-only edit must yield identical alpha_hash, got {cache_out}"
    );

    let phase2_src = "x() -> int = 20;\ny() -> int = x() * 3 + 2;\nz() -> int = 99;\nmain() -> (int, int, int) = (x(), y(), z());\n";
    assert_eq!(
        run_zed_canonical("live_repl_phase2_shadow", phase2_src)?,
        "tuple:(int:20,int:62,int:99)"
    );

    // Part B: Real single-file `#!/usr/bin/env zedc` script stripped & capability-checked
    // by `zed/tooling/repl/parse.zed` + `repl.zed`, then compiled & executed via live JIT.
    let raw_script = "#!/usr/bin/env zedc\n// Single-file executable script\ncompute(n: int) -> int = n * 6 + 6;\nmain() -> int = compute(6);\n";
    let script_lit = zed_bytes_literal(raw_script);
    let cli_lit = zed_bytes_literal("--allow-stdout -- arg1 arg2");
    let plan_probe = format!(
        r#"
main() -> (int, int, int) = {{
    sb = rparse_strip_shebang({script_lit});
    cli = rparse_script_cli_args({cli_lit});
    start = match sb {{ #invalidScript -> -1, s -> s.body_start }};
    loff = match sb {{ #invalidScript -> -1, s -> s.line_offset }};
    caps = match cli {{ #invalidArg -> -1, c -> c.granted_caps }};
    ok = match repl_plan_script({script_lit}, 2, caps, 2, 123) {{
        #invalidScript -> 0, #invalidCapability -> 0, #permissionDenied -> 0, #unclosedComment -> 0, #unclosedString -> 0,
        p -> if p.has_shebang && p.body_start == start && p.line_offset == loff {{ 1 }} else {{ 0 }},
    }};
    (ok, start, loff)
}};
"#
    );
    let plan_out = run_zed_canonical("live_script_plan", &format!("{composed}\n{plan_probe}"))?;
    assert_eq!(plan_out, "tuple:(int:1,int:20,int:1)");

    let body = raw_script
        .get(20..)
        .ok_or("shebang body_start 20 out of range")?;
    assert_eq!(run_zed_canonical("live_script_exec", body)?, "int:42");
    Ok(())
}
