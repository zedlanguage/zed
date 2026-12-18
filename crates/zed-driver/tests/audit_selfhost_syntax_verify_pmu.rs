//! Pre-retirement closure audit for `zed/selfhost/syntax/**` and `zed/verify/**`:
//! - 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF `< 1 MB`,
//!   `0` compiler symbols, `0` debug bytes, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`)
//! - Lockstep Rust `zed-syntax` vs. Pure-Zed `zed/selfhost/syntax/**` parity (packed consecutive
//!   top-level imports, `where` / `where match` / `collect` / BiMap `<->`, and edited files)
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared harness exports helpers used by sibling formatter parity tests"
)]
#[path = "port_syntax_format/harness.rs"]
mod harness;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use harness::shared_probe;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format::{format_module_with_mode, format_source_canonical_with_mode};
use zed_syntax::parser::parse_module_with_mode;
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PROBE_PATH: &str = "zed/selfhost/syntax/tests/format_probe.zed";

const PROBE_ENTRIES: &[&str] = &[
    "probe_format_module_with_mode",
    "probe_format_source_canonical_with_mode",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64, expect_zero_maps: bool) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    if expect_zero_maps {
        let makes = res
            .residual_module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
            .count();
        let gets = res
            .residual_module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)))
            .count();
        assert_eq!(makes, 0, "[{tag}] expected 0 residual MapMake, got {makes}");
        assert_eq!(gets, 0, "[{tag}] expected 0 residual MapGet, got {gets}");
    }

    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_syn_ver_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn compile_release_jit(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_zir::FuncId, zed_driver::CompiledUnit), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(entry))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid, unit))
}

fn unpack_canon_tuple(res: &harness::ProbeResult) -> Result<(bool, String, bool), Box<dyn Error>> {
    let xs = res.as_tuple()?;
    let (Some(Value::Bool(ok)), Some(Value::Str(text)), Some(Value::Bool(changed))) =
        (xs.first(), xs.get(1), xs.get(2))
    else {
        return Err(format!("unexpected canon tuple: {xs:?}").into());
    };
    Ok((*ok, text.clone(), *changed))
}

fn gen_packed_imports_and_where_match_source(n: usize) -> String {
    let mut s = String::with_capacity(n * 96 + 256);
    s.push_str("//! Synthetic packed-import and surface-syntax stress module.\n\n");
    for i in 0..n {
        s.push_str(&format!("import m{i}.sub.{{\n  a{i},\n}};\n"));
        if i % 3 == 0 {
            s.push('\n');
        }
    }
    s.push_str("\nf(xs: [#ok(int) | #none]) -> [int] = for x in xs where match { #ok(v) -> v };\n");
    s
}

struct OwnedPayloadFixture {
    ctx: RefCell<RtContext>,
    payload: Option<OwnedWord>,
}

impl Drop for OwnedPayloadFixture {
    fn drop(&mut self) {
        if let Some(w) = self.payload.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0, "fixture drop leaked heap");
        }
    }
}

#[test]
fn four_way_parity_verify_self_proofs_and_proof_replay_zero_residual_maps() -> TestRes {
    let sp_src = read_zed_file("zed/verify/self_proofs.zed")?;
    run_four_way_and_aot(&sp_src, "verify_self_proofs", 756, true)?;

    let pr_src = read_zed_file("zed/verify/self_proofs/proof_replay_self.zed")?;
    run_four_way_and_aot(&pr_src, "verify_proof_replay_self", 2, true)?;
    Ok(())
}

#[test]
fn four_way_parity_repeat_zeros_binary_doubling_and_corpus_linear_push() -> TestRes {
    let harness_src = r#"
local repeat_zeros(n: int) -> Utf8String = if n <= 0 { "" } else {
  loop {
    initial rem = n;
    initial chunk = "0";
    initial .acc = "";
    while rem > 0;
    acc' = if bitAnd(rem, 1) == 1 then acc ++ chunk else acc;
    chunk' = if rem > 1 then chunk ++ chunk else chunk;
    rem' = shr(rem, 1);
  }.acc
};

local flatten_groups(groups: [[int]]) -> [int] {
  empty_g: [int] = [];
  loop i {
    initial .acc: [int] = [];
    while i < groups.len;
    g = groups[i] else #outOfBounds -> empty_g;
  acc' = loop j {
    initial .cur = acc;
    while j < g.len;
    cur' = cur.push(g[j] else #outOfBounds -> 0);
  }.cur;
  }.acc
}

main() -> int {
  z0 = repeat_zeros(0).len;
  z1 = repeat_zeros(1).len;
  z17 = repeat_zeros(17).len;
  z308 = repeat_zeros(308).len;
  flat = flatten_groups([[1, 2], [3, 4, 5], [6]]);
  if z0 == 0 && z1 == 1 && z17 == 17 && z308 == 308 && flat.len == 6 { 332 } else { -1 }
}
"#;
    run_four_way_and_aot(harness_src, "syntax_repeat_zeros_and_flatten", 332, false)?;
    Ok(())
}

#[test]
fn lockstep_rust_vs_selfhost_packed_imports_and_modern_surface_syntax() -> TestRes {
    let probe = shared_probe()?;

    let synthetic_cases: &[(&str, &str)] = &[
        (
            "unpacked_consecutive_imports_pack_identically",
            concat!(
                "//! Packed import parity.\n\n",
                "import a.b.{x};\n\nimport c.d.{y};\n\n",
                "@allow(unused)\nimport e.f.{z};\n\nf() -> int = 1;\n",
            ),
        ),
        (
            "where_where_match_collect_bimap_surface",
            concat!(
                "local TOK: (#a | #b) <-> int = { #a <-> 1, #b <-> 2 };\n\n",
                "f(xs: [#ok(int) | #none]) -> [int] = ",
                "for x in xs where match { #ok(v) -> v + TOK[#a] };\n\n",
                "g(xs: [int]) -> [int] = for v in xs where v < 10 { v + TOK[#b] };\n",
            ),
        ),
    ];

    let real_files = [
        "zed/verify/self_proofs.zed",
        "zed/verify/self_proofs/proof_replay_self.zed",
        "zed/verify/self_proofs_full/abc_cert.zed",
        "zed/selfhost/syntax/user_grammar/float_fmt.zed",
        "zed/selfhost/syntax/lexer.zed",
        "zed/selfhost/syntax/lexer/scanner.zed",
        "zed/selfhost/syntax/peg/memo.zed",
        "zed/selfhost/syntax/user_grammar/memo.zed",
    ];

    let mut cases: Vec<(String, String)> = synthetic_cases
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    for rel in real_files {
        cases.push((rel.to_owned(), read_zed_file(rel)?));
    }

    for (name, src) in &cases {
        let rust_canon = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
        let sh_raw = probe.call(
            "probe_format_source_canonical_with_mode",
            &[Value::Str(src.clone()), Value::Bool(true)],
        )?;
        let (sh_ok, sh_text, sh_changed) = unpack_canon_tuple(&sh_raw)?;
        assert!(sh_ok, "[{name}] selfhost canonical format failed");
        assert_eq!(
            sh_text, rust_canon.formatted,
            "[{name}] Rust vs selfhost canonical format drift"
        );
        assert_eq!(
            sh_changed, rust_canon.changed,
            "[{name}] Rust vs selfhost changed-flag drift"
        );

        let mut it = Interner::new();
        let parsed = parse_module_with_mode(
            FileId(0),
            &rust_canon.formatted,
            &mut it,
            SyntaxMode::DotAssign,
        );
        assert!(
            parsed.errors.is_empty(),
            "[{name}] formatted output failed to reparse: {:?}",
            parsed.errors
        );
        let rust_mod =
            format_module_with_mode(&parsed.arena, &it, &parsed.top_decls, SyntaxMode::DotAssign);
        let sh_mod = probe.call(
            "probe_format_module_with_mode",
            &[Value::Str(rust_canon.formatted.clone()), Value::Bool(true)],
        )?;
        assert_eq!(
            sh_mod.as_str()?,
            rust_mod,
            "[{name}] Rust vs selfhost format_module_with_mode drift"
        );
    }

    let packed_check =
        format_source_canonical_with_mode(FileId(0), synthetic_cases[0].1, SyntaxMode::DotAssign)?;
    assert!(
        packed_check
            .formatted
            .contains("import a.b.{x};\nimport c.d.{y};\n@allow(unused)\nimport e.f.{z};\n\nf()"),
        "expected consecutive top-level imports packed without blank lines, got:\n{}",
        packed_check.formatted
    );
    Ok(())
}

#[test]
fn pmu_verify_self_proofs_commit_verdicts_linear_zero_alloc_scaling() -> TestRes {
    let helper = r#"

make_verdicts(n: int) -> Vec(int) = loop i {
  initial .v: Vec(int) = [];
  while i < n;
  v' = v.push(i * 31 + 7);
}.v;
"#;
    let sp_src = format!("{}{helper}", read_zed_file("zed/verify/self_proofs.zed")?);
    let (jit, fid, unit) = compile_release_jit("pmu_sp_commit", &sp_src, "sp_commit_verdicts")?;
    let make_sym = unit
        .interner
        .get("make_verdicts")
        .ok_or("missing make_verdicts")?;

    let rep = check_scaling(
        "verify_self_proofs_commit_verdicts_256_to_2048",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(n as i64);
            let payload = jit.call_by_name_owned(make_sym, &mut ctx, &[&n_arg]).ok();
            OwnedPayloadFixture {
                ctx: RefCell::new(ctx),
                payload,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Some(ref arg) = fx.payload else {
                return 0_i64;
            };
            let out = jit
                .call_func_owned(fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let val = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 1, "expected only fixture Vec live");
            black_box(val)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    eprintln!(
        "[PMU] verify_self_proofs_commit_verdicts: work={:.2}x ({}->{}), bytes={:?}",
        rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn pmu_rust_packed_imports_and_where_match_linear_scaling() -> TestRes {
    let rep = check_scaling(
        "syntax_packed_imports_where_match_16_to_128",
        16,
        5,
        gen_packed_imports_and_where_match_source,
        |src| {
            format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)
                .map(|o| black_box(o.formatted.len()))
                .unwrap_or(0)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    eprintln!(
        "[PMU] syntax_packed_imports_where_match: work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_reject_quadratic_work_and_unexpected_alloc() -> TestRes {
    let alloc_rep = check_scaling(
        "syn_ver_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "syn_ver_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
