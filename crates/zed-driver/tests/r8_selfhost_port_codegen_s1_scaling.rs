//! Pinned hardware-PMU `1x -> 8x` scaling suite for `zed/selfhost/codegen/` Shard 1
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) DWARF5 `.debug_line` + `.debug_frame` round-trip (`N = 16 -> 128`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) C-ABI `N`-field struct layout + BLAKE3 digest (`N = 16 -> 128`).
//! 3. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `target_abi_spec` / `target_intrinsic_lowering` lookup.
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;
const PKGS: [&str; 8] = [
    "codegen", "zir", "rt", "span", "hash", "ds", "intern", "num",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_GLUE: &str = r#"//! Linear `O(N)` scaling probes for DWARF5 encode+decode and C-ABI struct layout.
import codegen.tests_s1.probe_c_abi_dwarf.{
  probe_c_abi_linear_struct,
  probe_dwarf5_roundtrip_count,
};

/// Measures DWARF5 `.debug_line` + `.debug_frame` encode/decode over `n` line entries.
bench_dwarf5(n: int) -> int = probe_dwarf5_roundtrip_count(n);

/// Measures `c_abi` layout solving + `_Static_assert` + BLAKE3 digest over an `n`-field struct.
bench_c_abi_struct(n: int) -> int = probe_c_abi_linear_struct(n);

/// Entry point.
main() -> int {
  1
}
"#;

const O1_GLUE: &str = r#"//! Constant `O(1)` zero-allocation table lookup probe for `c_abi.target` and `approx_math.types`.
import codegen.approx_math.types.{bilinear_mul_count};

import codegen.c_abi.target.{align_up_checked, c_abi_target_tag, check_pointer_alignment};

/// Zero-allocation `O(1)` scalar target-tag, alignment, and bilinear-mul lookup.
bench_target_spec_const(sel: int) -> int {
  t = match sel mod 6 {
    0 -> #sysVAmd64,
    1 -> #aarch64Aapcs64,
    2 -> #win64,
    3 -> #wasm32,
    4 -> #rv32Im,
    _ -> #cortexM,
  };
  bk = match sel mod 4 {
    0 -> #gaussComplexI64,
    1 -> #deGrooteQuatI64,
    2 -> #karatsuba2LimbI64,
    _ -> #strassenWinograd2x2I64,
  };
  al_ok = if check_pointer_alignment(sel * 16, 16) then 1 else 0;
  up = match align_up_checked(sel + 3, 16) { #none -> 0, v -> v };
  c_abi_target_tag(t) + bilinear_mul_count(bk) + al_ok + (up mod 64)
}

/// Entry point.
main() -> int {
  1
}
"#;

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-cg-s1-bench-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct StagedOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl StagedOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("bench_glue.zed");
        fs::write(&entry, glue)?;
        let pkg_cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &pkg_cfg)?;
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
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(roots),
        );
        let live_decls: Vec<DeclId> = parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                if reach.kept_all_fallback {
                    return true;
                }
                let inner = unwrap_decl(&parsed.arena, raw_id);
                match parsed.arena.decl(inner) {
                    Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                        .decl_def(inner)
                        .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                    _ => true,
                }
            })
            .collect();
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
        validate_module(&module)?;
        let rc_plan = plan_module_rc(&module)?;
        apply_alias_facts(&mut module, &rc_plan);
        verify_rc_balance(&module, &rc_plan)?;
        let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
        let config = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?)
    }

    fn call_int_arg(&self, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
        let out = self.jit.call_by_name_owned(sym, rt, &[arg]);
        match out {
            Ok(w) => {
                let iv = w.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(w);
                iv.unwrap_or(-1)
            }
            Err(_) => -1,
        }
    }
}

fn measure_int_probe(
    sh: &StagedOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let pick = |n: usize| if n == small_n { &arg_s } else { &arg_l };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh.call_int_arg(sym, rt, a);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_codegen_s1_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

#[test]
fn scaling_codegen_s1_dwarf5_and_c_abi_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 12 } else { 16 };
    let sh = StagedOracle::compile(
        "linear",
        LINEAR_GLUE,
        &["bench_dwarf5", "bench_c_abi_struct"],
    )?;
    let mut rt = RtContext::default();

    let rep_dw = measure_int_probe(
        &sh,
        &mut rt,
        &format!("codegen_s1_dwarf5_{small_n}_to_{}", small_n * 8),
        "bench_dwarf5",
        small_n,
    )?;
    rep_dw.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_dw.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep_dw.above_preferred && rep_dw.work_ratio <= PREFERRED,
        "dwarf5 work {:.2}x > {PREFERRED}x",
        rep_dw.work_ratio
    );
    if let Some(b) = rep_dw.bytes_ratio {
        assert!(b <= PREFERRED, "dwarf5 bytes {b:.2}x > {PREFERRED}x");
    }

    let rep_c = measure_int_probe(
        &sh,
        &mut rt,
        &format!("codegen_s1_c_abi_struct_{small_n}_to_{}", small_n * 8),
        "bench_c_abi_struct",
        small_n,
    )?;
    rep_c.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_c.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep_c.above_preferred && rep_c.work_ratio <= PREFERRED,
        "c_abi struct work {:.2}x > {PREFERRED}x",
        rep_c.work_ratio
    );
    if let Some(b) = rep_c.bytes_ratio {
        assert!(b <= PREFERRED, "c_abi struct bytes {b:.2}x > {PREFERRED}x");
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_codegen_s1_target_spec_constant_expect_zero() -> BenchRes {
    let sh = StagedOracle::compile("o1_spec", O1_GLUE, &["bench_target_spec_const"])?;
    let mut rt = RtContext::default();
    let sym = sh.sym("bench_target_spec_const")?;
    let warm = sh.call_int_arg(sym, &mut rt, &OwnedWord::int(0));
    assert!(warm > 0);
    let rep = measure_int_probe(
        &sh,
        &mut rt,
        "codegen_s1_target_spec_o1",
        "bench_target_spec_const",
        16,
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_codegen_s1_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_cg_s1_neg_quad",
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
        "r8_cg_s1_neg_alloc",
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
        "r8_cg_s1_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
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
