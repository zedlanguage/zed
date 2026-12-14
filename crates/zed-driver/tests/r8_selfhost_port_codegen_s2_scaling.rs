//! Hardware-PMU `1x -> 8x` scaling suite for the pure-Zed `zed/selfhost/codegen/` Shard 2 port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Measures:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `match_gen.lut.fill_u64_table` (`N = 32 -> 256`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `linalg.reference.eval_dot_f64_ref` (`N = 32 -> 256`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `quant_simd` base-3 pack + ternary dot (`N = 40 -> 320`).
//! 4. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `mlir.lower_mlir` on an `N`-node `Add` chain (`N = 16 -> 128`).
//! 5. `O(1)` (`<= 1.5x`, `ExpectZero`) `quant_simd.types.lut_format_decode_nibble_scalar` table decode.
//! 6. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{EdgeFact, ModuleBuilder, PrimOp, ZirType, encode_binary};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PKGS: [&str; 8] = [
    "codegen", "zir", "span", "hash", "ds", "intern", "num", "rt",
];
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear `1x -> 8x` probes for `match_gen.lut`, `linalg`, `quant_simd`, and `mlir`.
import codegen.linalg.desc_la.{vec_desc_contiguous};
import codegen.linalg.reference.{eval_dot_f64_ref};
import codegen.match_gen.lut.{fill_u64_table};
import codegen.mlir.{lower_mlir};
import codegen.quant_simd.reference.{eval_t1_58_dot_ref};
import codegen.quant_simd.reference_pack.{pack_t1_58_base3};
import intern.interner.{interner_new};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.ir.{ZirModule};

/// Decodes binary ZIR fixture outside the measured closure.
bench_decode_zir(bs: [int]) -> ZirModule = match decode_binary(bs, interner_new()) {
  #err(_) -> builder_finish(builder_new()),
  fx -> fx[1],
};
/// Builds a `[f64]` fixture vector of length [n] outside the measured closure.
bench_f64_vec(n: int) -> [f64] = loop i { initial .out: [f64] = []; while i < n; out' = out.push(1.25); }.out;
/// Builds a ternary trit vector of length [n] outside the measured closure.
bench_trit_vec(n: int) -> [int] = loop i { initial .out: [int] = []; while i < n; out' = out.push((i mod 3) - 1); }.out;
/// Builds dense sorted switch cases of length [n] outside the measured closure.
bench_cases(n: int) -> [(int, int)] = loop i { initial .out: [(int, int)] = []; while i < n; out' = out.push((i, i mod 4)); }.out;
/// Measures `O(N)` `.rodata` LUT packing.
probe_lut_fill(cases: [(int, int)], span: int) -> int = fill_u64_table(span, 0, 99, cases, [10, 20, 30, 40]).len;
/// Measures `O(N)` `linalg.reference.eval_dot_f64_ref`.
probe_linalg_dot(u: [f64], v: [f64]) -> int {
  vd = vec_desc_contiguous(u.len, #f64);
  match eval_dot_f64_ref(vd, vd, u, v) { #ok(x) -> if x > 0.0 then u.len else -1, #err(_) -> -1 }
}
/// Measures `O(N)` base-3 ternary pack + `eval_t1_58_dot_ref`.
probe_quant_base3(trits: [int], acts: [int]) -> int = match pack_t1_58_base3(trits) {
  #err(_) -> -1,
  #ok(pw) -> match eval_t1_58_dot_ref(#base3FivePerByte, pw, acts) {
    #err(_) -> -1,
    #ok(v) -> if v >= 0 then v + 1 else 1 - v,
  },
};
/// Measures `O(N)` `mlir.lower_mlir` over a pre-decoded `ZirModule`.
probe_mlir_lower(m: ZirModule) -> int = match lower_mlir(m, false) { #err(_) -> -1, #ok(t) -> t.byte_len };
/// Entry point required by workspace loader.
main() -> int { 1 }
"#;

const CONST_GLUE: &str = r#"//! `O(1)` zero-allocation table lookup probe for `quant_simd.types`.
import codegen.quant_simd.types.{lut_format_decode_nibble_scalar};
/// `O(1)` zero-allocation signed 4-bit nibble decode probe.
probe_nibble_decode(nib: int) -> int = lut_format_decode_nibble_scalar(#i4, nib) + 16;
/// Entry point required by workspace loader.
main() -> int { 1 }
"#;

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-codegen-s2-scale-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            copy_zed_tree(&selfhost.join(pkg), &selfhost, &root)?;
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> BenchRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            copy_zed_tree(&path, base, dst_root)?;
        } else if path.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(path.strip_prefix(base)?);
            fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
            fs::copy(&path, &dst)?;
        }
    }
    Ok(())
}

struct CompiledHarness {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl CompiledHarness {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("scaling_s2.zed");
        fs::write(&entry, glue)?;
        let pkg_cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &pkg_cfg)?;
        assert!(
            !loaded.has_errors(),
            "{}",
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
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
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
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.sym(name)?, rt, args)?)
    }

    fn measure(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small_n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        let rep = check_scaling(label, small_n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                    let _ = rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{fn_name} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[r8_selfhost_port_codegen_s2_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

    fn check_linear(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small_n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> BenchRes {
        let rep = self.measure(rt, label, fn_name, small_n, args)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            !rep.above_preferred && rep.work_ratio <= PREFERRED,
            "{label} work {:.2}x > {PREFERRED}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
        }
        Ok(())
    }
}

fn build_add_chain_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let sp = Span::synthetic();
    let fact = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb.begin_function(int.intern("main"), &[], true, sp)?;
    let (_, one) = mb.emit_const(body, zed_zir::ConstVal::Int(Int::from(1)), fact.clone(), sp)?;
    let mut acc = one;
    for _ in 0..n {
        acc = mb
            .emit_prim(body, PrimOp::Add, &[acc, one], fact.clone(), sp)?
            .1;
    }
    mb.set_region_results(body, &[acc])?;
    let mut m = mb.finish();
    m.entry = Some(fid);
    Ok(encode_binary(&m, &int)?)
}

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let val = Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    );
    Ok(kernel_to_word(rt, &val)?)
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_codegen_s2_lut_linalg_and_quant_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let large_n = small_n * 8;
    let h = CompiledHarness::compile(
        "s2_lin",
        LINEAR_GLUE,
        &[
            "bench_cases",
            "bench_f64_vec",
            "bench_trit_vec",
            "probe_lut_fill",
            "probe_linalg_dot",
            "probe_quant_base3",
        ],
    )?;
    let mut rt = RtContext::default();
    let ns = OwnedWord::int(small_n as i64);
    let nl = OwnedWord::int(large_n as i64);
    let cs_s = h.call_owned(&mut rt, "bench_cases", &[&ns])?;
    let cs_l = h.call_owned(&mut rt, "bench_cases", &[&nl])?;
    h.check_linear(
        &mut rt,
        &format!("codegen_s2_lut_fill_{small_n}_to_{large_n}"),
        "probe_lut_fill",
        small_n,
        [&[&cs_s, &ns][..], &[&cs_l, &nl][..]],
    )?;

    let dot_small = small_n * 8;
    let dot_large = dot_small * 8;
    let dns = OwnedWord::int(dot_small as i64);
    let dnl = OwnedWord::int(dot_large as i64);
    let fv_s = h.call_owned(&mut rt, "bench_f64_vec", &[&dns])?;
    let fv_l = h.call_owned(&mut rt, "bench_f64_vec", &[&dnl])?;
    h.check_linear(
        &mut rt,
        &format!("codegen_s2_linalg_dot_{dot_small}_to_{dot_large}"),
        "probe_linalg_dot",
        dot_small,
        [&[&fv_s, &fv_s][..], &[&fv_l, &fv_l][..]],
    )?;

    let q_s = OwnedWord::int((small_n * 5 / 4) as i64);
    let q_l = OwnedWord::int((large_n * 5 / 4) as i64);
    let tr_s = h.call_owned(&mut rt, "bench_trit_vec", &[&q_s])?;
    let tr_l = h.call_owned(&mut rt, "bench_trit_vec", &[&q_l])?;
    h.check_linear(
        &mut rt,
        &format!("codegen_s2_quant_base3_{small_n}_to_{large_n}"),
        "probe_quant_base3",
        small_n,
        [&[&tr_s, &tr_s][..], &[&tr_l, &tr_l][..]],
    )?;
    release_all(&mut rt, vec![cs_s, cs_l, fv_s, fv_l, tr_s, tr_l])
}

#[test]
fn scaling_codegen_s2_mlir_linear_and_table_lookup_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let large_n = small_n * 8;
    let h = CompiledHarness::compile(
        "s2_mlir",
        LINEAR_GLUE,
        &["bench_decode_zir", "probe_mlir_lower"],
    )?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &build_add_chain_bin(small_n)?)?;
    let b_l = alloc_bytes(&mut rt, &build_add_chain_bin(large_n)?)?;
    let m_s = h.call_owned(&mut rt, "bench_decode_zir", &[&b_s])?;
    let m_l = h.call_owned(&mut rt, "bench_decode_zir", &[&b_l])?;
    h.check_linear(
        &mut rt,
        &format!("codegen_s2_mlir_lower_{small_n}_to_{large_n}"),
        "probe_mlir_lower",
        small_n,
        [&[&m_s][..], &[&m_l][..]],
    )?;

    let c = CompiledHarness::compile("s2_const", CONST_GLUE, &["probe_nibble_decode"])?;
    let a_s = OwnedWord::int(5);
    let a_l = OwnedWord::int(13);
    let rep_c = c.measure(
        &mut rt,
        "codegen_s2_nibble_decode_o1",
        "probe_nibble_decode",
        small_n,
        [&[&a_s][..], &[&a_l][..]],
    )?;
    rep_c.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_c.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![b_s, b_l, m_s, m_l])
}

#[test]
fn scaling_codegen_s2_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_codegen_s2_neg_quad",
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
        "r8_codegen_s2_neg_alloc",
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

    let rep_lin = check_scaling_fresh(
        "r8_codegen_s2_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in &v {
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
