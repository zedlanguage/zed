//! Comprehensive differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), typecheck,
//! and 4-way `< 1 MB` stripped AOT ELF verification suite for the pure-Zed self-hosted
//! core abstract domains port (`zed/selfhost/domains/**` vs `crates/zed-domains`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_domains::{
    AcyclicLinearSolver, Bound, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution,
    DiffUnsatWitness, DomainProduct, FiniteSet, FloatInterval, Guard, IntDomain, Interval,
    LinearConstraint, LinearSolution, LinearTerm, PreimageOutcome, RefusalKind, ScalarDomain,
    UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId, WtoConfig, guard_to_utvpi,
    narrow_float_cmp_const, narrow_guard, narrow_guards, solve_wto, solve_wto_all,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, inspect_elf64, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
    word_to_kernel,
};
use zed_ds::{DiGraph, NodeId};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, DEFAULT_CRT_MAX_BITS, Int, Rat};
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const EXPECTED_CORE_FILE_COUNT: usize = 45;

fn collect_core_domain_files() -> Result<Vec<String>, Box<dyn Error>> {
    let root = repo_root();
    let mut out = Vec::new();
    let mut stack = vec![root.join("zed/selfhost/domains")];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
                let rel = path.strip_prefix(&root)?.to_string_lossy().into_owned();
                if !rel.contains("/injective")
                    && !rel.contains("/shapes")
                    && !rel.contains("/units")
                {
                    out.push(rel);
                }
            }
        }
    }
    out.sort();
    assert_eq!(
        out.len(),
        EXPECTED_CORE_FILE_COUNT,
        "core domain file count"
    );
    Ok(out)
}

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
cprefix = \"zedselfhost\";\noptions = \"bootstrap, deterministic\";\n";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_port_dom_core_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_domains_workspace(
    label: &str,
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    fs::create_dir_all(tmp.path().join("domains/float_interval"))?;
    for rel in collect_core_domain_files()? {
        let dst_rel = rel.strip_prefix("zed/selfhost/").ok_or("bad rel path")?;
        fs::copy(repo_root().join(&rel), tmp.path().join(dst_rel))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn link_staged_entry(label: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let (_tmp, entry) = stage_domains_workspace(label, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHarness {
    fn compile(tag: &str, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let linked = link_staged_entry(tag, entry_src)?;
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] compile errors/warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        Ok(val)
    }
}

fn i64_or0(n: &Int) -> i64 {
    n.to_i64().unwrap_or(0)
}

fn int_args<T: Into<Int> + Copy>(xs: &[T]) -> Vec<Value> {
    xs.iter().map(|&x| Value::Int(x.into())).collect()
}

fn expect_str(val: &Value) -> Result<&str, Box<dyn Error>> {
    let Value::Str(s) = val else {
        return Err(format!("expected Str, got {val:?}").into());
    };
    Ok(s.as_str())
}

fn expect_ints(val: &Value) -> Result<Vec<i64>, Box<dyn Error>> {
    let Value::Tuple(xs) = val else {
        return Err(format!("expected Tuple, got {val:?}").into());
    };
    xs.iter()
        .map(|v| match v {
            Value::Int(n) => Ok(n.to_i64().ok_or("int out of i64")?),
            o => Err(format!("expected Int, got {o:?}").into()),
        })
        .collect()
}

fn expect_u64s(val: &Value) -> Result<Vec<u64>, Box<dyn Error>> {
    let Value::Tuple(xs) = val else {
        return Err(format!("expected Tuple, got {val:?}").into());
    };
    xs.iter()
        .map(|v| match v {
            Value::Int(n) => Ok(n.to_u64().ok_or("int out of u64")?),
            o => Err(format!("expected Int, got {o:?}").into()),
        })
        .collect()
}

fn encode_iv(iv: &Interval) -> [i64; 5] {
    match iv {
        Interval::Empty => [0, 0, 0, 0, 0],
        Interval::Range { lo, hi } => {
            let enc = |b: &Bound| match b {
                Bound::NegInf => (-1, 0),
                Bound::Finite(n) => (0, i64_or0(n)),
                Bound::PosInf => (1, 0),
            };
            let ((lt, lv), (ht, hv)) = (enc(lo), enc(hi));
            [1, lt, lv, ht, hv]
        }
    }
}

fn refusal_code(k: RefusalKind) -> i64 {
    match k {
        RefusalKind::NonLinearTerm => 1,
        RefusalKind::CoupledDenseSystem => 2,
        RefusalKind::ModulusOverflow => 3,
        RefusalKind::UnboundedSplit => 4,
        RefusalKind::VarOutOfBounds => 5,
        RefusalKind::InvalidConstraint => 6,
    }
}

fn check_float_carrier<F: zed_domains::CanonFloat>(
    j: &JitHarness,
    kind: u64,
    ops: &[i64],
    a: (F, F, bool),
    b: (F, F, bool),
    bits: impl Fn(F) -> u64,
) -> TestRes {
    let (ia, ib) = (
        FloatInterval::closed(a.0, a.1, a.2),
        FloatInterval::closed(b.0, b.1, b.2),
    );
    for &op in ops {
        let want = match op {
            0 => ia.add(&ib),
            1 => ia.sub(&ib),
            2 => ia.mul(&ib),
            3 => ia.div(&ib),
            4 => ia.neg(),
            5 => ia.abs(),
            6 => ia.min(ib),
            7 => ia.max(ib),
            8 => ia.join(ib),
            9 => ia.meet(ib),
            10 => ia.widen(ib),
            _ => ia.widen(ib).narrow(ib),
        };
        let args = int_args(&[
            kind,
            op as u64,
            bits(a.0),
            bits(a.1),
            u64::from(a.2),
            bits(b.0),
            bits(b.1),
            u64::from(b.2),
        ]);
        let enc = match want.bounds() {
            Some((l, h)) => [1, bits(l), bits(h), u64::from(want.may_nan())],
            None => [0, 0, 0, u64::from(want.may_nan())],
        };
        assert_eq!(
            expect_u64s(&j.call("run_fiv", &args)?)?,
            enc,
            "carrier={kind} op={op}"
        );
    }
    Ok(())
}

fn build_diff(n: usize, cs: &[DiffConstraint]) -> Result<DiffGraph, Box<dyn Error>> {
    let mut g = DiffGraph::new(n);
    for c in cs {
        g.add(c.clone())?;
    }
    Ok(g)
}

fn build_utvpi(n: usize, cs: &[UtvpiConstraint]) -> Result<UtvpiSolver, Box<dyn Error>> {
    let mut s = UtvpiSolver::new(n);
    for c in cs {
        s.add(c.clone())?;
    }
    Ok(s)
}

fn audit_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected raw RPATHs"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(&bad.to_ascii_lowercase()),
                "[{tag}] symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

const PROBE_ENTRY: &str = "\
//! Re-exports all differential probes from `domains.core_tests` and `domains.core_tests_rel`.
import domains.core_tests.{
  probe_cong, probe_cong_display, probe_fiv, probe_four_way_smoke, probe_fset, probe_iv_display,
  probe_iv_op, probe_product,
};
import domains.core_tests_rel.{
  probe_acyclic, probe_diff_cases, probe_preimage, probe_utvpi, probe_wto_loop,
};

run_iv(op: int, a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> (int, int, int, int, int) =
  probe_iv_op(op, a0, a1, a2, b0, b1, b2);
run_iv_disp(lo: int, hi: int) -> Utf8String = probe_iv_display(lo, hi);
run_cong(m1: int, r1: int, m2: int, r2: int, exp: int, mb: int) -> (int, int, int, int, int, int, int, int, int, int, int) =
  probe_cong(m1, r1, m2, r2, exp, mb);
run_cong_disp(m: int, r: int) -> Utf8String = probe_cong_display(m, r);
run_fset() -> (int, int, int, int, int, int) = probe_fset();
run_product() -> (int, int, int, int, int, int, int, int, int, int) = probe_product();
run_fiv(k: int, op: int, al: int, ah: int, an: int, bl: int, bh: int, bn: int) -> (int, int, int, int) =
  probe_fiv(k, op, al, ah, an, bl, bh, bn);
run_wto() -> (int, int, int, int, int, int, int) = probe_wto_loop();
run_diff(id: int) -> (int, int, int, int, int) = probe_diff_cases(id);
run_acyclic(id: int) -> (int, int, int, int, int) = probe_acyclic(id);
run_utvpi(id: int) -> (int, int, int, int, int) = probe_utvpi(id);
run_preimage() -> (int, int, int, int, int, int) = probe_preimage();
main() -> int = probe_four_way_smoke();
";

#[test]
fn all_42_files_parse_canon_fmt_and_typecheck_dot_assign() -> TestRes {
    for (idx, rel) in collect_core_domain_files()?.iter().enumerate() {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let fid = FileId(idx as u32);
        let (mut i1, mut i2) = (Interner::new(), Interner::new());
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        assert!(
            p1.errors.is_empty(),
            "[{rel}] parse errors: {:?}",
            p1.errors
        );
        let fmt1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("[{rel}] CanonFmt failed: {e:?}"))?;
        assert_eq!(fmt1.formatted, src, "[{rel}] CanonFmt drift");
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, SyntaxMode::DotAssign)
            .map_err(|e| format!("[{rel}] CanonFmt re-run: {e:?}"))?;
        assert_eq!(fmt2.formatted, fmt1.formatted, "[{rel}] not idempotent");
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
        assert!(p2.errors.is_empty(), "[{rel}] reparse errors");
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("[{rel}] AST diff: {e:?}"))?;
        assert!(src.lines().count() <= 500, "[{rel}] > 500 LOC");
        for (li, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "[{rel}:{}] > 110 cols", li + 1);
        }
    }
    let (_tmp, entry) = stage_domains_workspace("typecheck_core_tests", PROBE_ENTRY)?;
    let lib_path = entry
        .parent()
        .ok_or("missing parent")?
        .join("domains/core_tests.zed");
    let ws = compile_workspace_file(&lib_path, dot_pkg_config())?;
    assert!(
        !ws.has_errors() && ws.diagnostics.warning_count() == 0,
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn differential_scalar_congruence_finiteset_product_parity() -> TestRes {
    let j = JitHarness::compile("scalar_diff", PROBE_ENTRY)?;

    // 1. Interval differential parity across all 12 transfer ops.
    let iv_cases = [
        (Interval::from_i64(-7, 5), Interval::from_i64(2, 3)),
        (Interval::from_i64(-9, -3), Interval::from_i64(-2, -1)),
        (Interval::from_i64(-4, 6), Interval::from_i64(-2, 4)),
        (Interval::from_i64(0, 1), Interval::from_i64(0, 3)),
        (Interval::from_i64(-7, -7), Interval::from_i64(2, 2)),
    ];
    for (a, b) in iv_cases {
        let (ea, eb) = (encode_iv(&a), encode_iv(&b));
        for op in 0..=11i64 {
            let want = match op {
                0 => a.add(&b),
                1 => a.sub(&b),
                2 => a.mul(&b),
                3 => a.div_floor(&b),
                4 => a.div_euclid(&b),
                5 => a.rem_euclid(&b),
                6 => a.pow(eb[2].max(0) as u32),
                7 => a.widen(&b),
                8 => a.widen(&b).narrow(&b),
                9 => a.abs(),
                10 => a.min(&b),
                _ => a.max(&b),
            };
            let b1_arg = if op == 6 { eb[2].max(0) } else { eb[2] };
            let args = int_args(&[op, ea[0], ea[2], ea[4], eb[0], b1_arg, eb[4]]);
            assert_eq!(
                expect_ints(&j.call("run_iv", &args)?)?,
                encode_iv(&want),
                "iv op={op}"
            );
        }
        let d = j.call("run_iv_disp", &int_args(&[ea[2], ea[4]]))?;
        assert_eq!(expect_str(&d)?, a.to_string());
    }

    // 2. Congruence differential parity (CRT, empty, ModulusOverflow refusal, pow, display).
    let cong_cases = [
        (4i64, 1i64, 6i64, 5i64, 3i64, DEFAULT_CRT_MAX_BITS as i64),
        (4, 1, 6, 2, 5, DEFAULT_CRT_MAX_BITS as i64),
        (0, 3, 0, 9, 4, DEFAULT_CRT_MAX_BITS as i64),
        (7, 3, 11, 2, 6, 4),
        (1, 0, 5, 2, 0, DEFAULT_CRT_MAX_BITS as i64),
    ];
    for (m1, r1, m2, r2, exp, mb) in cong_cases {
        let (a, b) = (
            Congruence::new(Int::from(m1), Int::from(r1)),
            Congruence::new(Int::from(m2), Int::from(r2)),
        );
        let jn = a.join(&b);
        let (mt, mm, mr) = match a.meet(&b, mb as u64) {
            Ok(None) => (0, 0, 0),
            Ok(Some(c)) => (1, i64_or0(&c.modulus), i64_or0(&c.residue)),
            Err(_) => (2, 0, 0),
        };
        let pw = a.pow(exp as u32);
        let want = vec![
            i64_or0(&jn.modulus),
            i64_or0(&jn.residue),
            mt,
            mm,
            mr,
            i64_or0(&a.add(&b).modulus),
            i64_or0(&a.sub(&b).residue),
            i64_or0(&a.mul(&b).modulus),
            i64_or0(&a.scale(&Int::from(exp)).modulus),
            i64_or0(&pw.modulus),
            i64_or0(&pw.residue),
        ];
        assert_eq!(
            expect_ints(&j.call("run_cong", &int_args(&[m1, r1, m2, r2, exp, mb]))?)?,
            want
        );
        assert_eq!(
            expect_str(&j.call("run_cong_disp", &int_args(&[m1, r1]))?)?,
            a.to_string()
        );
    }

    // 3. FiniteSet parity.
    let s1 = FiniteSet::from_vec([9, -2, 4, 4, 1].into_iter().map(Int::from).collect());
    let s2 = FiniteSet::from_vec([1, 4, 7].into_iter().map(Int::from).collect());
    let want_fs = vec![
        s1.union(&s2).len() as i64,
        s1.intersect(&s2).len() as i64,
        s1.diff(&s2).len() as i64,
        s1.without(&Int::from(4)).len() as i64,
        i64::from(s1.intersect(&s2).is_subset_of(&s1)),
        i64::from(s1.without(&Int::from(4)).contains(&Int::from(4))),
    ];
    assert_eq!(expect_ints(&j.call("run_fset", &[])?)?, want_fs);

    // 4. DomainProduct / IntDomain / ScalarDomain parity.
    let iv = Interval::from_i64;
    let cg = |m, r| Congruence::new(Int::from(m), Int::from(r));
    let dp = DomainProduct::reduce(iv(1, 10), cg(3, 2));
    let id1 = IntDomain::reduce(iv(0, 10), cg(2, 1), None).ok_or("id1")?;
    let id2 = IntDomain::reduce(iv(3, 9), cg(3, 0), None).ok_or("id2")?;
    let met = id1.meet(&id2, DEFAULT_CRT_MAX_BITS)?.ok_or("met")?;
    let jn = id1.join(&id2);
    let nr = id1.widen(&jn).narrow(&jn).ok_or("nr")?;
    let dv = id1.div_euclid(&id2).ok_or("dv")?;
    let rm = id1.rem_euclid(&id2).ok_or("rm")?;
    let (sc1, sc2) = (
        ScalarDomain::int_interval(iv(0, 4)),
        ScalarDomain::int_interval(iv(5, 9)),
    );
    let want_prod = vec![
        encode_iv(&dp.interval)[2],
        encode_iv(&dp.interval)[4],
        i64_or0(&met.congruence().modulus),
        i64_or0(&met.congruence().residue),
        encode_iv(nr.interval())[4],
        i64_or0(&id1.add(&id2).congruence().residue),
        i64_or0(&id1.sub(&id2).congruence().modulus),
        i64_or0(&id1.mul(&id2).congruence().modulus)
            + encode_iv(dv.interval())[4]
            + encode_iv(rm.interval())[4],
        i64_or0(&id1.pow(2).congruence().modulus),
        i64::from(sc1.meet(&sc2, DEFAULT_CRT_MAX_BITS)?.is_bottom()) * 10
            + i64::from(!sc1.join(&sc2).is_bottom()),
    ];
    assert_eq!(expect_ints(&j.call("run_product", &[])?)?, want_prod);
    Ok(())
}

#[test]
fn differential_float_interval_all_four_carriers_parity() -> TestRes {
    type F64Iv = (f64, f64, bool);
    let j = JitHarness::compile("float_diff", PROBE_ENTRY)?;
    let all_ops: Vec<i64> = (0..=11).collect();
    let f64_pairs: [(F64Iv, F64Iv); 5] = [
        ((-0.0, 0.0, false), (-0.0, -0.0, false)),
        ((-2.5, 3.25, false), (0.5, 4.0, false)),
        (
            (f64::from_bits(1), 1.0e300, false),
            (1.0e300, f64::INFINITY, false),
        ),
        ((f64::NEG_INFINITY, -1.0, false), (-0.0, 2.0, true)),
        ((-1.0, 1.0, false), (-0.0, 0.0, false)),
    ];
    for ((al, ah, an), (bl, bh, bn)) in f64_pairs {
        check_float_carrier(
            &j,
            0,
            &all_ops,
            (CanonF64::new(al), CanonF64::new(ah), an),
            (CanonF64::new(bl), CanonF64::new(bh), bn),
            CanonF64::to_bits,
        )?;
    }
    // Regression: subnormal/normal, normal/subnormal, and subnormal/subnormal f64 division
    // (dynamic significand shift prevents 44-bit precision loss & unsound containment).
    let sub_div_pairs: [(u64, u64); 5] = [
        (0x0000_0000_0000_0001, 0x0178_0000_0000_0000),
        (0x0000_0000_0000_0001, 0x0010_0000_0000_0001),
        (0x0010_0000_0000_0001, 0x0000_0000_0000_0003),
        (0x0000_0000_0000_0001, 0x0000_0000_0000_0003),
        (0x0000_0000_0000_0007, 0x0000_0000_0000_0003),
    ];
    for (ab, bb) in sub_div_pairs {
        let (a, b) = (CanonF64::from_bits(ab), CanonF64::from_bits(bb));
        check_float_carrier(&j, 0, &[3], (a, a, false), (b, b, false), CanonF64::to_bits)?;
        let exact = CanonF64::new(f64::from_bits(ab) / f64::from_bits(bb));
        let iv = FloatInterval::closed(a, a, false).div(&FloatInterval::closed(b, b, false));
        let (lo, hi) = iv.bounds().ok_or("expected finite subnormal div bounds")?;
        assert!(lo <= exact && exact <= hi);
    }
    check_float_carrier(
        &j,
        1,
        &[0, 1, 2, 3, 10],
        (CanonF32::from_bits(1), CanonF32::new(1.5e38), false),
        (CanonF32::new(-0.0), CanonF32::new(2.0), false),
        |f| u64::from(f.to_bits()),
    )?;
    check_float_carrier(
        &j,
        2,
        &[0, 1, 2, 3],
        (CanonF16::from_f32(-1.5), CanonF16::from_f32(32768.0), false),
        (CanonF16::from_bits(1), CanonF16::from_f32(2.0), false),
        |f| u64::from(f.to_bits()),
    )?;
    check_float_carrier(
        &j,
        3,
        &[0, 1, 2, 3],
        (
            CanonBf16::from_f32(-2.25),
            CanonBf16::from_f32(1.0e38),
            false,
        ),
        (CanonBf16::from_f32(0.5), CanonBf16::from_f32(4.0), false),
        |f| u64::from(f.to_bits()),
    )
}

#[test]
fn differential_wto_diff_acyclic_utvpi_preimage_parity() -> TestRes {
    let j = JitHarness::compile("solvers_diff", PROBE_ENTRY)?;

    // 1. Bourdoncle WTO differential parity.
    let cfg = DiGraph::from_edges(
        3,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(1)),
        ],
    );
    let r_wto =
        solve_wto::<Interval, _>(&cfg, NodeId(0), WtoConfig::default(), |n, _, st| {
            match n.0 {
                0 => Interval::from_i64(0, 0),
                1 => st[0].join(&st[2]),
                _ => st[1]
                    .meet(&Interval::from_i64(0, 9))
                    .add(&Interval::from_i64(1, 1)),
            }
        })?;
    let _ = solve_wto_all::<Interval, _>(&cfg, WtoConfig::default(), |_, _, _| Interval::empty());
    assert_eq!(
        expect_ints(&j.call("run_wto", &[])?)?,
        vec![
            encode_iv(&r_wto.states[1])[2],
            encode_iv(&r_wto.states[1])[4],
            encode_iv(&r_wto.states[2])[2],
            encode_iv(&r_wto.states[2])[4],
            r_wto.evaluations as i64,
            r_wto.widenings as i64,
            r_wto.narrowings as i64,
        ]
    );

    // 2. DiffGraph (5 cases: simple cycle, neg cycle, bound conflict, Dijkstra, refusal).
    let d_diff = |a, b, c| DiffConstraint::diff(VarId(a), VarId(b), Int::from(c));
    let d_lo = |a, c| DiffConstraint::lower(VarId(a), Int::from(c));
    let d_hi = |a, c| DiffConstraint::upper(VarId(a), Int::from(c));
    let diff_cases: [(usize, Vec<DiffConstraint>, bool); 5] = [
        (
            2,
            vec![d_diff(0, 1, 2), d_diff(1, 0, -2), d_lo(1, 3), d_hi(0, 10)],
            false,
        ),
        (
            3,
            vec![d_diff(0, 1, 1), d_diff(1, 2, -3), d_diff(2, 0, 1)],
            false,
        ),
        (2, vec![d_lo(0, 5), d_hi(1, 1), d_diff(0, 1, 2)], false),
        (
            3,
            vec![
                d_diff(1, 0, 2),
                d_diff(0, 1, 3),
                d_diff(2, 1, 1),
                d_diff(1, 2, 4),
                d_hi(0, 10),
                d_lo(2, 0),
            ],
            true,
        ),
        (
            3,
            vec![
                d_diff(1, 0, 1),
                d_diff(2, 1, 2),
                d_diff(0, 2, -2),
                d_diff(2, 0, 3),
            ],
            false,
        ),
    ];
    for (cid, (n, cs, use_v2)) in diff_cases.into_iter().enumerate() {
        let want = match build_diff(n, &cs)?.solve() {
            Err(r) => vec![9, refusal_code(r.kind), 0, 0, 0],
            Ok(DiffSolution::Unsat(DiffUnsatWitness::NegativeCycle {
                cycle,
                total_weight,
            })) => {
                vec![2, cycle.len() as i64, i64_or0(&total_weight), 0, 0]
            }
            Ok(DiffSolution::Unsat(DiffUnsatWitness::BoundConflict { var, lo, hi })) => {
                vec![3, i64::from(var.0), i64_or0(&lo), i64_or0(&hi), 0]
            }
            Ok(DiffSolution::Sat { bounds, model }) if use_v2 => vec![
                1,
                encode_iv(&bounds[0])[2],
                encode_iv(&bounds[0])[4],
                encode_iv(&bounds[2])[4],
                i64_or0(&model[0]) + encode_iv(&bounds[2])[2],
            ],
            Ok(DiffSolution::Sat { bounds, model }) => vec![
                1,
                encode_iv(&bounds[0])[2],
                encode_iv(&bounds[0])[4],
                i64_or0(&model[0]),
                i64_or0(&model[1]),
            ],
        };
        assert_eq!(
            expect_ints(&j.call("run_diff", &int_args(&[cid as u64]))?)?,
            want,
            "diff {cid}"
        );
    }

    // 3. AcyclicLinearSolver (3 cases: forest reduction, GCD UNSAT, cycle refusal).
    let lc = |ts: &[(u32, i64)], op: CmpOp, rhs: i64| {
        LinearConstraint::new(
            ts.iter()
                .map(|&(v, c)| LinearTerm {
                    var: VarId(v),
                    coeff: Rat::from_int(Int::from(c)),
                })
                .collect(),
            op,
            Rat::from_int(Int::from(rhs)),
        )
    };
    let mut lin_cases = vec![
        vec![
            lc(&[(0, 2), (1, 3)], CmpOp::Eq, 12),
            lc(&[(0, 1)], CmpOp::Ge, 1),
            lc(&[(0, 1)], CmpOp::Le, 5),
        ],
        vec![lc(&[(0, 2), (1, 4)], CmpOp::Eq, 3)],
        vec![
            lc(&[(0, 1), (1, 1)], CmpOp::Eq, 4),
            lc(&[(0, 1), (1, -1)], CmpOp::Eq, 2),
        ],
    ];
    for (cid, cs) in lin_cases.drain(..).enumerate() {
        let mut s = AcyclicLinearSolver::new(2);
        for c in cs {
            s.add(c)?;
        }
        let want = match s.solve() {
            Err(r) => vec![9, refusal_code(r.kind), 0, 0, 0],
            Ok(LinearSolution::Unsat) => vec![0; 5],
            Ok(LinearSolution::Narrowed { bounds }) => vec![
                1,
                encode_iv(&bounds[0])[2],
                encode_iv(&bounds[0])[4],
                encode_iv(&bounds[1])[2],
                encode_iv(&bounds[1])[4],
            ],
        };
        assert_eq!(
            expect_ints(&j.call("run_acyclic", &int_args(&[cid as u64]))?)?,
            want,
            "lin {cid}"
        );
    }

    // 4. UtvpiSolver (3 cases: same-pair odd diag, 2-SAT parity UNSAT, 3-var derived diag).
    let u_sum = |a, b, c| UtvpiConstraint::sum(VarId(a), VarId(b), Int::from(c));
    let u_neg = |a, b, c| UtvpiConstraint::neg_sum(VarId(a), VarId(b), Int::from(c));
    let u_dif = |a, b, c| UtvpiConstraint::diff(VarId(a), VarId(b), Int::from(c));
    let u_lo = |a, c| UtvpiConstraint::lower(VarId(a), Int::from(c));
    let u_hi = |a, c| UtvpiConstraint::upper(VarId(a), Int::from(c));
    let ut_cases: [(usize, Vec<UtvpiConstraint>, bool); 3] = [
        (
            2,
            vec![u_sum(0, 1, 3), u_dif(0, 1, 0), u_lo(0, 0), u_hi(1, 5)],
            true,
        ),
        (
            2,
            vec![
                u_sum(0, 1, 1),
                u_neg(0, 1, -1),
                u_dif(0, 1, 0),
                u_dif(1, 0, 0),
            ],
            false,
        ),
        (
            3,
            vec![u_dif(0, 1, 0), u_sum(1, 2, 3), u_dif(0, 2, 0), u_lo(0, 0)],
            false,
        ),
    ];
    for (cid, (n, cs, emit_model)) in ut_cases.into_iter().enumerate() {
        let want = match build_utvpi(n, &cs)?.solve()? {
            UtvpiSolution::Unsat => vec![0; 5],
            UtvpiSolution::Sat { bounds, model } if emit_model => vec![
                1,
                encode_iv(&bounds[0])[2],
                encode_iv(&bounds[0])[4],
                model[0].to_i64().unwrap_or(0),
                model[1].to_i64().unwrap_or(0),
            ],
            UtvpiSolution::Sat { bounds, .. } => {
                vec![1, encode_iv(&bounds[0])[2], encode_iv(&bounds[0])[4], 0, 0]
            }
        };
        assert_eq!(
            expect_ints(&j.call("run_utvpi", &int_args(&[cid as u64]))?)?,
            want,
            "utvpi {cid}"
        );
    }

    // 5. Preimage + Float Preimage parity.
    let env0 = vec![
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
    ];
    let g1 = Guard::AddCmpConst {
        x: VarId(0),
        y: VarId(1),
        op: CmpOp::Eq,
        rhs: Int::from(15),
    };
    let g2 = Guard::ModEq {
        x: VarId(0),
        modulus: Int::from(2),
        rem: Int::from(0),
    };
    let PreimageOutcome::Narrowed(e1) = narrow_guards(&env0, &[g1.clone(), g2])? else {
        return Err("expected narrowed".into());
    };
    let ScalarDomain::Int(d0) = &e1[0] else {
        return Err("expected Int".into());
    };
    let z_iv = FloatInterval::closed(CanonF64::new(-0.0), CanonF64::new(-0.0), true);
    let nz = narrow_float_cmp_const(z_iv, CmpOp::Eq, CanonF64::new(0.0));
    let f_env = vec![ScalarDomain::float64(z_iv), ScalarDomain::Top];
    let g_eq = Guard::VarCmpVar {
        x: VarId(0),
        op: CmpOp::Eq,
        y: VarId(1),
    };
    let PreimageOutcome::Narrowed(fe) = narrow_guard(&f_env, &g_eq)? else {
        return Err("expected float narrowed".into());
    };
    let ScalarDomain::Float64(tiv) = fe[1] else {
        return Err("expected Float64".into());
    };
    assert_eq!(
        expect_ints(&j.call("run_preimage", &[])?)?,
        vec![
            encode_iv(d0.interval())[2],
            encode_iv(d0.interval())[4],
            i64_or0(&d0.congruence().modulus),
            i64::from(!nz.may_nan() && nz.bounds().is_some()),
            i64::from(
                !tiv.may_nan() && tiv.bounds() == Some((CanonF64::new(-0.0), CanonF64::new(0.0)))
            ),
            guard_to_utvpi(&g1).len() as i64,
        ]
    );
    Ok(())
}

fn assert_four_way_under_1mb(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let linked = link_staged_entry(tag, entry_src)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way] {tag}: {} B (< 1 MB), out={}",
        rep.aot_size_bytes, rep.aot_canonical
    );
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    // 1. Scalar + Congruence + FiniteSet + DomainProduct 4-way < 1 MB AOT ELF.
    let scalar_entry = "\
import domains.congruence.{cong_meet_default, cong_new};
import domains.finite_set.{fs_from_vec, fs_intersect, fs_len};
import domains.interval.{iv_eq, iv_from_i64};
import domains.product.{dp_reduce};
main() -> int {
  c = match cong_meet_default(cong_new(4, 1), cong_new(6, 5)) {
    #some(m) -> if m.modulus == 12 && m.residue == 5 then 1 else 0,
    _ -> 0,
  };
  fs_ok = if fs_len(fs_intersect(fs_from_vec([5, 1, 3]), fs_from_vec([3, 5, 9]))) == 2 then 1 else 0;
  dp_ok = if iv_eq(dp_reduce(iv_from_i64(1, 10), cong_new(3, 2)).interval, iv_from_i64(2, 8)) then 1 else 0;
  c + fs_ok + dp_ok
}
";
    assert_four_way_under_1mb("r8_dom_core_scalar_4way", scalar_entry, "int:3")?;

    // 2. FloatInterval (IEEE 754 totalOrder + directed rounding) 4-way < 1 MB AOT ELF.
    let float_entry = "\
import domains.float_interval.{fiv64_closed, fiv_add, fiv_eq};
main() -> int {
  b1 = 4607182418800017408;
  b2 = 4611686018427387904;
  b3 = 4613937818241073152;
  if fiv_eq(fiv_add(fiv64_closed(b1, b2, false), fiv64_closed(b1, b1, false)), fiv64_closed(b2, b3, false))
    then 1 else 0
}
";
    assert_four_way_under_1mb("r8_dom_core_float_4way", float_entry, "int:1")?;

    // 3. Bourdoncle WTO fixpoint solver 4-way < 1 MB AOT ELF.
    let wto_entry = "\
import domains.core_ds.{digraph_from_edges};
import domains.interval.{iv_add, iv_empty, iv_eq, iv_from_i64, iv_join, iv_meet};
import domains.wto_solver.{solve_wto};
import domains.wto_val.{get_wval, wto_bot_interval};
main() -> int {
  cfg = digraph_from_edges(3, [0, 1, 2], [1, 2, 1]);
  bot = wto_bot_interval();
  match solve_wto(cfg, 0, bot, (n, _p, st) -> if n == 0 { #wIv(iv: iv_from_i64(0, 0)) }
    else if n == 1 {
      s0 = match get_wval(st, 0, bot) { #wIv(x) -> x, _ -> iv_empty() };
      s2 = match get_wval(st, 2, bot) { #wIv(x) -> x, _ -> iv_empty() };
      #wIv(iv: iv_join(s0, s2))
    } else {
      s1 = match get_wval(st, 1, bot) { #wIv(x) -> x, _ -> iv_empty() };
      #wIv(iv: iv_add(iv_meet(s1, iv_from_i64(0, 9)), iv_from_i64(1, 1)))
    }) {
    #nodeOutOfBounds -> 0,
    rep -> {
      v1 = match get_wval(rep.states, 1, bot) { #wIv(x) -> x, _ -> iv_empty() };
      if iv_eq(v1, iv_from_i64(0, 10)) then 1 else 0
    },
  }
}
";
    assert_four_way_under_1mb("r8_dom_core_wto_4way", wto_entry, "int:1")
}
