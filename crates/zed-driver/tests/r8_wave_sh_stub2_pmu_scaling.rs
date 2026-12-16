//! Wave SH-STUB-2 Rust-vs-Zed differential parity, hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`, `<= 9.0x` preferred /
//! `< 10.5x` hard cap), `O(1)` `0 -> 0 B`, and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::{CtorAuditPolicy, audit_ffi_library_bytes};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_PKGS: [&str; 20] = [
    "driver",
    "codegen",
    "opt",
    "verify",
    "zir",
    "rt",
    "span",
    "hash",
    "ds",
    "intern",
    "num",
    "types",
    "domains",
    "syntax",
    "resolve",
    "check",
    "diag",
    "kernel",
    "stage",
    "libzed_rebind",
];

const SCALING_PROBE: &str = r#"//! Hardware-PMU scaling probe harness for Wave SH-STUB-2 selfhost mirrors.
import codegen.ffi_call.ctor_audit.{
  audit_ffi_library_bytes, classify_binary_magic, ctor_audit_policy_default,
};
import codegen.jit_move.{validate_jit_arg_mode};
import codegen.loop_gen_exec.{fits_i64_bounds};
import driver.gardel.trace_replay.{CanonicalTrace, TraceEventRecord};
import driver.gardel.trace_replay_codec.{encode_trace_jsonl};

/// Audits raw ELF64 bytes (`1` = clean pass, `2` = ctor violation, `0` = parse error).
probe_ctor_audit(bs: [int]) -> int = match audit_ffi_library_bytes(
  "libprobe.so", bs, ctor_audit_policy_default(),
) {
  #ok(_) -> 1,
  #err(#ctorViolation(_, _)) -> 2,
  #err(#auditError(_)) -> 0,
};

/// Builds a synthetic trace with `n` events outside measurement.
mk_trace(n: int) -> CanonicalTrace {
  evs = loop i {
    initial .acc: [TraceEventRecord] = [];
    while i < n;
    acc' = acc.push(TraceEventRecord(
      seq: i, port: "clock", op: "now", detail: "ok", step_hash: "aa",
    ));
  }.acc;
  CanonicalTrace(
    source_hash: "aa",
    has_initial_mono: false,
    initial_monotonic_ns: 0,
    return_surface: "0",
    return_canonical: "0",
    stdout_text: "",
    stderr_text: "",
    live_objects: 0,
    merkle_root: "00",
    chain_tip: "00",
    events: evs,
    trace_digest: "bb",
  )
}

/// Encodes a trace to canonical JSONL and returns its byte length.
probe_encode_trace(tr: CanonicalTrace) -> int = encode_trace_jsonl(tr).byte_len;

/// Pure O(1) zero-allocation lookup across `ctor_audit` + `jit_move` + `loop_gen_exec`.
probe_o1_zero(n: int) -> int {
  f = match classify_binary_magic(127, 69, 76, 70) { #elf64 -> 1, _ -> 0 };
  j = match validate_jit_arg_mode(#move, true) { #ok -> 10, _ -> 0 };
  b = if fits_i64_bounds(-100, 100) then 100 else 0;
  f + j + b + (if n >= 0 then 1 else 0)
}

/// Entrypoint keeping all scaling probes live through reachability.
main() -> int = probe_ctor_audit([1, 2, 3, 4]) + probe_encode_trace(mk_trace(1)) + probe_o1_zero(0);
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..Default::default()
    }
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-sh-stub2-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            let src = selfhost.join(pkg);
            if src.exists() {
                copy_zed_tree(&src, &selfhost, &root)?;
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

fn build_synthetic_elf64(n_sections: usize, inject_ctor: bool) -> Vec<u8> {
    let shstrtab = b"\0.shstrtab\0.text\0.init_array\0";
    let str_off = 64usize;
    let total_secs = 2 + n_sections + usize::from(inject_ctor);
    let shoff = str_off + shstrtab.len();
    let mut buf = vec![0u8; shoff + total_secs * 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&(total_secs as u16).to_le_bytes());
    buf[62..64].copy_from_slice(&1u16.to_le_bytes());
    buf[str_off..str_off + shstrtab.len()].copy_from_slice(shstrtab);
    let s1 = shoff + 64;
    buf[s1..s1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[s1 + 4..s1 + 8].copy_from_slice(&3u32.to_le_bytes());
    buf[s1 + 24..s1 + 32].copy_from_slice(&(str_off as u64).to_le_bytes());
    buf[s1 + 32..s1 + 40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    for i in 0..n_sections {
        let s = shoff + (2 + i) * 64;
        buf[s..s + 4].copy_from_slice(&11u32.to_le_bytes());
        buf[s + 4..s + 8].copy_from_slice(&1u32.to_le_bytes());
        buf[s + 32..s + 40].copy_from_slice(&16u64.to_le_bytes());
    }
    if inject_ctor {
        let s = shoff + (2 + n_sections) * 64;
        buf[s..s + 4].copy_from_slice(&17u32.to_le_bytes());
        buf[s + 4..s + 8].copy_from_slice(&14u32.to_le_bytes());
        buf[s + 32..s + 40].copy_from_slice(&8u64.to_le_bytes());
    }
    buf
}

struct BenchCone {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
}

impl BenchCone {
    fn compile(ws: &StagedWs, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let entry = ws.root.join("probe_stub2_scaling.zed");
        fs::write(&entry, entry_src)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
        assert!(
            loaded.diagnostics.is_empty(),
            "ws diags: {:?}",
            loaded.diagnostics
        );
        let linked = link_workspace_to_source(&loaded);
        let unit = compile_source_with_mode(
            "probe_stub2_scaling.zed",
            &linked,
            CompileConfig::default(),
            DotAssign,
        )?;
        let res = unit
            .staged
            .residual
            .as_ref()
            .ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            interner: unit.interner,
            jit,
            rt: RtContext::new(DEFAULT_STACK_LIMIT),
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn bytes_word(&mut self, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
        let items: Vec<OwnedWord> = bs.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
        let refs: Vec<&OwnedWord> = items.iter().collect();
        Ok(self.rt.heap.alloc_pvec_owned(&refs)?)
    }

    fn call_owned(&mut self, sym: SymId, args: &[&OwnedWord]) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, &mut self.rt, args)?)
    }

    fn call_int(&mut self, sym: SymId, args: &[&OwnedWord]) -> Result<i64, Box<dyn Error>> {
        let out = self.call_owned(sym, args)?;
        let v = out.as_raw_word().as_int().ok_or("expected int word")?;
        self.rt.heap.release(out)?;
        Ok(v)
    }
}

fn report_line(rep: &ScalingReport) {
    let b_str = match rep.bytes_ratio {
        Some(r) => format!("{r:.2}x"),
        None => "0/0".to_owned(),
    };
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({}->{}) bytes={} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        b_str,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn wave_sh_stub2_differential_parity_and_pmu_scaling_with_negative_controls() -> TestRes {
    let ws = StagedWs::new("scaling")?;
    let mut cone = BenchCone::compile(&ws, SCALING_PROBE)?;

    let clean_elf = build_synthetic_elf64(4, false);
    let dirty_elf = build_synthetic_elf64(4, true);
    assert!(
        audit_ffi_library_bytes("libprobe.so", &clean_elf, &CtorAuditPolicy::default()).is_ok()
    );
    assert!(
        audit_ffi_library_bytes("libprobe.so", &dirty_elf, &CtorAuditPolicy::default()).is_err()
    );

    let sym_ctor = cone.sym("probe_ctor_audit")?;
    let clean_w = cone.bytes_word(&clean_elf)?;
    let dirty_w = cone.bytes_word(&dirty_elf)?;
    assert_eq!(cone.call_int(sym_ctor, &[&clean_w])?, 1);
    assert_eq!(cone.call_int(sym_ctor, &[&dirty_w])?, 2);
    cone.rt.heap.release(clean_w)?;
    cone.rt.heap.release(dirty_w)?;

    let w_1x = cone.bytes_word(&build_synthetic_elf64(32, false))?;
    let w_8x = cone.bytes_word(&build_synthetic_elf64(256, false))?;
    let mut call_err = false;
    let rep_ctor = check_scaling(
        "ctor_audit_elf64_32_to_256",
        32,
        5,
        |n| n,
        |&n| {
            let arg = if n == 32 { &w_1x } else { &w_8x };
            match cone.call_int(sym_ctor, &[arg]) {
                Ok(r) => black_box(r),
                Err(_) => {
                    call_err = true;
                    0
                }
            }
        },
    )?;
    assert!(!call_err, "ctor_audit call failed during scaling");
    report_line(&rep_ctor);
    rep_ctor.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_ctor.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep_ctor.work_ratio < HARD_LIMIT_RATIO);
    assert!(rep_ctor.work_ratio <= PREFERRED_RATIO);
    cone.rt.heap.release(w_1x)?;
    cone.rt.heap.release(w_8x)?;

    let sym_mk = cone.sym("mk_trace")?;
    let sym_enc = cone.sym("probe_encode_trace")?;
    let tr_1x = cone.call_owned(sym_mk, &[&OwnedWord::int(32)])?;
    let tr_8x = cone.call_owned(sym_mk, &[&OwnedWord::int(256)])?;
    let rep_tr = check_scaling(
        "trace_replay_encode_32_to_256",
        32,
        5,
        |n| n,
        |&n| {
            let arg = if n == 32 { &tr_1x } else { &tr_8x };
            match cone.call_int(sym_enc, &[arg]) {
                Ok(r) => black_box(r),
                Err(_) => {
                    call_err = true;
                    0
                }
            }
        },
    )?;
    assert!(!call_err, "encode_trace call failed during scaling");
    report_line(&rep_tr);
    rep_tr.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_tr.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep_tr.work_ratio < HARD_LIMIT_RATIO);
    assert!(rep_tr.work_ratio <= PREFERRED_RATIO);
    cone.rt.heap.release(tr_1x)?;
    cone.rt.heap.release(tr_8x)?;

    let sym_o1 = cone.sym("probe_o1_zero")?;
    let rep_o1 = check_scaling(
        "stub2_o1_zero_alloc",
        64,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| match cone.call_int(sym_o1, &[arg]) {
            Ok(r) => black_box(r),
            Err(_) => {
                call_err = true;
                0
            }
        },
    )?;
    assert!(!call_err, "o1_zero call failed during scaling");
    report_line(&rep_o1);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    assert_eq!(cone.rt.heap.live_objects(), 0, "RtHeap leaked objects");

    let neg_quad = check_scaling_fresh(
        "neg_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box(i as u64).wrapping_mul(j as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling_fresh(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sublin = check_scaling_fresh(
        "neg_sublinear",
        64,
        3,
        |n| n,
        |n| {
            let mut s = 0u64;
            for i in 0..(n * 64) {
                s = s.wrapping_add(black_box(i as u64));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        neg_sublin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
