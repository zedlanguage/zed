//! Genuine live native `stage0 -> stage1_full -> stage2_full == stage3_full` self-compilation
//! engine for `r9_full_parallel_bootstrap`, driven by our real pure-Zed `zed/selfhost/stage1_driver/`
//! + `zed/backend/x64_full/` native Linux x86-64 compiler under hermetic `PATH=/nonexistent`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Barrier;
use std::time::Instant;

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, check_standalone_elf, link_executable,
};
use zed_driver::{
    BuildConfig, DiagFormat, PackageConfig, SyntaxMode, compile_workspace_file, emit_aot_object,
    inspect_elf64,
};
use zed_hash::{Digest, Hasher};
use zed_rt::PortCaps;

use super::harness::{TempDirGuard, TestRes, digest_bytes, repo_root, temp_dir};

pub const PROG_FACT5_DOT: &str =
    "fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\nmain() -> int = fact(5);\n";
pub const PROG_FACT4_TAMPER_DOT: &str =
    "fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\nmain() -> int = fact(4);\n";
pub const PROG_FIB7_DOT: &str = "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(7);\n";

pub struct LiveFixpointArtifacts {
    pub stage1_bytes: Vec<u8>,
    pub stage1_digest: Digest,
    pub stage2_obj_bytes: Vec<u8>,
    pub stage2_obj_digest: Digest,
    pub stage2_exe_bytes: Vec<u8>,
    pub stage2_exe_digest: Digest,
    pub stage3_obj_bytes: Vec<u8>,
    pub stage3_obj_digest: Digest,
    pub stage3_exe_bytes: Vec<u8>,
    pub stage3_exe_digest: Digest,
    pub defined_fns: usize,
    pub s1_to_s2_secs: f64,
    pub s2_to_s3_secs: f64,
    pub stage2_scale_1c_us: i64,
    pub stage2_scale_16c_us: i64,
    pub stage2_scale_digest: Digest,
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let target = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_tree(&p, &target)?;
        } else {
            fs::copy(&p, &target)?;
        }
    }
    Ok(())
}

fn stage_selfhost_compiler_workspace(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = temp_dir(label)?;
    let root = repo_root();
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.0.join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &tmp.0.join(pkg))?;
    }
    let _ = fs::remove_file(tmp.0.join("stage1_driver/zed.manifest"));
    let mut x64_files: Vec<PathBuf> = fs::read_dir(root.join("zed/backend/x64_full"))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "zed"))
        .collect();
    x64_files.sort();
    for f in x64_files {
        fs::copy(&f, tmp.0.join(f.file_name().ok_or("missing name")?))?;
    }
    Ok(tmp)
}

fn audit_compiler_elf_hygiene(tag: &str, elf: &[u8]) -> TestRes {
    let audit = check_standalone_elf(elf, COMPILER_SYMBOL_DENYLIST, None)?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug bytes");
    let rpaths = extract_elf_rpaths(elf)?;
    assert!(rpaths.is_empty(), "[{tag}] host rpaths leaked: {rpaths:?}");
    let info = inspect_elf64(elf)?;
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
                "[{tag}] compiler symbol `{sym}` leaked (`{bad}`)"
            );
        }
    }
    Ok(())
}

fn build_stage1_from_rust(ws_root: &Path, out_exe: &Path) -> Result<Vec<u8>, Box<dyn Error>> {
    let entry = ws_root.join("stage1_driver/main.zed");
    let cw = compile_workspace_file(&entry, dot_pkg_cfg())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "stage1 compile failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    assert!(unit.metrics().max_check_executions <= 1);
    let mut bcfg = BuildConfig::new(out_exe);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = OptLevel::Speed;
    bcfg.stack_limit = 4096;
    bcfg.port_caps = PortCaps::stdio()
        .allow_read("/")?
        .allow_read(".")?
        .allow_write("/")?
        .allow_write(".")?;
    let obj = emit_aot_object(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(out_exe);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    let elf = fs::read(&linked.path)?;
    audit_compiler_elf_hygiene("stage1_full", &elf)?;
    Ok(elf)
}

fn run_hermetic_emit_obj(
    tag: &str,
    compiler_exe: &Path,
    cwd: &Path,
    entry: &Path,
    out_obj: &Path,
) -> TestRes {
    let out = Command::new(compiler_exe)
        .current_dir(cwd)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .arg("emit-obj")
        .arg(entry)
        .arg(out_obj)
        .output()?;
    assert!(
        out.status.success(),
        "[{tag}] hermetic emit-obj failed ({:?}):\n{}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

fn link_stage_compiler_exe(work: &Path, tag: &str, obj_path: &Path, out_exe: &Path) -> TestRes {
    let entry_c = work.join("s1_cli_entry.c");
    if !entry_c.exists() {
        fs::write(
            &entry_c,
            "#include <stdint.h>\nextern void s1_init_argv(int argc, char **argv);\n\
             extern int64_t zed_main(int64_t m);\n\
             int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
        )?;
    }
    let shim = repo_root().join("zed/selfhost/stage1_driver/rt_shim.c");
    let cc = Command::new("/usr/bin/cc")
        .args([
            "-O2",
            "-no-pie",
            "-fno-strict-aliasing",
            "-s",
            "-Wl,--build-id=none",
        ])
        .arg(&entry_c)
        .arg(&shim)
        .arg(obj_path)
        .args(["-o"])
        .arg(out_exe)
        .output()?;
    assert!(
        cc.status.success(),
        "[{tag}] cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    Ok(())
}

fn link_and_run_user_hw(work: &Path, tag: &str, obj_path: &Path) -> Result<i64, Box<dyn Error>> {
    let c_path = work.join(format!("{tag}_main.c"));
    fs::write(
        &c_path,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_main(void);\n\
         int main(void) { printf(\"%lld\\n\", (long long)zed_main()); return 0; }\n",
    )?;
    let exe = work.join(format!("{tag}_hw"));
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie", "-s", "-Wl,--build-id=none"])
        .arg(&c_path)
        .arg(obj_path)
        .args(["-o"])
        .arg(&exe)
        .output()?;
    assert!(
        cc.status.success(),
        "[{tag}] hw link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let exe_bytes = fs::read(&exe)?;
    assert!(
        exe_bytes.len() < 1_000_000,
        "[{tag}] user ELF {} >= 1 MB",
        exe_bytes.len()
    );
    let run = Command::new(&exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .output()?;
    assert!(run.status.success(), "[{tag}] hw run failed");
    Ok(String::from_utf8(run.stdout)?.trim().parse::<i64>()?)
}

fn run_stage2_parallel_scaling(stage2_exe: &Path) -> Result<(i64, i64, Digest), Box<dyn Error>> {
    let work = temp_dir("s2_par_scale")?;
    let mut progs = Vec::with_capacity(32);
    for idx in 0..32usize {
        let p = work.0.join(format!("p_{idx:02}.zed"));
        let k = (idx % 7) + 3;
        fs::write(
            &p,
            format!(
                "calc(n: int) -> int = if n <= 1 then 1 else n * calc(n - 1);\n\
                 main() -> int = calc({k}) + {};\n",
                idx * 3 + 1
            ),
        )?;
        progs.push(p);
    }
    let mut timings: BTreeMap<usize, i64> = BTreeMap::new();
    let mut ref_digest: Option<Digest> = None;
    for threads in [1usize, 2, 4, 8, 16] {
        let out_dir = temp_dir(&format!("s2_par_t{threads}"))?;
        let barrier = Barrier::new(threads);
        let n = progs.len();
        let chunk = n.div_ceil(threads);
        let t0 = Instant::now();
        let mut results: Vec<(usize, Digest)> = std::thread::scope(|s| {
            let mut hs = Vec::with_capacity(threads);
            for tid in 0..threads {
                let start = (tid * chunk).min(n);
                let end = ((tid + 1) * chunk).min(n);
                let slice = &progs[start..end];
                let b = &barrier;
                let od = out_dir.0.as_path();
                let wd = work.0.as_path();
                hs.push(s.spawn(move || {
                    b.wait();
                    let mut loc = Vec::with_capacity(slice.len());
                    for (off, src_p) in slice.iter().enumerate() {
                        let idx = start + off;
                        let obj_p = od.join(format!("o_{idx:02}.o"));
                        let r = Command::new(stage2_exe)
                            .current_dir(wd)
                            .env_clear()
                            .env("PATH", "/nonexistent")
                            .env("SOURCE_DATE_EPOCH", "0")
                            .arg("emit-obj")
                            .arg(src_p)
                            .arg(&obj_p)
                            .output();
                        assert!(matches!(r, Ok(ref o) if o.status.success()));
                        let bytes = fs::read(&obj_p).unwrap_or_default();
                        assert!(bytes.len() > 256);
                        loc.push((idx, digest_bytes("fpf.s2.par.obj", &bytes)));
                    }
                    loc
                }));
            }
            let mut all = Vec::with_capacity(n);
            for h in hs {
                if let Ok(part) = h.join() {
                    all.extend(part);
                }
            }
            all
        });
        let us = i64::try_from(t0.elapsed().as_micros().max(1))?;
        results.sort_by_key(|(idx, _)| *idx);
        assert_eq!(results.len(), n);
        let mut agg = Hasher::with_domain("fpf.s2.par.agg.v1");
        for (_, d) in &results {
            agg.write_bytes(&d.0);
        }
        let dig = agg.finish();
        let _ = timings.insert(threads, us);
        match &ref_digest {
            None => ref_digest = Some(dig),
            Some(prev) => assert_eq!(
                prev, &dig,
                "stage2 parallel .o digest diverged at {threads}c"
            ),
        }
    }
    let t1 = timings[&1];
    let t16 = timings[&16];
    assert!(
        t1 > 0 && t16 > 0 && t16 < t1,
        "stage2 16c ({t16}us) >= 1c ({t1}us)"
    );
    Ok((t1, t16, ref_digest.ok_or("missing stage2 scale digest")?))
}

/// Executes the genuine live native `stage0 -> stage1_full -> stage2_full == stage3_full`
/// cross-directory hermetic fixpoint + 3-stage bit-exact user hardware compilation + tamper
/// negative controls + live `stage2_full` `1c -> 16c` parallel compilation scaling!
pub fn run_genuine_live_3stage_fixpoint() -> Result<LiveFixpointArtifacts, Box<dyn Error>> {
    let ws_alpha =
        stage_selfhost_compiler_workspace("alpha_very_long_full_parallel_bootstrap_dir_01")?;
    let ws_beta = stage_selfhost_compiler_workspace("b3")?;
    let bins = temp_dir("live_bins")?;

    // 1. Stage 0 (Rust zedc) -> Stage 1 (native Linux x86-64 pure-Zed compiler).
    let s1_exe = bins.0.join("stage1_full");
    let s1_bytes = build_stage1_from_rust(&ws_alpha.0, &s1_exe)?;
    let s1_dig = digest_bytes("fpf.stage1", &s1_bytes);

    // 2. Stage 1 -> Stage 2 (GENUINE live self-compilation in hermetic PATH=/nonexistent).
    let t12 = Instant::now();
    let s2_obj = bins.0.join("stage2_full.o");
    run_hermetic_emit_obj(
        "s1->s2",
        &s1_exe,
        &ws_alpha.0,
        &ws_alpha.0.join("stage1_driver/main.zed"),
        &s2_obj,
    )?;
    let s12_secs = t12.elapsed().as_secs_f64();
    let s2_obj_bytes = fs::read(&s2_obj)?;
    let s2_info = inspect_elf64(&s2_obj_bytes)?;
    assert!(s2_info.defined.iter().any(|s| s.name == "zed_main"));
    let s2_exe = bins.0.join("stage2_full");
    link_stage_compiler_exe(&bins.0, "stage2_full", &s2_obj, &s2_exe)?;
    let s2_exe_bytes = fs::read(&s2_exe)?;
    audit_compiler_elf_hygiene("stage2_full", &s2_exe_bytes)?;

    // Verify `stage2_full version` runs hermetically.
    let ver = Command::new(&s2_exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("version")
        .output()?;
    assert!(ver.status.success() && String::from_utf8(ver.stdout)?.contains("zed-stage1"));

    // 3. Stage 2 -> Stage 3 (GENUINE live cross-directory self-compilation in `b3`).
    let t23 = Instant::now();
    let s3_obj = bins.0.join("stage3_full.o");
    run_hermetic_emit_obj(
        "s2->s3",
        &s2_exe,
        &ws_beta.0,
        &ws_beta.0.join("stage1_driver/main.zed"),
        &s3_obj,
    )?;
    let s23_secs = t23.elapsed().as_secs_f64();
    let s3_obj_bytes = fs::read(&s3_obj)?;
    let s3_exe = bins.0.join("stage3_full");
    link_stage_compiler_exe(&bins.0, "stage3_full", &s3_obj, &s3_exe)?;
    let s3_exe_bytes = fs::read(&s3_exe)?;
    audit_compiler_elf_hygiene("stage3_full", &s3_exe_bytes)?;

    let s2_obj_dig = digest_bytes("fpf.obj", &s2_obj_bytes);
    let s3_obj_dig = digest_bytes("fpf.obj", &s3_obj_bytes);
    let s2_exe_dig = digest_bytes("fpf.elf", &s2_exe_bytes);
    let s3_exe_dig = digest_bytes("fpf.elf", &s3_exe_bytes);

    // 4. PROVE GENUINE BIT-FOR-BIT FIXPOINT (`stage2 != stage1`, `stage2.o == stage3.o`, `stage2 == stage3`)!
    assert_ne!(
        s1_bytes, s2_exe_bytes,
        "stage2_full must differ from Rust-built stage1_full"
    );
    assert_eq!(s2_obj_bytes, s3_obj_bytes, "stage2_full.o != stage3_full.o");
    assert_eq!(s2_obj_dig, s3_obj_dig);
    assert_eq!(s2_exe_bytes, s3_exe_bytes, "stage2_full != stage3_full");
    assert_eq!(s2_exe_dig, s3_exe_dig);

    // Zero host directory path leaks in BOTH `stage2_full.o` and `stage2_full`!
    for needle in [
        b"alpha_very_long_full_parallel_bootstrap_dir_01".as_slice(),
        b"zed_r9_fullfp_".as_slice(),
    ] {
        assert!(!s2_obj_bytes.windows(needle.len()).any(|w| w == needle));
        assert!(!s2_exe_bytes.windows(needle.len()).any(|w| w == needle));
    }

    // 5. Prove 3-stage bit-exact emission + native HW execution + tamper/malformed negatives!
    let work = temp_dir("live_progs")?;
    for (tag, src, want) in [
        ("fact5", PROG_FACT5_DOT, 120i64),
        ("fib7", PROG_FIB7_DOT, 13i64),
    ] {
        let sp = work.0.join(format!("{tag}.zed"));
        fs::write(&sp, src)?;
        let (o1, o2, o3) = (
            work.0.join(format!("{tag}_s1.o")),
            work.0.join(format!("{tag}_s2.o")),
            work.0.join(format!("{tag}_s3.o")),
        );
        run_hermetic_emit_obj("s1", &s1_exe, &work.0, &sp, &o1)?;
        run_hermetic_emit_obj("s2", &s2_exe, &work.0, &sp, &o2)?;
        run_hermetic_emit_obj("s3", &s3_exe, &work.0, &sp, &o3)?;
        let (b1, b2, b3) = (fs::read(&o1)?, fs::read(&o2)?, fs::read(&o3)?);
        assert!(b1 == b2 && b2 == b3, "[{tag}] 3-stage emitted .o diverged");
        assert_eq!(link_and_run_user_hw(&work.0, tag, &o3)?, want);
    }

    // Tamper negative 1: mutated program source -> different .o and different HW result (24 != 120).
    let tamp_p = work.0.join("fact4_tamper.zed");
    let tamp_o = work.0.join("fact4_tamper.o");
    fs::write(&tamp_p, PROG_FACT4_TAMPER_DOT)?;
    run_hermetic_emit_obj("s2/tamper", &s2_exe, &work.0, &tamp_p, &tamp_o)?;
    assert_ne!(fs::read(&tamp_o)?, fs::read(work.0.join("fact5_s3.o"))?);
    assert_eq!(link_and_run_user_hw(&work.0, "fact4_tamper", &tamp_o)?, 24);

    // Tamper negative 2: malformed source fails closed with non-zero exit & writes NO .o!
    let bad_p = work.0.join("bad.zed");
    let bad_o = work.0.join("bad.o");
    fs::write(&bad_p, "broken(x: int -> = +++ ;\n")?;
    let bad_run = Command::new(&s2_exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .args(["emit-obj"])
        .arg(&bad_p)
        .arg(&bad_o)
        .output()?;
    assert!(!bad_run.status.success() && !bad_o.exists());

    // Tamper negative 3: mutating compiler source in a separate workspace changes emitted compiler .o!
    let ws_tamper = stage_selfhost_compiler_workspace("tamper_compiler")?;
    let main_p = ws_tamper.0.join("stage1_driver/main.zed");
    let main_orig = fs::read_to_string(&main_p)?;
    assert!(main_orig.contains("zed-stage1 0.1.0"));
    fs::write(
        &main_p,
        main_orig.replace("zed-stage1 0.1.0", "zed-stage1 0.1.9"),
    )?;
    let tamp_c_o = bins.0.join("stage3_tamper.o");
    run_hermetic_emit_obj("s2->s3_tamper", &s2_exe, &ws_tamper.0, &main_p, &tamp_c_o)?;
    assert_ne!(
        fs::read(&tamp_c_o)?,
        s2_obj_bytes,
        "tampered compiler source must change .o"
    );

    // 6. Live `1c -> 16c` parallel compilation scaling using our real native `stage2_full`!
    let (s2_1c, s2_16c, s2_sc_dig) = run_stage2_parallel_scaling(&s2_exe)?;

    Ok(LiveFixpointArtifacts {
        stage1_bytes: s1_bytes,
        stage1_digest: s1_dig,
        stage2_obj_bytes: s2_obj_bytes,
        stage2_obj_digest: s2_obj_dig,
        stage2_exe_bytes: s2_exe_bytes,
        stage2_exe_digest: s2_exe_dig,
        stage3_obj_bytes: s3_obj_bytes,
        stage3_obj_digest: s3_obj_dig,
        stage3_exe_bytes: s3_exe_bytes,
        stage3_exe_digest: s3_exe_dig,
        defined_fns: s2_info.defined.len(),
        s1_to_s2_secs: s12_secs,
        s2_to_s3_secs: s23_secs,
        stage2_scale_1c_us: s2_1c,
        stage2_scale_16c_us: s2_16c,
        stage2_scale_digest: s2_sc_dig,
    })
}
