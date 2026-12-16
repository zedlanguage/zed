//! Genuine Wheeler DDC (`stage1_a != stage1_b -> stage2_a == stage2_b`),
//! live Trusting-Trust Trojan detection, and `TraceOrderCert` self-verification.

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::oracle::MAX_STANDALONE_AOT_BYTES;
use zed_driver::{CompiledUnit, RunConfig, run_zir_jit, verify_compiled_trace_order};
use zed_verify::{Grade, verify_trace_order_cert};

use crate::postlink::verify_postlink_elf_and_tcb;
use crate::real_stage1::{
    LiveStageArtifact, Stage1Config, TempDirGuard, ensure_native_stage1_exe, eval_host_zedc_i64,
    link_and_run_user_hw, run_hermetic_emit, self_compile_stage, stage_combined_workspace,
};
use crate::{
    JsonVal, TestRes, TocAudit, bytes_lit, compile_dot, eval_kernel_canon, jfield,
    parse_stage_json, read_rel,
};

const STAGE2_HW_PARITY_PROGS: &[(&str, &str, i64, bool)] = &[
    (
        "ddc_fib_tail",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\n\
         tail_sum(n: int, acc: int) -> int = if n <= 0 then acc else tail_sum(n - 1, acc + n);\n\
         main() -> int = fib(14) + tail_sum(50, 0);\n",
        1652,
        false,
    ),
    (
        "ddc_cryptosafe_cmov",
        "@cryptosafe\n\
         ct_pick(c: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int = if c != 0 then a else b;\n\
         main() -> int = ct_pick(1, 700, 11) + ct_pick(0, 700, 77);\n",
        777,
        false,
    ),
    (
        "ddc_arrays_loops",
        "sum_sq(n: int) -> int {\n\
           xs = for x in 1..=n { x * x };\n\
           loop i { initial .acc = 0; while i < xs.len; acc' = acc + (xs[i] else #outOfBounds -> 0); }.acc\n\
         }\n\
         main() -> int = sum_sq(10);\n",
        385,
        true,
    ),
    (
        "ddc_f64_sse2",
        "main() -> int {\n\
           v = (f64(9) * 1.5 + 2.25) / 0.25;\n\
           int(v) else #notFinite -> -1\n\
         }\n",
        63,
        false,
    ),
];

fn verify_stage2_hardware_and_kernel_parity(s2_exe: &Path) -> TestRes {
    let work = TempDirGuard::new("ddc_hw_parity")?;
    for &(tag, src, want, needs_rt) in STAGE2_HW_PARITY_PROGS {
        let host_jit = eval_host_zedc_i64(tag, src)?;
        assert_eq!(host_jit, want, "[{tag}] host JIT mismatch");
        let unit = compile_dot(tag, src)?;
        assert_eq!(
            eval_kernel_canon(&unit)?,
            format!("int:{want}"),
            "[{tag}] zed-kernel mismatch"
        );
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, s2_exe, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &obj_p, needs_rt)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(hw_v, want, "[{tag}] stage2_a live hw != kernel/host");
    }
    Ok(())
}

fn verify_real_trusting_trust_trojan(
    clean_stage2: &LiveStageArtifact,
) -> Result<(String, String), Box<dyn Error>> {
    let ws_tr = stage_combined_workspace("ddc_trojan_src")?;
    let main_p = ws_tr.path().join("stage1_driver/cli_post_retire.zed");
    let orig = fs::read_to_string(&main_p)?;
    let injected = orig.replacen("zed-stage1 0.1.0", "zed-stage1 0.1.0-trojan", 1);
    assert_ne!(orig, injected);
    fs::write(&main_p, injected)?;
    let bin_dir = TempDirGuard::new("ddc_trojan_bins")?;
    let s2_tr = self_compile_stage(
        "clean->trojan_s2",
        &clean_stage2.exe_path,
        ws_tr.path(),
        bin_dir.path(),
        "stage2_trojan",
    )?;
    let s3_tr = self_compile_stage(
        "trojan_s2->trojan_s3",
        &s2_tr.exe_path,
        ws_tr.path(),
        bin_dir.path(),
        "stage3_trojan",
    )?;
    assert_eq!(
        s2_tr.obj_sha256, s3_tr.obj_sha256,
        "trojan compiler must self-reproduce (.o)"
    );
    assert_eq!(
        s2_tr.exe_sha256, s3_tr.exe_sha256,
        "trojan compiler must self-reproduce (ELF)"
    );
    assert_ne!(
        s2_tr.exe_sha256, clean_stage2.exe_sha256,
        "Wheeler DDC must distinguish trojan stage2 from clean diverse stage2_b"
    );
    assert_ne!(s2_tr.exe_blake3, clean_stage2.exe_blake3);
    Ok((s2_tr.exe_blake3, s2_tr.obj_blake3))
}

pub(crate) fn verify_tcb_trace_order_cert() -> Result<(CompiledUnit, TocAudit), Box<dyn Error>> {
    // Uncertified non-tail recursive call-graph SCC (Collatz-like mutual recursion on dynamic
    // input, non-tail so `contify_scc` cannot turn it into a Theta loop) must fail closed in
    // `verify_compiled_trace_order`.
    let rec_u = compile_dot(
        "ddc_rec_scc_neg",
        "f(n: int) -> int = if n <= 1 then 0 else if n mod 2 == 0 then 1 + g(n div 2) else 1 + g(3 * n + 1);\n\
         g(n: int) -> int = if n <= 1 then 1 else 1 + f(n);\n\
         main(n: int) -> int = f(n);\n",
    )?;
    assert!(
        verify_compiled_trace_order(&rec_u, true).is_err(),
        "uncertified recursive SCC must fail closed"
    );

    let tcb_src = format!(
        "{}\n{}\n{}\nmain() -> int = ddc_verify_hermetic_env(DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: 1293328, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0)) + ddc_json_escape_bytes(Bytes(97, 98)).len;\n",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    let u = compile_dot("ddc_tcb_trace_order", &tcb_src)?;
    let (pre, res) = (
        verify_compiled_trace_order(&u, false)?,
        verify_compiled_trace_order(&u, true)?,
    );
    assert!(pre.tier1_count > 0 && res.tier1_count > 0);
    let mut bad = u.trace_order_cert.clone().ok_or("no cert")?;
    bad.module_alpha_hash.0[0] ^= 1;
    let rmod = &u.residual().ok_or("no res")?.residual_module;
    assert!(verify_trace_order_cert(rmod, &bad, &u.interner).is_err());
    let tc = [res.tier1_count, res.tier2_count, res.tier3_count];
    let audit = (
        pre.cert_digest.to_hex(),
        res.cert_digest.to_hex(),
        tc,
        res.grade == Grade::Proved,
    );
    Ok((u, audit))
}

pub(crate) fn eval_tcb_json(
    digs: [&str; 9],
    nums: [usize; 10],
    p: bool,
) -> Result<JsonVal, Box<dyn Error>> {
    let [s1a, s1b, s2l, alen, t1, t2, t3, pt, rt, cp] = nums;
    let [d0, d1, d2, d3, d4, d5, d6, d7, d8] = digs.map(|s| bytes_lit(s.as_bytes()));
    let ddc_src = read_rel("zed/bootstrap/ddc.zed")?;
    let prog = format!(
        "{ddc_src}\nmain() -> Utf8String = ddc_render_tcb_json(ddc_verify_report(\
         DdcStageBuild(path_id: 1, ok: true, stage1_digest_hex: {d0}, stage2_digest_hex: {d2}, stage1_bytes: {s1a}, stage2_bytes: {s2l}, artifact_digest_hex: {d4}, artifact_len: {alen}),\
         DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: {d1}, stage2_digest_hex: {d3}, stage1_bytes: {s1b}, stage2_bytes: {s2l}, artifact_digest_hex: {d5}, artifact_len: {alen}),\
         true, DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: {s2l}, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0),\
         DdcTcbScope(tcb_crate_count: 8, lean_trust_level: 0, lean_axioms_clean: true, trace_order_ok: true, trace_order_grade_proved: {p}, trace_order_tier1: {t1}, trace_order_tier2: {t2}, trace_order_tier3: {t3}, trace_order_pre_digest: {d6}, trace_order_res_digest: {d7}, elf_audit_code: 0, pt_load_count: {pt}, rwx_segments: 0, text_writable: false, tcb_routines_verified: {rt}, corpus_total: 31, corpus_passed: {cp}, corpus_units: 39, corpus_digest_hex: {d8}, assumed_waivers: 0)));\n",
    );
    let u = compile_dot("ddc_tcb_json", &prog)?;
    let r = u.residual().ok_or("no res")?;
    let cfg = RunConfig::default();
    let run = run_zir_jit(
        &r.residual_module,
        &r.residual_rc_plan,
        u.atoms,
        &u.interner,
        &cfg,
        None,
    )?;
    assert_eq!(run.live_objects, 0);
    parse_stage_json(&run.canonical)
}

fn verify_ddc_json_verdicts(d: [&str; 9], tr: (&str, &str), n: [usize; 10], p: bool) -> TestRes {
    let ok = eval_tcb_json(d, n, p)?;
    assert!(jfield(&ok, "schema")? == &JsonVal::Str("zed.tcb.ddc.v1".into()));
    assert!(jfield(&ok, "ok")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "stage1_diverse")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "ddc_equal")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "trojan_detected")? == &JsonVal::Bool(false));
    assert!(jfield(jfield(&ok, "scope")?, "tcb_crate_count")? == &JsonVal::Int(8));
    assert!(jfield(jfield(&ok, "premises")?, "assumed_waivers")? == &JsonVal::Int(0));
    let mut td = d;
    (td[2], td[4]) = tr;
    let tj = eval_tcb_json(td, n, p)?;
    assert!(jfield(&tj, "error_code")? == &JsonVal::Int(4));
    assert!(jfield(jfield(&tj, "ddc")?, "trojan_detected")? == &JsonVal::Bool(true));
    Ok(())
}

#[test]
fn r8_ddc_real_diverse_double_compiling_trojan_and_postlink_audit() -> TestRes {
    // 1. Build TWO genuinely diverse host `stage1` binaries from the exact same pure-Zed source:
    //    - Path A: MiddleEndLevel::Release + OptLevel::Speed + proof_opts=true + LLVM lld
    //    - Path B: MiddleEndLevel::Off     + OptLevel::Fast  + proof_opts=false + system GNU ld
    let s1_a = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let s1_b = ensure_native_stage1_exe(Stage1Config::DiverseOffSysLd)?;
    assert_ne!(
        s1_a.blake3, s1_b.blake3,
        "Wheeler DDC requires genuinely diverse stage1_a != stage1_b (BLAKE3)"
    );
    assert_ne!(
        s1_a.sha256, s1_b.sha256,
        "Wheeler DDC requires genuinely diverse stage1_a != stage1_b (SHA-256)"
    );
    assert_ne!(fs::read(&s1_a.path)?, fs::read(&s1_b.path)?);

    // 2. Run `stage1_a -> stage2_a` and `stage1_b -> stage2_b` hermetically in parallel from
    //    distinct directories under `env_clear() + PATH=/nonexistent + SOURCE_DATE_EPOCH=0`.
    let ws_a = stage_combined_workspace("ddc_path_a_long_dir")?;
    let ws_b = stage_combined_workspace("ddc_path_b_dir")?;
    let bin_a = TempDirGuard::new("ddc_bins_a")?;
    let bin_b = TempDirGuard::new("ddc_bins_b")?;
    let (res_a, res_b) = std::thread::scope(|s| {
        let ha = s.spawn(|| {
            self_compile_stage("ddc_a", &s1_a.path, ws_a.path(), bin_a.path(), "stage2_a")
                .map_err(|e| e.to_string())
        });
        let hb = s.spawn(|| {
            self_compile_stage("ddc_b", &s1_b.path, ws_b.path(), bin_b.path(), "stage2_b")
                .map_err(|e| e.to_string())
        });
        (
            ha.join().unwrap_or_else(|_| Err("ddc_a panic".into())),
            hb.join().unwrap_or_else(|_| Err("ddc_b panic".into())),
        )
    });
    let s2_a = res_a?;
    let s2_b = res_b?;

    // 3. PROVE BIT-FOR-BIT WHEELER DDC: `stage2_a.o == stage2_b.o` AND `stage2_a == stage2_b`!
    assert_eq!(
        fs::read(&s2_a.obj_path)?,
        fs::read(&s2_b.obj_path)?,
        "Wheeler DDC failed: stage2_a.o != stage2_b.o"
    );
    assert_eq!(
        fs::read(&s2_a.exe_path)?,
        fs::read(&s2_b.exe_path)?,
        "Wheeler DDC failed: stage2_a != stage2_b"
    );
    assert_eq!(s2_a.obj_sha256, s2_b.obj_sha256);
    assert_eq!(s2_a.exe_sha256, s2_b.exe_sha256);
    assert_eq!(s2_a.obj_blake3, s2_b.obj_blake3);
    assert_eq!(s2_a.exe_blake3, s2_b.exe_blake3);

    // 4. Verify live hardware + kernel parity of `stage2_a` across real programs.
    verify_stage2_hardware_and_kernel_parity(&s2_a.exe_path)?;

    // 5. Genuine self-reproducing Trusting-Trust trojan caught fail-closed by diverse `stage2_b`.
    let (htr, atr) = verify_real_trusting_trust_trojan(&s2_a)?;

    // 6. TraceOrderCert self-verification (`Grade::Proved`) + post-link ELF64/x86-64 audit.
    let (tcb_unit, (pre_h, res_h, [t1, t2, t3], toc_ok)) = verify_tcb_trace_order_cert()?;
    assert!(toc_ok);
    let (pt, rt) = verify_postlink_elf_and_tcb(&s2_a, &tcb_unit)?;

    // 7. Render & validate strict RFC-8259 `zed.tcb.ddc.v1` JSON over REAL DDC digests & sizes!
    let digs: [&str; 9] = [
        &s1_a.blake3,
        &s1_b.blake3,
        &s2_a.exe_blake3,
        &s2_b.exe_blake3,
        &s2_a.obj_blake3,
        &s2_b.obj_blake3,
        &pre_h,
        &res_h,
        &s2_a.exe_blake3,
    ];
    let nums = [
        s1_a.size_bytes,
        s1_b.size_bytes,
        s2_a.exe_len,
        s2_a.obj_len,
        t1,
        t2,
        t3,
        pt as usize,
        rt,
        31,
    ];
    verify_ddc_json_verdicts(digs, (&htr, &atr), nums, toc_ok)?;
    eprintln!(
        "[r8_ddc_audit] GENUINE WHEELER DDC PASS: stage1_a({} B, sha256={}) != stage1_b({} B, sha256={}) -> stage2_a==stage2_b(.o={} B sha256={}, elf={} B sha256={}, blake3={}, a={:.2}s, b={:.2}s), TOC(T1={t1}), TCB_routines={rt}",
        s1_a.size_bytes,
        s1_a.sha256,
        s1_b.size_bytes,
        s1_b.sha256,
        s2_a.obj_len,
        s2_a.obj_sha256,
        s2_a.exe_len,
        s2_a.exe_sha256,
        s2_a.exe_blake3,
        s2_a.elapsed_secs,
        s2_b.elapsed_secs,
    );
    Ok(())
}
