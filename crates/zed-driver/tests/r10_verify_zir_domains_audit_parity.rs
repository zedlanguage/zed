//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `0` compiler symbols, and `live_objects == 0` audit for:
//! 1. `zed/selfhost/domains/{congruence, interval_ops, interval_bits}` negative-exp & shift fixes.
//! 2. `zed/selfhost/verify/contify_scc_check.zed` `#parFork` region-tree scan + metadata/non-SCC preservation.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use std::error::Error;
use std::fs;

use corpus::{Oracle, bytes_val, wrap_glue};
use helpers::{StagedWorkspace, TestRes, selfhost_dir, zed_files};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccGroupCert, ContifySccKind, compute_contify_scc_cert_digest,
    verify_contify_scc_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParForkEmitSpec,
    ParamSpec, RegionKind, WorkQuantum, ZirModule, ZirType, alpha_hash_module, encode_binary,
};

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn run_4way_on_staged(ws: &StagedWorkspace, tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let entry = ws.write_entry("main.zed", entry_src)?;
    let pkg = load_workspace_from_file(&entry, &PackageConfig::default())?;
    let linked = link_workspace_to_source(&pkg);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected);
    assert_eq!(jit_out.live_objects, 0, "{tag}: Perceus RC leak");

    let bin_path = ws.root.join("audit_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(elf.debug_bytes, 0);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    Ok(())
}

/// Verifies `cong_pow`, `pow_interval`, `cong_shl`/`shr`/`bit_and_pow2_mask`, and `iv_shl`/`shr`
/// edge cases (negative exponents, negative shifts, `> 65535` shifts, zero, and valid positive).
#[test]
fn selfhost_domains_neg_exp_and_shift_bounds_4way_parity() -> TestRes {
    let ws = StagedWorkspace::new("domains-audit")?;
    let sh = selfhost_dir();
    for src in zed_files(&sh.join("domains"))? {
        let dst = ws.root.join(src.strip_prefix(&sh)?);
        fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
        fs::copy(&src, &dst)?;
    }
    let src = r#"import domains.congruence.{
  Congruence, cong_bit_and_pow2_mask, cong_is_top, cong_new, cong_pow, cong_shl, cong_shr,
};
import domains.interval_bits.{iv_shl, iv_shr};
import domains.interval_ops.{pow_interval};
import domains.interval.{Bound, Interval, iv_closed, iv_is_top};

check_domains() -> int {
  c24 = cong_new(4, 2);
  ok1 = if cong_is_top(cong_pow(c24, -1)) && cong_is_top(cong_pow(c24, -3)) then 1 else 0;
  p2 = cong_pow(c24, 2);
  ok2 = if p2.modulus == 4 && p2.residue == 0 then 1 else 0;
  ok3 = if cong_is_top(cong_shl(c24, -1)) && cong_is_top(cong_shl(c24, 70000)) then 1 else 0;
  ok4 = if cong_is_top(cong_shr(c24, -2)) && cong_is_top(cong_shr(c24, 70000)) then 1 else 0;
  ok5 = if cong_is_top(cong_bit_and_pow2_mask(c24, -1))
    && cong_is_top(cong_bit_and_pow2_mask(c24, 70000)) then 1 else 0;
  m0 = cong_bit_and_pow2_mask(c24, 0);
  ok6 = if cong_shl(c24, 0).modulus == 4 && m0.modulus == 0 && m0.residue == 0 then 1 else 0;
  iv = iv_closed(#finite(v: 2), #finite(v: 5));
  ok7 = if iv_is_top(pow_interval(iv, -1)) && iv_is_top(pow_interval(iv, -2)) then 1 else 0;
  ok8 = if iv_is_top(iv_shl(iv, -1)) && iv_is_top(iv_shl(iv, 70000)) then 1 else 0;
  ok9 = if iv_is_top(iv_shr(iv, -1)) && iv_is_top(iv_shr(iv, 70000)) then 1 else 0;
  ok10 = match iv_shl(iv, 2) {
    #range(#finite(lo), #finite(hi)) -> if lo == 8 && hi == 20 then 1 else 0,
    _ -> 0,
  };
  ok1 + ok2 + ok3 + ok4 + ok5 + ok6 + ok7 + ok8 + ok9 + ok10
}

main() -> int = check_domains();
"#;
    run_4way_on_staged(&ws, "domains_audit_4way", src, "10")
}

type SccParityCases = (ZirModule, ZirModule, ZirModule, FuncId, FuncId, FuncId);

fn build_scc_cases(interner: &mut Interner) -> Result<SccParityCases, Box<dyn Error>> {
    let f0_s = interner.intern("even");
    let f1_s = interner.intern("odd");
    let h_s = interner.intern("helper");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    let (fh, rh, ph) = b.begin_function(h_s, &ps, true, sp())?;
    b.set_entry(f0);
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(f1), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(r0, cond, &[p0[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;
    let (_, call0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call0)?;
    b.set_region_results(rh, &[ph[0]])?;
    let mut before = b.finish();
    before.cryptosafe_funcs.push(fh);

    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (_af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    let (afh, arh, aph) = a.begin_function(h_s, &ps, true, sp())?;
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    a.set_region_results(tb, &[stop, tb_ps[0]])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &th_out)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    a.set_region_results(arh, &[aph[0]])?;
    let mut after_ok = a.finish();
    after_ok.cryptosafe_funcs.push(afh);

    let mut ap = ModuleBuilder::new();
    let (pf0, pr0, pp0) = ap.begin_function(f0_s, &ps, true, sp())?;
    let (pf1, pr1, pp1) = ap.begin_function(f1_s, &ps, true, sp())?;
    let (pfh, prh, pph) = ap.begin_function(h_s, &ps, true, sp())?;
    ap.set_entry(pf0);
    let (ptb, ptb_ps) = ap.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, pstop) = ap.emit_const(ptb, ConstVal::Bool(false), f_bool(), sp())?;
    let (pb0, pb0_ps) = ap.create_region(RegionKind::ParForkBranch, &p_anon)?;
    ap.set_region_results(pb0, &[pb0_ps[0]])?;
    let (pb1, pb1_ps) = ap.create_region(RegionKind::ParForkBranch, &p_anon)?;
    let (_, hidden_call) = ap.emit_apply(
        pb1,
        ApplyTarget::Direct(pf1),
        &[pb1_ps[0]],
        &[f_int()],
        sp(),
    )?;
    ap.set_region_results(pb1, &hidden_call)?;
    let (_, pf_outs) = ap.emit_par_fork(
        ptb,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ptb_ps[0]],
            branches: &[pb0, pb1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[f_int(), f_int()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    ap.set_region_results(ptb, &[pstop, pf_outs[0]])?;
    let (_, pth_out) = ap.emit_theta(pr0, ptb, &[pp0[0]], &[f_int()], sp())?;
    ap.set_region_results(pr0, &pth_out)?;
    ap.set_region_results(pr1, &[pp1[0]])?;
    ap.set_region_results(prh, &[pph[0]])?;
    let mut after_par_fork = ap.finish();
    after_par_fork.cryptosafe_funcs.push(pfh);

    Ok((before, after_ok, after_par_fork, f0, f1, fh))
}

/// Verifies Rust `<->` selfhost parity for `contify_scc_check`:
/// valid pass, hidden `#parFork` intra-SCC `Apply`, tampered `entry`, stripped `cryptosafe_funcs`,
/// and mutated non-SCC `exported` flag across all 4 engines + stripped AOT ELF `< 1 MB`.
#[test]
fn selfhost_contify_scc_par_fork_and_metadata_4way_parity() -> TestRes {
    let mut interner = Interner::new();
    let (before, after_ok, after_pf, f0, f1, fh) = build_scc_cases(&mut interner)?;
    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };

    let check_rust = |aft: &ZirModule| -> Result<bool, Box<dyn Error>> {
        let bd = alpha_hash_module(&before, &interner)?;
        let ad = alpha_hash_module(aft, &interner)?;
        let cd = compute_contify_scc_cert_digest(bd, ad, std::slice::from_ref(&grp));
        let cert = ContifySccCert {
            before_digest: bd,
            after_digest: ad,
            groups: vec![grp.clone()],
            cert_digest: cd,
        };
        Ok(verify_contify_scc_cert(&before, aft, &cert, &interner).is_ok())
    };

    let mut after_bad_entry = after_ok.clone();
    after_bad_entry.entry = Some(fh);
    let mut after_bad_crypto = after_ok.clone();
    after_bad_crypto.cryptosafe_funcs.clear();
    let mut after_bad_export = after_ok.clone();
    if let Some(fd) = after_bad_export.funcs.get_mut(fh) {
        fd.exported = false;
    }

    assert!(check_rust(&after_ok)?);
    assert!(!check_rust(&after_pf)?);
    assert!(!check_rust(&after_bad_entry)?);
    assert!(!check_rust(&after_bad_crypto)?);
    assert!(!check_rust(&after_bad_export)?);

    let b_bin = encode_binary(&before, &interner)?;
    let a_ok_bin = encode_binary(&after_ok, &interner)?;
    let a_pf_bin = encode_binary(&after_pf, &interner)?;
    let a_ent_bin = encode_binary(&after_bad_entry, &interner)?;
    let a_cry_bin = encode_binary(&after_bad_crypto, &interner)?;
    let a_exp_bin = encode_binary(&after_bad_export, &interner)?;

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import verify.contify_scc_check.{\n\
           ContifySccCert, ContifySccGroupCert, compute_contify_scc_cert_digest,\n\
           verify_contify_scc_cert,\n\
         };\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.hash.{alpha_hash_module};\n",
        r#"
probe_scc(b_raw: [int], a_raw: [int], a_cs: [int]) -> Utf8String =
  match decode_binary(b_raw, interner_new()) {
    #err(_) -> "b_err",
    bfx -> match decode_binary(a_raw, interner_new()) {
      #err(_) -> "a_err",
      afx -> {
        bm = bfx[1] with { cryptosafe_funcs = [2] };
        am = afx[1] with { cryptosafe_funcs = a_cs };
        match alpha_hash_module(bm, bfx[0]) {
          #err(_) -> "bh_err",
          bd -> match alpha_hash_module(am, afx[0]) {
            #err(_) -> "ah_err",
            ad -> {
              g = ContifySccGroupCert(
                kind: #stateMachine,
                entry_func: 0,
                fused_func: 0,
                members: [0, 1],
                shared_slot_count: 1,
                result_count: 1,
              );
              cd = compute_contify_scc_cert_digest(bd, ad, [g]);
              cert = ContifySccCert(
                before_digest: bd,
                after_digest: ad,
                groups: [g],
                cert_digest: cd,
              );
              match verify_contify_scc_cert(bm, am, cert, bfx[0]) {
                #ok(_) -> "ok",
                #err(_) -> "err",
              }
            },
          },
        }
      },
    },
  };
"#,
    );
    let cs_ok = bytes_val(&[2]);
    let cs_empty = bytes_val(&[]);
    let oracle = Oracle::compile("contify_scc_audit_parity", &glue, &["probe_scc"])?;
    assert_eq!(
        oracle.call_str(
            "probe_scc",
            &[bytes_val(&b_bin), bytes_val(&a_ok_bin), cs_ok.clone()]
        )?,
        "ok"
    );
    assert_eq!(
        oracle.call_str(
            "probe_scc",
            &[bytes_val(&b_bin), bytes_val(&a_pf_bin), cs_ok.clone()]
        )?,
        "err"
    );
    assert_eq!(
        oracle.call_str(
            "probe_scc",
            &[bytes_val(&b_bin), bytes_val(&a_ent_bin), cs_ok.clone()]
        )?,
        "err"
    );
    assert_eq!(
        oracle.call_str(
            "probe_scc",
            &[bytes_val(&b_bin), bytes_val(&a_cry_bin), cs_empty]
        )?,
        "err"
    );
    assert_eq!(
        oracle.call_str(
            "probe_scc",
            &[bytes_val(&b_bin), bytes_val(&a_exp_bin), cs_ok]
        )?,
        "err"
    );
    Ok(())
}
