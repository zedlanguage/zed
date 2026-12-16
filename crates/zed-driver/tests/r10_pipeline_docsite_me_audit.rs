//! Adversarial correctness, security, and fail-closed regression suite covering
//! `pipeline_aot`, `doc_site`, and `middle_end`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::middle_end::pass_cert::{
    MiddleEndPassKind, certify_and_verify_middle_end_pass, module_structural_hash,
    verify_middle_end_pass_cert,
};
use zed_driver::middle_end::reactive_pass::build_default_wave_spec;
use zed_driver::middle_end::{
    EGraphPassConfig, MiddleEndLevel, egraph_pass_with_config, optimize_residual_with_certs,
};
use zed_driver::{
    BuildConfig, CompileConfig, DocSiteConfig, build_aot, build_doc_site,
    build_doc_site_from_workspace, compile_source, extract_doc_workspace,
};
use zed_num::Int;
use zed_zir::{
    ConstVal, DdgEdgeRank, FuncId, NodeKind, PrimOp, RegionId, ValueDdgRank, ValueId, VersionRank,
    ZirAdKind, ZirAdSite,
};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed-audit-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    let _ = fs::create_dir_all(&d);
    d
}

fn compile_ok(name: &str, src: &str) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let u = compile_source(name, src, CompileConfig::default())?;
    assert!(!u.has_errors(), "unexpected diags: {:?}", u.diagnostics);
    Ok(u)
}

fn mk_ad_site(func: FuncId) -> ZirAdSite {
    ZirAdSite {
        func,
        primal_func: func,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    }
}

#[test]
fn t01_pipeline_aot_rejects_empty_dir_and_symlink_outputs() -> TestRes {
    let base = tmp_dir("paot");
    let u = compile_ok("a.zed", "main() -> int = 42;\n")?;

    assert!(build_aot(&u, &BuildConfig::new("")).is_err());

    let existing_dir = base.join("dir_target");
    fs::create_dir_all(&existing_dir)?;
    assert!(build_aot(&u, &BuildConfig::new(&existing_dir)).is_err());

    #[cfg(unix)]
    {
        let victim = base.join("victim.txt");
        fs::write(&victim, b"DO_NOT_OVERWRITE")?;
        let sym_out = base.join("sym_bin");
        std::os::unix::fs::symlink(&victim, &sym_out)?;
        assert!(build_aot(&u, &BuildConfig::new(&sym_out)).is_err());
        assert_eq!(fs::read(&victim)?, b"DO_NOT_OVERWRITE");
    }

    let good = base.join("ok_bin");
    let out = build_aot(&u, &BuildConfig::new(&good))?;
    assert!(good.exists());
    assert!(out.binary.size_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn t02_doc_site_discover_rejects_symlinked_manifest() -> TestRes {
    let base = tmp_dir("doc_disc");
    let outside = base.join("outside_secret.txt");
    fs::write(&outside, "name = leaked_secret\n")?;
    let src_root = base.join("my_pkg");
    fs::create_dir_all(&src_root)?;
    fs::write(
        src_root.join("lib.zed"),
        "/// Doc.\nadd(a: int) -> int = a + 1;\n",
    )?;

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&outside, src_root.join("zed.manifest"))?;
        let ws = extract_doc_workspace(&src_root, DocSiteConfig::default())?;
        assert_eq!(ws.modules.len(), 1);
        assert_ne!(ws.modules[0].pkg, "leaked_secret");
        assert_eq!(ws.modules[0].pkg, "my_pkg");

        let ws_single = extract_doc_workspace(&src_root.join("lib.zed"), DocSiteConfig::default())?;
        assert_ne!(ws_single.modules[0].pkg, "leaked_secret");
    }

    let clean_root = base.join("clean_pkg");
    fs::create_dir_all(&clean_root)?;
    fs::write(clean_root.join("zed.manifest"), "name = trusted_pkg\n")?;
    fs::write(
        clean_root.join("lib.zed"),
        "/// Doc.\nid(x: int) -> int = x;\n",
    )?;
    let ws_clean = extract_doc_workspace(&clean_root, DocSiteConfig::default())?;
    assert_eq!(ws_clean.modules[0].pkg, "trusted_pkg");

    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn t03_doc_site_render_rejects_output_symlink_escapes() -> TestRes {
    let base = tmp_dir("doc_render");
    let src_root = base.join("pkg");
    fs::create_dir_all(&src_root)?;
    fs::write(src_root.join("zed.manifest"), "name = demo\n")?;
    fs::write(
        src_root.join("mod_a.zed"),
        "/// Mod.\nf(x: int) -> int = x;\n",
    )?;
    let ws = extract_doc_workspace(&src_root, DocSiteConfig::default())?;

    #[cfg(unix)]
    {
        let victim_dir = base.join("victim_dir");
        fs::create_dir_all(&victim_dir)?;
        let victim_file = base.join("victim.html");
        fs::write(&victim_file, "SAFE")?;

        let sym_root = base.join("sym_out");
        std::os::unix::fs::symlink(&victim_dir, &sym_root)?;
        assert!(build_doc_site_from_workspace(&ws, &sym_root, DocSiteConfig::default()).is_err());

        let out_a = base.join("out_a");
        fs::create_dir_all(&out_a)?;
        std::os::unix::fs::symlink(&victim_dir, out_a.join("assets"))?;
        assert!(build_doc_site_from_workspace(&ws, &out_a, DocSiteConfig::default()).is_err());
        assert!(!victim_dir.join("style.css").exists());

        let out_b = base.join("out_b");
        fs::create_dir_all(&out_b)?;
        std::os::unix::fs::symlink(&victim_file, out_b.join("index.html"))?;
        assert!(build_doc_site_from_workspace(&ws, &out_b, DocSiteConfig::default()).is_err());
        assert_eq!(fs::read_to_string(&victim_file)?, "SAFE");

        let out_c = base.join("out_c");
        fs::create_dir_all(out_c.join("modules"))?;
        std::os::unix::fs::symlink(&victim_dir, out_c.join("modules").join("demo"))?;
        assert!(build_doc_site_from_workspace(&ws, &out_c, DocSiteConfig::default()).is_err());
        assert!(!victim_dir.join("mod_a.html").exists());
    }

    let out_file = base.join("out_file");
    fs::create_dir_all(&out_file)?;
    fs::write(out_file.join("assets"), "not_a_dir")?;
    assert!(build_doc_site(&src_root, &out_file, DocSiteConfig::default()).is_err());

    let out_ok = base.join("out_ok");
    let rep = build_doc_site(&src_root, &out_ok, DocSiteConfig::default())?;
    assert!(out_ok.join("index.html").exists());
    assert_eq!(rep.modules, 1);

    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn t04_pass_cert_fail_closed_on_ddg_plus_structural_and_tamper() -> TestRes {
    let u = compile_ok("pc.zed", "main(x: int) -> int = x + 1;\n")?;
    let base_mod = u
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let cert =
        certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, &base_mod, &base_mod, 0)?;

    let mut tampered_op = base_mod.clone();
    let mut swapped = false;
    for (_, n) in tampered_op.nodes.iter_enumerated_mut() {
        if let NodeKind::Prim(PrimOp::Add) = n.kind {
            n.kind = NodeKind::Prim(PrimOp::Sub);
            swapped = true;
        }
    }
    assert!(swapped);
    assert_ne!(
        module_structural_hash(&base_mod),
        module_structural_hash(&tampered_op)
    );
    assert!(verify_middle_end_pass_cert(&cert, &base_mod, &tampered_op).is_err());

    let mut tampered_const = base_mod.clone();
    for (_, c) in tampered_const.consts.iter_enumerated_mut() {
        if let ConstVal::Int(v) = c {
            *v = Int::from(999);
        }
    }
    assert_ne!(
        module_structural_hash(&base_mod),
        module_structural_hash(&tampered_const)
    );
    let mut tampered_cs = base_mod.clone();
    tampered_cs.cryptosafe_funcs.push(FuncId(0));
    assert_ne!(
        module_structural_hash(&base_mod),
        module_structural_hash(&tampered_cs)
    );

    let bad_ddg = ValueDdgRank {
        value: ValueId(0),
        source: Some(ValueId(0)),
        edge_rank: DdgEdgeRank::Tier3WaveDelay {
            delta_scope: 0,
            min_delay: 0,
        },
        version_rank: VersionRank::new(0, 0),
    };
    let mut broken = base_mod.clone();
    broken.ddg_ranks.push(bad_ddg);
    if let Some(f0) = broken.funcs.get_mut(FuncId(0)) {
        f0.body = RegionId(999_999);
    }
    assert!(
        certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, &base_mod, &broken, 1)
            .is_err()
    );

    let mut ddg_only = base_mod.clone();
    ddg_only.ddg_ranks.push(bad_ddg);
    assert!(
        certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, &base_mod, &ddg_only, 0)
            .is_ok()
    );
    Ok(())
}

#[test]
fn t05_middle_end_cryptosafe_ad_opt_fuel_cycle_and_subdag_budget() -> TestRes {
    let u_cs = compile_ok("cs.zed", "@cryptosafe\nmain(x: int) -> int = x * 1;\n")?;
    let mut m_cs = u_cs
        .residual()
        .ok_or("missing res")?
        .residual_module
        .clone();
    m_cs.ad_sites.push(mk_ad_site(FuncId(0)));
    let out_cs = optimize_residual_with_certs(&m_cs, &u_cs.interner, MiddleEndLevel::Release)?;
    assert_eq!(out_cs.report.skipped, Some("cryptosafe_funcs"));
    assert!(!out_cs.report.applied);
    assert_eq!(out_cs.report.ad_nodes_eliminated, 0);
    assert_eq!(out_cs.report.cert_steps, 0);

    let u_mix = compile_ok(
        "mix.zed",
        "@cryptosafe\nsecret(x: int) -> int = x * 1;\nmain(x: int) -> int = secret(x);\n",
    )?;
    let mut m_mix = u_mix
        .residual()
        .ok_or("missing res")?
        .residual_module
        .clone();
    m_mix.ad_sites.push(mk_ad_site(FuncId(1)));
    let out_mix = optimize_residual_with_certs(&m_mix, &u_mix.interner, MiddleEndLevel::Release)?;
    assert_eq!(out_mix.report.ad_nodes_eliminated, 0);

    let u_fuel = compile_source(
        "fuel.zed",
        "leaf(x: int) -> int = x + 1;\n\
         @fuel(10)\n\
         main(n: int) -> int | #fuelExhausted = if n <= 0 { leaf(n) } else { main(n - 1) };\n",
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(!u_fuel.has_errors());
    let has_apply = u_fuel
        .residual()
        .ok_or("missing res")?
        .residual_module
        .nodes
        .values()
        .any(|n| matches!(n.kind, NodeKind::Apply { .. }));
    assert!(has_apply, "@fuel module must preserve Apply call sites");

    let mut m_cyc = u_cs
        .residual()
        .ok_or("missing res")?
        .residual_module
        .clone();
    let f0_body = m_cyc.funcs.get(FuncId(0)).ok_or("missing f0")?.body;
    if let Some((_, n)) = m_cyc.nodes.iter_enumerated_mut().next() {
        n.kind = NodeKind::Theta { body: f0_body };
    }
    let spec = build_default_wave_spec(&m_cyc);
    assert!(!spec.secret_nodes.is_empty());

    let u_sd = compile_ok(
        "sd.zed",
        "main(x: int) -> int = if x > 0 { (x + 0) * 1 + (x + 0) } else { x };\n",
    )?;
    let m_sd = &u_sd.residual().ok_or("missing res")?.residual_module;
    let mut eg_cfg = EGraphPassConfig::default();
    eg_cfg.converge.limits.max_rebuild_steps = 1;
    eg_cfg.converge.limits.max_nodes = 4;
    let eg_res = egraph_pass_with_config(m_sd, &u_sd.interner, &eg_cfg);
    assert!(
        eg_res.is_ok(),
        "rebuild budget cap must skip cleanly: {eg_res:?}"
    );
    Ok(())
}

#[test]
fn pass_cert_rejects_entry_count_before_hash_and_digest_tampering() -> TestRes {
    let u = compile_source(
        "pc_tamper.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
    )?;
    let base = u
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let cert = certify_and_verify_middle_end_pass(MiddleEndPassKind::AdOpt, &base, &base, 0)?;

    let mut wrong_entry = base.clone();
    wrong_entry.entry = None;
    let err_entry = verify_middle_end_pass_cert(&cert, &base, &wrong_entry)
        .err()
        .ok_or("expected error")?;
    assert!(err_entry.to_string().contains("entry point"), "{err_entry}");

    let mut bad_count = cert.clone();
    bad_count.after_funcs = base.funcs.len() + 1;
    let err_cnt = verify_middle_end_pass_cert(&bad_count, &base, &base)
        .err()
        .ok_or("expected error")?;
    assert!(err_cnt.to_string().contains("function count"), "{err_cnt}");

    let mut bad_before = cert.clone();
    bad_before.before_hash = zed_hash::Digest::ZERO;
    let err_bh = verify_middle_end_pass_cert(&bad_before, &base, &base)
        .err()
        .ok_or("expected error")?;
    assert!(
        err_bh.to_string().contains("before-module hash"),
        "{err_bh}"
    );

    let mut bad_digest = cert.clone();
    bad_digest.digest = zed_hash::Digest::ZERO;
    let err_dg = verify_middle_end_pass_cert(&bad_digest, &base, &base)
        .err()
        .ok_or("expected error")?;
    assert!(err_dg.to_string().contains("digest tamper"), "{err_dg}");
    Ok(())
}

#[test]
fn middle_end_release_contify_scc_and_doc_site_discover_edge_cases() -> TestRes {
    let scc_src = "\
even(n: int) -> int = if n <= 0 then 1 else odd(n - 1);
odd(n: int) -> int = if n <= 0 then 0 else even(n - 1);
main() -> int = even(10);
";
    let u = compile_source(
        "scc_cov.zed",
        scc_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    let scc_mod = &u
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module;
    let _ = optimize_residual_with_certs(scc_mod, &u.interner, MiddleEndLevel::Release)?;

    let root = tmp_dir("discover-edge");
    let out = tmp_dir("discover-edge-out");
    fs::create_dir_all(root.join(".hidden"))?;
    fs::write(
        root.join(".hidden").join("skip.zed"),
        "skip() -> int = 0;\n",
    )?;
    fs::write(root.join("README.txt"), "ignored\n")?;
    fs::write(
        root.join("src.zed"),
        "/// Main entry.\nmain() -> int = 1;\n",
    )?;
    let res = build_doc_site(&root, &out, DocSiteConfig::default())?;
    assert_eq!(res.modules, 1);
    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&out);
    Ok(())
}

#[test]
fn t08_discover_special_file_and_aot_overwrite_plus_readonly_dir() -> TestRes {
    let out = tmp_dir("discover-devnull-out");
    #[cfg(unix)]
    {
        let devnull = std::path::Path::new("/dev/null");
        if devnull.exists() {
            assert!(build_doc_site(devnull, &out, DocSiteConfig::default()).is_err());
        }
    }
    let _ = fs::remove_dir_all(&out);

    let aot_dir = tmp_dir("aot-cov-edges");
    fs::create_dir_all(&aot_dir)?;
    let u = compile_source(
        "aot_ovw.zed",
        "main() -> int = 7;\n",
        CompileConfig::default(),
    )?;
    let existing = aot_dir.join("out_bin");
    fs::write(&existing, b"old-binary")?;
    let _ = build_aot(&u, &BuildConfig::new(&existing))?;
    assert!(existing.exists());

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let ro_dir = aot_dir.join("ro_dir");
        fs::create_dir_all(&ro_dir)?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
        let ro_res = build_aot(&u, &BuildConfig::new(ro_dir.join("blocked_bin")));
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
        assert!(ro_res.is_err());
    }
    let bare = std::path::PathBuf::from(format!("zed_bare_aot_cov_{}", std::process::id()));
    let _ = fs::remove_file(&bare);
    let _ = build_aot(&u, &BuildConfig::new(&bare))?;
    assert!(bare.exists());
    let _ = fs::remove_file(&bare);

    let blocker = aot_dir.join("blocker_file");
    fs::write(&blocker, b"x")?;
    assert!(build_aot(&u, &BuildConfig::new(blocker.join("out_bin"))).is_err());

    let _ = fs::remove_dir_all(&aot_dir);
    Ok(())
}
