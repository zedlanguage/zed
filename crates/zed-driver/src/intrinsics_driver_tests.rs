//! Unit tests for `intrinsics_driver` error and differential-oracle paths.

#![forbid(unsafe_code)]

use super::*;
use crate::compile_source;
use zed_zir::{ConstVal, FuncId, IntrinsicId, IntrinsicTag};

fn bump_int(m: &mut ZirModule) {
    for (_, cv) in m.consts.iter_enumerated_mut() {
        *cv = ConstVal::Int(99i64.into());
    }
}

fn corrupt_res(u: &mut CompiledUnit) {
    u.staged.residual.iter_mut().for_each(|r| {
        r.residual_module.entry = Some(FuncId(999));
        r.residual_module.intrinsics.push(IntrinsicTag {
            func: FuncId(999),
            id: IntrinsicId::BitPopcount,
        });
    });
}

#[test]
fn aot_elf_and_eval_error_paths() {
    assert!(matches!(rt_err("boom"), DriverError::Runtime(_)));
    for p in [
        "/nonexistent/zed_no_elf",
        "Cargo.toml",
        "/bin/false",
        "/bin/true",
    ] {
        assert!(verify_aot_elf(Path::new(p), "1").is_err());
    }
    assert!(exec_aot_with_tier_mask(Path::new("/nonexistent/zed_no_bin"), None).is_err());
    let (src, cfg) = ("main() -> int = 1;\n", CompileConfig::default());
    let chk = |s: &str, f: fn(&mut CompiledUnit)| {
        assert!(
            compile_source("e.zed", s, cfg)
                .and_then(|mut u| {
                    f(&mut u);
                    eval_kernel_and_jits(&mut u)
                })
                .is_err()
        );
    };
    chk("main() -> int = bogus;\n", |_| {});
    chk(src, |u| u.staged.elaborated = None);
    chk(src, |u| u.staged.residual = None);
    chk(src, |u| {
        u.staged
            .residual
            .iter_mut()
            .for_each(|r| bump_int(&mut r.residual_module));
    });
    chk(src, |u| {
        u.staged
            .elaborated
            .iter_mut()
            .for_each(|e| bump_int(&mut e.module));
    });
}

#[test]
fn tier_parity_and_stage_error_paths() {
    let (src, cfg) = ("main() -> int = 1;\n", CompileConfig::default());
    let mut unsup = CpuTierSpec::baseline(TargetArch::X86_64);
    unsup.req_mask = u64::MAX;
    let tiers = [unsup, CpuTierSpec::baseline(TargetArch::X86_64)];
    let (rc, t, f) = (
        RunConfig::default(),
        Path::new("/bin/true"),
        Path::new("/bin/false"),
    );
    assert!(
        compile_source("nm.zed", "foo() -> int = 1;\n", cfg)
            .and_then(|u| verify_tier_parity_entries(&u, &tiers, &rc, t, "1"))
            .is_err()
    );
    assert!(
        compile_source("ok.zed", src, cfg)
            .and_then(|mut u| {
                assert!(verify_tier_parity_entries(&u, &tiers, &rc, f, "1").is_err());
                assert!(verify_tier_parity_entries(&u, &tiers, &rc, t, "WRONG").is_err());
                assert!(verify_tier_parity_entries(&u, &tiers, &rc, t, "1").is_err());
                assert!(eval_kernel_and_jits(&mut u).is_ok());
                assert!(
                    stage_and_plan_tiers(
                        &mut u.staged,
                        &u.diagnostics,
                        &tiers[1..],
                        crate::MiddleEndLevel::Release,
                        &mut u.interner
                    )
                    .is_ok()
                );
                corrupt_res(&mut u);
                assert!(stage_unit_default_intrinsics(&mut u.staged).is_err());
                corrupt_res(&mut u);
                assert!(
                    stage_and_plan_tiers(
                        &mut u.staged,
                        &u.diagnostics,
                        &tiers[..1],
                        crate::MiddleEndLevel::Release,
                        &mut u.interner
                    )
                    .is_err()
                );
                corrupt_res(&mut u);
                let res = stage_and_plan_tiers(
                    &mut u.staged,
                    &u.diagnostics,
                    &tiers,
                    crate::MiddleEndLevel::Release,
                    &mut u.interner,
                );
                u.staged.residual = None;
                assert!(
                    stage_and_plan_tiers(
                        &mut u.staged,
                        &u.diagnostics,
                        &tiers,
                        crate::MiddleEndLevel::Release,
                        &mut u.interner
                    )
                    .is_ok()
                );
                res
            })
            .is_err()
    );
}

#[test]
fn public_tier_api_paths() {
    let cfg = CompileConfig::default();
    assert!(compile_source("pop_def.zed", "main() -> int = popcount(7);\n", cfg).is_ok());
    assert!(
        compile_source(
            "q_def.zed",
            "main() -> int = @equivalent if target::has_intrinsic(\"bit.popcount\") { 1 } else { 1 };\n",
            cfg,
        )
        .is_ok()
    );
    assert!(
        inspect_file_with_cpu_tiers(
            Path::new("/nonexistent/zed_no_file.zed"),
            &[],
            None,
            &InspectConfig::default(),
        )
        .is_err()
    );
    let bad_cfg = BuildConfig::new("/dev/null/z/out");
    assert!(build_aot_with_cpu_tiers("e1.zed", "main() -> int = bogus;\n", &[], &bad_cfg).is_err());
    assert!(build_aot_with_cpu_tiers("e2.zed", "main() -> int = 1;\n", &[], &bad_cfg).is_err());
    let dir = std::env::temp_dir().join(format!("zed_ti_drv_ut_{}", std::process::id()));
    assert!(
        verify_multi_tier_differential("e3.zed", "main() -> int = bogus;\n", &[], &dir).is_err()
    );
    assert!(verify_multi_tier_differential("e4.zed", "foo() -> int = 1;\n", &[], &dir).is_err());
    assert!(
        verify_multi_tier_differential(
            "e5.zed",
            "main() -> int = 1;\n",
            &[],
            Path::new("/dev/null/z_bad_dir"),
        )
        .is_err()
    );
    let multi = parse_cpu_tiers_flag("baseline,v3");
    assert!(multi.is_ok());
    if let Ok(ts) = multi {
        let rep =
            verify_multi_tier_differential("pop.zed", "main() -> int = popcount(7);\n", &ts, &dir);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(rep.is_ok());
    }
}

#[test]
fn slice_d_cov_final_closure_batch_d() -> Result<(), Box<dyn std::error::Error>> {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    let tmp = std::env::temp_dir().join(format!("zed_slice_d_d_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;

    // 1. pin_workflow: non-existent path exercises canonicalize unwrap_or_else closure.
    let missing_entry = tmp.join("no_such_dir/main.zed");
    assert!(crate::pin_workflow::pin_workspace(&missing_entry, false, false).is_err());

    // 2. agent_edit: parse_param_spec + write + atomic_write_file failure in ro dir.
    let (pn, pt) = crate::agent_edit::parse_param_spec("y: int")?;
    assert_eq!((pn.as_str(), pt.as_str()), ("y", "int"));
    let ro_dir = tmp.join("ro_edit");
    fs::create_dir_all(&ro_dir)?;
    let real_f = ro_dir.join("real.zed");
    let real_src = "f(x: int) -> int = x;\nmain() -> int = f(1);\n";
    fs::write(&real_f, real_src)?;
    let opts = crate::agent_edit::EditOptions {
        expect_hash: crate::agent_json::hash_source_hex(real_src),
        op: crate::agent_edit::EditOp::AddParam {
            func: "f".into(),
            param_name: "y".into(),
            param_type: "int".into(),
            default_expr: "0".into(),
        },
        dry_run: false,
        force: false,
    };
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
    assert!(crate::agent_edit::edit_file(&real_f, &opts).is_err());
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
    let _ = crate::agent_edit::edit_file(&real_f, &opts)?;

    // 3. format_tree: non-regular dir, invalid UTF-8, nonexistent path, unreadable dir.
    assert!(crate::format_tree::read_to_string_nofollow(&tmp).is_err());
    let bad_utf8 = tmp.join("bad_utf8.zed");
    fs::write(&bad_utf8, [0xffu8, 0xfe])?;
    assert!(crate::format_tree::read_to_string_nofollow(&bad_utf8).is_err());
    assert!(crate::format_tree::format_path(&tmp.join("does_not_exist"), true).is_err());
    let ft_dir = tmp.join("ft_cases");
    fs::create_dir_all(&ft_dir)?;
    let ft_clean = ft_dir.join("clean.zed");
    fs::write(&ft_clean, "f(x: int) -> int = x + 1;\n")?;
    let ft_messy = ft_dir.join("messy.zed");
    fs::write(&ft_messy, "f(x:int)->int=x+1;\n")?;
    let _ = crate::format_tree::format_path(&ft_clean, true)?;
    let _ = crate::format_tree::format_path(&ft_clean, false)?;
    let _ = crate::format_tree::format_path(&ft_messy, true)?;
    fs::set_permissions(&ft_dir, fs::Permissions::from_mode(0o555))?;
    let _ = crate::format_tree::format_path(&ft_messy, false)?;
    fs::set_permissions(&ft_dir, fs::Permissions::from_mode(0o755))?;
    let ft_unrd = ft_dir.join("unrd.zed");
    fs::write(&ft_unrd, "f(x: int) -> int = x;\n")?;
    fs::set_permissions(&ft_unrd, fs::Permissions::from_mode(0o000))?;
    let _ = crate::format_tree::format_path(&ft_unrd, true)?;
    fs::set_permissions(&ft_unrd, fs::Permissions::from_mode(0o644))?;
    let no_read = tmp.join("no_read_dir");
    fs::create_dir_all(&no_read)?;
    fs::set_permissions(&no_read, fs::Permissions::from_mode(0o000))?;
    assert!(crate::format_tree::discover_zed_files(&no_read).is_err());
    fs::set_permissions(&no_read, fs::Permissions::from_mode(0o755))?;

    // 4. workspace_atomic: ENOTDIR parent, unreadable dest in batch, rename onto dir.
    let reg_f = tmp.join("reg_file");
    fs::write(&reg_f, b"x")?;
    assert!(crate::workspace_atomic::atomic_write_file(&reg_f.join("sub/f.txt"), b"hi").is_err());
    let unrd = tmp.join("unrd.txt");
    let dst2 = tmp.join("dst2.txt");
    fs::write(&unrd, b"orig")?;
    fs::set_permissions(&unrd, fs::Permissions::from_mode(0o000))?;
    assert!(crate::workspace_atomic::atomic_write_batch(&[(&unrd, b"a"), (&dst2, b"b")]).is_err());
    fs::set_permissions(&unrd, fs::Permissions::from_mode(0o644))?;
    let ro_wa = tmp.join("ro_wa");
    fs::create_dir_all(&ro_wa)?;
    let ro_f = ro_wa.join("f.txt");
    fs::write(&ro_f, b"old")?;
    fs::set_permissions(&ro_wa, fs::Permissions::from_mode(0o555))?;
    assert!(
        crate::workspace_atomic::atomic_write_batch(&[(&ro_f, b"new"), (&dst2, b"b")]).is_err()
    );
    fs::set_permissions(&ro_wa, fs::Permissions::from_mode(0o755))?;
    assert!(crate::workspace_atomic::atomic_write_file(&tmp, b"dir_rename_err").is_err());

    // 5. zedi_cache: put keys then replace with directory (IoError) & oversized file (FrameTooLarge).
    let zdir = tmp.join("zcache");
    let cfg = crate::zedi_cache::ZediCacheConfig {
        root: zdir,
        no_cache: false,
        max_bytes: 1024 * 1024,
        max_entries: 64,
    };
    let mut cache = crate::zedi_cache::ZediDiskCache::open(cfg.clone())?;
    let summary = crate::zedi_codec::ZediSummary {
        unit_path: "u".into(),
        abi_tag: "v1".into(),
        interface_hash: zed_hash::Digest::from_bytes([3u8; 32]),
        body_hash: zed_hash::Digest::from_bytes([4u8; 32]),
        deps: vec![],
        s0_payload: b"ok".to_vec(),
        integrity_tag: zed_hash::Digest::ZERO,
    };
    let k_dir = zed_hash::Digest::from_bytes([1u8; 32]);
    let k_big = zed_hash::Digest::from_bytes([2u8; 32]);
    cache.put(k_dir, &summary)?;
    cache.put(k_big, &summary)?;
    let p_dir = cache.path_for(k_dir);
    fs::remove_file(&p_dir)?;
    fs::create_dir_all(&p_dir)?;
    assert!(matches!(
        cache.get(k_dir),
        crate::zedi_cache::ZediCacheLookup::Miss(_)
    ));
    let p_big = cache.path_for(k_big);
    let big_f = fs::OpenOptions::new().write(true).open(&p_big)?;
    big_f.set_len(crate::zedi_codec::ZEDI_MAX_FRAME_BYTES as u64 + 1)?;
    drop(big_f);
    assert!(matches!(
        cache.get(k_big),
        crate::zedi_cache::ZediCacheLookup::Miss(_)
    ));
    let k_ren = zed_hash::Digest::from_bytes([9u8; 32]);
    let p_ren = cache.path_for(k_ren);
    fs::create_dir_all(&p_ren)?;
    assert!(cache.put(k_ren, &summary).is_err());
    let _ = fs::remove_dir_all(&p_ren);
    let store_d = p_dir.parent().unwrap().to_path_buf();
    fs::set_permissions(&store_d, fs::Permissions::from_mode(0o555))?;
    assert!(cache.put(k_ren, &summary).is_err());
    fs::set_permissions(&store_d, fs::Permissions::from_mode(0o000))?;
    assert!(crate::zedi_cache::ZediDiskCache::open(cfg.clone()).is_err());
    fs::set_permissions(&store_d, fs::Permissions::from_mode(0o755))?;
    assert!(
        crate::zedi_cache::ZediDiskCache::open(crate::zedi_cache::ZediCacheConfig {
            root: reg_f.join("sub"),
            ..cfg
        })
        .is_err()
    );
    let _ = fs::remove_dir_all(&p_dir);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
