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
