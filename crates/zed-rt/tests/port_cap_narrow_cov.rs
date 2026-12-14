//! Exhaustive branch, error-path, short-circuit, and intersection coverage
//! for `zed_rt::PortCaps` (`crates/zed-rt/src/port_cap/narrow.rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::net::{Ipv4Addr, SocketAddr};

use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{PortCaps, PortError};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn port_caps_builders_flag_checks_and_all_boolean_intersections() -> TestRes {
    let all_true = PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .with_pmu(true)
        .with_signal(true);
    let all_false = PortCaps::stdio()
        .with_stdin(false)
        .with_stdout(false)
        .with_stderr(false)
        .with_clock(false)
        .with_log(false)
        .with_pmu(false)
        .with_signal(false);

    assert!(all_true.check_log().is_ok());
    assert!(all_true.check_pmu().is_ok());
    assert!(all_true.check_signal().is_ok());
    assert!(all_false.check_log().is_err());
    assert!(all_false.check_pmu().is_err());
    assert!(all_false.check_signal().is_err());

    // Exercise (true, true), (true, false), and (false, true) across all 7 boolean axes.
    let tt = all_true.intersect(&all_true);
    assert!(tt.stdin && tt.stdout && tt.stderr && tt.clock && tt.log && tt.pmu && tt.signal);
    let tf = all_true.intersect(&all_false);
    assert!(!tf.stdin && !tf.stdout && !tf.stderr && !tf.clock && !tf.log && !tf.pmu && !tf.signal);
    let ft = all_false.intersect(&all_true);
    assert!(!ft.stdin && !ft.stdout && !ft.stderr && !ft.clock && !ft.log && !ft.pmu && !ft.signal);
    Ok(())
}

#[test]
fn port_caps_path_coverage_empty_target_root_dot_and_prefix_walks() -> TestRes {
    // Raw empty-string grant in `pub read_paths` hits `target.is_empty()` inside `intersect_path_sets`.
    let mut raw_empty_a = PortCaps::deny_all();
    raw_empty_a.read_paths.insert(String::new());
    let mut raw_empty_b = PortCaps::deny_all();
    raw_empty_b.read_paths.insert(String::new());
    raw_empty_b.read_paths.insert(".".to_owned());
    let empty_narrow = raw_empty_a.intersect(&raw_empty_b);
    assert!(empty_narrow.read_paths.is_empty());
    assert!(raw_empty_a.check_read_path("/etc/hosts").is_err());
    assert!(raw_empty_a.check_read_path("rel/item").is_err());

    // Absolute exact match, `/` root grant, multi-level prefix hit, and `slash == 0` break miss.
    let abs_caps = PortCaps::deny_all()
        .allow_read("/srv/data")?
        .allow_write("/")?;
    assert_eq!(abs_caps.check_read_path("/srv/data")?, "/srv/data");
    assert_eq!(
        abs_caps.check_read_path("/srv/data/a/b/c")?,
        "/srv/data/a/b/c"
    );
    assert!(abs_caps.check_read_path("/other/x/y").is_err());
    assert!(abs_caps.check_read_path("/single").is_err());
    assert_eq!(abs_caps.check_write_path("/any/abs/path")?, "/any/abs/path");
    assert!(abs_caps.check_write_path("rel/not/abs").is_err());

    // Relative `.` wildcard vs specific relative prefix walk vs multi-segment relative miss.
    let dot_caps = PortCaps::deny_all().allow_read(".")?;
    assert_eq!(
        dot_caps.check_read_path("pkg/src/lib.zed")?,
        "pkg/src/lib.zed"
    );
    assert!(dot_caps.check_read_path("/abs/denied").is_err());

    let rel_caps = PortCaps::deny_all().allow_read("pkg/src")?;
    assert_eq!(rel_caps.check_read_path("pkg/src")?, "pkg/src");
    assert_eq!(
        rel_caps.check_read_path("pkg/src/sub/mod.zed")?,
        "pkg/src/sub/mod.zed"
    );
    assert!(rel_caps.check_read_path("other/a/b").is_err());
    assert!(rel_caps.check_read_path("leaf_only").is_err());

    // Symmetric `intersect_path_sets` keeping narrower entries from both `a` and `b`.
    let p_a = PortCaps::deny_all()
        .allow_read("/a")?
        .allow_read("/b/sub")?
        .allow_read("/only_a")?
        .allow_write("w/sub")?;
    let p_b = PortCaps::deny_all()
        .allow_read("/a/inner")?
        .allow_read("/b")?
        .allow_read("/only_b")?
        .allow_write(".")?;
    let p_n = p_a.intersect(&p_b);
    let exp_r: BTreeSet<String> = ["/a/inner", "/b/sub"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let exp_w: BTreeSet<String> = ["w/sub"].into_iter().map(str::to_owned).collect();
    assert_eq!(p_n.read_paths, exp_r);
    assert_eq!(p_n.write_paths, exp_w);
    Ok(())
}

#[test]
fn port_caps_env_and_net_grant_checks_errors_and_intersections() -> TestRes {
    assert!(PortCaps::deny_all().allow_env("").is_err());
    assert!(PortCaps::deny_all().allow_env("BAD=VAL").is_err());
    assert!(PortCaps::deny_all().allow_env("BAD SPACE").is_err());

    let env_a = PortCaps::deny_all()
        .allow_env("ALPHA")?
        .allow_env("SHARED")?;
    let env_b = PortCaps::deny_all()
        .allow_env("BETA")?
        .allow_env("SHARED")?;
    assert!(env_a.check_env("ALPHA").is_ok());
    assert!(env_a.check_env("MISSING").is_err());
    assert!(env_a.check_env("").is_err());
    assert!(env_a.check_env("A=B").is_err());
    let env_n = env_a.intersect(&env_b);
    assert!(env_n.check_env("SHARED").is_ok());
    assert!(env_n.check_env("ALPHA").is_err() && env_n.check_env("BETA").is_err());

    let lo_80: SocketAddr = "127.0.0.1:80".parse()?;
    let lo_8080: SocketAddr = "127.0.0.1:8080".parse()?;
    let lo_9999: SocketAddr = "127.0.0.1:9999".parse()?;
    assert!(PortCaps::deny_all().check_net_connect(lo_8080).is_err());
    assert!(
        PortCaps::deny_all()
            .check_net_connect_host("api.zed.dev", 443)
            .is_err()
    );
    assert!(PortCaps::deny_all().check_net_listen(lo_8080).is_err());

    let g_v6 = NetGrant::loopback_v6(PortRange::single(443));
    let g_lo_wide = NetGrant::new(
        HostPattern::ipv4_cidr(Ipv4Addr::new(127, 0, 0, 0), 8)?,
        PortRange::new(1000, 9000)?,
    );
    let g_lo_sub = NetGrant::loopback_v4(PortRange::new(8000, 8500)?);
    let g_host = NetGrant::new(
        HostPattern::exact_host("api.zed.dev")?,
        PortRange::single(443),
    );

    let net_a = PortCaps::deny_all()
        .allow_net_connect(g_v6.clone())
        .allow_net_connect(g_lo_wide.clone())
        .allow_net_connect(g_host.clone())
        .allow_net_listen(g_v6)
        .allow_net_listen(g_lo_wide);
    let net_b = PortCaps::deny_all()
        .allow_net_connect(g_lo_sub.clone())
        .allow_net_connect(g_host)
        .allow_net_listen(g_lo_sub);

    assert!(net_a.check_net_connect(lo_8080).is_ok());
    assert!(net_a.check_net_connect(lo_80).is_err());
    assert!(net_a.check_net_connect_host("API.ZED.DEV", 443).is_ok());
    assert!(net_a.check_net_connect_host("api.zed.dev", 80).is_err());
    assert!(net_a.check_net_connect_host("other.zed.dev", 443).is_err());
    assert!(net_a.check_net_listen(lo_8080).is_ok());
    assert!(net_a.check_net_listen(lo_80).is_err());

    let net_n = net_a.intersect(&net_b);
    assert!(net_n.check_net_connect(lo_8080).is_ok());
    assert!(net_n.check_net_connect(lo_9999).is_err());
    assert!(net_n.check_net_connect_host("api.zed.dev", 443).is_ok());
    assert!(net_n.check_net_listen(lo_8080).is_ok());
    assert!(net_n.check_net_listen(lo_9999).is_err());
    Ok(())
}

#[test]
fn port_caps_proc_spawn_validation_errors_and_multi_run_intersection() -> TestRes {
    let g_sh_a = ProcGrant::new("/bin/sh")?.allow_env("A")?;
    let g_sh_ab = ProcGrant::new("/bin/sh")?.allow_env("A")?.allow_env("B")?;
    let caps = PortCaps::deny_all()
        .allow_proc_spawn(ProcGrant::new("/bin/cat")?)
        .allow_proc_spawn(g_sh_a)
        .allow_proc_spawn(g_sh_ab);

    // Invalid executable paths: empty, traversal, relative, and bare root `/`.
    for bad_exe in ["", "/bin/../etc/passwd", "rel/tool", "/", "///"] {
        assert!(matches!(
            caps.check_proc_spawn(bad_exe, &[]),
            Err(PortError::InvalidPath { .. })
        ));
    }
    // Invalid env key fails closed with `InvalidPath`.
    assert!(matches!(
        caps.check_proc_spawn("/bin/sh", &["A", "BAD=1"]),
        Err(PortError::InvalidPath { .. })
    ));
    // Unlisted executable fails with `proc.spawn`.
    assert!(matches!(
        caps.check_proc_spawn("/usr/bin/env", &[]),
        Err(PortError::PermissionDenied {
            capability: "proc.spawn",
            ..
        })
    ));
    // Unlisted env key fails with `proc.env`; multi-grant second entry satisfies `["A", "B"]`.
    assert!(matches!(
        caps.check_proc_spawn("/bin/sh", &["A", "C"]),
        Err(PortError::PermissionDenied {
            capability: "proc.env",
            ..
        })
    ));
    assert_eq!(caps.check_proc_spawn("/bin//sh", &["A", "B"])?, "/bin/sh");
    assert_eq!(caps.check_proc_spawn("/bin/cat", &[])?, "/bin/cat");

    // `intersect_proc_grants` Less, Greater, Equal multi-grant runs, and trailing elements.
    let left = PortCaps::deny_all()
        .allow_proc_spawn(ProcGrant::new("/bin/aaa")?)
        .allow_proc_spawn(
            ProcGrant::new("/bin/mid")?
                .allow_env("E1")?
                .allow_env("E2")?,
        )
        .allow_proc_spawn(ProcGrant::new("/bin/mid")?.allow_env("E3")?)
        .allow_proc_spawn(ProcGrant::new("/bin/zzz")?);
    let right = PortCaps::deny_all()
        .allow_proc_spawn(ProcGrant::new("/bin/bbb")?)
        .allow_proc_spawn(ProcGrant::new("/bin/mid")?.allow_env("E2")?)
        .allow_proc_spawn(
            ProcGrant::new("/bin/mid")?
                .allow_env("E3")?
                .allow_env("E4")?,
        )
        .allow_proc_spawn(ProcGrant::new("/bin/yyy")?);
    let merged = left.intersect(&right);
    assert!(merged.check_proc_spawn("/bin/mid", &["E2"]).is_ok());
    assert!(merged.check_proc_spawn("/bin/mid", &["E3"]).is_ok());
    assert!(merged.check_proc_spawn("/bin/mid", &["E1"]).is_err());
    assert!(merged.check_proc_spawn("/bin/aaa", &[]).is_err());
    assert!(merged.check_proc_spawn("/bin/zzz", &[]).is_err());
    Ok(())
}
