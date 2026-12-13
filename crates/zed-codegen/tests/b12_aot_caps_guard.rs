//! Standalone executable grant encoding and fail-closed validation.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_codegen::{AotConfig, AotObject, AtomTable, CodegenError, OptLevel, emit_module_object};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

fn stdio_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    }
}

fn emit_with_caps(
    elab: &zed_check::ElaboratedUnit,
    sources: &SourceMap,
    interner: &Interner,
    atoms: AtomTable,
    port_caps: PortCaps,
) -> Result<AotObject, CodegenError> {
    emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(sources),
        Some(interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            atoms,
            port_caps,
            ..AotConfig::default()
        },
    )
}

#[test]
fn aot_preserves_extended_grants_and_rejects_invalid_descriptors() -> TestRes {
    let src = "main() -> int = 42;\n";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("caps_guard.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

    let accepted = [
        PortCaps {
            read_paths: BTreeSet::from(["/data".to_owned()]),
            ..stdio_caps()
        },
        PortCaps {
            log: true,
            ..stdio_caps()
        },
        PortCaps {
            env_vars: BTreeSet::from(["HOME".to_owned()]),
            ..stdio_caps()
        },
        PortCaps::deny_all()
            .allow_net_connect(zed_rt::port_net::NetGrant::loopback_v4(
                zed_rt::port_net::PortRange::any(),
            ))
            .allow_net_listen(zed_rt::port_net::NetGrant::loopback_v6(
                zed_rt::port_net::PortRange::ephemeral(),
            )),
    ];
    for caps in accepted {
        assert!(
            !emit_with_caps(&elab, &sources, &interner, atoms, caps)?
                .bytes
                .is_empty()
        );
    }
    for caps in [
        PortCaps {
            read_paths: BTreeSet::from(["../private".into()]),
            ..stdio_caps()
        },
        PortCaps {
            env_vars: BTreeSet::from(["A\0r/".into()]),
            ..stdio_caps()
        },
        PortCaps {
            write_paths: BTreeSet::from([String::new()]),
            ..stdio_caps()
        },
        stdio_caps().allow_proc_spawn(zed_rt::port_proc::ProcGrant {
            executable: "/bin/x\0y".into(),
            allowed_env: BTreeSet::new(),
        }),
        stdio_caps().allow_proc_spawn(zed_rt::port_proc::ProcGrant {
            executable: "/bin/x".into(),
            allowed_env: BTreeSet::from(["ENV\0TAIL".into()]),
        }),
        PortCaps::deny_all().allow_net_connect(zed_rt::port_net::NetGrant::new(
            zed_rt::port_net::HostPattern::loopback_v4(),
            zed_rt::port_net::PortRange {
                start: 9000,
                end: 8000,
            },
        )),
    ] {
        let res = emit_with_caps(&elab, &sources, &interner, atoms, caps);
        assert_eq!(res.err(), Some(CodegenError::UnencodableCaps));
    }

    let ok_caps = PortCaps {
        clock: true,
        ..stdio_caps()
    };
    let ok_obj = emit_with_caps(&elab, &sources, &interner, atoms, ok_caps)?;
    assert!(!ok_obj.bytes.is_empty());
    Ok(())
}

#[test]
fn archive_exports_the_complete_port_abi() -> TestRes {
    let archive = zed_codegen::ensure_runtime_archive(&Default::default())?;
    let nm = std::process::Command::new("nm")
        .args(["--defined-only", "--extern-only"])
        .arg(&archive.archive_path)
        .output()?;
    assert!(nm.status.success());
    let symbols = String::from_utf8(nm.stdout)?;
    let exports: BTreeSet<_> = symbols
        .lines()
        .filter_map(|line| line.split_whitespace().nth(2))
        .collect();
    for name in [
        "zed_rt_port_stdin_read_line",
        "zed_rt_port_stdin_read_bytes",
        "zed_rt_port_stdout_write",
        "zed_rt_port_stderr_write",
        "zed_rt_port_file_read",
        "zed_rt_port_file_write",
        "zed_rt_port_file_read_bytes",
        "zed_rt_port_file_write_bytes",
        "zed_rt_port_file_exists",
        "zed_rt_port_file_list",
        "zed_rt_port_clock_now",
        "zed_rt_port_clock_wall_ns",
        "zed_rt_port_clock_monotonic_ns",
        "zed_rt_port_log_write",
        "zed_rt_port_proc_run",
        "zed_rt_port_net_tcp_listen",
        "zed_rt_port_net_tcp_connect",
        "zed_rt_port_net_tcp_accept",
        "zed_rt_port_net_tcp_send",
        "zed_rt_port_net_tcp_recv",
        "zed_rt_port_net_tcp_send_bytes",
        "zed_rt_port_net_tcp_recv_bytes",
        "zed_rt_port_net_local_addr",
        "zed_rt_port_net_udp_bind",
        "zed_rt_port_net_udp_send_to",
        "zed_rt_port_net_udp_recv_from",
        "zed_rt_port_net_close",
        "zed_rt_port_store_new",
        "zed_rt_port_store_begin",
        "zed_rt_port_store_get",
        "zed_rt_port_store_put",
        "zed_rt_port_store_delete",
        "zed_rt_port_store_commit",
        "zed_rt_port_store_rollback",
        "zed_rt_port_store_gen",
        "zed_rt_port_policy_timeout",
        "zed_rt_port_policy_retry",
        "zed_rt_port_policy_hedge",
        "zed_rt_port_policy_breaker_new",
        "zed_rt_port_policy_breaker_call",
        "zed_rt_port_policy_rate_new",
        "zed_rt_port_policy_rate_allow",
        "zed_rt_port_policy_bound_new",
        "zed_rt_port_policy_bound_push",
        "zed_rt_port_policy_bound_pop",
        "zed_rt_check_limits",
        "zed_rt_ctx_new_with_limits",
    ] {
        assert!(exports.contains(name), "missing {name}");
    }
    Ok(())
}
