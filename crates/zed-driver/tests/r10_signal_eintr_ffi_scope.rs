//! Integration & negative-control suite for `docs/TODO.md §10.2`:
//! 1. Scoped/mockable `Signal` port doubles (`MockPortHost` / `RtPortHost` / `CancelGroup`).
//! 2. `EINTR`-safe absolute `CLOCK_MONOTONIC` deadlines across network & retry loops.
//! 3. Cross-language `@foreign` FFI Scope Graph interface (EVCS 2023) with fail-closed
//!    rename rejection on read-only external symbols and hover ABI surfacing.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::io::{self, ErrorKind};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::time::{Duration, Instant};

use zed_driver::live_patch::LivePatchEngine;
use zed_driver::lsp_session::features::{build_hover_info, build_span_index};
use zed_driver::{
    CompileConfig, EditOp, EditOptions, compile_source, edit_source, hash_source_hex,
};
use zed_resolve::{CaptureConflictKind, ForeignAbiKind};
use zed_rt::port_mock::{FaultTarget, MockFault, MockPortHost};
use zed_rt::port_net::{HostPattern, NetError, NetGrant, NetHost, PortRange};
use zed_rt::resource::{ResourceRegistry, ResourceSpec};
use zed_rt::{
    CancelGroup, MonotonicDeadline, PortCaps, PortError, RtContext, RtPortHost, SignalKind,
    retry_on_eintr_with_clock, retry_on_eintr_with_deadline,
};

struct TestHandleSpec;
impl ResourceSpec<u64, u64, ()> for TestHandleSpec {
    const TYPE_NAME: &'static str = "signal_shutdown_handle";
    fn init(cfg: u64) -> Result<u64, ()> {
        Ok(cfg)
    }
    fn close(_resource: u64) {}
}

#[test]
fn mock_signal_port_enforces_caps_delivers_deterministically_and_propagates_cancel_group()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Default-deny fails closed without `signal` capability.
    let mut denied = MockPortHost::new(PortCaps::deny_all()).with_signal(SignalKind::SigInt);
    assert!(matches!(
        denied.signal_poll(),
        Err(PortError::PermissionDenied {
            capability: "signal",
            ..
        })
    ));
    assert!(matches!(
        denied.signal_subscribe(SignalKind::SigTerm),
        Err(PortError::PermissionDenied {
            capability: "signal",
            ..
        })
    ));

    // 2. Intersectional narrowing can never widen `signal` capability.
    let narrowed = PortCaps::deny_all()
        .with_signal(false)
        .intersect(&PortCaps::deny_all().with_signal(true));
    assert!(!narrowed.signal);

    // 3. Deterministic queueing, subscription filter, fault injection, and CancelGroup shutdown.
    let caps = PortCaps::deny_all().with_signal(true);
    let group = CancelGroup::new(3);
    let mut host = MockPortHost::new(caps)
        .with_clock(10_000, 1_000, 10)
        .with_signal(SignalKind::SigPipe)
        .with_signal(SignalKind::SigUsr1)
        .with_signal(SignalKind::SigTerm);
    host.signal_mut()
        .attach_shutdown_cancel(group.root_token().clone());
    host.signal_unsubscribe(SignalKind::SigPipe)?;
    host.faults_mut()
        .push_fault(FaultTarget::Signal, MockFault::Timeout);

    // Scripted fault fires deterministically on first poll without losing queued signals.
    assert!(host.signal_poll().is_err());

    let mut ctx = RtContext::new(64).with_ports(Box::new(host));
    let resources = ResourceRegistry::new();
    {
        let _conn = resources
            .acquire::<u64, u64, (), TestHandleSpec>(7)
            .map_err(|()| "acquire failed")?;
        assert_eq!(resources.open_resources(), 1);
        let payload = ctx.heap.alloc_rope_str_owned("graceful-shutdown-buffer")?;

        // SigPipe skipped (unsubscribed); SigUsr1 delivered without triggering shutdown.
        let ev1 = ctx
            .ports_mut()
            .ok_or("missing ports")?
            .signal_poll()?
            .ok_or("expected SigUsr1")?;
        assert_eq!(ev1.kind, SignalKind::SigUsr1);
        assert!(!group.is_cancelled());

        // SigTerm delivered -> propagates cancellation across all 3 CancelGroup lanes.
        let ev2 = ctx
            .ports_mut()
            .ok_or("missing ports")?
            .signal_poll()?
            .ok_or("expected SigTerm")?;
        assert_eq!(ev2.kind, SignalKind::SigTerm);
        assert!(group.is_cancelled());
        for lane in 0..3 {
            assert!(group.is_lane_cancelled(lane));
        }
        ctx.heap.release(payload)?;
    }

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(resources.open_resources(), 0);
    Ok(())
}

#[test]
fn eintr_retries_enforce_monotonic_absolute_deadline_and_tcp_timeout()
-> Result<(), Box<dyn std::error::Error>> {
    // Deterministic clock-injected proof: repeated EINTR shrinks remaining budget strictly.
    let now_ns = Cell::new(50_000u64);
    let mut seen_rem = Vec::new();
    let res: io::Result<()> = retry_on_eintr_with_clock(
        Some(120),
        || now_ns.get(),
        |rem| {
            seen_rem.push(rem);
            now_ns.set(now_ns.get() + 45);
            Err(io::Error::new(ErrorKind::Interrupted, "EINTR"))
        },
    );
    assert_eq!(seen_rem, vec![Some(120), Some(75), Some(30)]);
    assert_eq!(res.err().map(|e| e.kind()), Some(ErrorKind::TimedOut));

    // Real CLOCK_MONOTONIC Instant-backed deadline terminates cleanly across EINTR bursts.
    let started = Instant::now();
    let mut attempts = 0u32;
    let live: io::Result<()> =
        retry_on_eintr_with_deadline(Some(Duration::from_millis(15)), |_rem| {
            attempts += 1;
            std::thread::sleep(Duration::from_millis(5));
            Err(io::Error::new(ErrorKind::Interrupted, "EINTR"))
        });
    assert_eq!(live.err().map(|e| e.kind()), Some(ErrorKind::TimedOut));
    assert!((1..=10).contains(&attempts));
    assert!(started.elapsed() < Duration::from_secs(1));
    assert!(MonotonicDeadline::after(Duration::ZERO).is_expired());

    // Live TCP loopback read timeout under absolute monotonic deadline.
    let loopback = IpAddr::V4(Ipv4Addr::LOCALHOST);
    let grant = NetGrant::new(HostPattern::loopback_v4(), PortRange::any());
    let caps = PortCaps::deny_all()
        .allow_net_listen(grant.clone())
        .allow_net_connect(grant);
    let net = NetHost::new(caps);
    let listener = net.listen(SocketAddr::new(loopback, 0))?;
    let addr = listener.local_addr()?;
    let mut client = net.connect(addr, Some(Duration::from_secs(1)))?;
    let (_server, _) = listener.accept()?;
    client.set_read_timeout(Some(Duration::from_millis(25)))?;
    let err = client.read_chunk_bounded(64, None);
    assert!(matches!(err, Err(NetError::Timeout { .. })));
    Ok(())
}

#[test]
fn foreign_scope_graph_pins_abi_forbids_rename_allows_local_alias_and_enriches_hover()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
@foreign("c", "strlen")
c_strlen(n: int) -> int = n;

@foreign("wasi_snapshot_preview1", "fd_write", abi: "wasm")
wasi_write(fd: int) -> int = fd;

@foreign("cuda", "launch_kernel", abi: "gpu", isolate: true)
gpu_launch(grid: int) -> int = grid;

local_wrapper(x: int) -> int = c_strlen(x) + wasi_write(x) + gpu_launch(x);
"#;

    let unit = compile_source("ffi_scope.zed", src, CompileConfig::default())?;
    let sg = unit.staged.resolved.scope_graph();

    // 1. Unified ScopeGraph extracts all 3 read-only external @foreign nodes with pinned ABI sigs.
    assert_eq!(sg.foreign_nodes().len(), 3);
    let c_node = sg
        .foreign_node_by_symbol("c", "strlen")
        .ok_or("missing c::strlen foreign node")?;
    assert_eq!(c_node.sig.abi, ForeignAbiKind::C);
    assert!(c_node.sig.read_only);
    assert!(!c_node.sig.isolated);
    assert!(sg.is_read_only_foreign(c_node.def_id));

    let wasm_node = sg
        .foreign_node_by_symbol("wasi_snapshot_preview1", "fd_write")
        .ok_or("missing wasi::fd_write foreign node")?;
    assert_eq!(wasm_node.sig.abi, ForeignAbiKind::Wasm);
    assert!(wasm_node.sig.read_only);

    let gpu_node = sg
        .foreign_node_by_symbol("cuda", "launch_kernel")
        .ok_or("missing cuda::launch_kernel foreign node")?;
    assert_eq!(gpu_node.sig.abi, ForeignAbiKind::Gpu);
    assert!(gpu_node.sig.isolated);
    assert!(gpu_node.sig.read_only);

    // 2. ScopeGraph::would_capture_rename rejects renaming a read-only @foreign node.
    let other_sym = unit
        .interner
        .get("local_wrapper")
        .ok_or("missing local_wrapper sym")?;
    let conflict = sg
        .would_capture_rename(c_node.scope, c_node.def_id, other_sym)
        .ok_or("expected ReadOnlyForeignSymbol conflict")?;
    assert_eq!(conflict.kind, CaptureConflictKind::ReadOnlyForeignSymbol);

    // 3. Negative control: `zedc edit --rename` MUST reject renaming `@foreign` even to a fresh name!
    let hash = hash_source_hex(src);
    let rename_foreign = edit_source(
        "ffi_scope.zed",
        src,
        &EditOptions {
            expect_hash: hash.clone(),
            op: EditOp::Rename {
                old: "c_strlen".to_owned(),
                new: "brand_new_uninterned_name".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    let err_msg = rename_foreign
        .err()
        .map(|e| e.to_string())
        .ok_or("expected rename of @foreign symbol to be rejected")?;
    assert!(
        err_msg.contains("read-only external @foreign symbol"),
        "unexpected error: {err_msg}"
    );

    // 4. Positive control: renaming a local wrapper/alias calling `@foreign` succeeds cleanly!
    let rename_local = edit_source(
        "ffi_scope.zed",
        src,
        &EditOptions {
            expect_hash: hash,
            op: EditOp::Rename {
                old: "local_wrapper".to_owned(),
                new: "safe_local_alias".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(rename_local.formatted.contains("safe_local_alias"));
    assert!(rename_local.formatted.contains("c_strlen"));

    // 5. Hover card surfaces pinned Foreign ABI signature directly from ScopeGraph.
    let spans = build_span_index(&unit, src.len());
    let live = LivePatchEngine::new();
    let foreign_entry = spans
        .iter()
        .find(|e| e.name == "c_strlen" && e.foreign_abi.is_some())
        .ok_or("expected SpanFactEntry with foreign_abi for c_strlen")?;
    let hover = build_hover_info(foreign_entry, &live, &[]);
    assert!(
        hover
            .markdown
            .contains("@foreign(\"c\", \"strlen\") [c, read-only]"),
        "unexpected hover markdown: {}",
        hover.markdown
    );
    Ok(())
}
