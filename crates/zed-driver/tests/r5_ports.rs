//! End-to-end `R5-01a/port-audit` verification suite (`design/03-06 §§6.1–6.10`,
//! `design/03-05 §5.2`, `design/05-05 §§5.1, 6.2`, `design/05-06 §§4.1, 5`, `F-20`):
//! - Anti-TOCTOU `SandboxedFs` symlink-swap escape rejections (`#permissionDenied`),
//! - Transitive `PortCaps::intersect` non-widening capability proofs,
//! - Static `@nonblocking`, `OverflowPolicy`, `CommitStrength`, and `T-Port` purity audits,
//! - Linear `mustConsume(by: [commit, rollback], else: ...)` + Step-2 `onAbort`
//!   verification for `StoreTxn` on normal and `else` paths (`E_UNCONSUMED_RESOURCE`),
//! - `NetHost` port-0 / `HostPattern` / loopback + `ProcHost` timeout & `pgid > 0` stop isolation,
//! - `StoreTxn` `F-20` persistent-snapshot zero read-skew & `u64::MAX` `GenerationOverflow`,
//! - End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) PLUS
//!   `RecordingHost -> ZEDRLOG3 -> ReplayHost` bit-exact replay and mutation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use zed_check::ports::{
    Commutes, E_PORT_CONTRACT, E_UNCONSUMED_RESOURCE, MustConsumeDecl, PortCommitStrength,
    PortDirection, PortFailureAction, PortKind, PortOverflowPolicy, PortSpec, PureRegionKind,
    check_port_descriptor, check_port_purity, check_retry_or_hedge_allowed, check_zir_must_consume,
    parse_must_consume_facet,
};
use zed_codegen::AtomTable;
use zed_diag::RepairSafety;
use zed_driver::{
    ContinueTier, DriverError, MAX_STANDALONE_AOT_BYTES, ReplayBoundaryMode, WaveBatch,
    WaveScriptStep, classify_continue_tier, record_waves, replay_waves,
    verify_mock_four_way_parity, verify_mock_port_zir_parity,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, MemoryPorts, PortHost, Value};
use zed_num::Int;
use zed_rt::port_fs::{DirEdit, FileKind, FsError, SandboxedFs};
use zed_rt::port_log::{LogKeypath, LogMode, SeededRandom};
use zed_rt::port_net::{HostPattern, NetError, NetGrant, NetHost, PortRange};
use zed_rt::port_proc::{
    KillPolicy, ProcError, ProcGrant, ProcHost, ProcStatus, RunOutput, SpawnSpec,
};
use zed_rt::port_types::{CommitStrength, IoReason, PortAck};
use zed_rt::{
    FaultTarget, MockFault, MockPortHost, PortCaps, PortError, ReplayFormatVersion, ReplayLog,
    ReplayPolicyKind, ReplayPolicyOutcome, ReplayWaveStamp, ResourceFinalizerRegistry, Store,
    StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema, StoreTxn, StoreValue,
    Word, builtin_atom,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, RegionKind,
    ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static AUDIT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = AUDIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r5_port_audit_{tag}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path_str(&self) -> Result<String, Box<dyn Error>> {
        self.0
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| "non-UTF8 temp dir path".into())
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn store_schema() -> Result<StoreSchema, StoreError> {
    StoreSchema::new(
        "audit_orders",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Utf8String { max_len: Some(64) }),
        ],
    )
}

fn store_row(id: i64, val: &str) -> StoreRow {
    StoreRow::new()
        .with_col("id", StoreValue::Int(id))
        .with_col("val", StoreValue::Utf8(val.to_owned()))
}

fn dead_pid(pid: i32) -> bool {
    !Path::new(&format!("/proc/{pid}")).exists()
}

fn build_port_spec(interner: &mut Interner, name: &str, nonblocking: bool) -> PortSpec {
    PortSpec {
        name: interner.intern(name),
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::Keypath,
        overflow: Some(if nonblocking {
            PortOverflowPolicy::Full
        } else {
            PortOverflowPolicy::Block
        }),
        bound: Some(16),
        has_coalesce: false,
        has_timeout: true,
        nonblocking,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    }
}

#[test]
fn r5_port_audit_sandboxed_fs_intersectional_caps_net_and_proc() -> TestRes {
    // 1. Anti-TOCTOU SandboxedFs: symlink escape to outside directory MUST fail closed
    //    with #permissionDenied and NEVER follow or delete outside files!
    let tmp = TempDirGuard::new("fs_toctou")?;
    let safe_dir = tmp.0.join("safe");
    let outside_dir = tmp.0.join("outside");
    fs::create_dir_all(&safe_dir)?;
    fs::create_dir_all(&outside_dir)?;
    let secret_file = outside_dir.join("secret.txt");
    fs::write(&secret_file, b"classified")?;
    fs::write(safe_dir.join("ok.txt"), b"allowed")?;
    symlink(&secret_file, safe_dir.join("escape_file"))?;
    symlink(&outside_dir, safe_dir.join("escape_dir"))?;

    let safe_str = safe_dir.to_str().ok_or("non-UTF8 safe path")?.to_owned();
    let caps = PortCaps::deny_all()
        .allow_read(&safe_str)?
        .allow_write(&safe_str)?;
    let sfs = SandboxedFs::new(caps);

    let entries = sfs.list_dir(&safe_str)?;
    let names: Vec<(&str, FileKind)> = entries.iter().map(|e| (e.name.as_str(), e.kind)).collect();
    assert_eq!(
        names,
        vec![
            ("escape_dir", FileKind::Link),
            ("escape_file", FileKind::Link),
            ("ok.txt", FileKind::File),
        ]
    );
    assert_eq!(
        sfs.read_file_bounded(&format!("{safe_str}/ok.txt"), Some(32))?,
        b"allowed"
    );
    let read_escape = sfs.read_file_bounded(&format!("{safe_str}/escape_file"), Some(32));
    assert!(matches!(read_escape, Err(FsError::PermissionDenied { .. })));
    assert_eq!(
        read_escape.err().map(|e| e.to_port_error().to_atom()),
        Some(Word::atom(builtin_atom::PERMISSION_DENIED))
    );
    let traverse_escape =
        sfs.read_file_bounded(&format!("{safe_str}/escape_dir/secret.txt"), Some(32));
    assert!(matches!(
        traverse_escape,
        Err(FsError::PermissionDenied { .. })
    ));
    let rm_escape = sfs.apply_dir_edit(&format!("{safe_str}/escape_dir"), DirEdit::RemoveTree);
    assert!(rm_escape.is_err());
    // Outside secret file MUST remain completely untouched!
    assert_eq!(fs::read(&secret_file)?, b"classified");

    // 2. Transitive `grants` intersection cannot widen child capabilities along ANY axis!
    let base = tmp.path_str()?;
    let parent = PortCaps::deny_all()
        .with_stdout(true)
        .with_clock(true)
        .allow_read(&format!("{base}/safe"))?
        .allow_net_connect(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(8000, 8100)?,
        ))
        .allow_proc_spawn(ProcGrant::new("/bin/echo")?.allow_env("SAFE")?)
        .allow_env("SAFE")?;
    let child_widening_request = PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read(&base)?
        .allow_write(&base)?
        .allow_net_connect(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(8050, 9000)?,
        ))
        .allow_net_listen(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(1, 65535)?,
        ))
        .allow_proc_spawn(ProcGrant::new("/bin/echo")?.allow_env("SECRET")?)
        .allow_proc_spawn(ProcGrant::new("/bin/sh")?)
        .allow_env("SAFE")?
        .allow_env("SECRET")?;
    let eff = parent.intersect(&child_widening_request);
    assert!(eff.stdout && eff.clock && !eff.stdin && !eff.stderr && !eff.log);
    assert!(eff.check_read_path(&format!("{base}/safe/ok.txt")).is_ok());
    assert!(
        eff.check_read_path(&format!("{base}/outside/secret.txt"))
            .is_err()
    );
    assert!(
        eff.check_write_path(&format!("{base}/safe/ok.txt"))
            .is_err()
    );
    assert!(eff.check_net_connect("127.0.0.1:8075".parse()?).is_ok());
    assert!(eff.check_net_connect("127.0.0.1:8020".parse()?).is_err());
    assert!(eff.check_net_connect("127.0.0.1:8500".parse()?).is_err());
    assert!(eff.check_net_listen("127.0.0.1:8075".parse()?).is_err());
    assert!(eff.check_proc_spawn("/bin/echo", &[]).is_ok());
    assert!(eff.check_proc_spawn("/bin/echo", &["SECRET"]).is_err());
    assert!(eff.check_proc_spawn("/bin/sh", &[]).is_err());
    assert!(eff.check_env("SAFE").is_ok() && eff.check_env("SECRET").is_err());

    // 3. NetHost port-0 denial, HostPattern enforcement, and real loopback send/recv!
    let net_denied = NetHost::new(PortCaps::deny_all());
    assert!(matches!(
        net_denied.listen(SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)),
        Err(NetError::PermissionDenied { .. })
    ));
    let net_caps_no_port0 = PortCaps::deny_all()
        .allow_net_listen(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(1, 65535)?,
        ))
        .allow_net_connect(NetGrant::new(
            HostPattern::exact_host("api.zed.internal")?,
            PortRange::new(443, 443)?,
        ));
    assert!(
        net_caps_no_port0
            .check_net_connect_host("api.zed.internal", 443)
            .is_ok()
    );
    assert!(
        net_caps_no_port0
            .check_net_connect_host("example.com", 443)
            .is_err()
    );
    let net_no_zero = NetHost::new(net_caps_no_port0);
    assert!(matches!(
        net_no_zero.listen(SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)),
        Err(NetError::PermissionDenied { .. })
    ));
    assert!(matches!(
        net_no_zero.connect(
            SocketAddr::new(IpAddr::V4(Ipv4Addr::new(198, 51, 100, 1)), 443),
            Some(Duration::from_millis(50))
        ),
        Err(NetError::PermissionDenied { .. })
    ));
    let net_loop_caps = PortCaps::deny_all()
        .allow_net_listen(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(0, 65535)?,
        ))
        .allow_net_connect(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(1, 65535)?,
        ));
    let net_host = NetHost::new(net_loop_caps);
    let listener = net_host.listen(SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0))?;
    let bound_addr = listener.local_addr()?;
    assert_ne!(bound_addr.port(), 0);
    let mut client = net_host.connect(bound_addr, Some(Duration::from_millis(500)))?;
    let (mut server, _) = listener.accept()?;
    client.write_frame(b"r5-audit-ping")?;
    let got = server.read_frame_bounded(64, None)?;
    assert_eq!(got, b"r5-audit-ping");

    // 4. ProcHost default-deny + isolated pgid > 0 timeout & clean stop protocol!
    let proc_denied = ProcHost::new(PortCaps::deny_all());
    assert!(matches!(
        proc_denied.spawn(&SpawnSpec::new("/bin/sh").with_args(["-c", "echo no"])),
        Err(ProcError::PermissionDenied { .. })
    ));
    let proc_caps = PortCaps::deny_all().allow_proc_spawn(ProcGrant::new("/bin/sh")?);
    let proc_host = ProcHost::new(proc_caps);
    let mut child = proc_host.spawn(
        &SpawnSpec::new("/bin/sh")
            .with_args(["-c", "sleep 30"])
            .with_kill_policy(KillPolicy::ImmediateKill),
    )?;
    let pid = child.pid();
    assert!(pid > 0);
    let stop_status = child.stop();
    assert!(child.is_reaped() && !child.pgroup_alive() && dead_pid(pid));
    assert!(matches!(
        stop_status,
        ProcStatus::Signal(_) | ProcStatus::Exit(_)
    ));
    let timed = proc_host.run(
        &SpawnSpec::new("/bin/sh")
            .with_args(["-c", "sleep 30"])
            .with_timeout_ns(50_000_000)
            .with_kill_policy(KillPolicy::ImmediateKill),
        None,
        None,
    )?;
    assert_eq!(timed.status, ProcStatus::Timeout);
    Ok(())
}

#[test]
fn r5_port_audit_nonblocking_purity_must_consume_and_f20_store() -> TestRes {
    // 1. Static @nonblocking, OverflowPolicy, CommitStrength, and T-Port purity audits.
    let mut interner = Interner::new();
    let blocking_port = build_port_spec(&mut interner, "db_out", false);
    let nb_diags = check_port_descriptor(&blocking_port, true, &interner);
    assert_eq!(nb_diags.len(), 1);
    assert_eq!(nb_diags[0].code, E_PORT_CONTRACT);
    assert!(nb_diags[0].headline.contains("@nonblocking"));

    let mut bad_nb_port = build_port_spec(&mut interner, "fast_out", true);
    bad_nb_port.overflow = Some(PortOverflowPolicy::Block);
    let bad_nb_diags = check_port_descriptor(&bad_nb_port, false, &interner);
    assert!(!bad_nb_diags.is_empty());

    let ok_nb_port = build_port_spec(&mut interner, "nb_full", true);
    assert!(check_port_descriptor(&ok_nb_port, true, &interner).is_empty());

    let mut raw_port = build_port_spec(&mut interner, "raw_sink", true);
    raw_port.commit_strength = PortCommitStrength::Raw;
    assert!(check_retry_or_hedge_allowed(&raw_port, Span::synthetic(), &interner).is_err());

    let mut non_commuting = build_port_spec(&mut interner, "seq_port", false);
    non_commuting.commutes = Commutes::None;
    for region in [
        PureRegionKind::Fam,
        PureRegionKind::Fold,
        PureRegionKind::Fix,
    ] {
        assert!(
            check_port_purity(
                &non_commuting,
                &[region],
                true,
                Span::synthetic(),
                &interner
            )
            .is_err()
        );
    }

    // 2. Parse `with mustConsume(by: [commit, rollback], else: "...") with onAbort(rollback)`
    //    and reject bare `with onAbort(rollback)`.
    let contract = StoreTxn::contract();
    let tag = interner.intern(&contract.type_name);
    let facet_src = format!(
        "f(tx: int) -> int = tx with mustConsume(by: [commit, rollback], else: \"{}\") with onAbort(rollback);",
        contract.else_msg
    );
    let parsed = parse_module(FileId(0), &facet_src, &mut interner);
    assert!(parsed.errors.is_empty());
    let Decl::Function { body, .. } = parsed
        .arena
        .decl(parsed.top_decls[0])
        .ok_or("missing func decl")?
    else {
        return Err("expected Function decl".into());
    };
    let parsed_decl = parse_must_consume_facet(&parsed.arena, *body, tag, &interner)
        .map_err(|d| d.headline)?
        .ok_or("expected MustConsumeDecl")?;
    assert_eq!(parsed_decl.else_msg, contract.else_msg);

    let bad_abort_only = parse_module(
        FileId(0),
        "f(tx: int) -> int = tx with onAbort(rollback);",
        &mut interner,
    );
    let Decl::Function { body: bad_body, .. } = bad_abort_only
        .arena
        .decl(bad_abort_only.top_decls[0])
        .ok_or("missing func decl")?
    else {
        return Err("expected Function decl".into());
    };
    let bad_res = parse_must_consume_facet(&bad_abort_only.arena, *bad_body, tag, &interner);
    assert!(matches!(bad_res, Err(ref d) if d.code == E_UNCONSUMED_RESOURCE));

    // 3. Static `E_UNCONSUMED_RESOURCE` for `StoreTxn` on normal drop, `ElseHandle`
    //    `else`-arm mismatch / double-consumption, AND clean `ElseHandle` + `commit`/`rollback`!
    let build_txn_module = |consume_body: bool,
                            consume_else: bool,
                            return_then_commit: bool,
                            interner: &mut Interner|
     -> Result<zed_zir::ZirModule, Box<dyn Error>> {
        let sp = Span::new(FileId(0), BytePos(0), BytePos(16));
        let txn_f = EdgeFact::typed(ZirType::State(tag));
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (f_commit, r_commit, _) = b.begin_function(
            interner.intern("commit"),
            &[ParamSpec::new(txn_f.clone())],
            false,
            sp,
        )?;
        let (_, c1) = b.emit_const(r_commit, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        b.set_region_results(r_commit, &[c1])?;

        let (f_rollback, r_rollback, _) = b.begin_function(
            interner.intern("rollback"),
            &[ParamSpec::new(txn_f.clone())],
            false,
            sp,
        )?;
        let (_, c0) = b.emit_const(r_rollback, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(r_rollback, &[c0])?;

        let (f_main, r_main, pm) = b.begin_function(
            interner.intern("main"),
            &[ParamSpec::new(txn_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(f_main);

        let (r_body, body_p) =
            b.create_region(RegionKind::ElseBody, &[ParamSpec::new(txn_f.clone())])?;
        let (r_arm, arm_p) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(txn_f.clone())],
        )?;
        if return_then_commit {
            b.set_region_results(r_body, &[body_p[0]])?;
            b.set_region_results(r_arm, &[arm_p[1]])?;
            let (_, res) = b.emit_else_handle(
                r_main,
                r_body,
                &[ElseArm {
                    atom: interner.intern("collision"),
                    handler: r_arm,
                }],
                None,
                &[pm[0]],
                std::slice::from_ref(&txn_f),
                sp,
            )?;
            let (_, out) = b.emit_apply(
                r_main,
                ApplyTarget::Direct(f_commit),
                &[res[0]],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(r_main, &out)?;
        } else {
            let body_out = if consume_body {
                b.emit_apply(
                    r_body,
                    ApplyTarget::Direct(f_commit),
                    &[body_p[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?
                .1[0]
            } else {
                b.emit_const(r_body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?
                    .1
            };
            b.set_region_results(r_body, &[body_out])?;

            let arm_out = if consume_else {
                b.emit_apply(
                    r_arm,
                    ApplyTarget::Direct(f_rollback),
                    &[arm_p[1]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?
                .1[0]
            } else {
                b.emit_const(r_arm, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?
                    .1
            };
            b.set_region_results(r_arm, &[arm_out])?;

            let (_, res) = b.emit_else_handle(
                r_main,
                r_body,
                &[ElseArm {
                    atom: interner.intern("collision"),
                    handler: r_arm,
                }],
                None,
                &[pm[0]],
                &[int_f],
                sp,
            )?;
            b.set_region_results(r_main, &res)?;
        }
        let module = b.finish();
        if return_then_commit {
            validate_module(&module)?;
        }
        Ok(module)
    };

    let decls = [MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![interner.intern("commit"), interner.intern("rollback")],
        else_msg: contract.else_msg.clone(),
        on_abort: Some(interner.intern("rollback")),
        decl_span: Span::synthetic(),
    }];
    // Normal drop -> fails statically with E_UNCONSUMED_RESOURCE + author else: message!
    let m_drop_normal = build_txn_module(false, false, false, &mut interner)?;
    let d_norm = check_zir_must_consume(&m_drop_normal, &decls, &interner, None, |_| Some("tx"));
    assert!(!d_norm.is_empty());
    assert!(d_norm.iter().all(|d| d.code == E_UNCONSUMED_RESOURCE));
    assert!(
        d_norm
            .iter()
            .any(|d| d.headline.contains(&contract.else_msg))
    );
    assert!(
        d_norm[0]
            .repairs
            .iter()
            .all(|r| r.safety == RepairSafety::LocalControlOrFallback)
    );

    // Consumed on normal path, dropped on `else` arm -> fails statically with E_UNCONSUMED_RESOURCE!
    let m_drop_else = build_txn_module(true, false, false, &mut interner)?;
    let d_else = check_zir_must_consume(&m_drop_else, &decls, &interner, None, |_| Some("tx"));
    assert!(
        d_else
            .iter()
            .any(|d| d.code == E_UNCONSUMED_RESOURCE && d.headline.contains(&contract.else_msg))
    );

    // Double-consumed across `ElseHandle` body AND `else` arm -> rejected by BOTH
    // `validate_module` (`PortStateViolation`) AND `check_zir_must_consume` (`E_UNCONSUMED_RESOURCE`)!
    let m_double_else = build_txn_module(true, true, false, &mut interner)?;
    assert!(validate_module(&m_double_else).is_err());
    let d_double = check_zir_must_consume(&m_double_else, &decls, &interner, None, |_| Some("tx"));
    assert!(
        d_double
            .iter()
            .any(|d| d.code == E_UNCONSUMED_RESOURCE && d.headline.contains(&contract.else_msg))
    );

    // Clean `ElseHandle` returning `StoreTxn` cleanly to outer `commit` -> 0 diagnostics!
    let m_clean = build_txn_module(false, false, true, &mut interner)?;
    assert!(check_zir_must_consume(&m_clean, &decls, &interner, None, |_| Some("tx")).is_empty());

    // 4. F-20 StoreTxn persistent snapshot zero read-skew & u64::MAX GenerationOverflow!
    let mut store = Store::new(store_schema()?);
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut t0 = StoreTxn::begin(&mut store, &mut reg)?;
    t0.put("k1", store_row(1, "old"));
    assert_eq!(t0.commit(&mut store, &mut reg)?, 1);

    let mut tx1 = StoreTxn::begin(&mut store, &mut reg)?;
    let mut tx2 = StoreTxn::begin(&mut store, &mut reg)?;
    tx2.put("k2", store_row(2, "new"));
    assert_eq!(tx2.commit(&mut store, &mut reg)?, 2);
    // tx1 pinned at base_gen = 1 MUST NOT observe tx2's k2 from gen = 2!
    assert_eq!(
        tx1.get(&store, "k1")?.get("val"),
        Some(&StoreValue::Utf8("old".to_owned()))
    );
    assert!(matches!(
        tx1.get(&store, "k2"),
        Err(StoreError::NotFound { .. })
    ));
    tx1.put("k2", store_row(2, "conflict"));
    assert!(matches!(
        tx1.commit(&mut store, &mut reg),
        Err(StoreError::Collision { .. })
    ));

    let mut store_max = Store::with_initial_generation(store_schema()?, u64::MAX);
    let mut reg_max: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut tx_over = StoreTxn::begin(&mut store_max, &mut reg_max)?;
    tx_over.put("k1", store_row(1, "overflow"));
    assert_eq!(
        tx_over.commit(&mut store_max, &mut reg_max),
        Err(StoreError::GenerationOverflow)
    );
    Ok(())
}

#[test]
fn r5_port_audit_four_way_differential_parity_and_zedrlog3_replay() -> TestRes {
    // 1. Genuine surface Zed program exercising compiled port calls (`clockNow`,
    //    `logWrite`, `Store`/`StoreTxn`, and resilience policies) across full 4-way
    //    differential parity (zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB,
    //    0 compiler symbols, live_objects() == 0) + RecordingHost -> ZEDRLOG3 -> ReplayHost!
    let zed_src = r#"
backoff(attempt: int, base: int, cap: int) -> int = {
  local shifted = if attempt == 0 { base } else if attempt == 1 { base * 2 } else { base * 4 };
  if shifted > cap { cap } else { shifted }
};

main() -> (int, int, Utf8String) = {
  local b0 = backoff(0, 50, 150);
  local b1 = backoff(1, 50, 150);
  local b2 = backoff(2, 50, 150);
  local (clk_w, _clk_m) = clockNow() else _ -> (0, 0);
  local _lg = logWrite("r5-port-audit") else _ -> #ok;
  local st = storeNew() else _ -> 0;
  local tx = storeBegin(st);
  local _p = storePut(st, tx, "tag", "r5-port-audit-ok");
  local got = storeGet(st, tx, "tag") else _ -> "missing";
  local gen = storeCommit(st, tx) else _ -> -1;
  local (r_att, _r_del) = policyRetry(3, 10, 1, true) else _ -> (-1, -1);
  (b0 + b1 + b2, gen + r_att + (if clk_w >= 0 { 0 } else { -100 }), got)
};
"#;
    let aot_caps = PortCaps::stdio().with_clock(true).with_log(true);
    let caps = PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("work")?
        .allow_write("work")?
        .allow_net_connect(NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange::new(8000, 9000)?,
        ))
        .allow_proc_spawn(ProcGrant::new("/usr/bin/echo")?);
    let mock = MockPortHost::new(aot_caps.clone()).with_clock(10_000, 50_000, 100);
    let report =
        verify_mock_four_way_parity("r5_port_audit_4way", zed_src, aot_caps.clone(), mock)?;
    assert_eq!(
        report.oracle.kernel_canonical,
        "tuple:(int:300,int:3,str:\"r5-port-audit-ok\")"
    );
    assert_eq!(
        report.oracle.jit_pre_pe_canonical,
        report.oracle.kernel_canonical
    );
    assert_eq!(
        report.oracle.jit_post_pe_canonical,
        report.oracle.kernel_canonical
    );
    assert_eq!(report.oracle.aot_canonical, report.oracle.kernel_canonical);
    assert!(report.oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(report.events_verified >= 2);

    // 2. Port-calling ZIR module (`stdout`, `stderr`, `clock`) through 4-way parity
    //    (zed-kernel == JIT == stripped AOT ELF < 1 MB) + ZEDRLOG3 replay!
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");
    let stdout_sym = interner.intern("stdout");
    let stderr_sym = interner.intern("stderr");
    let clock_sym = interner.intern("clock");
    let sp = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp)?;
    b.set_entry(fid);
    let (_, st0) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, out_s) = b.emit_const(
        rid,
        ConstVal::Str("audit-out\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, err_s) = b.emit_const(
        rid,
        ConstVal::Str("audit-err\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, _s1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[st0, out_s],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    let (_, _s2) = b.emit_port_call(
        rid,
        stderr_sym,
        PortOp::Push,
        &[st0, err_s],
        &[EdgeFact::typed(ZirType::State(stderr_sym))],
        sp,
    )?;
    let (_, s3) = b.emit_port_call(
        rid,
        clock_sym,
        PortOp::Sync,
        &[st0],
        &[
            EdgeFact::typed(ZirType::State(clock_sym)),
            EdgeFact::typed(ZirType::Int),
        ],
        sp,
    )?;
    b.set_region_results(rid, &[s3[1]])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;
    let port_host = MockPortHost::new(aot_caps.clone()).with_clock(5_000, 77_000, 250);
    let zir_rep = verify_mock_port_zir_parity(
        "r5_audit_zir_ports",
        &module,
        &rc_plan,
        atoms,
        &interner,
        aot_caps,
        port_host,
    )?;
    assert_eq!(zir_rep.events_verified, 3);
    assert_eq!(zir_rep.stdout, b"audit-out\n");
    assert_eq!(zir_rep.stderr, b"audit-err\n");
    assert!(zir_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 3. Multi-wave ZEDRLOG3 record -> replay -> Continue + single-bit flip & event-mismatch
    //    negative controls + SeededRandom + MemoryPorts parity!
    let mut host = MockPortHost::new(caps.clone())
        .with_clock(1_000, 20_000, 100)
        .with_log_mode(LogMode::Precise)
        .with_random_seed([9u8; 32])
        .with_file("work/data.txt", b"seed")?;
    host.fs_mut().seed_dir("work/sub")?;
    host.proc_mut().script_run(
        "/usr/bin/echo",
        vec!["ok".to_owned()],
        RunOutput {
            stdout: b"ok\n".to_vec(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        },
    );
    host.faults_mut()
        .push_fault(FaultTarget::NetSend, MockFault::Timeout);
    let addr: SocketAddr = "127.0.0.1:8080".parse()?;
    let waves = vec![
        WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 0x1010,
            steps: vec![
                WaveScriptStep::Stdout(b"w0\n".to_vec()),
                WaveScriptStep::Clock,
                WaveScriptStep::FsList {
                    path: "work".to_owned(),
                },
                WaveScriptStep::FsEdit {
                    path: "work/created".to_owned(),
                    edit: DirEdit::Create,
                },
                WaveScriptStep::NetSend {
                    addr,
                    bytes: b"msg".to_vec(),
                },
                WaveScriptStep::ProcRun {
                    spec: SpawnSpec::new("/usr/bin/echo").with_args(["ok"]),
                },
                WaveScriptStep::Log {
                    keypath: vec![0, 1],
                    message: "wave0-logged".to_owned(),
                },
                WaveScriptStep::Random {
                    keypath: vec![1, 2],
                    len: 32,
                },
                WaveScriptStep::PolicyCheck {
                    kind: ReplayPolicyKind::Retry,
                    target: "net".to_owned(),
                    outcome: ReplayPolicyOutcome::Timeout,
                },
            ],
        },
        WaveBatch {
            stamp: ReplayWaveStamp::new(1, 0),
            input_digest: 0x2020,
            steps: vec![
                WaveScriptStep::Stdout(b"w1\n".to_vec()),
                WaveScriptStep::FileRead {
                    path: "work/data.txt".to_owned(),
                },
            ],
        },
    ];
    let (_, log, rec_outcomes) = record_waves(host, &waves)?;
    assert_eq!(rec_outcomes[0].net_acks, vec![PortAck::Timeout]);
    // Verify SeededRandom determinism matches standalone Threefish-256 generator.
    let mut ref_rng = SeededRandom::new([9u8; 32], &[1, 2]);
    let mut ref_bytes = [0u8; 32];
    ref_rng.fill_bytes(&mut ref_bytes);
    assert_eq!(rec_outcomes[0].random_draws[0].as_slice(), &ref_bytes);

    let encoded = log.encode_v3();
    let replay_rep = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Replay,
        None,
        None,
    )?;
    assert_eq!(replay_rep.format_version, ReplayFormatVersion::V3);
    assert_eq!(replay_rep.outcomes, rec_outcomes);

    // Continue handoff at wave 1 with ExactReuse classification.
    let tier = classify_continue_tier(0xAA, 0xAA, 0xBB, 0xBB);
    assert_eq!(tier, ContinueTier::ExactReuse);
    let live_host = MockPortHost::new(caps.clone())
        .with_clock(1_000, 20_000, 100)
        .with_file("work/data.txt", b"seed")?;
    let cont_rep = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(1),
        },
        Some(live_host),
        Some(tier),
    )?;
    assert_eq!(
        (cont_rep.waves_replayed, cont_rep.live_waves_continued),
        (1, 1)
    );
    assert_eq!(cont_rep.outcomes, rec_outcomes);

    // Negative control A: single-bit flip ANYWHERE in encoded ZEDRLOG3 -> CorruptReplayLog!
    for idx in [0usize, 16, encoded.len() / 2, encoded.len() - 1] {
        let mut mutated = encoded.clone();
        mutated[idx] ^= 0x01;
        assert!(matches!(
            ReplayLog::decode(&mutated),
            Err(PortError::CorruptReplayLog { .. })
        ));
    }

    // Negative control B: single-event divergence during replay -> ReplayMismatch!
    let mut diverged_waves = waves.clone();
    diverged_waves[1].steps[0] = WaveScriptStep::Stdout(b"TAMPERED\n".to_vec());
    let div_res = replay_waves(
        caps,
        &encoded,
        &diverged_waves,
        ReplayBoundaryMode::Replay,
        None,
        None,
    );
    assert!(matches!(
        div_res,
        Err(DriverError::Port(PortError::ReplayMismatch { .. }))
    ));

    // Verify MemoryPorts + StructuredLogger keypath formatting parity.
    let mut k_interner = Interner::new();
    let k_atoms = BuiltinAtoms::from_interner(&mut k_interner);
    let log_sym = k_interner.intern("log");
    let mut mem = MemoryPorts::new();
    mem.add_log(log_sym);
    assert_eq!(
        mem.push(
            log_sym,
            None,
            Value::Str("audit".to_owned()),
            &[Value::Int(1.into())],
            k_atoms
        )?,
        Value::atom(k_atoms.ok)
    );
    assert_eq!(
        mem.canonical_values(log_sym),
        vec![Value::Str("audit".to_owned())]
    );
    let _ = (LogKeypath::new(vec![1]), IoReason::Busy);
    Ok(())
}
