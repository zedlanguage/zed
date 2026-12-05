//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-01a/port-audit` (`design/03-05 §5.2`, `design/03-06 §§6.1–6.10`, `F-20`):
//! - (a) `StoreTxn::begin` persistent snapshot open `O(1)` scaling across
//!   `N = 512 -> 4_096` committed rows (`<= 1.5x` instr & bytes), plus an
//!   `O(N)` full-table-clone negative control rejected by `SublinearLimitExceeded`.
//! - (b) `port-types` `O(V + E)` linearity / `mustConsume` validation (`128 -> 1_024` handles).
//! - (c) `port_policy` steady-state bounded ring (`2_048 -> 16_384` ops, `0 -> 0 B` `ExpectZero`).
//! - (d) `seededRandom` Threefish-256 (`1_024 -> 8_192` 32-byte draws, `0 -> 0 B` `ExpectZero`).
//! - (e) `ZEDRLOG3` end-to-end `record_waves -> encode_v3 -> replay_waves` (`64 -> 512` waves).
//! - (f) Explicit quadratic `WorkLimitExceeded` and `ExpectZero` `UnexpectedAllocation`
//!   negative controls proving every scaling and allocation check can fail.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::net::SocketAddr;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::ports::{MustConsumeDecl, check_zir_must_consume};
use zed_driver::{ReplayBoundaryMode, WaveBatch, WaveScriptStep, record_waves, replay_waves};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::port_log::{LogMode, SeededRandom};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_policy::{BoundedPortQueue, CircuitBreaker, QueuePushOutcome, RateLimiter};
use zed_rt::port_proc::{ProcGrant, ProcStatus, RunOutput, SpawnSpec};
use zed_rt::port_types::{CommitStrength, OverflowPolicy};
use zed_rt::{
    MockPortHost, PortCaps, ReplayPolicyKind, ReplayPolicyOutcome, ReplayWaveStamp,
    ResourceFinalizerRegistry, Store, StoreColType, StoreColumn, StoreRow, StoreSchema, StoreTxn,
    StoreValue,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r5_ports_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn populated_store(
    n_rows: usize,
) -> Result<(Store, ResourceFinalizerRegistry<Store>), Box<dyn Error>> {
    let schema = StoreSchema::new(
        "o1_snap",
        zed_rt::StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Int64),
        ],
    )?;
    let mut store = Store::new(schema);
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut tx = StoreTxn::begin(&mut store, &mut reg)?;
    for i in 0..n_rows {
        tx.put(
            format!("k{i:05}"),
            StoreRow::new()
                .with_col("id", StoreValue::Int(i as i64))
                .with_col("val", StoreValue::Int((i as i64) * 7)),
        );
    }
    tx.commit(&mut store, &mut reg)?;
    Ok((store, reg))
}

fn build_linear_must_consume_zir(
    n: usize,
) -> Result<(ZirModule, MustConsumeDecl, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let tag = interner.intern("StoreTxn");
    let commit_sym = interner.intern("commit");
    let rollback_sym = interner.intern("rollback");
    let txn_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);

    let gen_fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::State(tag)],
    });
    let mut b = ModuleBuilder::new();
    let (f_begin, r_begin, pb) = b.begin_function(
        interner.intern("beginTxn"),
        &[
            ParamSpec::new(gen_fn_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, raw_tx) = b.emit_apply(
        r_begin,
        ApplyTarget::Indirect,
        &[pb[0], pb[1]],
        std::slice::from_ref(&txn_f),
        sp,
    )?;
    b.set_region_results(r_begin, &[raw_tx[0]])?;

    let (f_commit, r_commit, _) =
        b.begin_function(commit_sym, &[ParamSpec::new(txn_f.clone())], false, sp)?;
    let (_, one) = b.emit_const(r_commit, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(r_commit, &[one])?;

    let (f_main, r_main, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(gen_fn_f)],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (_, mut acc) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    for _ in 0..n {
        let (_, tx_v) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_begin),
            &[pm[0], acc],
            std::slice::from_ref(&txn_f),
            sp,
        )?;
        let (_, done_v) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[tx_v[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, next_acc) =
            b.emit_prim(r_main, PrimOp::Add, &[acc, done_v[0]], int_f.clone(), sp)?;
        acc = next_acc;
    }
    b.set_region_results(r_main, &[acc])?;
    let module = b.finish();
    validate_module(&module)?;
    let decl = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![commit_sym, rollback_sym],
        else_msg: "consume StoreTxn via commit or rollback".to_owned(),
        on_abort: Some(rollback_sym),
        decl_span: sp,
    };
    Ok((module, decl, interner))
}

fn build_zedrlog3_waves(
    n_waves: usize,
) -> Result<(PortCaps, MockPortHost, Vec<WaveBatch>), Box<dyn Error>> {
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
    let mut host = MockPortHost::new(caps.clone())
        .with_clock(1_000, 10_000, 10)
        .with_log_mode(LogMode::Precise)
        .with_random_seed([5u8; 32])
        .with_file("work/f.txt", b"ok")?;
    let addr: SocketAddr = "127.0.0.1:8080".parse()?;
    let mut waves = Vec::with_capacity(n_waves);
    for w in 0..n_waves as u64 {
        host.proc_mut().script_run(
            "/usr/bin/echo",
            vec!["ok".to_owned()],
            RunOutput {
                stdout: b"ok\n".to_vec(),
                stderr: Vec::new(),
                status: ProcStatus::Ok,
            },
        );
        waves.push(WaveBatch {
            stamp: ReplayWaveStamp::new(w, 0),
            input_digest: w.wrapping_mul(0x9E37_79B9),
            steps: vec![
                WaveScriptStep::Stdout(b"w".to_vec()),
                WaveScriptStep::Clock,
                WaveScriptStep::NetSend {
                    addr,
                    bytes: b"p".to_vec(),
                },
                WaveScriptStep::ProcRun {
                    spec: SpawnSpec::new("/usr/bin/echo").with_args(["ok"]),
                },
                WaveScriptStep::Log {
                    keypath: vec![w],
                    message: "ok".to_owned(),
                },
                WaveScriptStep::Random {
                    keypath: vec![1],
                    len: 16,
                },
                WaveScriptStep::PolicyCheck {
                    kind: ReplayPolicyKind::Breaker,
                    target: "net".to_owned(),
                    outcome: ReplayPolicyOutcome::Ok,
                },
            ],
        });
    }
    Ok((caps, host, waves))
}

#[test]
fn r5_ports_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // (a) StoreTxn::begin persistent snapshot open O(1) across N = 512 -> 4_096 committed rows!
    let r_open_o1 = check_scaling_fresh(
        "store_txn_open_o1_512_to_4096_rows",
        512,
        3,
        |n_rows| populated_store(n_rows).expect("populated store"),
        |(mut store, mut reg)| {
            let mut sum_gen = 0u64;
            for _ in 0..64 {
                let tx = StoreTxn::begin(&mut store, &mut reg).expect("begin txn");
                sum_gen = sum_gen.wrapping_add(tx.base_gen());
                tx.rollback(&mut store, &mut reg).expect("rollback txn");
            }
            assert_eq!(store.active_txn_count(), 0);
            black_box((store, reg, sum_gen))
        },
    )?;
    log_report(&r_open_o1);
    r_open_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    if let Some(br) = r_open_o1.bytes_ratio {
        assert!(br <= 1.5, "store_txn_open_o1 bytes ratio {br:.2}x > 1.5x");
    }

    // (b) port-types O(V + E) linearity / mustConsume check: N = 128 -> 1_024 handles.
    let r_mc = check_scaling(
        "port_types_must_consume_128_to_1024",
        128,
        3,
        |n| build_linear_must_consume_zir(n).expect("build ZIR"),
        |(module, decl, interner)| {
            let diags =
                check_zir_must_consume(module, std::slice::from_ref(decl), interner, None, |_| {
                    Some("tx")
                });
            assert!(diags.is_empty());
            black_box(diags)
        },
    )?;
    assert_linear(
        &r_mc,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // (c) port_policy steady-state bounded ring + breaker + rate limiter: 0 -> 0 B ExpectZero!
    let r_policy = check_scaling_fresh(
        "port_policy_steady_ring_zero_alloc_2048_to_16384",
        2_048,
        3,
        |n| {
            let mut q = BoundedPortQueue::<u64>::new(16, OverflowPolicy::DropOldest).expect("q");
            for i in 0..16u64 {
                assert_eq!(q.push(i), QueuePushOutcome::Enqueued);
            }
            let cb = CircuitBreaker::new(4, 500).expect("cb");
            let rl = RateLimiter::new(100, 1_000, 0).expect("rl");
            (n, q, cb, rl)
        },
        |(n, mut q, mut cb, mut rl)| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                let now = i * 25;
                if let QueuePushOutcome::DroppedOldest(v) = q.push(i) {
                    acc = acc.wrapping_add(v);
                }
                rl.try_acquire(now).expect("rate");
                cb.allow_request(now).expect("breaker");
                cb.record_success();
            }
            assert_eq!(q.dropped_count(), n as u64);
            black_box((q, cb, rl, acc))
        },
    )?;
    assert_linear(
        &r_policy,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // (d) seededRandom Threefish-256 O(N) draws: 1_024 -> 8_192 x 32 B, 0 -> 0 B ExpectZero!
    let r_rng = check_scaling_fresh(
        "seeded_random_threefish256_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| (n, SeededRandom::new([0x42; 32], &[1, 2, 3]), [0u8; 32]),
        |(n, mut rng, mut buf)| {
            let mut acc = 0u64;
            for _ in 0..n {
                rng.fill_bytes(&mut buf);
                acc = acc.wrapping_add(u64::from(buf[0]));
            }
            black_box((rng, buf, acc))
        },
    )?;
    assert_linear(
        &r_rng,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // (e) ZEDRLOG3 end-to-end record_waves -> encode_v3 -> replay_waves: 64 -> 512 waves!
    let r_zedrlog3 = check_scaling_fresh(
        "zedrlog3_e2e_record_encode_replay_64_to_512_waves",
        64,
        3,
        |n| build_zedrlog3_waves(n).expect("waves"),
        |(caps, host, waves)| {
            let (host_after, log, rec_out) = record_waves(host, &waves).expect("record");
            let encoded = log.encode_v3();
            let rep = replay_waves(
                caps,
                &encoded,
                &waves,
                ReplayBoundaryMode::Replay,
                None,
                None,
            )
            .expect("replay");
            assert_eq!(rep.waves_replayed, waves.len());
            assert_eq!(rep.outcomes.len(), rec_out.len());
            black_box((host_after, log, encoded, rep, rec_out, waves))
        },
    )?;
    assert_linear(
        &r_zedrlog3,
        BytesExpectation::MustAllocate,
        4.5,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // (f1) Negative control: naive O(N) full-table BTreeMap::clone MUST fail Sublinear(<= 1.5x)!
    let neg_full_copy = check_scaling(
        "neg_ctrl_full_table_clone_vs_o1_snapshot",
        512,
        3,
        |n| {
            let mut m = BTreeMap::new();
            for i in 0..n {
                m.insert(format!("k{i:05}"), i as u64);
            }
            m
        },
        |table| {
            let snap = table.clone();
            assert_eq!(snap.len(), table.len());
            black_box(snap)
        },
    )?;
    assert!(matches!(
        neg_full_copy.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // (f2) Negative control: quadratic O(N^2) work MUST fail with WorkLimitExceeded!
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_port_audit",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // (f3) Negative control: unexpected per-op allocation MUST fail ExpectZero!
    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc_expect_zero",
        128,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
