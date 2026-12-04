//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-01a/net-proc`: Threefish-256 `seededRandom`, structured `log`,
//! `ResourceFinalizerRegistry::release_all` over real open port handles,
//! `SandboxedFs::list_dir`, and loopback TCP framed transfers.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::port_fs::SandboxedFs;
use zed_rt::port_log::{
    LogClock, LogKeypath, LogMode, SeededRandom, StructuredLogger, THREEFISH256_BLOCK_BYTES,
};
use zed_rt::port_net::{NetGrant, NetHost, NetResourceTable, PortRange};
use zed_rt::{ClockReading, PortCaps, ResourceFinalizerRegistry};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

static BENCH_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct BenchDirGuard {
    path: PathBuf,
    path_str: String,
}

impl BenchDirGuard {
    fn create(n_files: usize) -> Result<Self, std::io::Error> {
        let id = BENCH_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_rt_fs_bench_{}_{}", std::process::id(), id));
        fs::create_dir_all(&dir)?;
        for i in 0..n_files {
            // Deliberately unsorted file naming to exercise deterministic UTF-8 sort.
            let rank = (i * 37 + 13) % n_files;
            let p = dir.join(format!("{rank:04}_{i:04}_zed_sandbox_entry_file.dat"));
            fs::write(p, b"x")?;
        }
        let path_str = dir
            .to_str()
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidData, "non-UTF-8 path"))?
            .to_owned();
        Ok(Self {
            path: dir,
            path_str,
        })
    }

    fn path_str(&self) -> &str {
        &self.path_str
    }
}

impl Drop for BenchDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[port_net_proc_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
) -> TestResult {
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

#[test]
fn port_net_proc_hardware_pmu_scaling_suite() -> TestResult {
    // 1. `seededRandom` Threefish-256 generation (`1_024 -> 8_192` 32-byte blocks):
    //    `<= 9.0x` work, strictly `0 -> 0` B (`ExpectZero`) into pre-allocated slice.
    let r_rng = check_scaling_fresh(
        "seeded_random_threefish256_zero_alloc_1024_to_8192_blocks",
        1_024,
        3,
        |blocks| {
            let rng = SeededRandom::from_u64(0x0123_4567_89AB_CDEF, &[7, 42, 99]);
            let buf = vec![0u8; blocks * THREEFISH256_BLOCK_BYTES];
            (rng, buf)
        },
        |(mut rng, mut buf)| {
            rng.fill_bytes(&mut buf);
            black_box((rng, buf))
        },
    )?;
    assert_linear(
        &r_rng,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Structured `log` sanitization + keypath-canonical emission (`512 -> 4_096` entries):
    //    `<= 9.0x` work & heap bytes (`MustAllocate`).
    let r_log = check_scaling_fresh(
        "structured_log_sanitize_and_precise_order_512_to_4096",
        512,
        3,
        |n| {
            let caps = PortCaps::deny_all().with_log(true);
            let logger = StructuredLogger::new(
                caps,
                LogMode::Precise,
                LogClock::injected(
                    ClockReading {
                        wall_ns: 1_000_000,
                        monotonic_ns: 100,
                    },
                    1,
                ),
            );
            let items: Vec<(LogKeypath, String)> = (0..n)
                .map(|i| {
                    let rev = (n - 1 - i) as u64;
                    (
                        LogKeypath::new(vec![rev / 64, rev % 64]),
                        format!("event#{i}\nforged\x1b[31m\tvalue={rev}"),
                    )
                })
                .collect();
            (logger, items)
        },
        |(mut logger, items)| {
            let expected = items.len();
            for (kp, msg) in items {
                logger.log(kp, &msg).expect("log entry");
            }
            let drained = logger.drain_entries();
            assert_eq!(drained.len(), expected);
            black_box((logger, drained))
        },
    )?;
    assert_linear(
        &r_log,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. `ResourceFinalizerRegistry::release_all` closing `32 -> 256` real open port handles
    //    in strict DAG postorder with `<= 9.0x` work and strictly `0 -> 0` B (`ExpectZero`)!
    let r_rel = check_scaling_fresh(
        "finalizer_registry_release_all_port_handles_32_to_256",
        32,
        3,
        |n| {
            let caps =
                PortCaps::deny_all().allow_net_listen(NetGrant::loopback_v4(PortRange::any()));
            let host = NetHost::new(caps);
            let addr: SocketAddr = "127.0.0.1:0".parse().expect("loopback");
            let mut table = NetResourceTable::with_capacity(n);
            let mut reg = ResourceFinalizerRegistry::new();
            // Build 8 concurrent listener->socket DAG chains of length n/8 so
            // `release_all` exercises multi-root BinaryHeap ordering + DAG postorder
            // across N -> 8N real open OS sockets in O(N) with 0 heap allocation.
            let mut chain_tails = [None; 8];
            for i in 0..n {
                let lane = i % 8;
                let deps: Vec<_> = chain_tails[lane].into_iter().collect();
                let h = if i < 8 {
                    host.listen_registered(addr, &deps, &mut table, &mut reg)
                        .expect("listen")
                } else {
                    host.bind_udp_registered(addr, &deps, &mut table, &mut reg)
                        .expect("bind udp")
                };
                chain_tails[lane] = Some(h.resource_id());
            }
            (table, reg, n)
        },
        |(mut table, mut reg, n)| {
            let released = reg.release_all(&mut table);
            assert_eq!(released, n);
            assert_eq!(table.open_count(), 0);
            black_box((table, reg, released))
        },
    )?;
    assert_linear(
        &r_rel,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 4. `fs::dir` sorted listing (`256 -> 2_048` files) via anti-TOCTOU `SandboxedFs`:
    //    `<= 9.0x` work & bytes (`MustAllocate`, zero setup/cleanup noise inside closure).
    let r_fs = check_scaling_fresh(
        "sandboxed_fs_dir_sorted_listing_256_to_2048",
        256,
        3,
        |n| {
            let guard = BenchDirGuard::create(n).expect("create bench dir");
            let caps = PortCaps::deny_all()
                .allow_read(guard.path_str())
                .expect("allow_read");
            let sfs = SandboxedFs::new(caps);
            let path = guard.path_str().to_owned();
            (guard, sfs, path, n)
        },
        |(guard, sfs, path, n)| {
            let entries = sfs.list_dir(&path).expect("list_dir");
            assert_eq!(entries.len(), n);
            black_box((guard, sfs, path, entries))
        },
    )?;
    assert_linear(
        &r_fs,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Loopback TCP framed transfer (`128 -> 1_024` 256-byte chunks) in lockstep:
    //    `<= 9.0x` work and strictly `0 -> 0` B (`ExpectZero`) steady-state buffer reuse!
    let r_tcp = check_scaling_fresh(
        "loopback_tcp_framed_transfer_128_to_1024_chunks",
        128,
        3,
        |n| {
            let caps = PortCaps::deny_all()
                .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
                .allow_net_connect(NetGrant::loopback_v4(PortRange::ephemeral()));
            let host = NetHost::new(caps);
            let listener = host
                .listen("127.0.0.1:0".parse().expect("lo"))
                .expect("listen");
            let addr = listener.local_addr().expect("addr");
            let client = host.connect(addr, None).expect("connect");
            let (server, _) = listener.accept().expect("accept");
            client.set_nodelay(true).expect("nodelay client");
            server.set_nodelay(true).expect("nodelay server");
            let payload = vec![0xA5u8; 256];
            let recv_buf = Vec::with_capacity(256);
            (listener, client, server, payload, recv_buf, n)
        },
        |(listener, mut client, mut server, payload, mut recv_buf, n)| {
            let mut total = 0usize;
            for _ in 0..n {
                client.write_frame(&payload).expect("write_frame");
                total += server
                    .read_frame_into(&mut recv_buf, 1024, None)
                    .expect("read_frame_into");
            }
            assert_eq!(total, n * 256);
            black_box((listener, client, server, payload, recv_buf, total))
        },
    )?;
    assert_linear(
        &r_tcp,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 6. Negative control A: quadratic O(n^2) work MUST be rejected with `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "port_net_proc_quadratic_neg_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[port_net_proc_scaling] quadratic neg control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 7. Negative control B: heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let neg_alloc = check_scaling(
        "port_net_proc_alloc_neg_control_for_expect_zero",
        64,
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
