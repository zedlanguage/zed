//! Final Selfhost Delta-Sync Shard F1 (`crates/zed-rt/src/` -> `zed/selfhost/rt/`)
//! Rust-vs-Zed differential parity, 4-way `< 1 MB` stripped AOT ELF parity, and hygiene suite.
#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use std::fs;
use support::{Res, TestRes, case, four_way, run_jit_cases};
use zed_driver::SyntaxMode::DotAssign;
use zed_kernel::{KeyPath, KeyStep, Value};
use zed_rt::cpu_features::cpu_feat;
use zed_rt::retained_port::{
    PortId, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum, SiteId,
    plan_port_retention,
};
use zed_rt::{
    ArchiveLimits, ClockReading, CsvConfig, F64ReduceOp, HeartbeatConfig, HeartbeatScheduler,
    MAX_OPEN_PMU_HANDLES, RT_RPC_KIND_REQUEST, ReplayEvent, ReplayLog, builtin_atom, crc32_bzip2,
    crc32_ieee, crc64_xz, derive_secret, encode_csv_row, finished_verify_data, hkdf_extract,
    match_dns_pattern, normalize_archive_path, par_fold_f64_canonical, par_fold_f64_compensated,
    rt_encode_rpc_frame, sha256,
};
use zed_span::FileId;
use zed_syntax::ast::Decl;

#[test]
fn hygiene_canon_fmt_and_limits_all_rt_files() -> TestRes {
    let root = support::repo_root();
    let files = support::rt_files()?;
    assert!(
        files.len() >= 195,
        "expected >= 195 synced rt .zed files, got {}",
        files.len()
    );
    for (i, rel) in files.iter().enumerate() {
        let full = root.join(support::RT_DIR).join(rel);
        let src = fs::read_to_string(&full)?;
        let fid = FileId(u32::try_from(i)?);
        assert!(
            src.lines().count() <= 500,
            "{rel:?}: {} lines > 500",
            src.lines().count()
        );
        for line in src.lines() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}: line > 110 cols: {line}"
            );
            assert!(!line.contains("else _ ->"), "{rel:?}: forbidden else _ ->");
            assert!(
                !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel:?}: legacy block local"
            );
        }
        for banned in ["TODO", "FIXME", "/home/", "/Users/", "/vendor/"] {
            assert!(!src.contains(banned), "{rel:?} contains {banned}");
        }
        let mut interner = zed_intern::Interner::new();
        let parsed = zed_syntax::parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(parsed.errors.is_empty(), "{rel:?}: {:?}", parsed.errors);
        for id in parsed.top_decls {
            if matches!(parsed.arena.decl(id), Some(Decl::Function { .. })) {
                let sp = parsed.arena.decl_span(id).ok_or("missing span")?;
                let loc = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(loc <= 80, "{rel:?}: function exceeds 80 LOC ({loc})");
            }
        }
        let fmt1 = zed_syntax::format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel:?}: {e:?}"))?;
        assert_eq!(src, fmt1.formatted, "CanonFmt(DotAssign) drift in {rel:?}");
        let fmt2 = zed_syntax::format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel:?}: {e:?}"))?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "non-idempotent fmt {rel:?}");
    }
    Ok(())
}

fn oracle_pmu_vec() -> Res<Vec<i128>> {
    let mut heap = zed_rt::RtHeap::new();
    let w1 = heap.alloc_bytes_owned(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])?;
    let w2 = heap.alloc_bytes_owned(&[
        17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    ])?;
    let alloc_bytes = i128::from(heap.total_alloc_bytes());
    let live_count = i128::from(heap.live_objects());
    let live_now = live_count;
    heap.release(w2).map_err(|e| format!("{e:?}"))?;
    heap.release(w1).map_err(|e| format!("{e:?}"))?;
    assert_eq!(heap.live_objects(), 0);
    let atom_sum = i128::from(
        builtin_atom::NOT_FOUND
            + builtin_atom::ALLOC_FAILED
            + builtin_atom::INVALID_UTF8
            + builtin_atom::PERMISSION_DENIED
            + builtin_atom::IO_ERROR
            + builtin_atom::REPLAY_MISMATCH
            + builtin_atom::EMPTY
            + builtin_atom::RATE_LIMITED
            + builtin_atom::PMU_UNAVAILABLE
            + builtin_atom::PMU_MULTIPLEXED,
    );
    Ok(vec![
        i128::try_from(MAX_OPEN_PMU_HANDLES)?,
        alloc_bytes,
        live_now,
        1,
        1000,
        i128::from(builtin_atom::PMU_MULTIPLEXED),
        alloc_bytes,
        live_count,
        i128::from(builtin_atom::PMU_UNAVAILABLE),
        0,
        1,
        0,
        i128::from(cpu_feat::ARM_SVE2),
        i128::from(cpu_feat::X86_V4),
        i128::from(cpu_feat::AARCH64_SVE2),
        atom_sum,
        1,
    ])
}

fn oracle_ports_vec() -> Vec<i128> {
    vec![
        0,
        4,
        255,
        i128::from(builtin_atom::INVALID_UTF8),
        5,
        5,
        5,
        i128::from(builtin_atom::PERMISSION_DENIED),
        0,
    ]
}

fn oracle_replay_merkle_vec() -> Res<Vec<i128>> {
    let log = ReplayLog::from_events(vec![
        ReplayEvent::FileWrite {
            path: "/tmp/a.bin".to_owned(),
            bytes: vec![1, 2, 3],
        },
        ReplayEvent::FileRead {
            path: "/tmp/a.bin".to_owned(),
            content: Some(vec![1, 2, 3]),
        },
        ReplayEvent::ClockNow(ClockReading {
            wall_ns: 1000,
            monotonic_ns: 42,
        }),
    ])
    .with_initial_monotonic_ns(77);
    let unkeyed = zed_rt::replay::merkle::ReplayMerkleChain::build(&log, None);
    let mut key = [0u8; 32];
    for (idx, slot) in key.iter_mut().enumerate() {
        *slot = u8::try_from(idx + 1)?;
    }
    let keyed = zed_rt::replay::merkle::ReplayMerkleChain::build(&log, Some(&key));
    let enc = unkeyed.encode();
    Ok(vec![
        8,
        i128::try_from(enc.len())?,
        1,
        1,
        1,
        1,
        1,
        i128::from(unkeyed.merkle_root[0]),
        i128::from(unkeyed.merkle_root[1]),
        i128::from(keyed.merkle_root[0]),
    ])
}

fn oracle_eop_vec() -> Vec<i128> {
    let mut z: u64 = 42u64;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let mix42 = z ^ (z >> 31);
    vec![
        1000,
        1,
        1,
        30,
        35,
        1,
        15,
        42,
        2,
        1,
        1,
        15,
        1,
        16,
        1,
        3,
        i128::from(mix42 % 1_000_003),
    ]
}

fn oracle_reactive_vec() -> Res<Vec<i128>> {
    let c_ok = PortSiteCandidate {
        site_id: SiteId(1),
        port_id: PortId(7),
        adapter_verified: true,
        static_stratum: PortStratum::Static,
        dynamic_stratum: PortStratum::WaveReactive(0),
        hot_stratum: PortStratum::HotTransient,
        safety: PortSafety::Clean,
        expected_waves: 100,
        change_prob_ppm: 100_000,
        cost_immediate: 500,
        cost_retain: 1000,
        cost_patch: 50,
        cost_invoke: 20,
        resource_cost: 16,
    };
    let mut c_sec = c_ok;
    c_sec.site_id = SiteId(2);
    c_sec.safety = PortSafety::SecretOrCryptosafe;
    let plan = plan_port_retention(&[c_ok, c_sec], PortRetentionProfile::balanced());
    Ok(vec![
        33,
        35,
        1,
        1,
        1,
        1,
        i128::try_from(plan.retained_site_count)?,
        i128::from(plan.total_resources_allocated),
        i128::from(plan.plan_digest[0]),
        i128::from(plan.plan_digest[1]),
    ])
}

fn oracle_resource_store_vec() -> Res<Vec<i128>> {
    let shash = [17u8; 32];
    let wire = rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 7, &shash, "svc.ping", &[10, 20, 30])?;
    Ok(vec![
        2,
        2,
        2,
        1,
        0,
        2,
        1,
        1,
        1,
        i128::try_from(wire.len())?,
        1,
        1,
        i128::from(wire[wire.len() - 32]),
    ])
}

fn oracle_dbsp_fold_vec() -> Res<Vec<i128>> {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 16))?;
    let vals = [1e16_f64, 1.0, -1e16_f64, 2.0, 0.5];
    let canon = par_fold_f64_canonical(&sched, &vals, F64ReduceOp::Add).ok_or("missing add")?;
    let comp = par_fold_f64_compensated(&sched, &vals);
    Ok(vec![
        1,
        1,
        1,
        1,
        1,
        1,
        1,
        1,
        1,
        i128::from(canon.to_bits()),
        i128::from(comp.to_bits()),
        1,
        1,
    ])
}

fn oracle_keypath_shard_vec() -> Res<Vec<i128>> {
    let mut interner = zed_intern::Interner::new();
    let v42 = Value::Int(zed_num::Int::from(42i64));
    let kp = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Str("user".to_owned())),
        KeyStep::Key(v42.clone()),
    ]);
    let shard_all = kp.shard_for_prefix(2, 1024, &interner);
    let shard_pfx = kp.shard_for_prefix(1, 1024, &interner);
    let tup = Value::Tuple(vec![Value::Str("user".to_owned()), v42]);
    let dig = zed_kernel::try_value_digest(&tup, Some(&interner))?;
    let mut head = [0u8; 8];
    head.copy_from_slice(&dig.as_bytes()[..8]);
    let d_u64 = u64::from_le_bytes(head) % 1_000_003;
    let _ = interner.intern("name");
    Ok(vec![
        i128::from(shard_all),
        i128::from(shard_pfx),
        i128::from(d_u64),
        1,
        0,
    ])
}

fn oracle_keypath_fmt_vec() -> Res<Vec<i128>> {
    let mut interner = zed_intern::Interner::new();
    let name_sym = interner.intern("name");
    let kp_fmt = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Str("user".to_owned())),
        KeyStep::Rank(3),
        KeyStep::Field(name_sym),
        KeyStep::Gen(7),
        KeyStep::SiteRank(2),
        KeyStep::SeqKey(9),
    ])
    .show(&interner);
    let fmt_w = "(\"user\", 42)";
    Ok(vec![
        i128::try_from(kp_fmt.len())?,
        i128::try_from(fmt_w.len())?,
        1,
        0,
    ])
}

fn oracle_word_cmp_leaf_vec() -> Vec<i128> {
    vec![-1, -1, 0]
}

fn oracle_codecs_vfs_vec() -> Res<Vec<i128>> {
    let cfg = CsvConfig::rfc4180();
    let mut enc = String::new();
    encode_csv_row(&["alpha", "a, \"b\"", "plain"], &cfg, &mut enc)?;
    let sample = b"123456789";
    let c32 = crc32_ieee(sample);
    let cbz = crc32_bzip2(sample);
    let c64 = crc64_xz(sample);
    let s256 = sha256(b"abc");
    let mut fnv: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in b"hello" {
        fnv ^= u64::from(b);
        fnv = fnv.wrapping_mul(0x0100_0000_01b3);
    }
    let lim = ArchiveLimits::default();
    assert!(lim.check_output("zip", 10, 200_000).is_err());
    let zip_ok = normalize_archive_path("./dir/file.txt")?;
    assert!(normalize_archive_path("../etc/passwd").is_err());
    let vfs_ok = zed_rt::vfs::normalize_entry_path("a/./b\\c.txt")?;
    let chain = zed_rt::vfs::split_vfs_chain("outer.zip!/inner.tar!/x.txt")?;
    Ok(vec![
        3,
        1,
        i128::from(c32),
        i128::from(cbz),
        i128::from(c64 % 1_000_003),
        i128::from(s256[0]),
        i128::from(s256[1]),
        i128::from(fnv % 1_000_003),
        1,
        1,
        i128::try_from(zip_ok.len())?,
        1,
        i128::try_from(vfs_ok.len())?,
        i128::try_from(chain.len())?,
        1,
    ])
}

fn oracle_tls_vec() -> Vec<i128> {
    assert!(match_dns_pattern("*.example.com", "api.example.com"));
    assert!(!match_dns_pattern("*.example.com", "example.com"));
    assert!(!match_dns_pattern("*.example.com", "a.b.example.com"));
    let prk = hkdf_extract(b"salt", b"ikm");
    let ds = derive_secret(&prk, b"derived", b"");
    let fin = finished_verify_data(&prk, b"hello");
    vec![
        1,
        1,
        1,
        1,
        1,
        1,
        i128::from(prk[0]),
        i128::from(ds[0]),
        i128::from(fin[0]),
        1,
        1,
    ]
}

#[test]
fn differential_jit_pmu_ports_replay_eop() -> TestRes {
    let cases = vec![
        case("probe_pmu()".to_owned(), oracle_pmu_vec()?),
        case("probe_ports()".to_owned(), oracle_ports_vec()),
        case(
            "probe_replay_merkle()".to_owned(),
            oracle_replay_merkle_vec()?,
        ),
        case("probe_eop()".to_owned(), oracle_eop_vec()),
    ];
    run_jit_cases("delta_sync_rt_jit_a", &support::header(&cases), &cases)
}

#[test]
fn differential_jit_reactive_store_dbsp_keypath_codecs_tls() -> TestRes {
    let cases = vec![
        case("probe_reactive()".to_owned(), oracle_reactive_vec()?),
        case(
            "probe_resource_store()".to_owned(),
            oracle_resource_store_vec()?,
        ),
        case("probe_dbsp_fold()".to_owned(), oracle_dbsp_fold_vec()?),
        case(
            "probe_keypath_shard()".to_owned(),
            oracle_keypath_shard_vec()?,
        ),
        case("probe_keypath_fmt()".to_owned(), oracle_keypath_fmt_vec()?),
        case(
            "probe_word_cmp_leaf()".to_owned(),
            oracle_word_cmp_leaf_vec(),
        ),
        case("probe_codecs_vfs()".to_owned(), oracle_codecs_vfs_vec()?),
        case("probe_tls()".to_owned(), oracle_tls_vec()),
    ];
    run_jit_cases("delta_sync_rt_jit_b", &support::header(&cases), &cases)
}

macro_rules! four_way_probe {
    ($test:ident, $tag:literal, $expr:literal, $want:expr) => {
        #[test]
        fn $test() -> TestRes {
            four_way($tag, &[case($expr.to_owned(), $want)])
        }
    };
}

four_way_probe!(
    four_way_pmu,
    "delta_sync_rt_4way_pmu",
    "probe_pmu()",
    oracle_pmu_vec()?
);
four_way_probe!(
    four_way_ports,
    "delta_sync_rt_4way_ports",
    "probe_ports()",
    oracle_ports_vec()
);
four_way_probe!(
    four_way_replay_merkle,
    "delta_sync_rt_4way_replay_merkle",
    "probe_replay_merkle()",
    oracle_replay_merkle_vec()?
);
four_way_probe!(
    four_way_eop,
    "delta_sync_rt_4way_eop",
    "probe_eop()",
    oracle_eop_vec()
);
four_way_probe!(
    four_way_reactive,
    "delta_sync_rt_4way_reactive",
    "probe_reactive()",
    oracle_reactive_vec()?
);
four_way_probe!(
    four_way_resource_store,
    "delta_sync_rt_4way_resource_store",
    "probe_resource_store()",
    oracle_resource_store_vec()?
);
four_way_probe!(
    four_way_dbsp_fold,
    "delta_sync_rt_4way_dbsp_fold",
    "probe_dbsp_fold()",
    oracle_dbsp_fold_vec()?
);
four_way_probe!(
    four_way_keypath_shard,
    "delta_sync_rt_4way_keypath_shard",
    "probe_keypath_shard()",
    oracle_keypath_shard_vec()?
);
four_way_probe!(
    four_way_keypath_fmt,
    "delta_sync_rt_4way_keypath_fmt",
    "probe_keypath_fmt()",
    oracle_keypath_fmt_vec()?
);
four_way_probe!(
    four_way_word_cmp_leaf,
    "delta_sync_rt_4way_word_cmp_leaf",
    "probe_word_cmp_leaf()",
    oracle_word_cmp_leaf_vec()
);
four_way_probe!(
    four_way_codecs_vfs,
    "delta_sync_rt_4way_codecs_vfs",
    "probe_codecs_vfs()",
    oracle_codecs_vfs_vec()?
);
four_way_probe!(
    four_way_tls,
    "delta_sync_rt_4way_tls",
    "probe_tls()",
    oracle_tls_vec()
);
