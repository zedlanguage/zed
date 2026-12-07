//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `zed_rt::vfs`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1` and `dev`).
//!
//! Enforces:
//! 1. `vfs_zero_copy_subslice_and_cached_read_at_o1_zero_alloc`: `O(1)`
//!    `VfsSlice::subslice` + `VfsSlice::read_at` across `1x -> 8x` container
//!    scale stays constant (`<= 1.5x` work, **`0 -> 0 B` `BytesExpectation::ExpectZero`**).
//! 2. `vfs_archive_mount_walk_and_extract_linear_scaling`: `1x -> 8x` nested
//!    container mount + `walk_recursive` + multi-entry extraction scales linearly
//!    (`<= 9.0x` preferred work & heap bytes, `BytesExpectation::MustAllocate`).
//! 3. `vfs_lru_cache_eviction_churn_linear_scaling`: `1x -> 8x` bounded `O(log K)`
//!    `VfsSliceCache` insert + eviction churn scales near-linearly (`<= 9.0x`
//!    preferred work & heap bytes, `BytesExpectation::MustAllocate`).
//! 4. `vfs_scaling_negative_controls`: proves quadratic work (`WorkLimitExceeded`),
//!    unexpected allocation (`UnexpectedAllocation`), and linear-as-`O(1)`
//!    (`SublinearLimitExceeded`) all fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, VfsCacheKey, VfsCachePolicy, VfsEntryKind, VfsMount,
    VfsMountContext, VfsResourceTracker, VfsSlice, VfsSliceCache, crc32_ieee,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn build_stored_zip_with_n_entries(n: usize, payload_len: usize) -> Vec<u8> {
    let payload: Vec<u8> = (0..payload_len)
        .map(|i| ((i * 13 + 5) & 0xFF) as u8)
        .collect();
    let crc = crc32_ieee(&payload);
    let mut out = Vec::with_capacity(n * (payload_len + 128) + 64);
    let mut cd = Vec::with_capacity(n * 80);

    for idx in 0..n {
        let name = format!("dir/entry_{idx:05}.bin");
        let nb = name.as_bytes();
        let lfh_off = out.len() as u32;

        out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(nb);
        out.extend_from_slice(&payload);

        cd.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        cd.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        cd.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&lfh_off.to_le_bytes());
        cd.extend_from_slice(nb);
    }

    let cd_off = out.len() as u32;
    let cd_size = cd.len() as u32;
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(n as u16).to_le_bytes());
    out.extend_from_slice(&(n as u16).to_le_bytes());
    out.extend_from_slice(&cd_size.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    let bytes_ratio = report
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", report.name))?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{}: work {:.2}x > preferred {:.2}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "{}: bytes {:.2}x > preferred {:.2}x",
        report.name,
        bytes_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn vfs_zero_copy_subslice_and_cached_read_at_o1_zero_alloc() -> TestRes {
    let report = check_scaling(
        "vfs_subslice_read_at_o1",
        32,
        RUNS,
        |n| {
            let zip_bytes = build_stored_zip_with_n_entries(n, 2048);
            let ctx =
                VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
            let mount_res = VfsMount::open_slice(VfsSlice::from_bytes(zip_bytes), ctx);
            assert!(
                mount_res.is_ok(),
                "setup VfsMount::open_slice failed: {mount_res:?}"
            );
            let target = format!("dir/entry_{:05}.bin", n / 2);
            let entry_res = mount_res.and_then(|m| m.open_entry(&target, AccessHint::RandomAccess));
            assert!(
                entry_res.is_ok(),
                "setup VfsMount::open_entry({target}) failed: {entry_res:?}"
            );
            entry_res
        },
        |slice_res| {
            assert!(slice_res.is_ok(), "invalid setup slice");
            let mut buf = [0u8; 64];
            let mut acc = 0u64;
            let mut ok_iters = 0usize;
            if let Ok(slice) = slice_res {
                for i in 0..2_048usize {
                    let off = ((i * 29) % 1984) as u64;
                    let sub_res = slice.subslice(black_box(off), 64);
                    assert!(sub_res.is_ok(), "subslice failed at off={off}: {sub_res:?}");
                    if let Ok(sub) = sub_res {
                        let read_res = sub.read_exact_at(0, &mut buf);
                        assert!(read_res.is_ok(), "read_exact_at failed: {read_res:?}");
                        acc = acc.wrapping_add(u64::from(buf[0]) + u64::from(buf[63]) + 1);
                        ok_iters += 1;
                    }
                }
            }
            assert_eq!(ok_iters, 2_048);
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={} -> {} B metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn vfs_archive_mount_walk_and_extract_linear_scaling() -> TestRes {
    let report = check_scaling(
        "vfs_mount_walk_extract_linear",
        32,
        RUNS,
        |n| {
            let zip_bytes = build_stored_zip_with_n_entries(n, 512);
            (n, VfsSlice::from_bytes(zip_bytes))
        },
        |(n, zip_slice)| {
            let ctx =
                VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
            let tracker = ctx.tracker.clone();
            let mount_res = VfsMount::open_slice(zip_slice.clone(), ctx);
            assert!(mount_res.is_ok(), "open_slice failed: {mount_res:?}");
            let mut sum = 0u64;
            let mut extracted = 0usize;
            if let Ok(mount) = mount_res {
                let walk_res = mount.walk_recursive(2);
                assert!(walk_res.is_ok(), "walk_recursive failed: {walk_res:?}");
                if let Ok(walked) = walk_res {
                    for item in &walked {
                        if item.meta.kind == VfsEntryKind::File {
                            let sl_res =
                                mount.open_entry(&item.meta.path, AccessHint::SingleSequential);
                            assert!(sl_res.is_ok(), "open_entry failed: {sl_res:?}");
                            if let Ok(sl) = sl_res {
                                let data_res = sl.read_all(4096);
                                assert!(data_res.is_ok(), "read_all failed: {data_res:?}");
                                if let Ok(data) = data_res {
                                    sum = sum.wrapping_add(u64::from(crc32_ieee(&data)));
                                    extracted += 1;
                                }
                            }
                        }
                    }
                }
                drop(mount);
            }
            let st = tracker.snapshot();
            assert_eq!(extracted, *n);
            assert_eq!(st.open_fds, 0);
            assert_eq!(st.live_spill_files, 0);
            assert!(sum > 0);
            black_box(sum)
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn vfs_lru_cache_eviction_churn_linear_scaling() -> TestRes {
    let report = check_scaling(
        "vfs_lru_eviction_churn_linear",
        512,
        RUNS,
        |n| {
            let parent = VfsSlice::from_bytes(b"lru-parent".to_vec());
            let keys: Vec<VfsCacheKey> = (0..n)
                .map(|i| VfsCacheKey::new(&parent, &format!("k_{i:05}")))
                .collect();
            let val = VfsSlice::from_bytes(vec![0x5Au8; 64]);
            (keys, val)
        },
        |(keys, val)| {
            // Bounded capacity holds 128 x 64 B = 8192 B, forcing N - 128 LRU evictions!
            let cache = VfsSliceCache::new(128 * 64, 0);
            let tracker = VfsResourceTracker::new();
            for k in keys {
                cache.insert(k.clone(), val.clone(), &tracker);
            }
            let st = tracker.snapshot();
            assert_eq!(st.cache_evictions, (keys.len() - 128) as u64);
            assert_eq!(cache.stats().mem_entries, 128);
            black_box(st.cache_evictions)
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn vfs_scaling_negative_controls() -> TestRes {
    let quad = check_scaling(
        "vfs_neg_quad",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "vfs_neg_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin = check_scaling(
        "vfs_neg_linear_as_o1",
        1_024,
        RUNS,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut sum = 0u64;
            for &x in xs {
                sum = sum.wrapping_add(black_box(x ^ 0xA5A5));
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
