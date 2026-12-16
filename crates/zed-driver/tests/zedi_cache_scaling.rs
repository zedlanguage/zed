//! Hardware-PMU `1x -> 8x` scaling & fail-closed negative-control suite for `.zedi`
//! interface-hash cutoff and bounded-LRU `$ZED_CACHE_DIR` (`§9.2` / `§10.2`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver --test zedi_cache_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_driver::{
    ZEDI_ABI_TAG, ZediCacheConfig, ZediCacheLookup, ZediDepDigest, ZediDiskCache, ZediExportItem,
    ZediLruIndex, ZediUnitInput, ZediWorkspaceCutoff, build_zedi_summary, compute_zedi_cache_key,
    decode_zedi, encode_zedi,
};
use zed_hash::{Digest, Domain, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-pmu-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    dir
}

fn digest_of(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(label);
    h.finish()
}

fn make_unit_input(idx: usize, deps: Vec<ZediDepDigest>, payload_bytes: usize) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: format!("ws/u_{idx:05}"),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: vec![ZediExportItem {
            name: "compute".to_owned(),
            signature: "(x: int, y: int) -> int".to_owned(),
            effects: vec!["pure".to_owned()],
            caps: vec![],
        }],
        private_body: format!("x + y + {idx}"),
        deps,
        s0_payload: vec![(idx & 0xFF) as u8; payload_bytes],
    }
}

/// Scaling check 1: Warm `.zedi` lookup is `O(1)` in total cached entries (`1x -> 8x <= 1.5x`).
///
/// Uses `check_scaling` (borrowed `&I`, zero setup/teardown inside measured closure) for both
/// zero-allocation `ZediLruIndex::contains` + `touch` MRU short-circuit (`ExpectZero`) and warm
/// on-disk `.zedi` hit (`MustAllocate`).
#[test]
fn pmu_scaling_warm_zedi_lookup_o1() -> TestRes {
    let probes = 256usize;

    // 1a. Pure zero-allocation O(1) LRU index warm probe + MRU short-circuit.
    let rep_idx = check_scaling(
        "zedi_lru_warm_probe_o1",
        256,
        5,
        |n| {
            let mut idx = ZediLruIndex::new(u64::MAX, n + 16);
            let mut hot = Digest::ZERO;
            for i in 0..n {
                let k = compute_zedi_cache_key(
                    &format!("m/{i}"),
                    ZEDI_ABI_TAG,
                    digest_of(&i.to_string()),
                    &[],
                );
                idx.insert_and_evict(k, 256);
                if i + 1 == n {
                    hot = k;
                }
            }
            (RefCell::new(idx), hot)
        },
        |(idx_cell, hot)| {
            let mut idx = idx_cell.borrow_mut();
            let mut hits = 0usize;
            for _ in 0..probes {
                if idx.contains(hot) && idx.touch(*hot) {
                    hits += 1;
                }
            }
            assert_eq!(hits, probes);
            black_box(hits)
        },
    )?;
    rep_idx.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_idx.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[pmu] zedi_lru_warm_probe_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_idx.work_ratio, rep_idx.metric, rep_idx.bytes_small, rep_idx.bytes_large
    );

    // 1b. Warm on-disk `.zedi` hit lookup O(1) independent of cache population size.
    let mut dirs_to_clean: Vec<PathBuf> = Vec::new();
    let rep_disk = check_scaling(
        "zedi_disk_warm_hit_o1",
        128,
        5,
        |n| {
            let dir = fresh_temp_dir("warm-disk");
            dirs_to_clean.push(dir.clone());
            let cfg = ZediCacheConfig {
                root: dir,
                max_bytes: 256 * 1024 * 1024,
                max_entries: n + 16,
                no_cache: false,
            };
            let mut cache = ZediDiskCache::open(cfg).ok();
            let mut hot = Digest::ZERO;
            if let Some(c) = cache.as_mut() {
                for i in 0..n {
                    let inp = make_unit_input(i, vec![], 64);
                    let sum = build_zedi_summary(&inp);
                    let k =
                        compute_zedi_cache_key(&inp.unit_path, ZEDI_ABI_TAG, sum.body_hash, &[]);
                    let _ = c.put(k, &sum);
                    if i + 1 == n {
                        hot = k;
                    }
                }
            }
            (RefCell::new(cache), hot)
        },
        |(cache_cell, hot)| {
            let mut guard = cache_cell.borrow_mut();
            let mut hits = 0usize;
            if let Some(c) = guard.as_mut() {
                for _ in 0..16 {
                    if matches!(c.get(*hot), ZediCacheLookup::Hit(_)) {
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, 16);
            black_box(hits)
        },
    )?;
    for d in dirs_to_clean {
        let _ = fs::remove_dir_all(d);
    }
    rep_disk.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_disk.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[pmu] zedi_disk_warm_hit_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep_disk.work_ratio, rep_disk.metric, rep_disk.bytes_small, rep_disk.bytes_large
    );
    Ok(())
}

/// Scaling check 2: `.zedi` serialize + BLAKE3 verify is linear `O(n)` (`1x -> 8x <= 9.0x`).
#[test]
fn pmu_scaling_zedi_serialize_and_verify_on() -> TestRes {
    let rep = check_scaling(
        "zedi_serialize_verify_on",
        64 * 1024,
        5,
        |n| build_zedi_summary(&make_unit_input(1, vec![], n)),
        |sum| {
            let frame = encode_zedi(sum);
            let ok_len = decode_zedi(&frame).map(|d| d.s0_payload.len()).unwrap_or(0);
            assert!(ok_len > 0);
            black_box(ok_len)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <= 9.0x preferred ceiling, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[pmu] zedi_serialize_verify_on: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// Scaling check 3: Single-leaf private-body incremental cutoff is `O(1)` in total workspace size
/// (`1x -> 8x <= 1.5x`).
#[test]
fn pmu_scaling_single_leaf_private_body_cutoff_o1() -> TestRes {
    let rep = check_scaling(
        "zedi_private_body_cutoff_o1",
        128,
        5,
        |n| {
            let mut ws = ZediWorkspaceCutoff::new();
            let leaf_inp = make_unit_input(0, vec![], 128);
            let leaf_sum = build_zedi_summary(&leaf_inp);
            let leaf_dep = ZediDepDigest {
                unit: leaf_sum.unit_path.clone(),
                interface_hash: leaf_sum.interface_hash,
            };
            ws.register_unit(leaf_sum);
            for i in 1..n {
                let inp = make_unit_input(i, vec![leaf_dep.clone()], 64);
                ws.register_unit(build_zedi_summary(&inp));
            }
            let mut edited_leaf = leaf_inp;
            edited_leaf.private_body = "x * 7 + y + 99".to_owned();
            (RefCell::new(ws), edited_leaf)
        },
        |(ws_cell, edit)| {
            let mut ws = ws_cell.borrow_mut();
            let plan = ws.apply_edits(std::slice::from_ref(edit));
            assert_eq!(plan.cutoff_units.len(), 1);
            assert!(plan.invalidated_dependents.is_empty());
            black_box(plan.cutoff_units.len())
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[pmu] zedi_private_body_cutoff_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// Scaling check 4: Fail-closed negative controls proving the PMU harness catches both
/// super-linear work regressions (`>= 10.5x`) and hidden allocations (`ExpectZero`).
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // Negative control A: quadratic work trips hard scaling limit fail-closed.
    let quad = check_scaling_fresh(
        "neg_ctrl_quadratic_work",
        128,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "expected quadratic negative control to fail closed"
    );

    // Negative control B: hidden heap allocation trips ExpectZero fail-closed.
    let alloc_rep = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "expected hidden allocation to fail ExpectZero"
    );
    Ok(())
}
