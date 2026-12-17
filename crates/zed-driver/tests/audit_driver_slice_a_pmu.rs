//! Core-0 Hardware-PMU `1x -> 8x` scaling and fail-closed negative-control suite
//! for `crates/zed-driver/src/` Slice A:
//! - `zedi_codec` encode + BLAKE3 decode (`O(N)`)
//! - `unit_link` graph frontier linking (`O(N)`)
//! - `workspace_loader` multi-unit discovery & resolution (`O(N)`)
//! - `ZediLruIndex` warm hit (`O(1)`, `0 B` zero-allocation)
//! - `ZediWorkspaceCutoff::register_unit` star-graph reverse-dep registration (`O(N)`)
//! - Fail-closed quadratic (`WorkLimitExceeded`) & hidden-allocation (`UnexpectedAllocation`) controls.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test audit_driver_slice_a_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_driver::{
    PackageConfig, ZEDI_ABI_TAG, ZediDepDigest, ZediExportItem, ZediLruIndex, ZediUnitInput,
    ZediWorkspaceCutoff, build_zedi_summary, compute_zedi_cache_key, decode_zedi, encode_zedi,
    link_workspace_to_source, load_workspace_from_file,
};
use zed_hash::{Digest, Domain, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct DirGuard(PathBuf);

impl DirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-slice-a-pmu-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn digest_of(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(label);
    h.finish()
}

fn make_unit_input(idx: usize, deps: Vec<ZediDepDigest>, payload_bytes: usize) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: format!("pkg/u_{idx:05}"),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: vec![ZediExportItem {
            name: "step".to_owned(),
            signature: "(x: int) -> int".to_owned(),
            effects: vec!["pure".to_owned()],
            caps: vec![],
        }],
        private_body: format!("x + {idx}"),
        deps,
        s0_payload: vec![(idx & 0xFF) as u8; payload_bytes],
    }
}

fn build_chain_workspace(root: &Path, count: usize) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(root.join("zed.manifest"), "name = \"pmu_ws\";\n")?;
    for i in 0..count {
        let mut src = String::new();
        if i == 0 {
            let _ = writeln!(src, "f0(x: int) -> int = x + 1;");
        } else {
            let prev = i - 1;
            let _ = writeln!(src, "import u{prev};");
            let _ = writeln!(src, "f{i}(x: int) -> int = u{prev}.f{prev}(x) + 1;");
        }
        fs::write(root.join(format!("u{i}.zed")), src)?;
    }
    let last = count - 1;
    let entry = root.join("main.zed");
    fs::write(
        &entry,
        format!("import u{last};\nmain() -> int = u{last}.f{last}(1);\n"),
    )?;
    Ok(entry)
}

/// 1. `zedi_codec` encode + BLAKE3 verify/decode scales linearly `O(N)` (`1x -> 8x <= 9.0x`).
#[test]
fn pmu_scaling_zedi_codec_encode_decode_linear() -> TestRes {
    let rep = check_scaling(
        "slice_a_zedi_codec_linear",
        64 * 1024,
        5,
        |n| build_zedi_summary(&make_unit_input(7, vec![], n)),
        |summary| {
            let frame = encode_zedi(summary);
            let decoded = decode_zedi(&frame).ok();
            let len = decoded.map_or(0, |s| s.s0_payload.len());
            assert!(len > 0);
            black_box(len)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "zedi_codec expected <= 9.0x, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[pmu] slice_a_zedi_codec_linear: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// 2. `unit_link` graph frontier linking scales linearly `O(N)` (`1x -> 8x <= 9.0x` preferred, `< 10.5x` cap).
#[test]
fn pmu_scaling_unit_link_graph_frontier_linear() -> TestRes {
    let rep = check_scaling(
        "slice_a_unit_link_frontier",
        8,
        5,
        |n| {
            let guard = DirGuard::new("link").ok();
            let ws = guard.as_ref().and_then(|g| {
                let entry = build_chain_workspace(g.path(), n).ok()?;
                load_workspace_from_file(&entry, &PackageConfig::default()).ok()
            });
            (guard, ws)
        },
        |(_, ws_opt)| {
            let ws = ws_opt.as_ref();
            let out_len = ws.map_or(0, |w| link_workspace_to_source(w).len());
            assert!(out_len > 0);
            black_box(out_len)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < 10.5,
        "unit_link expected < 10.5x, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[pmu] slice_a_unit_link_frontier: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// 3. `workspace_loader` multi-unit discovery & resolution scales linearly `O(N)` (`< 10.5x` cap).
#[test]
fn pmu_scaling_workspace_loader_resolution_linear() -> TestRes {
    let rep = check_scaling(
        "slice_a_workspace_loader_resolution",
        8,
        5,
        |n| {
            let guard = DirGuard::new("loader").ok();
            let entry = guard
                .as_ref()
                .and_then(|g| build_chain_workspace(g.path(), n).ok());
            (guard, entry)
        },
        |(_, entry_opt)| {
            let count = entry_opt
                .as_ref()
                .and_then(|p| load_workspace_from_file(p, &PackageConfig::default()).ok())
                .map_or(0, |ws| ws.units.len());
            assert!(count > 0);
            black_box(count)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < 10.5,
        "workspace_loader expected < 10.5x, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[pmu] slice_a_workspace_loader_resolution: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// 4. Warm `.zedi` LRU cache hit is `O(1)` (`<= 1.5x`) with strict `0 B` heap allocation.
#[test]
fn pmu_scaling_warm_zedi_cache_hit_o1_zero_alloc() -> TestRes {
    let probes = 256usize;
    let rep = check_scaling(
        "slice_a_warm_cache_hit_o1",
        256,
        5,
        |n| {
            let mut idx = ZediLruIndex::new(u64::MAX, n + 16);
            let mut hot = Digest::ZERO;
            for i in 0..n {
                let k = compute_zedi_cache_key(
                    &format!("pkg/u_{i}"),
                    ZEDI_ABI_TAG,
                    digest_of(&i.to_string()),
                    &[],
                );
                idx.insert_and_evict(k, 128);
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
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[pmu] slice_a_warm_cache_hit_o1: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// 5. `ZediWorkspaceCutoff::register_unit` on a star graph (all `N` units depend on `u_0`)
///    scales linearly `O(N)` (regression guard against `Vec::contains` `O(N^2)` DoS).
#[test]
fn pmu_scaling_zedi_cutoff_star_graph_register_linear() -> TestRes {
    let rep = check_scaling_fresh(
        "slice_a_cutoff_star_register_linear",
        256,
        5,
        |n| {
            let leaf = build_zedi_summary(&make_unit_input(0, vec![], 16));
            let dep = ZediDepDigest {
                unit: leaf.unit_path.clone(),
                interface_hash: leaf.interface_hash,
            };
            let mut units = Vec::with_capacity(n);
            units.push(leaf);
            for i in 1..n {
                units.push(build_zedi_summary(&make_unit_input(
                    i,
                    vec![dep.clone()],
                    16,
                )));
            }
            units
        },
        |units| {
            let mut cutoff = ZediWorkspaceCutoff::new();
            let count = units.len();
            for summary in units {
                cutoff.register_unit(summary);
            }
            black_box((count, cutoff.summary("pkg/u_00000").is_some()))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.5,
        "ZediWorkspaceCutoff star register expected <= 9.5x, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[pmu] slice_a_cutoff_star_register_linear: ratio={:.3}x metric={:?} bytes=({}, {})",
        rep.work_ratio, rep.metric, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

/// 6. Fail-closed negative controls proving the Core-0 PMU harness catches both
///    quadratic work (`WorkLimitExceeded`) and hidden heap allocations (`UnexpectedAllocation`).
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling_fresh(
        "slice_a_neg_ctrl_quadratic",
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
        "expected quadratic negative control to fail closed with WorkLimitExceeded"
    );

    let alloc_rep = check_scaling_fresh(
        "slice_a_neg_ctrl_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "expected hidden allocation to fail ExpectZero with UnexpectedAllocation"
    );
    Ok(())
}
