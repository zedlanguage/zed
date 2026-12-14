//! Soundness, worker-stack, and hardware-PMU zero-allocation scaling regressions
//! for `zed-rt` (`try_drop_shallow_tuple2` immortal frame sentinel, `8 MiB` worker
//! stack budget, zero-allocation shallow compound hashing, and `O(N)` `FlatMap::kth`).

use std::error::Error;
use std::sync::Barrier;
use std::sync::atomic::Ordering;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_rt::heap::{RC_FRAME_IMMORTAL, RcHeader, RtHeap};
use zed_rt::heartbeat::{DEFAULT_WORKER_STACK_BYTES, HeartbeatConfig, HeartbeatScheduler};
use zed_rt::{Scheduler, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "verifying Tuple(2) fast-drop leaves RC_FRAME_IMMORTAL child headers untouched"
)]
fn unique_tuple2_drop_preserves_frame_immortal_sentinel_in_all_child_positions() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All words belong exclusively to `heap`; `imm_ptr` restores `rc = 1` before final free.
    unsafe {
        let imm = heap.alloc_closure(0x7777, 1, &[Word::int(42)])?;
        let imm_ptr =
            std::ptr::with_exposed_provenance_mut::<RcHeader>(imm.payload_bits() as usize);
        (*imm_ptr)
            .refcount
            .store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);

        // 1. Immortal child in slot 0, scalar in slot 1.
        let t0 = heap.alloc_tuple(&[imm, Word::int(1)])?;
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);
        heap.dec_rc(t0)?;
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);

        // 2. Scalar in slot 0, immortal child in slot 1.
        let t1 = heap.alloc_tuple(&[Word::int(2), imm])?;
        heap.dec_rc(t1)?;
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);

        // 3. Same immortal child in both slots (`p0 == p1`).
        let t_both = heap.alloc_tuple(&[imm, imm])?;
        heap.dec_rc(t_both)?;
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);

        // 4. Shared non-atomic heap sibling (`rc == 2 -> 1`) paired with immortal child.
        let sib = heap.alloc_tuple(&[Word::int(99)])?;
        let t_mixed = heap.alloc_tuple(&[sib, imm])?;
        assert_eq!(heap.refcount(sib)?, 2);
        heap.dec_rc(t_mixed)?;
        assert_eq!(heap.refcount(sib)?, 1);
        assert_eq!(heap.refcount(imm)?, RC_FRAME_IMMORTAL);

        heap.dec_rc(sib)?;
        (*imm_ptr).refcount.store(1, Ordering::Relaxed);
        heap.dec_rc(imm)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[inline(never)]
fn deep_worker_stack_probe(depth: usize, seed: u8) -> u64 {
    let mut frame_buf = [seed; 1536];
    let slice = black_box(frame_buf.as_mut_slice());
    if depth == 0 {
        return u64::from(slice[0]) + u64::from(slice[slice.len() - 1]);
    }
    let child = deep_worker_stack_probe(depth - 1, seed.wrapping_add(1));
    slice[depth & 1023] = slice[depth & 1023].wrapping_add(1);
    let tail = u64::from(black_box(&*slice)[depth & 1023]);
    child.wrapping_add(tail)
}

#[test]
fn heartbeat_worker_thread_has_8mib_stack_for_deep_parallel_recursion() -> TestRes {
    assert_eq!(DEFAULT_WORKER_STACK_BYTES, 8 * 1024 * 1024);
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1))?;
    let ready = Barrier::new(2);
    // 2048 frames * 1.5 KiB > 3.0 MiB of live stack frames on stolen background worker.
    let (left, (on_worker, sum)) = sched.join(
        || {
            ready.wait();
            7u64
        },
        || {
            ready.wait();
            let is_bg = std::thread::current()
                .name()
                .is_some_and(|n| n.starts_with("zed-hb-"));
            (is_bg, deep_worker_stack_probe(2048, 3))
        },
    );
    assert_eq!(left, 7);
    assert!(
        on_worker,
        "promoted right branch must run on zed-hb-* worker"
    );
    assert!(sum > 0);
    sched.shutdown();
    Ok(())
}

struct CompoundLookupFixture {
    heap: RtHeap,
    map: Word,
    tuple_keys: Vec<Word>,
    record_keys: Vec<Word>,
}

impl Drop for CompoundLookupFixture {
    fn drop(&mut self) {
        #[expect(
            unsafe_code,
            reason = "releasing pre-allocated benchmark fixture words on teardown"
        )]
        // SAFETY: All words in `self` were allocated on `self.heap` and are released once.
        unsafe {
            for &k in &self.tuple_keys {
                let _ = self.heap.dec_rc(k);
            }
            for &k in &self.record_keys {
                let _ = self.heap.dec_rc(k);
            }
            let _ = self.heap.dec_rc(self.map);
        }
    }
}

fn build_compound_lookup_fixture(n: usize) -> CompoundLookupFixture {
    let mut heap = RtHeap::new();
    let mut tuple_keys = Vec::with_capacity(n);
    let mut record_keys = Vec::with_capacity(n);
    #[expect(
        unsafe_code,
        reason = "constructing pre-allocated FlatMap with (i64, i64) and Record keys"
    )]
    // SAFETY: Every allocated key belongs to `heap` and remains live in the fixture.
    let map = unsafe {
        let unit = Word::unit();
        let mut m = heap.alloc_flat_map_empty().unwrap_or(unit);
        let label = Word::small_str("tag").unwrap_or(unit);
        for i in 0..n {
            let iv = i as i64;
            let tk = heap
                .alloc_tuple(&[Word::int(iv), Word::int(iv.wrapping_mul(3))])
                .unwrap_or(unit);
            let rk = heap
                .alloc_record(&[(1, Word::int(iv)), (2, label)])
                .unwrap_or(unit);
            m = heap.pmap_insert(m, tk, Word::int(iv)).unwrap_or(m);
            m = heap.pmap_insert(m, rk, Word::int(iv + 1)).unwrap_or(m);
            tuple_keys.push(tk);
            record_keys.push(rk);
        }
        m
    };
    CompoundLookupFixture {
        heap,
        map,
        tuple_keys,
        record_keys,
    }
}

#[test]
fn flat_map_compound_lookup_zero_alloc_and_kth_linear_scaling() -> TestRes {
    // 1. 1x -> 8x lookups of `(i64, i64)` and `(i64, SmallString)` record keys allocate 0 B.
    let rep_lookup = check_scaling(
        "rt_flat_map_shallow_tuple_record_lookup_zero_alloc",
        128,
        5,
        build_compound_lookup_fixture,
        |fx| {
            let mut acc = 0i64;
            #[expect(
                unsafe_code,
                reason = "benchmarking zero-allocation RtHeap::pmap_get on live fixture words"
            )]
            // SAFETY: `fx.map`, `fx.tuple_keys`, and `fx.record_keys` belong to `fx.heap`.
            unsafe {
                for (&tk, &rk) in fx.tuple_keys.iter().zip(&fx.record_keys) {
                    if let Ok(Some(v)) = fx.heap.pmap_get(fx.map, tk) {
                        acc = acc.wrapping_add(v.as_int().unwrap_or(0));
                    }
                    if let Ok(Some(v)) = fx.heap.pmap_get(fx.map, rk) {
                        acc = acc.wrapping_add(v.as_int().unwrap_or(0));
                    }
                }
            }
            black_box(acc)
        },
    )?;
    rep_lookup.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_lookup.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. 1x -> 8x `pmap_kth` on `FlatMap` scales linearly (`O(N)` selection, `< 10.5x`).
    let rep_kth = check_scaling(
        "rt_flat_map_kth_linear_selection",
        256,
        5,
        build_compound_lookup_fixture,
        |fx| {
            let mid = (fx.tuple_keys.len() as u64) / 2;
            #[expect(
                unsafe_code,
                reason = "benchmarking O(N) RtHeap::pmap_kth on live FlatMap fixture"
            )]
            // SAFETY: `fx.map` is a live `FlatMap` allocated on `fx.heap`.
            let res = unsafe { fx.heap.pmap_kth(fx.map, mid) };
            black_box(res.is_ok())
        },
    )?;
    rep_kth.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep_kth.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. Negative control: allocating inside `ExpectZero` fails closed.
    let neg_alloc = check_scaling(
        "rt_flat_map_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![0u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn ffi_candidate_library_paths_reject_relative_slashes_traversal_and_untrusted_search_dirs() {
    use zed_rt::ffi_runtime_desc::{
        candidate_library_paths, candidate_library_paths_with, is_valid_foreign_library_spec,
    };

    for bad in [
        "",
        ".",
        "..",
        "./evil.so",
        "../evil.so",
        "sub/evil.so",
        "/tmp/../evil.so",
        "/tmp/./evil.so",
        "/tmp//evil.so",
        "/tmp/",
        "/",
        "evil\\bad.so",
        "bad:colon",
        "bad\0nul",
        "bad\nline",
    ] {
        assert!(
            !is_valid_foreign_library_spec(bad),
            "accepted bad spec: {bad:?}"
        );
        assert!(
            candidate_library_paths(bad).is_empty(),
            "non-empty for {bad:?}"
        );
    }

    for good in [
        "c",
        "m",
        "foo",
        "libfoo.so.1",
        "/abs/libx.so",
        "/usr/lib/libm.so.6",
    ] {
        assert!(
            is_valid_foreign_library_spec(good),
            "rejected good spec: {good}"
        );
        assert!(!candidate_library_paths(good).is_empty());
    }

    let cands = candidate_library_paths_with(
        "demo",
        Some(".:./rel:../up:/opt/../bad:/opt//dup:/opt/clean/::/usr/local/lib"),
    );
    assert!(cands.iter().any(|p| p == "/opt/clean/libdemo.so"));
    assert!(cands.iter().any(|p| p == "/usr/local/lib/demo.so"));
    assert!(
        !cands
            .iter()
            .any(|p| p.starts_with("./") || p.starts_with("../"))
    );
    assert!(!cands.iter().any(|p| p.contains("..") || p.contains("//")));
}

#[test]
fn ffi_desc_refinement_and_port_cap_manifest_protection_coverage() -> TestRes {
    use zed_rt::ffi_runtime_desc::{check_ffi_ret_refinement, decode_ffi_desc};
    use zed_rt::{PortCaps, PortError, RtPortHost, StdPortHost};

    // 1. `decode_ffi_desc` with ret_refinement (`flags = 8`), truncated & valid + all prim arms.
    let mut raw = Vec::new();
    raw.extend_from_slice(b"ZFFI");
    raw.extend_from_slice(&[8u8, 8u8, 0u8, 0u8]);
    raw.extend_from_slice(&99u32.to_le_bytes()); // lost_atom
    raw.extend_from_slice(&0u32.to_le_bytes());
    raw.extend_from_slice(&0u32.to_le_bytes());
    raw.extend_from_slice(&0u32.to_le_bytes());
    for s in ["m", "f", ""] {
        raw.extend_from_slice(&(s.len() as u16).to_le_bytes());
        raw.extend_from_slice(s.as_bytes());
    }
    assert!(decode_ffi_desc(&raw).is_none()); // truncated refinement
    raw.push(7u8); // min + max + non_empty
    raw.extend_from_slice(&1i64.to_le_bytes());
    raw.extend_from_slice(&10i64.to_le_bytes());
    raw.extend_from_slice(&77u32.to_le_bytes());
    let mut desc = decode_ffi_desc(&raw).ok_or("decode valid refinement")?;
    assert_eq!(check_ffi_ret_refinement(&desc, 5), None);
    assert_eq!(check_ffi_ret_refinement(&desc, 0), Some(77));
    for prim in [2u8, 3, 4, 5, 6, 7, 8, 9, 10, 14, 99] {
        desc.ret_prim = prim;
        let _ = check_ffi_ret_refinement(&desc, 0);
        let _ = check_ffi_ret_refinement(&desc, 5);
    }
    if let Some(rr) = desc.ret_refinement.as_mut() {
        rr.fail_atom = u32::MAX;
    }
    desc.ret_prim = 8;
    assert_eq!(check_ffi_ret_refinement(&desc, 0), Some(99));
    desc.lost_atom = u32::MAX;
    assert!(check_ffi_ret_refinement(&desc, 0).is_some());

    // 2. Protected manifest writes & canonical grant edges in `PortCaps` / `StdPortHost`.
    let tmp = std::env::temp_dir().join(format!("zed_rt_cap_cov_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp)?;
    let dir_s = tmp.to_string_lossy().into_owned();
    let manifest_p = tmp.join("zed.manifest");
    let manifest_s = manifest_p.to_string_lossy().into_owned();
    let new_file_s = tmp.join("fresh.txt").to_string_lossy().into_owned();
    let dir_caps = PortCaps::deny_all()
        .allow_write(&dir_s)
        .map_err(|e| format!("{e:?}"))?
        .allow_write(&tmp.join("nonexistent_grant.txt").to_string_lossy())
        .map_err(|e| format!("{e:?}"))?
        .allow_write("bare_file_grant.txt")
        .map_err(|e| format!("{e:?}"))?;
    assert!(matches!(
        dir_caps.check_write_path(&manifest_s),
        Err(PortError::PermissionDenied { .. })
    ));
    let mut host = StdPortHost::new(dir_caps);
    assert!(host.file_write(&new_file_s, b"ok").is_ok());
    assert!(host.file_write(&new_file_s, b"ok2").is_ok());
    assert!(host.file_write(&manifest_s, b"no").is_err());

    let exact_caps = PortCaps::deny_all()
        .allow_write(&manifest_s)
        .map_err(|e| format!("{e:?}"))?;
    assert!(exact_caps.check_signal().is_err());
    let mut exact_host = StdPortHost::new(exact_caps);
    assert!(exact_host.file_write(&manifest_s, b"explicit").is_ok());
    assert!(exact_host.file_write(&manifest_s, b"explicit2").is_ok());

    // 3. Symlink & parent-escape rejection branches in `resolve_write_target`.
    let outside = std::env::temp_dir().join(format!("zed_rt_cap_out_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&outside);
    std::fs::create_dir_all(&outside)?;
    let out_file = outside.join("victim.txt");
    std::fs::write(&out_file, b"keep")?;
    let dangling_link = tmp.join("dangling.txt");
    let escape_link = tmp.join("escape.txt");
    let escape_dir_link = tmp.join("escape_dir");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(outside.join("missing.txt"), &dangling_link)?;
        std::os::unix::fs::symlink(&out_file, &escape_link)?;
        std::os::unix::fs::symlink(&outside, &escape_dir_link)?;
        assert!(
            host.file_write(&dangling_link.to_string_lossy(), b"x")
                .is_err()
        );
        assert!(
            host.file_write(&escape_link.to_string_lossy(), b"x")
                .is_err()
        );
        assert!(
            host.file_write(&escape_dir_link.join("new.txt").to_string_lossy(), b"x")
                .is_err()
        );
    }
    let no_parent = tmp.join("no_such_dir").join("f.txt");
    assert!(host.file_write(&no_parent.to_string_lossy(), b"x").is_err());
    let under_file = std::path::Path::new(&new_file_s).join("child.txt");
    assert!(
        host.file_write(&under_file.to_string_lossy(), b"x")
            .is_err()
    );
    let caps_all = PortCaps::stdio()
        .with_stdin(true)
        .with_stdout(true)
        .with_stderr(true)
        .with_clock(true);
    assert!(caps_all.check_stdin().is_ok());
    assert!(caps_all.check_stdout().is_ok());
    assert!(caps_all.check_stderr().is_ok());
    assert!(caps_all.check_clock().is_ok());
    assert_eq!(zed_rt::normalize_port_path("/").ok().as_deref(), Some("/"));
    assert_eq!(zed_rt::normalize_port_path(".").ok().as_deref(), Some("."));
    assert!(zed_rt::normalize_port_path("a\\b").is_err());
    assert!(zed_rt::normalize_port_path("a/../b").is_err());
    for err in [
        PortError::PermissionDenied {
            capability: "fs.write",
            target: "x".to_owned(),
        },
        PortError::InvalidPath {
            path: "..".to_owned(),
        },
        PortError::NotFound {
            path: "missing".to_owned(),
        },
        PortError::Io {
            op: "fs.write",
            detail: "e".to_owned(),
        },
        PortError::ReplayMismatch {
            index: 0,
            detail: "d".to_owned(),
        },
        PortError::CorruptReplayLog {
            offset: 0,
            detail: "c",
        },
        PortError::BudgetExceeded { bytes: 8, limit: 4 },
    ] {
        assert!(err.to_atom().is_atom());
    }
    let _ = std::fs::remove_dir_all(&outside);
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}
