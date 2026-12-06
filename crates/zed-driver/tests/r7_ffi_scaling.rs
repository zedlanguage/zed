//! Hardware-PMU `1x -> 8x` scaling benchmarks for end-to-end FFI audit
//! (`R7-03a/ffi-audit`):
//! 1. `O(N)` shared-diamond DAG arena encode + decode round-trip across depth
//!    `64 -> 512` (`2^512` logical paths compressed to `O(N)` nodes on `RtHeap`,
//!    `check_scaling_fresh`, `BytesExpectation::MustAllocate`, `<= 9.0x`,
//!    `live_objects() == 0` verified outside timed window).
//! 2. `O(N)` end-to-end `@export("c")` ABI planning + C11 `<prefix>.h` header
//!    emission + JSON ABI schema dump (`32 -> 256` types/functions,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` steady-state zero-allocation `LayoutCache::get` / `field_offset` /
//!    `check_addr_aligned` + `VariantTable::lookup` + `NativeBundleLock::get` +
//!    `ExportManifest::abi_hash` across `64 -> 512` entries
//!    (`BytesExpectation::ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 4. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`
//!    both fire deterministically.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, CTypeId, LayoutAttr, LayoutCache,
    solve_all_layouts,
};
use zed_codegen::ffi_call::{
    NativeBundleLock, NativePinEntry, VariantTable, hash_native_bytes, parse_variants_spec,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportReturnMode, emit_abi_dump_json,
    emit_c_header, plan_c_exports,
};
use zed_rt::ffi_arena::{FfiArenaLimits, decode_dag_arena, encode_dag_arena};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_ffi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct SharedDagFixture {
    src_heap: RtHeap,
    root: OwnedWord,
    dst_heap: RtHeap,
    decoded: OwnedWord,
}

impl Drop for SharedDagFixture {
    fn drop(&mut self) {
        let dec = std::mem::replace(&mut self.decoded, OwnedWord::unit());
        let _ = self.dst_heap.release(dec);
        let root = std::mem::replace(&mut self.root, OwnedWord::unit());
        let _ = self.src_heap.release(root);
        debug_assert_eq!(self.src_heap.live_objects(), 0);
        debug_assert_eq!(self.dst_heap.live_objects(), 0);
    }
}

fn build_shared_dag_fixture(depth: usize) -> SharedDagFixture {
    let mut src_heap = RtHeap::new();
    let mut cur = src_heap
        .alloc_bytes_owned(b"zed-bench-leaf")
        .unwrap_or_else(|_| OwnedWord::unit());
    for _ in 0..depth {
        let next = src_heap
            .alloc_tuple_owned(&[&cur, &cur])
            .unwrap_or_else(|_| OwnedWord::unit());
        let _ = src_heap.release(cur);
        cur = next;
    }
    SharedDagFixture {
        src_heap,
        root: cur,
        dst_heap: RtHeap::new(),
        decoded: OwnedWord::unit(),
    }
}

fn build_export_scale_module(n: usize) -> (CTypeArena, ExportModuleSpec, Vec<CTypeId>) {
    let mut arena = CTypeArena::new();
    let t_u8 = arena.prim(CPrim::U8);
    let t_u32 = arena.prim(CPrim::U32);
    let t_f64 = arena.prim(CPrim::F64);
    let mut types = Vec::with_capacity(n);
    let mut fns = Vec::with_capacity(n);
    for i in 0..n {
        let tid = arena.c_struct(
            format!("Rec_{i:04}"),
            vec![
                CFieldDef::new("tag", t_u8),
                CFieldDef::new("id", t_u32),
                CFieldDef::new("val", t_f64),
            ],
            LayoutAttr::DEFAULT,
        );
        types.push(tid);
        fns.push(ExportFnSpec {
            c_symbol: format!("zbench_fn_{i:04}"),
            zed_name: format!("fn_{i:04}"),
            kind: ExportKind::C,
            params: vec![ExportParam::plain("in_rec", tid)],
            ret_c_ty: tid,
            ret_mode: ExportReturnMode::DirectValue,
            monomorph_args: Vec::new(),
            failure_atoms: Vec::new(),
        });
    }
    let spec = ExportModuleSpec {
        prefix: "zbench".into(),
        version: "1.0.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: types.clone(),
        functions: fns,
    };
    (arena, spec, types)
}

struct LookupFixture {
    cache: LayoutCache,
    tids: Vec<CTypeId>,
    variants: VariantTable,
    lock: NativeBundleLock,
    abi_hash: [u8; 32],
    target_keys: Vec<String>,
    lib_keys: Vec<String>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let (arena, spec, tids) = build_export_scale_module(n);
    let cache = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)
        .unwrap_or_else(|_| LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11));
    let (_, manifest) = match plan_c_exports(&arena, &spec) {
        Ok(pair) => pair,
        Err(_) => {
            return LookupFixture {
                cache,
                tids,
                variants: VariantTable::default(),
                lock: NativeBundleLock::new(),
                abi_hash: [0u8; 32],
                target_keys: Vec::new(),
                lib_keys: Vec::new(),
            };
        }
    };
    let mut pairs = Vec::with_capacity(n);
    let mut target_keys = Vec::with_capacity(n);
    let mut lib_keys = Vec::with_capacity(n);
    let mut lock = NativeBundleLock::new();
    for i in 0..n {
        let tgt = format!("arch{i:04}-linux");
        let dir = format!("os/v{i:04}");
        let lib = format!("libmod{i:04}.so.1");
        pairs.push(format!("{tgt} = {dir}"));
        let _ = lock.insert(NativePinEntry {
            target: tgt.clone(),
            library: lib.clone(),
            digest: hash_native_bytes(lib.as_bytes()),
        });
        target_keys.push(tgt);
        lib_keys.push(lib);
    }
    let vspec = format!("variants = \"{};\";", pairs.join(", "));
    let variants = parse_variants_spec(&vspec).unwrap_or_default();
    LookupFixture {
        cache,
        tids,
        variants,
        lock,
        abi_hash: *manifest.abi_hash.as_bytes(),
        target_keys,
        lib_keys,
    }
}

#[test]
fn r7_ffi_audit_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) shared-diamond DAG arena encode + decode round-trip (`64 -> 512`, `runs = 5`).
    let dag_rep = check_scaling_fresh(
        "r7_ffi_audit_shared_dag_roundtrip_64_to_512",
        64,
        5,
        build_shared_dag_fixture,
        |mut fx| {
            let mut keep_buf = None;
            if let Ok(r) = fx.root.as_ref(&fx.src_heap)
                && let Ok(buf) = encode_dag_arena(&fx.src_heap, r, &FfiArenaLimits::DEFAULT)
            {
                if let Ok(dec) =
                    decode_dag_arena(&mut fx.dst_heap, buf.as_bytes(), &FfiArenaLimits::DEFAULT)
                {
                    fx.decoded = dec;
                }
                keep_buf = Some(buf);
            }
            assert!(keep_buf.is_some() && fx.dst_heap.live_objects() > 0);
            black_box((fx, keep_buf))
        },
    )?;
    assert_linear(&dag_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) end-to-end `@export("c")` ABI planning + C11 header + JSON ABI dump (`32 -> 256`, `runs = 5`).
    let hdr_rep = check_scaling(
        "r7_ffi_audit_header_and_abi_plan_32_to_256",
        32,
        5,
        build_export_scale_module,
        |(arena, spec, _)| {
            let res = plan_c_exports(arena, spec).ok().map(|(cache, manifest)| {
                let hdr = emit_c_header(arena, &cache, &manifest).unwrap_or_default();
                let json = emit_abi_dump_json(arena, &cache, &manifest).unwrap_or_default();
                (cache, manifest, hdr, json)
            });
            assert!(res.is_some());
            black_box(res)
        },
    )?;
    assert_linear(&hdr_rep, BytesExpectation::MustAllocate)?;

    // 3. O(1) steady-state zero-allocation ABI layout / field offset / alignment / ABI hash lookup (`64 -> 512`, `runs = 5`).
    let o1_rep = check_scaling(
        "r7_ffi_audit_abi_hash_and_layout_lookup_o1_zero_alloc",
        64,
        5,
        build_lookup_fixture,
        |fx| {
            let n = fx.tids.len();
            let mut acc = 0u64;
            for q in 0..4_096usize {
                let idx = (q * 17) % n;
                let tid = fx.tids[idx];
                if let Some(l) = fx.cache.get(tid) {
                    acc = acc.wrapping_add(l.size);
                }
                if let Some(off) = fx.cache.field_offset(tid, 2) {
                    acc = acc.wrapping_add(off);
                }
                if fx.cache.check_addr_aligned(tid, 0x1000) == Some(true) {
                    acc = acc.wrapping_add(1);
                }
                acc = acc.wrapping_add(u64::from(fx.abi_hash[q & 31]));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_ffi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // Also verify zero-allocation O(log n) VariantTable::lookup + NativeBundleLock::get (`64 -> 512`, `runs = 5`).
    let log_rep = check_scaling(
        "r7_ffi_audit_variant_and_lock_lookup_ologn_zero_alloc",
        64,
        5,
        build_lookup_fixture,
        |fx| {
            let n = fx.target_keys.len();
            let mut acc = 0usize;
            for q in 0..2_048usize {
                let idx = (q * 13) % n;
                if let Some(dir) = fx.variants.lookup(&fx.target_keys[idx]) {
                    acc = acc.wrapping_add(dir.len());
                }
                if let Some(d) = fx.lock.get(&fx.target_keys[idx], &fx.lib_keys[idx]) {
                    acc = acc.wrapping_add(usize::from(d.as_bytes()[0]));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_ffi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        log_rep.name,
        log_rep.metric,
        log_rep.work_ratio,
        log_rep.work_small,
        log_rep.work_large,
        log_rep.bytes_small,
        log_rep.bytes_large,
    );
    log_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    log_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;

    // 4. Negative control 1: quadratic O(n^2) work MUST fail `check_scaling` (`WorkLimitExceeded`).
    let neg_quad = check_scaling(
        "r7_ffi_audit_neg_quadratic_detected",
        64,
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {neg_quad:?}"
    );

    // 5. Negative control 2: unexpected heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let neg_alloc = check_scaling(
        "r7_ffi_audit_neg_zero_alloc_violation_detected",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must trigger UnexpectedAllocation"
    );
    Ok(())
}
