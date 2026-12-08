//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_codegen::ffi_call`]
//! (`R7-03a/foreign-call`):
//! 1. `O(N)` `@foreign` call-lowering plan + `c_abi` classification across all 6 targets
//!    (`128 -> 1,024` calls, `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(V + E)` iterative `DT_NEEDED` transitive loader-closure audit + BLAKE3 digest
//!    (`64 -> 512` shared libraries, `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 3. `O(N)` Sealed Object Boundary symbol allowlist audit (`256 -> 2,048` symbols,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 4. `O(1)` steady-state zero-allocation `ForeignCallPlanCache::get_by_index` queries
//!    (`1,024 -> 8,192` plans, fixed query count, `BytesExpectation::ExpectZero` `0 -> 0 B`,
//!    `<= 1.5x`).
//! 5. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::c_abi::{
    ALL_C_ABI_TARGETS, AbiStandard, CAbiTarget, CFnPtrSig, CPrim, CTypeArena, LayoutCache,
};
use zed_codegen::ffi_call::{
    ForeignCallPlanCache, ForeignExecutionModel, ForeignImportDecl, ForeignParamMarshaling,
    ForeignReturnMarshaling, NativeAuditMode, NativeBundleLock, NativeLibraryArtifact,
    NativePinEntry, ObjectSymbolRecord, SealedBoundaryPolicy, SymbolBinding, SymbolVisibility,
    audit_dt_needed_closure, audit_sealed_object_symbols, hash_native_bytes, lower_foreign_call,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_ffi_call_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct LowerBatchFixture {
    arena: CTypeArena,
    decls: Vec<(CAbiTarget, ForeignImportDecl)>,
}

fn build_lower_batch(n: usize) -> LowerBatchFixture {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let u64_ty = arena.prim(CPrim::U64);
    let h_ty = arena.opaque("Handle");
    let ptr_h = arena.ptr(h_ty, false, false);

    let mut decls = Vec::with_capacity(n);
    for i in 0..n {
        let target = ALL_C_ABI_TARGETS[i % ALL_C_ABI_TARGETS.len()];
        decls.push((
            target,
            ForeignImportDecl {
                library: "libnative".to_owned(),
                symbol: format!("fn_import_{i}"),
                sig: CFnPtrSig {
                    params: vec![ptr_h, u64_ty],
                    ret: i32_ty,
                    variadic: false,
                },
                execution: ForeignExecutionModel::CallerThread,
                commutes_all: false,
                param_marshaling: vec![
                    ForeignParamMarshaling::ConsumesHandle {
                        unless_return_code: Some(-1),
                        is_must_consume: true,
                    },
                    ForeignParamMarshaling::ByValue,
                ],
                return_marshaling: ForeignReturnMarshaling::FallibleStatus {
                    ok_codes: vec![0],
                    failure_atom: "closeFailed".to_owned(),
                },
                includes_lost_atom: true,
                requires_fp_isolation: true,
            },
        ));
    }
    LowerBatchFixture { arena, decls }
}

struct ClosureFixture {
    roots: Vec<String>,
    artifacts: BTreeMap<String, NativeLibraryArtifact>,
    lock: NativeBundleLock,
}

fn build_closure_fixture(n: usize) -> ClosureFixture {
    let mut artifacts = BTreeMap::new();
    let mut lock = NativeBundleLock::new();
    for i in 0..n {
        let name = format!("libmod_{i:04}.so.1");
        let bytes = format!("binary-payload-{i:04}-payload-bytes").into_bytes();
        let digest = hash_native_bytes(&bytes);
        let mut needed = Vec::new();
        if i + 1 < n {
            needed.push(format!("libmod_{:04}.so.1", i + 1));
        }
        if i + 2 < n && i % 4 == 0 {
            needed.push(format!("libmod_{:04}.so.1", i + 2));
        }
        artifacts.insert(
            name.clone(),
            NativeLibraryArtifact::with_needed(name.clone(), bytes, needed),
        );
        let _ = lock.insert(NativePinEntry {
            target: "x86_64-linux".to_owned(),
            library: name,
            digest,
        });
    }
    ClosureFixture {
        roots: vec!["libmod_0000.so.1".to_owned()],
        artifacts,
        lock,
    }
}

struct SealFixture {
    symbols: Vec<ObjectSymbolRecord>,
    policy: SealedBoundaryPolicy,
}

fn build_seal_fixture(n: usize) -> SealFixture {
    let mut exports = Vec::with_capacity(n / 4 + 1);
    let mut imports = Vec::with_capacity(n / 4 + 1);
    let mut symbols = Vec::with_capacity(n);
    for i in 0..n {
        match i % 4 {
            0 => {
                let name = format!("zed_exp_{i:06}");
                exports.push(name.clone());
                symbols.push(ObjectSymbolRecord {
                    name,
                    binding: SymbolBinding::Global,
                    visibility: SymbolVisibility::Default,
                    is_defined: true,
                });
            }
            1 => {
                let name = format!("ext_imp_{i:06}");
                imports.push(name.clone());
                symbols.push(ObjectSymbolRecord {
                    name,
                    binding: SymbolBinding::Global,
                    visibility: SymbolVisibility::Default,
                    is_defined: false,
                });
            }
            _ => {
                symbols.push(ObjectSymbolRecord {
                    name: format!("zed_rt_internal_{i:06}"),
                    binding: SymbolBinding::Local,
                    visibility: SymbolVisibility::Default,
                    is_defined: true,
                });
            }
        }
    }
    let policy = SealedBoundaryPolicy::with_standard_os_abi(exports, imports);
    SealFixture { symbols, policy }
}

struct CacheLookupFixture {
    cache: ForeignCallPlanCache,
    indices: Vec<usize>,
}

fn build_cache_lookup_fixture(n: usize) -> CacheLookupFixture {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let mut layout = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let mut cache = ForeignCallPlanCache::new();
    for i in 0..n {
        let decl = ForeignImportDecl {
            library: "libm".to_owned(),
            symbol: format!("op_{i:05}"),
            sig: CFnPtrSig {
                params: vec![i32_ty],
                ret: i32_ty,
                variadic: false,
            },
            execution: ForeignExecutionModel::CallerThread,
            commutes_all: true,
            param_marshaling: vec![ForeignParamMarshaling::ByValue],
            return_marshaling: ForeignReturnMarshaling::PlainValue,
            includes_lost_atom: false,
            requires_fp_isolation: false,
        };
        if let Ok(plan) = lower_foreign_call(&arena, &mut layout, &decl) {
            assert!(cache.insert(plan).is_ok());
        }
    }
    let mask = n - 1;
    let mut indices = Vec::with_capacity(4_096);
    for step in 0..4_096usize {
        indices.push((step * 19) & mask);
    }
    CacheLookupFixture { cache, indices }
}

#[test]
fn r7_ffi_call_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) `@foreign` call lowering + `c_abi` classification (`128 -> 1,024`, `MustAllocate`).
    let lower_rep = check_scaling(
        "r7_ffi_call_lower_plans_128_to_1024",
        128,
        3,
        build_lower_batch,
        |fx| {
            let mut caches = [
                LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Win64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Rv32Im, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11),
            ];
            let mut plan_cache = ForeignCallPlanCache::new();
            for (target, decl) in &fx.decls {
                let cidx = usize::from(target.tag() - 1);
                let plan = lower_foreign_call(&fx.arena, &mut caches[cidx], decl);
                assert!(plan.is_ok());
                if let Ok(p) = plan {
                    assert!(plan_cache.insert(p).is_ok());
                }
            }
            black_box((plan_cache, caches))
        },
    )?;
    assert_linear(&lower_rep, BytesExpectation::MustAllocate)?;

    // 2. O(V + E) iterative `DT_NEEDED` transitive closure audit (`64 -> 512`, `MustAllocate`).
    let closure_rep = check_scaling(
        "r7_ffi_call_dt_needed_closure_64_to_512",
        64,
        3,
        build_closure_fixture,
        |fx| {
            let rep = audit_dt_needed_closure(
                "x86_64-linux",
                &fx.roots,
                &fx.artifacts,
                &fx.lock,
                NativeAuditMode::Strict,
                true,
            );
            assert!(rep.is_ok());
            black_box(rep)
        },
    )?;
    assert_linear(&closure_rep, BytesExpectation::MustAllocate)?;

    // 3. O(N) Sealed Object Boundary symbol table audit (`256 -> 2,048`, `MustAllocate`).
    let seal_rep = check_scaling(
        "r7_ffi_call_sealed_boundary_256_to_2048",
        256,
        3,
        build_seal_fixture,
        |fx| {
            let rep = audit_sealed_object_symbols(&fx.symbols, &fx.policy);
            assert!(rep.is_ok());
            black_box(rep)
        },
    )?;
    assert_linear(&seal_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) steady-state zero-alloc cached plan lookup (`1,024 -> 8,192`, `ExpectZero`, <= 1.5x).
    let lookup_rep = check_scaling(
        "r7_ffi_call_cache_lookup_o1_zero_alloc",
        1_024,
        3,
        build_cache_lookup_fixture,
        |fx| {
            let mut acc = 0u64;
            for &idx in &fx.indices {
                if let Some(plan) = fx.cache.get_by_index(idx) {
                    acc = acc.wrapping_add(u64::from(plan.plan_digest.as_bytes()[0]));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_ffi_call_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        lookup_rep.name,
        lookup_rep.metric,
        lookup_rep.work_ratio,
        lookup_rep.work_small,
        lookup_rep.work_large,
        lookup_rep.bytes_small,
        lookup_rep.bytes_large,
    );
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        lookup_rep.work_ratio <= 1.5,
        "O(1) lookup work_ratio {:.2}x exceeded 1.5x",
        lookup_rep.work_ratio
    );

    // 5. Complete 5-control negative block proving every scaling & bytes check can fail.
    let neg_quad = check_scaling(
        "r7_ffi_call_neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x33CC);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_const = check_scaling(
        "r7_ffi_call_neg_ctrl_const_as_linear",
        64,
        3,
        |n| n,
        |_| {
            let mut acc = 0u64;
            for i in 0..1_000u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        neg_const
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    let neg_lin = check_scaling(
        "r7_ffi_call_neg_ctrl_linear_as_sublinear",
        1_000,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        neg_lin
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(
        neg_lin
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    let neg_alloc = check_scaling(
        "r7_ffi_call_neg_ctrl_alloc_in_zero",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
