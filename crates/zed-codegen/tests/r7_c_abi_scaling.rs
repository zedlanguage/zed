//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_codegen::c_abi`]
//! (`R7-03a/c-layout`):
//! 1. `O(V + E)` iterative C11 ABI DAG layout solving (`256 -> 2,048` structs,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(N)` call-ABI classification across all 6 targets (`128 -> 1,024` calls,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 3. `O(1)` steady-state zero-allocation `LayoutCache` offset & alignment
//!    queries (`1,024 -> 8,192` structs, fixed query count,
//!    `BytesExpectation::ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 4. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::c_abi::{
    ALL_C_ABI_TARGETS, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CPrim, CTypeArena, CTypeId,
    LayoutAttr, LayoutCache, classify_call_abi, solve_all_layouts, target_abi_spec,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_c_abi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_struct_dag_arena(n: usize) -> (CTypeArena, CTypeId) {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let u32_ty = arena.prim(CPrim::U32);
    let f64_ty = arena.prim(CPrim::F64);
    let mut leaf = arena.c_struct(
        "Leaf0",
        vec![
            CFieldDef::new("tag", u8_ty),
            CFieldDef::new("val", u32_ty),
            CFieldDef::new("weight", f64_ty),
        ],
        LayoutAttr::DEFAULT,
    );
    for i in 1..n {
        // Shared DAG: each struct references the base leaf plus a fixed-size pair so
        // total value size stays bounded while vertex/edge count scales linearly in n.
        let elem = if i % 4 == 0 { leaf } else { f64_ty };
        let next = arena.c_struct(
            format!("Node{i}"),
            vec![
                CFieldDef::new("k", u8_ty),
                CFieldDef::new("a", elem),
                CFieldDef::new("b", u32_ty),
            ],
            LayoutAttr::DEFAULT,
        );
        if i % 4 == 0 && i <= 8 {
            leaf = next;
        }
    }
    (arena, leaf)
}

struct CallBatchFixture {
    arena: CTypeArena,
    sigs: Vec<(CAbiTarget, CFnPtrSig)>,
}

fn build_call_batch_fixture(n: usize) -> CallBatchFixture {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let i64_ty = arena.prim(CPrim::I64);
    let f32_ty = arena.prim(CPrim::F32);
    let f64_ty = arena.prim(CPrim::F64);
    let pair = arena.c_struct(
        "Pair",
        vec![CFieldDef::new("k", i64_ty), CFieldDef::new("v", f64_ty)],
        LayoutAttr::DEFAULT,
    );
    let hfa = arena.c_struct(
        "Vec3",
        vec![
            CFieldDef::new("x", f32_ty),
            CFieldDef::new("y", f32_ty),
            CFieldDef::new("z", f32_ty),
        ],
        LayoutAttr::DEFAULT,
    );
    let mut sigs = Vec::with_capacity(n);
    for i in 0..n {
        let target = ALL_C_ABI_TARGETS[i % ALL_C_ABI_TARGETS.len()];
        let sig = CFnPtrSig {
            params: vec![i32_ty, pair, hfa, i64_ty],
            ret: if i % 2 == 0 { pair } else { hfa },
            variadic: false,
        };
        sigs.push((target, sig));
    }
    CallBatchFixture { arena, sigs }
}

struct LookupFixture {
    cache: LayoutCache,
    queries: Vec<(CTypeId, u64)>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let (arena, _) = build_struct_dag_arena(n);
    let cache = match solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11) {
        Ok(c) => c,
        Err(_) => LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11),
    };
    assert!(cache.get(CTypeId(3)).is_some());
    let base_idx = 3usize;
    let queries: Vec<(CTypeId, u64)> = (0..512)
        .map(|q| {
            let idx = base_idx + ((q * 17) % n);
            let addr = 0x1000u64 + ((q as u64) * 8);
            (CTypeId(idx as u32), addr)
        })
        .collect();
    LookupFixture { cache, queries }
}

#[test]
fn r7_c_abi_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(V + E) iterative C11 ABI DAG layout solving (`MustAllocate`, <= 9.0x).
    let solve_rep = check_scaling(
        "r7_c_abi_solve_dag_256_to_2048",
        256,
        3,
        build_struct_dag_arena,
        |(arena, _)| {
            let cache = solve_all_layouts(arena, CAbiTarget::SysVAmd64, AbiStandard::C11);
            assert!(cache.is_ok());
            black_box(cache)
        },
    )?;
    assert_linear(&solve_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) call-ABI classification across all 6 targets (`MustAllocate`, <= 9.0x).
    let classify_rep = check_scaling(
        "r7_c_abi_classify_calls_128_to_1024",
        128,
        3,
        build_call_batch_fixture,
        |fx| {
            let mut caches = [
                LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Win64, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::Rv32Im, AbiStandard::C11),
                LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11),
            ];
            let mut plans = Vec::with_capacity(fx.sigs.len());
            let mut acc = 0u64;
            for (target, sig) in &fx.sigs {
                let cidx = usize::from(target.tag() - 1);
                let plan = classify_call_abi(&fx.arena, &mut caches[cidx], sig);
                assert!(plan.is_ok());
                if let Ok(p) = plan {
                    acc = acc.wrapping_add(p.stack_arg_bytes + p.shadow_space_bytes);
                    plans.push(p);
                }
            }
            black_box((plans, caches, acc))
        },
    )?;
    assert_linear(&classify_rep, BytesExpectation::MustAllocate)?;

    // 3. O(1) steady-state zero-allocation cached offset & alignment lookup (`ExpectZero`, <= 1.5x).
    let lookup_rep = check_scaling(
        "r7_c_abi_cached_lookup_o1_zero_alloc",
        1_024,
        3,
        build_lookup_fixture,
        |fx| {
            let mut acc = 0u64;
            for &(tid, addr) in &fx.queries {
                let off = fx.cache.field_offset(tid, 1).unwrap_or(0);
                let aligned = fx.cache.check_addr_aligned(tid, addr).unwrap_or(false);
                let spec = target_abi_spec(CAbiTarget::SysVAmd64);
                acc = acc.wrapping_add(off + u64::from(aligned) + spec.pointer_size);
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_c_abi_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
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

    // 4. Negative controls: quadratic work & ExpectZero allocation.
    let neg_quad = check_scaling(
        "r7_c_abi_neg_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = check_scaling(
        "r7_c_abi_neg_control_expect_zero",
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
