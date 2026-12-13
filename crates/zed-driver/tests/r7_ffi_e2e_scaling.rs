//! Hardware-PMU `1x -> 8x` scaling benchmarks for wired production C FFI
//! (`R7-03a/ffi-audit`):
//! 1. `O(N)` `compile_source_with_mode` running wired `check_unit_ffi` +
//!    linear `mustConsume` handle audit over `16 -> 128` `@foreign`/`@export("c")`
//!    declarations (`BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 2. `O(N)` `plan_foreign_import` + `encode_ffi_desc` + `decode_ffi_desc`
//!    over `32 -> 256` foreign imports (`BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` steady-state zero-allocation `FfiHandleRegistry::is_live` lookup
//!    over `64 -> 512` registered handles (`BytesExpectation::ExpectZero`, `<= 1.5x`).
//! 4. `O(N)` `encode_dag_arena` + `decode_dag_arena` over shared diamond DAG
//!    (`depth 64 -> 512`, `BytesExpectation::MustAllocate`, `<= 9.0x`, `live_objects() == 0`).
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`
//!    both fire deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::lower_ssa::{encode_ffi_desc, plan_foreign_import};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::decode_ffi_desc;
use zed_rt::ffi_arena::{FfiArenaLimits, decode_dag_arena, encode_dag_arena};
use zed_rt::ffi_handle::{
    FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
};
use zed_rt::{OwnedWord, RtHeap};
use zed_zir::{FuncId, ZirFfiPrim, ZirForeignImport};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, min_ratio: f64) -> BenchRes {
    eprintln!(
        "[r7_ffi_e2e_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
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

fn gen_ffi_module_source(n: usize) -> String {
    let mut s = String::with_capacity(n * 140 + 64);
    for i in 0..n {
        let _ = writeln!(
            s,
            "@foreign(\"m\", \"f_{i}\")\nimp_{i}: (a: i64, b: f64) -> i64;"
        );
        let _ = writeln!(s, "@export(\"c\")\nexp_{i}(x: i32) -> i64 = x + {i};");
    }
    s.push_str("main() -> int = exp_0(1);\n");
    s
}

fn gen_foreign_imports(n: usize) -> Vec<ZirForeignImport> {
    (0..n)
        .map(|i| ZirForeignImport {
            func: FuncId(i as u32),
            library: "m".to_owned(),
            symbol: format!("sym_{i}"),
            isolated: (i & 1) == 1,
            commutes_all: false,
            params: vec![ZirFfiPrim::I64, ZirFfiPrim::F64],
            param_consumes: vec![false, false],
            ret: ZirFfiPrim::I64,
            ret_must_consume: false,
            release_symbol: None,
            lost_atom: 10,
            signal_atom: 11,
            exit_atom: 12,
            none_atom: u32::MAX,
            ret_refinement: None,
        })
        .collect()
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
        .alloc_bytes_owned(b"zed-e2e-leaf")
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

#[test]
fn r7_ffi_e2e_scaling_wired_check_plan_handles_and_arena() -> BenchRes {
    // 1. O(N) wired `compile_source_with_mode` (`check_unit_ffi` + handle audit) over 16 -> 128 decls.
    let check_rep = check_scaling_fresh(
        "r7_ffi_e2e_wired_check_unit_16_to_128",
        16,
        5,
        |n| {
            let src = gen_ffi_module_source(n);
            (src, Option::<zed_driver::CompiledUnit>::None)
        },
        |mut fx| {
            if let Ok(unit) = compile_source_with_mode(
                "scale_ffi.zed",
                black_box(fx.0.as_str()),
                CompileConfig {
                    use_prelude: false,
                    ..CompileConfig::default()
                },
                SyntaxMode::Legacy,
            ) {
                assert!(!unit.has_errors());
                fx.1 = Some(unit);
            }
            fx
        },
    )?;
    assert_linear(&check_rep, 4.0)?;

    // 2. O(N) `plan_foreign_import` + `encode_ffi_desc` + `decode_ffi_desc` over 32 -> 256 imports.
    let desc_rep = check_scaling_fresh(
        "r7_ffi_e2e_plan_and_desc_32_to_256",
        32,
        5,
        |n| (gen_foreign_imports(n), Vec::<u8>::new()),
        |mut fx| {
            let mut total = 0usize;
            for imp in &fx.0 {
                if let Ok(plan) = plan_foreign_import(black_box(imp))
                    && let Ok(bytes) = encode_ffi_desc(imp)
                    && let Some(dec) = decode_ffi_desc(&bytes)
                {
                    total += plan.abi.params.len() + dec.param_prims.len() + bytes.len();
                    fx.1.push(dec.ret_prim);
                }
            }
            (fx, total)
        },
    )?;
    assert_linear(&desc_rep, 4.0)?;

    // 3. O(1) ExpectZero `FfiHandleRegistry::is_live` lookup over 64 -> 512 live handles.
    let handle_rep = check_scaling(
        "r7_ffi_e2e_handle_is_live_o1_64_to_512",
        64,
        5,
        |n| {
            let mut reg = FfiHandleRegistry::with_capacity(n);
            let mut ids: Vec<HandleId> = Vec::with_capacity(n);
            for i in 0..n {
                let spec = HandleSpec {
                    kind: HandleKind::OpaquePtr {
                        raw_addr: 0x1000 + (i as u64) * 8,
                        type_tag: "Counter".to_owned(),
                        required_align: 8,
                    },
                    policy: HandleConsumePolicy::AutoRelease {
                        release_fn: "counter_free".to_owned(),
                    },
                    keeps: Vec::new(),
                    not_passed_during_stop: false,
                };
                if let Ok(hid) = reg.register(spec) {
                    ids.push(hid);
                }
            }
            let target = ids[n / 2];
            (reg, target)
        },
        |(reg, target)| {
            let mut hits = 0usize;
            for _ in 0..4_096 {
                if reg.is_live(black_box(*target)) {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    eprintln!(
        "[r7_ffi_e2e_scaling] {} ({:?}): work={:.2}x bytes={:?}",
        handle_rep.name, handle_rep.metric, handle_rep.work_ratio, handle_rep.bytes_ratio
    );
    handle_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    handle_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 4. O(N) shared diamond DAG arena encode + decode roundtrip (depth 64 -> 512).
    let arena_rep = check_scaling_fresh(
        "r7_ffi_e2e_dag_arena_64_to_512",
        64,
        5,
        build_shared_dag_fixture,
        |mut fx| {
            let mut buf_opt = None;
            if let Ok(wref) = fx.root.as_ref(&fx.src_heap)
                && let Ok(buf) = encode_dag_arena(&fx.src_heap, wref, &FfiArenaLimits::default())
                && let Ok(dec) =
                    decode_dag_arena(&mut fx.dst_heap, buf.as_bytes(), &FfiArenaLimits::default())
            {
                fx.decoded = dec;
                buf_opt = Some(buf);
            }
            (fx, buf_opt)
        },
    )?;
    assert_linear(&arena_rep, 4.0)?;

    // 5. Negative controls: prove both `WorkLimitExceeded` and `UnexpectedAllocation` fire.
    let quad_res = check_scaling(
        "r7_ffi_e2e_neg_quadratic",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64) ^ (j as u64));
                }
            }
            black_box(acc);
        },
    )
    .and_then(|rep| rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "r7_ffi_e2e_neg_unexpected_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![0u8; n * 64];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
