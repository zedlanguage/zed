//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04c` Bucket `A7`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Directly measures our `A7` algorithms with zero setup/teardown inside
//! measured closures:
//! 1. `O(K)` `assign_named_slots` over `64 -> 512` reversed named arguments.
//! 2. `O(K)` `check_arrow_name_compat` over `64 -> 512` parameter arrows & nested chains.
//! 3. `O(N)` `check_unit` over `32 -> 256` mixed direct/UFCS/indirect named calls.
//! 4. `O(1)` (`<= 1.5x`, `ExpectZero` heap) `TypedUnit::indirect_call_arg_order`
//!    lookup across `256 -> 2,048` recorded indirect calls.
//! 5. Negative controls proving `check_scaling` rejects `O(N^2)` work and
//!    `BytesExpectation::ExpectZero` rejects unexpected heap allocations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::arrow_names::slots::assign_named_slots;
use zed_check::arrow_names::{ArrowNameShape, check_arrow_name_compat};
use zed_check::calls::ResolvedCallArg;
use zed_check::{check_module_source, check_unit};
use zed_intern::{Interner, SymId};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parse_module;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r9_04c_a7_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

#[test]
fn scaling_o_k_assign_named_slots_64_to_512() -> BenchRes {
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let rep = check_scaling(
        "o_k_a7_assign_named_slots_64_to_512",
        64,
        5,
        |k| {
            let mut interner = Interner::new();
            let names: Vec<SymId> = (0..k).map(|i| interner.intern(&format!("p{i}"))).collect();
            let defaults = vec![false; k];
            let args: Vec<ResolvedCallArg> = names
                .iter()
                .rev()
                .map(|&lbl| ResolvedCallArg {
                    label: Some(lbl),
                    ty: int_ty,
                    span: sp,
                })
                .collect();
            (names, defaults, args)
        },
        |(names, defaults, args)| {
            let mut out = Vec::with_capacity(32);
            for _ in 0..32 {
                if let Ok(slots) = assign_named_slots(Some(names), defaults, args, false) {
                    out.push(slots);
                }
            }
            black_box(out)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_o_k_arrow_name_compat_64_to_512() -> BenchRes {
    let rep = check_scaling(
        "o_k_a7_arrow_name_compat_64_to_512",
        64,
        5,
        |k| {
            let mut interner = Interner::new();
            let wild = interner.intern("_");
            let mut a = ArrowNameShape::None;
            let mut b = ArrowNameShape::None;
            let flat: Box<[SymId]> = (0..k).map(|i| interner.intern(&format!("a{i}"))).collect();
            let flat_ok: Box<[SymId]> = (0..k).map(|i| interner.intern(&format!("x{i}"))).collect();
            for _ in 0..4 {
                a = ArrowNameShape::Arrow {
                    param_names: Some(flat.clone()),
                    param_shapes: vec![ArrowNameShape::None; k].into_boxed_slice(),
                    ret_shape: Box::new(a),
                };
                b = ArrowNameShape::Arrow {
                    param_names: Some(flat_ok.clone()),
                    param_shapes: vec![ArrowNameShape::None; k].into_boxed_slice(),
                    ret_shape: Box::new(b),
                };
            }
            (a, b, wild)
        },
        |(act, exp, wild)| {
            let mut ok_cnt = 0usize;
            for _ in 0..32 {
                if check_arrow_name_compat(act, exp, *wild).is_ok() {
                    ok_cnt += 1;
                }
            }
            black_box(ok_cnt)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_o_n_check_a7_mixed_and_indirect_calls_32_to_256() -> BenchRes {
    let rep = check_scaling_fresh(
        "o_n_a7_check_unit_32_to_256",
        32,
        5,
        |n| {
            let mut src = String::from(
                "sub(a: int, b: int) -> int = a - b;\n\
                 struct Box { op: (a: int, b: int) -> int }\n",
            );
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "f{i}(x: int) -> int = {{ local cb = sub; local bx = Box(op: sub); sub(b: x, a: {i}) + cb(b: {i}, a: x) + (bx.op)(b: 1, a: x) + x.sub(b: {i}) }};"
                );
            }
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prelude = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            assert!(resolved.errors.is_empty());
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
            );
            assert!(!typed.has_errors());
            black_box((typed, parsed, resolved, interner))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_o1_indirect_arg_order_lookup_expect_zero() -> BenchRes {
    let rep = check_scaling(
        "o1_a7_indirect_arg_order_lookup_256_to_2048",
        256,
        5,
        |n| {
            let mut src = String::from(
                "sub(a: int, b: int) -> int = a - b;\nmain() -> int = {\n    local cb = sub;\n    local acc = 0;\n",
            );
            for i in 0..n {
                let _ = writeln!(src, "    local v{i} = cb(b: {i}, a: 10);");
            }
            src.push_str("    acc\n};\n");
            let mut interner = Interner::new();
            let (parsed, _resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
            assert!(!typed.has_errors());
            let mut call_ids = Vec::new();
            for idx in 0..parsed.arena.expr_count() {
                let eid = ExprId(u32::try_from(idx).unwrap_or(0));
                if matches!(parsed.arena.expr(eid), Some(Expr::Call { .. }))
                    && typed.indirect_call_arg_order(eid).is_some()
                {
                    call_ids.push(eid);
                }
            }
            assert!(call_ids.len() >= n);
            (typed, call_ids)
        },
        |(typed, call_ids)| {
            let mut sum = 0usize;
            for step in 0..4096usize {
                let eid = call_ids[(step * 17) % call_ids.len()];
                if let Some(perm) = typed.indirect_call_arg_order(eid) {
                    sum = sum.wrapping_add(perm[0]);
                }
            }
            black_box(sum)
        },
    )?;
    eprintln!(
        "[r9_04c_a7_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_quadratic_and_unexpected_alloc() -> BenchRes {
    let quad_res = check_scaling(
        "neg_ctrl_a7_quadratic",
        64,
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
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(format!("expected WorkLimitExceeded, got {other:?}").into());
        }
    }

    let alloc = check_scaling(
        "neg_ctrl_a7_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v)
        },
    )?;
    match alloc.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
        other => Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
}
