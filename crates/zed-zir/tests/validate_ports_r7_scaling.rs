//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7`/`R8`/`R9-CONV-ZIR`
//! parametric `validate_ports` (`O(V + E)`) and `prim_is_non_retaining_read`
//! (`O(1)` / `ExpectZero`) under `ZED_BENCH_REQUIRE_PMU=1`:
//! 1. `validate_ports_r7_polymorphic_direct_and_lambda_128_to_1024`:
//!    `128 -> 1,024` polymorphic `Direct` + known-`Lambda` `Indirect` + higher-order
//!    `ZirType::Function` calls alternating `State(io)` and `Int` (`WorkExpectation::Linear`,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred / `< 10.5x` hard cap).
//! 2. `prim_is_non_retaining_read_zero_alloc_1024_to_8192`:
//!    `1,024 -> 8,192` table probes (`WorkExpectation::Linear`, `BytesExpectation::ExpectZero`).
//! 3. `validate_ports_r7_mutual_scc_ring_128_to_1024`:
//!    `128 -> 1,024` mutually recursive polymorphic SCC ring (`O(V + E)`).
//! 4. `validate_ports_r8_nested_gamma_root_consts_128_to_1024`:
//!    `D = T = 128 -> 1,024` nested Gamma branches with `T` outer root constants.
//! 5. `validate_ports_r9_nested_gamma_state_params_128_to_1024` &
//!    `validate_ports_r9_nested_gamma_root_unit_tokens_128_to_1024`:
//!    `D = T = 128 -> 1,024` nested Gamma branches consuming `T` outer `State`
//!    params or `T` distinct `RootPort` tokens (closing `R9-U5` `O(D * T)`).
//! 6. Explicit quadratic and `ExpectZero` negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn build_poly_calls_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });

    let mut b = ModuleBuilder::new();
    let (id_fid, id_r, id_ps) = b.begin_function(
        interner.intern("id_unk"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    b.set_region_results(id_r, &[id_ps[0]])?;

    let (main_fid, r, ps) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(st_io.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_st),
        ],
        true,
        sp(),
    )?;
    b.set_entry(main_fid);

    let mut cur_st = ps[0];
    let mut cur_int = ps[1];
    let ho_fn = ps[2];

    for i in 0..n {
        let (_, st_d) = b.emit_apply(
            r,
            ApplyTarget::Direct(id_fid),
            &[cur_st],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, int_d) = b.emit_apply(
            r,
            ApplyTarget::Direct(id_fid),
            &[cur_int],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, int_sum) =
            b.emit_prim(r, PrimOp::Add, &[int_d[0], int_d[0]], int_f.clone(), sp())?;

        let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(lb, &[lps[0]])?;
        let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], unk.clone(), sp())?;
        let (_, st_l) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[lam, st_d[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, int_l) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[lam, int_sum],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp())?;
        let (_, int_next) = b.emit_prim(r, PrimOp::Add, &[int_l[0], c1], int_f.clone(), sp())?;

        let (_, st_ho) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[ho_fn, st_l[0]],
            std::slice::from_ref(&st_io),
            sp(),
        )?;
        let (_, st_next) = b.emit_port_call(
            r,
            p_io,
            PortOp::Push,
            &[st_ho[0], int_next],
            std::slice::from_ref(&st_io),
            sp(),
        )?;
        cur_st = st_next[0];
        cur_int = int_next;
    }

    b.set_region_results(r, &[cur_st, cur_int])?;
    Ok(b.finish())
}

#[test]
fn validate_ports_r7_polymorphic_direct_and_lambda_128_to_1024() -> BenchRes {
    let small = build_poly_calls_module(128)?;
    let large = build_poly_calls_module(1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r7_poly_direct_lambda",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn prim_is_non_retaining_read_zero_alloc_1024_to_8192() -> BenchRes {
    let ops = [
        PrimOp::ArrayLen,
        PrimOp::TupleGet(0),
        PrimOp::SeqMake,
        PrimOp::SeqSort,
        PrimOp::ArraySet,
        PrimOp::MapRemove,
        PrimOp::SetUnion,
        PrimOp::ArraySlice,
    ];
    let report = check_scaling(
        "prim_is_non_retaining_read_zero_alloc",
        1024,
        3,
        |n| {
            (0..n)
                .map(|i| (ops[i & 7], i & 3))
                .collect::<Vec<(PrimOp, usize)>>()
        },
        |pairs| {
            let mut hits = 0usize;
            for &(op, slot) in pairs.iter() {
                if prim_is_non_retaining_read(black_box(op), black_box(slot)) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    assert_eq!(report.bytes_small, 0);
    assert_eq!(report.bytes_large, 0);
    Ok(())
}

#[test]
fn validate_ports_r7_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "validate_ports_r7_quad_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {quad:?})"
    );

    let alloc_neg = check_scaling(
        "validate_ports_r7_expect_zero_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

fn build_mutual_scc_ring_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    let mut funcs = Vec::with_capacity(n);
    for i in 0..n {
        let name = interner.intern(&format!("ring_{i}"));
        let (fid, rid, ps) = b.begin_function(
            name,
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
            ],
            false,
            sp(),
        )?;
        funcs.push((fid, rid, ps));
    }

    // Ring call `f_i -> f_{(i+1) % n}` where `ps[1]` is threaded through the ring and
    // `ps[2]` is an independent per-function Unknown param (`n` distinct Poly classes in 1 SCC!).
    for i in 0..n {
        let (_, rid, ref ps) = funcs[i];
        let next_fid = funcs[(i + 1) % n].0;
        let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(b0, &[bp0[0]])?;
        let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        let (_, cf) = b.emit_const(b1, ConstVal::Bool(false), bool_f.clone(), sp())?;
        let (_, c0) = b.emit_const(b1, ConstVal::Int(Int::from(0)), unk.clone(), sp())?;
        let (_, call) = b.emit_apply(
            b1,
            ApplyTarget::Direct(next_fid),
            &[cf, bp1[0], c0],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(b1, &[call[0]])?;
        let (_, g) = b.emit_gamma(
            rid,
            ps[0],
            &[ps[1]],
            &[b0, b1],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(rid, &[g[0]])?;
    }

    let (mf, mr, mps) = b.begin_function(
        interner.intern("main_ring"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(st_io),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), unk.clone(), sp())?;
    let (_, r1) = b.emit_apply(
        mr,
        ApplyTarget::Direct(funcs[0].0),
        &[mps[0], mps[1], c0],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, r2) = b.emit_apply(
        mr,
        ApplyTarget::Direct(funcs[0].0),
        &[mps[0], mps[2], c0],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[r2[0], r2[0]], int_f, sp())?;
    b.set_region_results(mr, &[r1[0], sum])?;
    Ok(b.finish())
}

#[test]
fn validate_ports_r7_mutual_scc_ring_128_to_1024() -> BenchRes {
    let small = build_mutual_scc_ring_module(128)?;
    let large = build_mutual_scc_ring_module(1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r7_mutual_scc_ring",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn build_nested_gamma_root_consts_module(d: usize, t: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        interner.intern("main_nest"),
        &[ParamSpec::new(st_io), ParamSpec::new(bool_f)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let mut cs = Vec::with_capacity(t);
    for k in 0..t {
        let (_, c) = b.emit_const(mr, ConstVal::Int(Int::from(k as i64)), int_f.clone(), sp())?;
        cs.push(c);
    }
    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = cs[0];
    for &c in &cs {
        let (_, s) = b.emit_prim(inner, PrimOp::Add, &[c, c], int_f.clone(), sp())?;
        last = s;
    }
    b.set_region_results(inner, &[last])?;
    let mut cur = inner;
    for lvl in 0..d {
        let host = if lvl + 1 == d {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (_, go) = b.emit_gamma(host, mp[1], &[], &[cur], std::slice::from_ref(&int_f), sp())?;
        if host != mr {
            b.set_region_results(host, &[go[0]])?;
            cur = host;
        } else {
            b.set_region_results(mr, &[mp[0], go[0]])?;
        }
    }
    Ok(b.finish())
}

#[test]
fn validate_ports_r8_nested_gamma_root_consts_128_to_1024() -> BenchRes {
    let small = build_nested_gamma_root_consts_module(128, 128)?;
    let large = build_nested_gamma_root_consts_module(1024, 1024)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        "validate_ports_r8_nested_gamma_root_consts",
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn build_nested_gamma_state_tokens_module(
    d: usize,
    t: usize,
    use_root_unit_tokens: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    let (drain_fid, drain_r, _) = b.begin_function(
        interner.intern("drain_state"),
        &[ParamSpec::new(st_io.clone())],
        false,
        sp(),
    )?;
    let (_, dz) = b.emit_const(drain_r, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    b.set_region_results(drain_r, &[dz])?;

    let mut main_params = vec![ParamSpec::new(bool_f)];
    if !use_root_unit_tokens {
        main_params.resize_with(1 + t, || ParamSpec::new(st_io.clone()));
    }
    let (mf, mr, mp) =
        b.begin_function(interner.intern("main_r9_nest"), &main_params, true, sp())?;
    b.set_entry(mf);
    let (_, cu) = b.emit_const(mr, ConstVal::Unit, unit_f, sp())?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;

    let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut last = c0;
    if use_root_unit_tokens {
        for k in 0..t {
            let pk = interner.intern(&format!("p_{k}"));
            let st_k = EdgeFact::typed(ZirType::State(pk));
            let _ = b.emit_port_call(inner, pk, PortOp::Push, &[cu, c0], &[st_k], sp())?;
        }
    } else {
        for &sv in &mp[1..] {
            let (_, out) = b.emit_apply(
                inner,
                ApplyTarget::Direct(drain_fid),
                &[sv],
                std::slice::from_ref(&int_f),
                sp(),
            )?;
            last = out[0];
        }
    }
    b.set_region_results(inner, &[last])?;

    let mut cur = inner;
    for lvl in 0..d {
        let host = if lvl + 1 == d {
            mr
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?.0
        };
        let (_, go) = b.emit_gamma(host, mp[0], &[], &[cur], std::slice::from_ref(&int_f), sp())?;
        if host != mr {
            b.set_region_results(host, &[go[0]])?;
            cur = host;
        } else {
            b.set_region_results(mr, &[go[0]])?;
        }
    }
    Ok(b.finish())
}

fn check_nested_state_tokens(name: &str, use_root_unit_tokens: bool) -> BenchRes {
    let small = build_nested_gamma_state_tokens_module(128, 128, use_root_unit_tokens)?;
    let large = build_nested_gamma_state_tokens_module(1024, 1024, use_root_unit_tokens)?;
    validate_module(&small)?;
    validate_module(&large)?;
    let report = check_scaling(
        name,
        128,
        3,
        |n| n == 128,
        |&is_small| {
            let m = if is_small { &small } else { &large };
            let res = validate_module(black_box(m));
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn validate_ports_r9_nested_gamma_state_params_128_to_1024() -> BenchRes {
    check_nested_state_tokens("validate_ports_r9_nested_gamma_state_params", false)
}

#[test]
fn validate_ports_r9_nested_gamma_root_unit_tokens_128_to_1024() -> BenchRes {
    check_nested_state_tokens("validate_ports_r9_nested_gamma_root_unit_tokens", true)
}
