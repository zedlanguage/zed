#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-zir` using `zed-benchkit`.
//!
//! Asserts `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, and
//! `!rep.above_preferred` (`<= 9.0x` CPU work AND allocated heap bytes) across
//! validation, α-hashing (deep shared DAG, recursive/tied SCCs, wide `Gamma` and
//! `ElseHandle` child cursors), text/binary codecs, Perceus RC planning, and R3
//! collections, plus quadratic and `ExpectZero` negative controls.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_allocating,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, ParamSpec, PrimOp, Purity, RegionKind, ZirError, ZirModule, ZirRemapOp, ZirType,
    alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text, plan_module_rc,
    validate_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn unwrap_built<T>(res: Result<T, ZirError>, fallback: impl FnOnce() -> T) -> T {
    assert!(res.is_ok(), "benchmark builder failed: {:?}", res.err());
    res.unwrap_or_else(|_| fallback())
}

fn build_staged_rvsdg(n: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let (f_main, p_x, p_cond) = (
                interner.intern("bench_main"),
                interner.intern("x"),
                interner.intern("cond"),
            );
            let sp = Span::synthetic();
            let mut b = ModuleBuilder::new();
            let x_f = EdgeFact::typed(ZirType::Int)
                .with_domain(DomainSummary::from_interval(IntInterval::at_least(
                    Int::from(0),
                )))
                .with_alias(AliasClass::Unique)
                .with_cost(CostHint::Constant(1));
            let (fid, r0, ps) = b.begin_function(
                f_main,
                &[
                    ParamSpec::named(p_x, x_f),
                    ParamSpec::named(p_cond, EdgeFact::typed(ZirType::Bool)),
                ],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let int_f = EdgeFact::typed(ZirType::Int)
                .with_purity(Purity::Pure)
                .with_cost(CostHint::Constant(1));
            let mut acc = ps[0];
            for step in 0..n {
                let c = ConstVal::Int(Int::from(step as i64 + 1));
                let (_, cv) = b.emit_const(r0, c, int_f.clone(), sp)?;
                let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[acc, cv], int_f.clone(), sp)?;
                if step % 8 == 0 {
                    let pspec = [ParamSpec::new(int_f.clone())];
                    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                    let (_, n0) = b.emit_prim(br0, PrimOp::Neg, &[bp0[0]], int_f.clone(), sp)?;
                    b.set_region_results(br0, &[n0])?;
                    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                    b.set_region_results(br1, &[bp1[0]])?;
                    let (_, gam) = b.emit_gamma(
                        r0,
                        ps[1],
                        &[sum],
                        &[br0, br1],
                        std::slice::from_ref(&int_f),
                        sp,
                    )?;
                    acc = gam[0];
                } else {
                    acc = sum;
                }
            }
            b.set_region_results(r0, &[acc])?;
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_deep_diamond_dag(n: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let int_f = EdgeFact::typed(ZirType::Int);
            let mut b = ModuleBuilder::new();
            let (fid, r0, ps) = b.begin_function(
                interner.intern("diamond"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let mut cur = ps[0];
            for _ in 0..n {
                let (_, d) = b.emit_prim(r0, PrimOp::Add, &[cur, cur], int_f.clone(), sp)?;
                (_, cur) = b.emit_prim(r0, PrimOp::BitXor, &[d, cur], int_f.clone(), sp)?;
            }
            b.set_region_results(r0, &[cur])?;
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_recursive_scc_ring(n: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let (mut interner, sp, int_f) = (
                Interner::new(),
                Span::synthetic(),
                EdgeFact::typed(ZirType::Int),
            );
            let mut b = ModuleBuilder::new();
            let (fids, rids, ps) = alloc_int_fns(&mut b, &mut interner, "scc", n)?;
            for i in 0..n {
                let target = ApplyTarget::Direct(fids[(i + 1) % n]);
                let (_, call) =
                    b.emit_apply(rids[i], target, &[ps[i]], std::slice::from_ref(&int_f), sp)?;
                let c = ConstVal::Int(Int::from(i as i64 + 1));
                let (_, cv) = b.emit_const(rids[i], c, int_f.clone(), sp)?;
                let (_, out) =
                    b.emit_prim(rids[i], PrimOp::Add, &[call[0], cv], int_f.clone(), sp)?;
                b.set_region_results(rids[i], &[out])?;
            }
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_many_independent_tied_sccs(m: usize, with_remaps: bool) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let int_f = EdgeFact::typed(ZirType::Int);
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let mut first_entry = None;
            for g in 0..m {
                let mut fids = [zed_zir::FuncId(0); 3];
                let mut rids = [zed_zir::RegionId(0); 3];
                let mut ps = [zed_zir::ValueId(0); 3];
                for i in 0..3 {
                    let name = interner.intern(&format!("tied_{g}_{i}"));
                    let (rid, p) =
                        b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
                    fids[i] = b.add_function(name, rid, g == 0 && i == 0, sp)?;
                    rids[i] = rid;
                    ps[i] = p[0];
                }
                if first_entry.is_none() {
                    first_entry = Some(fids[0]);
                }
                for i in 0..3 {
                    let next = ApplyTarget::Direct(fids[(i + 1) % 3]);
                    let prev = ApplyTarget::Direct(fids[(i + 2) % 3]);
                    let (_, c1) = b.emit_apply(rids[i], next, &[ps[i]], one_int, sp)?;
                    let (_, c2) = b.emit_apply(rids[i], prev, &[ps[i]], one_int, sp)?;
                    let (_, diff) =
                        b.emit_prim(rids[i], PrimOp::Sub, &[c1[0], c2[0]], int_f.clone(), sp)?;
                    b.set_region_results(rids[i], &[diff])?;
                }
            }
            if with_remaps {
                // Keep remaps outside the tied components so 1-WL rank refinement
                // does not split the 3-cycles before peer-graph canonicalization.
                let map =
                    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
                let (_, root, input) = b.begin_function(
                    interner.intern("remaps"),
                    &[ParamSpec::new(map.clone())],
                    false,
                    sp,
                )?;
                for _ in 0..3 * m {
                    b.emit_unary_remap(
                        root,
                        ZirRemapOp::Image,
                        input[0],
                        None,
                        false,
                        None,
                        map.clone(),
                        sp,
                    )?;
                }
                b.set_region_results(root, &input)?;
            }
            if let Some(entry) = first_entry {
                b.set_entry(entry);
            }
            let module = b.finish();
            validate_module(&module)?;
            Ok((module, interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_wide_control_tied_scc(k: usize, is_else: bool) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let (mut interner, sp) = (Interner::new(), Span::synthetic());
            let (int_f, bool_f) = (
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Bool),
            );
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let mut fs = Vec::with_capacity(3);
            for j in 0..3 {
                let name = interner.intern(&format!("wf_{j}"));
                let specs = [
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(bool_f.clone()),
                ];
                fs.push(b.begin_function(name, &specs, j == 0, sp)?);
            }
            b.set_entry(fs[0].0);
            for &(fid, r, ref p) in &fs {
                for &(other, _, _) in &fs {
                    if fid != other {
                        let _ = b.emit_apply(r, ApplyTarget::Direct(other), p, one_int, sp)?;
                    }
                }
                if is_else {
                    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                    b.set_region_results(eb, &[p[0]])?;
                    let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))];
                    let mut arms = Vec::with_capacity(k);
                    for idx in 0..k {
                        let atom = interner.intern(&format!("e_{idx:04}"));
                        let (hr, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
                        b.set_region_results(hr, &[p[0]])?;
                        arms.push(ElseArm { atom, handler: hr });
                    }
                    let (def_r, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
                    b.set_region_results(def_r, &[p[0]])?;
                    let (_, v) = b.emit_else_handle(r, eb, &arms, Some(def_r), &[], one_int, sp)?;
                    b.set_region_results(r, &v)?;
                } else {
                    let mut brs = Vec::with_capacity(k);
                    for _ in 0..k {
                        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                        b.set_region_results(br, &[p[0]])?;
                        brs.push(br);
                    }
                    let (_, v) = b.emit_gamma(r, p[1], &[], &brs, one_int, sp)?;
                    b.set_region_results(r, &v)?;
                }
            }
            let module = b.finish();
            validate_module(&module)?;
            Ok((module, interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

type IntFnTable = (
    Vec<zed_zir::FuncId>,
    Vec<zed_zir::RegionId>,
    Vec<zed_zir::ValueId>,
);

fn alloc_int_fns(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    k: usize,
) -> Result<IntFnTable, ZirError> {
    let sp = Span::synthetic();
    let pspec = [ParamSpec::new(EdgeFact::typed(ZirType::Int))];
    let (mut fids, mut rids, mut ps) = (
        Vec::with_capacity(k),
        Vec::with_capacity(k),
        Vec::with_capacity(k),
    );
    for i in 0..k {
        let name = interner.intern(&format!("{prefix}_{i}"));
        let (rid, p) = b.create_region(RegionKind::Function, &pspec)?;
        fids.push(b.add_function(name, rid, i == 0, sp)?);
        rids.push(rid);
        ps.push(p[0]);
    }
    if let Some(&entry) = fids.first() {
        b.set_entry(entry);
    }
    Ok((fids, rids, ps))
}

fn build_single_tied_cycle(k: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let (mut interner, sp, int_f) = (
                Interner::new(),
                Span::synthetic(),
                EdgeFact::typed(ZirType::Int),
            );
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let (fids, rids, ps) = alloc_int_fns(&mut b, &mut interner, "tcyc", k)?;
            for i in 0..k {
                let next = ApplyTarget::Direct(fids[(i + 1) % k]);
                let (_, c1) = b.emit_apply(rids[i], next, &[ps[i]], one_int, sp)?;
                let (_, k1) =
                    b.emit_const(rids[i], ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
                let (_, out) =
                    b.emit_prim(rids[i], PrimOp::Add, &[c1[0], k1], int_f.clone(), sp)?;
                b.set_region_results(rids[i], &[out])?;
            }
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_tied_ring_2reg(k: usize, change_first_edge: bool) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let (mut interner, sp, int_f) = (
                Interner::new(),
                Span::synthetic(),
                EdgeFact::typed(ZirType::Int),
            );
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let prefix = if change_first_edge {
                "ring1e"
            } else {
                "tring2"
            };
            let (fids, rids, ps) = alloc_int_fns(&mut b, &mut interner, prefix, k)?;
            for i in 0..k {
                let next = ApplyTarget::Direct(fids[(i + 1) % k]);
                let alt = if change_first_edge && i == 0 {
                    2 % k
                } else {
                    (i + k - 1) % k
                };
                let (_, c1) = b.emit_apply(rids[i], next, &[ps[i]], one_int, sp)?;
                let (_, c2) = b.emit_apply(
                    rids[i],
                    ApplyTarget::Direct(fids[alt]),
                    &[ps[i]],
                    one_int,
                    sp,
                )?;
                let (_, out) =
                    b.emit_prim(rids[i], PrimOp::Sub, &[c1[0], c2[0]], int_f.clone(), sp)?;
                b.set_region_results(rids[i], &[out])?;
            }
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_distinct_ring_plus_pair(n: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let k = n + 2;
            let (mut interner, sp, int_f) = (
                Interner::new(),
                Span::synthetic(),
                EdgeFact::typed(ZirType::Int),
            );
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let (fids, rids, ps) = alloc_int_fns(&mut b, &mut interner, "dring", k)?;
            for i in 0..n {
                let next = ApplyTarget::Direct(fids[(i + 1) % n]);
                let (_, c1) = b.emit_apply(rids[i], next, &[ps[i]], one_int, sp)?;
                if i == 0 {
                    let _ =
                        b.emit_apply(rids[i], ApplyTarget::Direct(fids[n]), &[ps[i]], one_int, sp)?;
                    let _ = b.emit_apply(
                        rids[i],
                        ApplyTarget::Direct(fids[n + 1]),
                        &[ps[i]],
                        one_int,
                        sp,
                    )?;
                }
                let (_, k_i) = b.emit_const(
                    rids[i],
                    ConstVal::Int(Int::from((i + 1) as i64)),
                    int_f.clone(),
                    sp,
                )?;
                let (_, out) =
                    b.emit_prim(rids[i], PrimOp::Add, &[c1[0], k_i], int_f.clone(), sp)?;
                b.set_region_results(rids[i], &[out])?;
            }
            for pair_i in [n, n + 1] {
                let _ = b.emit_apply(
                    rids[pair_i],
                    ApplyTarget::Direct(fids[0]),
                    &[ps[pair_i]],
                    one_int,
                    sp,
                )?;
                b.set_region_results(rids[pair_i], &[ps[pair_i]])?;
            }
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

#[derive(Clone, Copy)]
enum DeadStarMode {
    Plain,
    CompoundAdd,
    GammaBranchConst,
    IdenticalConsumer,
}

fn build_dead_star_variant(n: usize, mode: DeadStarMode) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let k = n + 1;
            let (mut interner, sp) = (Interner::new(), Span::synthetic());
            let (int_f, bool_f) = (
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Bool),
            );
            let one_int = std::slice::from_ref(&int_f);
            let mut b = ModuleBuilder::new();
            let (mut fids, mut rids, mut ps) = (
                Vec::with_capacity(k),
                Vec::with_capacity(k),
                Vec::with_capacity(k),
            );
            let is_gam = matches!(mode, DeadStarMode::GammaBranchConst);
            let mut cond0 = zed_zir::ValueId(0);
            for i in 0..k {
                let name = interner.intern(&format!("dsv_{i}"));
                let specs = if i == 0 && is_gam {
                    vec![
                        ParamSpec::new(int_f.clone()),
                        ParamSpec::new(bool_f.clone()),
                    ]
                } else {
                    vec![ParamSpec::new(int_f.clone())]
                };
                let (rid, p) = b.create_region(RegionKind::Function, &specs)?;
                fids.push(b.add_function(name, rid, i == 0, sp)?);
                rids.push(rid);
                ps.push(p[0]);
                if i == 0 && p.len() > 1 {
                    cond0 = p[1];
                }
            }
            b.set_entry(fids[0]);
            let (call_reg, x_ref) = if is_gam {
                let pspec = [ParamSpec::new(int_f.clone())];
                let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                b.set_region_results(br0, &[bp0[0]])?;
                b.set_region_results(br1, &[bp1[0]])?;
                let (_, go) = b.emit_gamma(rids[0], cond0, &[ps[0]], &[br0, br1], one_int, sp)?;
                b.set_region_results(rids[0], &[go[0]])?;
                (br0, bp0[0])
            } else {
                b.set_region_results(rids[0], &[ps[0]])?;
                (rids[0], ps[0])
            };
            let (_, c1) = b.emit_const(call_reg, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
            for leaf in 1..k {
                let target = ApplyTarget::Direct(fids[leaf]);
                match mode {
                    DeadStarMode::Plain => {
                        let _ = b.emit_apply(call_reg, target, &[x_ref], one_int, sp)?;
                    }
                    DeadStarMode::CompoundAdd => {
                        let (_, ki) = b.emit_const(
                            call_reg,
                            ConstVal::Int(Int::from(leaf as i64)),
                            int_f.clone(),
                            sp,
                        )?;
                        let (_, arg) =
                            b.emit_prim(call_reg, PrimOp::Add, &[x_ref, ki], int_f.clone(), sp)?;
                        let _ = b.emit_apply(call_reg, target, &[arg], one_int, sp)?;
                    }
                    DeadStarMode::GammaBranchConst => {
                        let (_, ki) = b.emit_const(
                            call_reg,
                            ConstVal::Int(Int::from(leaf as i64)),
                            int_f.clone(),
                            sp,
                        )?;
                        let _ = b.emit_apply(call_reg, target, &[ki], one_int, sp)?;
                    }
                    DeadStarMode::IdenticalConsumer => {
                        let (_, call) = b.emit_apply(call_reg, target, &[x_ref], one_int, sp)?;
                        let _ =
                            b.emit_prim(call_reg, PrimOp::Add, &[call[0], c1], int_f.clone(), sp)?;
                    }
                }
                if is_gam {
                    let (_, cf) =
                        b.emit_const(rids[leaf], ConstVal::Bool(false), bool_f.clone(), sp)?;
                    let _ = b.emit_apply(
                        rids[leaf],
                        ApplyTarget::Direct(fids[0]),
                        &[ps[leaf], cf],
                        one_int,
                        sp,
                    )?;
                } else {
                    let _ = b.emit_apply(
                        rids[leaf],
                        ApplyTarget::Direct(fids[0]),
                        &[ps[leaf]],
                        one_int,
                        sp,
                    )?;
                }
                b.set_region_results(rids[leaf], &[ps[leaf]])?;
            }
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn build_rc_reuse_chain(n: usize) -> ZirModule {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let str_f = EdgeFact::typed(ZirType::Str);
            let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
            let mut b = ModuleBuilder::new();
            let (fid, r0, ps) = b.begin_function(
                interner.intern("rc_chain"),
                &[ParamSpec::new(pair_f.clone())],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let mut cur = ps[0];
            for _ in 0..n {
                let (_, a) = b.emit_prim(r0, PrimOp::TupleGet(0), &[cur], str_f.clone(), sp)?;
                let (_, c) = b.emit_prim(r0, PrimOp::TupleGet(1), &[cur], str_f.clone(), sp)?;
                (_, cur) = b.emit_prim(r0, PrimOp::TupleMake, &[c, a], pair_f.clone(), sp)?;
            }
            b.set_region_results(r0, &[cur])?;
            Ok(b.finish())
        })(),
        ZirModule::new,
    )
}

/// High reuse-pool contention (`S4-21`): `n + n / 4` live `Tuple(1)` blocks drop
/// simultaneously into `WordSeq(1)`, followed by `n` `AtomWrap`s + `n / 4` `Tuple(1)`s.
fn build_rc_reuse_pool_contention(n: usize) -> ZirModule {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let tag_err = interner.intern("err");
            let sp = Span::synthetic();
            let str_f = EdgeFact::typed(ZirType::Str);
            let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
            let atom_f = EdgeFact::typed(ZirType::Atom(None));
            let mut b = ModuleBuilder::new();
            let (fid, r0, ps) = b.begin_function(
                interner.intern("reuse_contention"),
                &[ParamSpec::new(str_f.clone())],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let (_, mut cur) =
                b.emit_const(r0, ConstVal::Str("s".to_owned()), str_f.clone(), sp)?;
            let pool_count = n + n / 4;
            let mut tuples = Vec::with_capacity(pool_count);
            for _ in 0..pool_count {
                let (_, s) = b.emit_const(r0, ConstVal::Str("d".to_owned()), str_f.clone(), sp)?;
                let (_, t) = b.emit_prim(r0, PrimOp::TupleMake, &[s], tup1_f.clone(), sp)?;
                tuples.push(t);
            }
            for &t in &tuples {
                let _ = b.emit_prim(r0, PrimOp::TupleGet(0), &[t], str_f.clone(), sp)?;
            }
            for _ in 0..n {
                (_, cur) =
                    b.emit_prim(r0, PrimOp::AtomWrap(tag_err), &[cur], atom_f.clone(), sp)?;
            }
            for _ in 0..(n / 4) {
                (_, cur) = b.emit_prim(r0, PrimOp::TupleMake, &[ps[0]], tup1_f.clone(), sp)?;
            }
            b.set_region_results(r0, &[cur])?;
            Ok(b.finish())
        })(),
        ZirModule::new,
    )
}

fn build_rc_wide_gamma_dag(n: usize) -> ZirModule {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let bool_f = EdgeFact::typed(ZirType::Bool);
            let str_f = EdgeFact::typed(ZirType::Str);
            let mut b = ModuleBuilder::new();
            let (fid, r0, ps) = b.begin_function(
                interner.intern("rc_gamma"),
                &[ParamSpec::new(bool_f), ParamSpec::new(str_f.clone())],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let mut acc = ps[1];
            for step in 0..n {
                let pspec = [ParamSpec::new(str_f.clone())];
                let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                b.set_region_results(br0, &[bp0[0]])?;
                let (br1, _) = b.create_region(RegionKind::GammaBranch, &pspec)?;
                let (_, alt) =
                    b.emit_const(br1, ConstVal::Str(format!("s{step}")), str_f.clone(), sp)?;
                b.set_region_results(br1, &[alt])?;
                let (_, gam) = b.emit_gamma(
                    r0,
                    ps[0],
                    &[acc],
                    &[br0, br1],
                    std::slice::from_ref(&str_f),
                    sp,
                )?;
                acc = gam[0];
            }
            b.set_region_results(r0, &[acc])?;
            Ok(b.finish())
        })(),
        ZirModule::new,
    )
}

fn build_rc_apply_call_graph(n: usize) -> ZirModule {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let str_f = EdgeFact::typed(ZirType::Str);
            let bool_f = EdgeFact::typed(ZirType::Bool);
            let params = [ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())];
            let mut b = ModuleBuilder::new();
            let (mut prev_fid, r_leaf, p_leaf) =
                b.begin_function(interner.intern("leaf"), &params, false, sp)?;
            let _ = b.emit_prim(r_leaf, PrimOp::Eq, &[p_leaf[1], p_leaf[1]], bool_f, sp)?;
            b.set_region_results(r_leaf, &[p_leaf[0]])?;
            for idx in 1..n {
                let name = interner.intern(&format!("fn_{idx}"));
                let (fid, rid, ps) = b.begin_function(name, &params, idx + 1 == n, sp)?;
                let (_, out) = b.emit_apply(
                    rid,
                    ApplyTarget::Direct(prev_fid),
                    &[ps[0], ps[1]],
                    std::slice::from_ref(&str_f),
                    sp,
                )?;
                b.set_region_results(rid, &[out[0]])?;
                prev_fid = fid;
            }
            b.set_entry(prev_fid);
            Ok(b.finish())
        })(),
        ZirModule::new,
    )
}

fn build_collections_pipeline(n: usize) -> (ZirModule, Interner) {
    unwrap_built(
        (|| -> Result<_, ZirError> {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let f_int = EdgeFact::typed(ZirType::Int);
            let f_map =
                EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
            let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
            let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
            let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
            let mut b = ModuleBuilder::new();
            let (fid, rid, _) = b.begin_function(interner.intern("coll_pipe"), &[], true, sp)?;
            b.set_entry(fid);
            let (_, mut m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map.clone(), sp)?;
            let (_, mut s) = b.emit_prim(rid, PrimOp::SetMake, &[], f_set.clone(), sp)?;
            let (_, mut a) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr.clone(), sp)?;
            let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
            let incl = PrimOp::RangeMake { inclusive: true };
            let (_, mut r) = b.emit_prim(rid, incl, &[c0, c0], f_rng.clone(), sp)?;
            for step in 0..n {
                let c = ConstVal::Int(Int::from(step as i64));
                let (_, k) = b.emit_const(rid, c, f_int.clone(), sp)?;
                (_, m) = b.emit_prim(rid, PrimOp::MapSet, &[m, k, k], f_map.clone(), sp)?;
                (_, s) = b.emit_prim(rid, PrimOp::SetInsert, &[s, k], f_set.clone(), sp)?;
                (_, a) = b.emit_prim(rid, PrimOp::ArrayPush, &[a, k], f_arr.clone(), sp)?;
                let (_, r_next) = b.emit_prim(rid, incl, &[c0, k], f_rng.clone(), sp)?;
                let _ = b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int.clone(), sp)?;
                r = r_next;
            }
            let (_, ml) = b.emit_prim(rid, PrimOp::MapLen, &[m], f_int.clone(), sp)?;
            let (_, sl) = b.emit_prim(rid, PrimOp::SetLen, &[s], f_int.clone(), sp)?;
            let (_, al) = b.emit_prim(rid, PrimOp::ArrayLen, &[a], f_int.clone(), sp)?;
            let (_, rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int.clone(), sp)?;
            let (_, t1) = b.emit_prim(rid, PrimOp::Add, &[ml, sl], f_int.clone(), sp)?;
            let (_, t2) = b.emit_prim(rid, PrimOp::Add, &[al, rl], f_int.clone(), sp)?;
            let (_, out) = b.emit_prim(rid, PrimOp::Add, &[t1, t2], f_int, sp)?;
            b.set_region_results(rid, &[out])?;
            Ok((b.finish(), interner))
        })(),
        || (ZirModule::new(), Interner::new()),
    )
}

fn assert_preferred(rep: &ScalingReport) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work_ratio={:.2}x ({}->{}) bytes_ratio={:.2}x ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred,
        "{} exceeded 9.0x preferred ceiling: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    Ok(())
}

fn run_rc_plan_verified(module: &ZirModule, min_reuses: usize) -> Option<impl Sized + use<>> {
    let res = plan_module_rc(module);
    assert!(res.is_ok(), "plan_module_rc failed: {:?}", res.err());
    if let Ok(plan) = res {
        assert!(verify_rc_balance(module, &plan).is_ok());
        let counts = plan.op_counts();
        assert!(
            counts.2 >= min_reuses,
            "expected >= {min_reuses} TryReuse ops, got {counts:?}"
        );
        return Some(plan);
    }
    None
}

fn check_alpha_scaling(
    name: &str,
    small_n: usize,
    build: impl FnMut(usize) -> (ZirModule, Interner),
) -> TestRes {
    assert_preferred(&check_scaling_allocating(
        name,
        small_n,
        3,
        build,
        |(m, i)| {
            let d = alpha_hash_module(m, i);
            assert!(d.is_ok());
            black_box(d.ok())
        },
    )?)?;
    Ok(())
}

fn zir_scaling_negative_controls() -> TestRes {
    let quad = check_scaling(
        "zir_quadratic_negative_control",
        64,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "zir_expect_zero_negative_control",
        128,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

/// Runs all 1x-vs-8x scaling checks sequentially inside one test so
/// process-global `CountingAllocator` byte counts stay deterministic.
#[test]
fn zir_scaling_suite() -> TestRes {
    assert_preferred(&check_scaling_allocating(
        "zir_construct_and_validate",
        500,
        3,
        |n| n,
        |&n| {
            let (m, i) = build_staged_rvsdg(n);
            assert!(validate_module(&m).is_ok());
            black_box((m, i))
        },
    )?)?;
    check_alpha_scaling(
        "zir_alpha_hash_deep_shared_dag",
        500,
        build_deep_diamond_dag,
    )?;
    check_alpha_scaling(
        "zir_alpha_hash_recursive_scc",
        100,
        build_recursive_scc_ring,
    )?;
    check_alpha_scaling("zir_alpha_hash_many_tied_sccs", 64, |m| {
        build_many_independent_tied_sccs(m, false)
    })?;
    check_alpha_scaling("zir_alpha_hash_many_tied_sccs_with_remaps", 128, |m| {
        build_many_independent_tied_sccs(m, true)
    })?;
    check_alpha_scaling("zir_alpha_hash_wide_gamma_tied_scc", 512, |k| {
        build_wide_control_tied_scc(k, false)
    })?;
    check_alpha_scaling("zir_alpha_hash_wide_else_tied_scc", 512, |k| {
        build_wide_control_tied_scc(k, true)
    })?;
    check_alpha_scaling(
        "zir_alpha_hash_single_tied_cycle",
        125,
        build_single_tied_cycle,
    )?;
    check_alpha_scaling("zir_alpha_hash_single_tied_ring_2reg", 24, |k| {
        build_tied_ring_2reg(k, false)
    })?;
    check_alpha_scaling("zir_alpha_hash_ring_with_one_changed_edge", 24, |k| {
        build_tied_ring_2reg(k, true)
    })?;
    check_alpha_scaling(
        "zir_alpha_hash_distinct_ring_plus_pair",
        64,
        build_distinct_ring_plus_pair,
    )?;
    check_alpha_scaling("zir_alpha_hash_dead_call_star", 16, |n| {
        build_dead_star_variant(n, DeadStarMode::Plain)
    })?;
    check_alpha_scaling("zir_alpha_hash_dead_compound_add", 16, |n| {
        build_dead_star_variant(n, DeadStarMode::CompoundAdd)
    })?;
    check_alpha_scaling("zir_alpha_hash_dead_gamma_branch_const", 16, |n| {
        build_dead_star_variant(n, DeadStarMode::GammaBranchConst)
    })?;
    check_alpha_scaling("zir_alpha_hash_dead_identical_consumer_star", 16, |n| {
        build_dead_star_variant(n, DeadStarMode::IdenticalConsumer)
    })?;
    assert_preferred(&check_scaling_allocating(
        "zir_text_encode_decode",
        400,
        3,
        build_staged_rvsdg,
        |(m, i)| {
            let txt = encode_text(m, i);
            assert!(txt.is_ok());
            let mut out_i = Interner::new();
            let txt_s = txt.ok();
            let dec = txt_s
                .as_deref()
                .and_then(|t| decode_text(t, &mut out_i).ok());
            assert!(dec.as_ref().is_some_and(|d| !d.nodes.is_empty()));
            black_box((txt_s, dec, out_i))
        },
    )?)?;
    assert_preferred(&check_scaling_allocating(
        "zir_binary_encode_decode",
        500,
        3,
        build_staged_rvsdg,
        |(m, i)| {
            let bin = encode_binary(m, i);
            assert!(bin.is_ok());
            let mut out_i = Interner::new();
            let bin_b = bin.ok();
            let dec = bin_b
                .as_deref()
                .and_then(|bs| decode_binary(bs, &mut out_i).ok());
            assert!(dec.as_ref().is_some_and(|d| !d.nodes.is_empty()));
            black_box((bin_b, dec, out_i))
        },
    )?)?;
    for (name, n, min_r, build) in [
        (
            "zir_rc_plan_straight_line_chain",
            500usize,
            1usize,
            build_rc_reuse_chain as fn(usize) -> ZirModule,
        ),
        (
            "zir_rc_plan_wide_gamma_dag",
            400,
            0,
            build_rc_wide_gamma_dag,
        ),
        (
            "zir_rc_plan_apply_call_graph",
            400,
            0,
            build_rc_apply_call_graph,
        ),
    ] {
        assert_preferred(&check_scaling_allocating(name, n, 3, build, |m| {
            black_box(run_rc_plan_verified(m, min_r))
        })?)?;
    }
    assert_preferred(&check_scaling_allocating(
        "zir_rc_reuse_pool_contention",
        500,
        3,
        |n| (build_rc_reuse_pool_contention(n), n),
        |(m, n)| black_box(run_rc_plan_verified(m, *n + *n / 4)),
    )?)?;
    assert_preferred(&check_scaling_allocating(
        "zir_collections_rc_hash_and_codecs",
        250,
        3,
        build_collections_pipeline,
        |(m, i)| {
            assert!(validate_module(m).is_ok());
            let plan = run_rc_plan_verified(m, 0);
            let d = alpha_hash_module(m, i);
            assert!(d.is_ok());
            let bin = encode_binary(m, i).ok();
            let mut i2 = Interner::new();
            let bin_dec = bin
                .as_deref()
                .and_then(|bs| decode_binary(bs, &mut i2).ok());
            assert!(bin_dec.is_some());
            let txt = encode_text(m, i).ok();
            let mut i3 = Interner::new();
            let txt_dec = txt.as_deref().and_then(|ts| decode_text(ts, &mut i3).ok());
            assert!(txt_dec.is_some());
            black_box((plan, d.ok(), bin, bin_dec, i2, txt, txt_dec, i3))
        },
    )?)?;
    zir_scaling_negative_controls()?;
    Ok(())
}
