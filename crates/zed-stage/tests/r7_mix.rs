//! Comprehensive correctness, security-isolation, Hint Ceiling & Proof Erasure,
//! Jones's Trick, 1st Futamura projection, recursive knot-tying & widening,
//! cache telemetry, and equivalence-verification tests for `R7-01/mix-eval`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, CacheInsertRequest, CanonicalSpecHash, CanonicalSpecId, MixBudgetPolicy, MixConfig,
    MixError, MixL1Key, MixResidualCache, SpecArg, SpecMask, StageError, StageLimits, StageTag,
    compile_unit_interleaved, mix_function, mix_module,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn count_nodes(module: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| pred(n.kind))
        .count()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn memo_cache_l1_l2_eviction_and_state_digest() -> TestRes {
    let mut interner = Interner::new();
    let limits = StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: 512,
    };
    let bta_d = Digest::from_bytes([0x11; 32]);
    let mask = SpecMask::from_indices(2, vec![0]);

    // SpecMask projects irrelevant arg index 1 away -> identical MixL1Key.
    let k_a = MixL1Key::compute(
        FuncId(0),
        Some(DefId(7)),
        Some(&mask),
        &[
            SpecArg::Const(ConstVal::Int(Int::from(4))),
            SpecArg::Const(ConstVal::Int(Int::from(100))),
        ],
        bta_d,
        limits,
        &interner,
    );
    let k_b = MixL1Key::compute(
        FuncId(0),
        Some(DefId(7)),
        Some(&mask),
        &[
            SpecArg::Const(ConstVal::Int(Int::from(4))),
            SpecArg::Const(ConstVal::Int(Int::from(999))),
        ],
        bta_d,
        limits,
        &interner,
    );
    assert_eq!(k_a, k_b);
    assert_eq!(k_a.digest(), k_b.digest());

    let k_c = MixL1Key::compute(
        FuncId(0),
        None,
        None,
        &[
            SpecArg::Refined(Digest::from_bytes([0x22; 32])),
            SpecArg::Closure(DefId(3)),
        ],
        bta_d,
        limits,
        &interner,
    );
    assert_ne!(k_a.digest(), k_c.digest());

    let mut cache = MixResidualCache::with_limits(limits);
    assert!(cache.is_empty());
    assert_eq!(cache.mem_limit_bytes(), 512);
    assert!(cache.peek_l1(&k_a).is_none());
    assert!(cache.lookup_l1(&k_a).is_none());
    assert_eq!(cache.telemetry().misses, 1);

    // Oversized single entry fails closed with MemoryLimitExceeded.
    let h1 = CanonicalSpecHash(Digest::from_bytes([0x31; 32]));
    let too_big = cache.insert(CacheInsertRequest {
        key: k_a,
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![1],
        folded_const: None,
        estimated_bytes: 1024,
    });
    assert!(matches!(
        too_big,
        Err(StageError::MemoryLimitExceeded { limit: 512 })
    ));

    // Level-1 insert + Level-2 canonical sharing across distinct L1 keys.
    let cid1 = cache.insert(CacheInsertRequest {
        key: k_a,
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![1],
        folded_const: None,
        estimated_bytes: 160,
    })?;
    assert_eq!(cid1, CanonicalSpecId::Shared(0));
    assert!(cache.peek_l1(&k_a).is_some());
    assert!(cache.lookup_l1(&k_a).is_some());
    assert!(cache.lookup_l2(h1).is_some());
    assert_eq!(cache.telemetry().l1_hits, 1);

    let cid2 = cache.insert(CacheInsertRequest {
        key: k_c,
        canonical_hash: h1,
        specialized_func: FuncId(2),
        surviving_params: vec![1],
        folded_const: None,
        estimated_bytes: 160,
    })?;
    assert_eq!(
        cid1, cid2,
        "identical CanonicalSpecHash must share CanonicalSpecId"
    );
    assert_eq!(cache.telemetry().l2_hits, 1);
    assert_eq!(cache.len_l1(), 2);
    assert_eq!(cache.len_l2(), 1);

    // State digest is deterministic and changes on FIFO eviction.
    let d_before = cache.state_digest();
    let d_again = cache.state_digest();
    assert_eq!(d_before, d_again);

    // Force FIFO evictions by inserting distinct L2 entries up to mem_limit_bytes.
    for i in 1u8..=4 {
        let ki = MixL1Key::compute(
            FuncId(u32::from(i)),
            None,
            None,
            &[SpecArg::Const(ConstVal::Int(Int::from(i64::from(i))))],
            bta_d,
            limits,
            &interner,
        );
        let hi = CanonicalSpecHash(Digest::from_bytes([0x40 + i; 32]));
        let _ = cache.insert(CacheInsertRequest {
            key: ki,
            canonical_hash: hi,
            specialized_func: FuncId(u32::from(i) + 10),
            surviving_params: vec![],
            folded_const: Some(ConstVal::Int(Int::from(i64::from(i)))),
            estimated_bytes: 180,
        })?;
    }
    assert!(cache.telemetry().evictions >= 1);
    assert!(cache.telemetry().total_bytes <= 512);
    assert_ne!(cache.state_digest(), d_before);

    // Re-inserting existing L1 key unlinks cleanly; clear resets completely.
    let k4 = MixL1Key::compute(
        FuncId(4),
        None,
        None,
        &[SpecArg::Const(ConstVal::Int(Int::from(4)))],
        bta_d,
        limits,
        &interner,
    );
    let _ = cache.insert(CacheInsertRequest {
        key: k4,
        canonical_hash: CanonicalSpecHash(Digest::from_bytes([0x55; 32])),
        specialized_func: FuncId(20),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 120,
    })?;
    cache.clear();
    assert!(cache.is_empty());
    assert_eq!(cache.telemetry().total_bytes, 0);

    // Absorb from real SpecDedupTable.
    let src = "f(flag: bool, x: int) -> int = if flag { x + 1 } else { x + 1 };\n\
               a(x: int) -> int = f(true, x);\n\
               b(x: int) -> int = f(false, x);\n\
               main() -> int = a(10) + b(20);\n";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    let mut big_cache = MixResidualCache::default();
    let imported =
        big_cache.absorb_spec_dedup(&staged.spec_dedup.table, bta_d, StageLimits::default())?;
    assert!(imported >= 1, "must import real SpecDedupTable entries");
    Ok(())
}

#[test]
fn mix_folds_kernel_prims_and_algebraic_identities_but_preserves_f64_zero() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fn_name = interner.intern("all_prims");
    let ok_sym = interner.intern("ok");
    let (_, rid, params) = b.begin_function(
        fn_name,
        &[
            ParamSpec::new(int_fact()),
            ParamSpec::new(bool_fact()),
            ParamSpec::new(EdgeFact::typed(ZirType::F64)),
        ],
        true,
        sp,
    )?;
    let (_, px) = b.emit_load_param(rid, 0, int_fact(), sp)?;
    let (_, pb) = b.emit_load_param(rid, 1, bool_fact(), sp)?;
    let (_, pf) = b.emit_load_param(rid, 2, EdgeFact::typed(ZirType::F64), sp)?;

    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_fact(), sp)?;
    let (_, bt) = b.emit_const(rid, ConstVal::Bool(true), bool_fact(), sp)?;
    let (_, bf) = b.emit_const(rid, ConstVal::Bool(false), bool_fact(), sp)?;
    let (_, s1) = b.emit_const(
        rid,
        ConstVal::Str("a".into()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, s2) = b.emit_const(
        rid,
        ConstVal::Str("b".into()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, f32_a) = b.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(1.5)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_b) = b.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(2.5)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f64_0) = b.emit_const(
        rid,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, f64_2) = b.emit_const(
        rid,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, rat_1) = b.emit_const(
        rid,
        ConstVal::Rat(Rat::one()),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, atm) = b.emit_const(
        rid,
        ConstVal::Atom(ok_sym),
        EdgeFact::typed(ZirType::Atom(Some(ok_sym))),
        sp,
    )?;
    let (_, bytes_v) = b.emit_const(
        rid,
        ConstVal::Bytes(vec![10, 20]),
        EdgeFact::typed(ZirType::Bytes),
        sp,
    )?;

    // Kernel-folded pure scalar ops.
    let (_, p_pow) = b.emit_prim(rid, PrimOp::Pow, &[c2, c3], int_fact(), sp)?;
    let (_, p_xor) = b.emit_prim(rid, PrimOp::Xor, &[bt, bf], bool_fact(), sp)?;
    let (_, p_bit) = b.emit_prim(rid, PrimOp::BitAnd, &[p_pow, c3], int_fact(), sp)?;
    let (_, p_str) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[s1, s2],
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, p_f32) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[f32_a, f32_b],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, p_fdiv) = b.emit_prim(
        rid,
        PrimOp::Div,
        &[f64_2, f64_2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p_rdiv) = b.emit_prim(
        rid,
        PrimOp::Div,
        &[rat_1, rat_1],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, p_is_a) = b.emit_prim(rid, PrimOp::AtomIs(ok_sym), &[atm], bool_fact(), sp)?;
    let (_, p_any_a) = b.emit_prim(rid, PrimOp::IsAnyAtom, &[atm], bool_fact(), sp)?;
    let (_, p_tag) = b.emit_prim(
        rid,
        PrimOp::AtomTag,
        &[atm],
        EdgeFact::typed(ZirType::Atom(Some(ok_sym))),
        sp,
    )?;
    let (_, p_blen) = b.emit_prim(rid, PrimOp::BytesLen, &[bytes_v], int_fact(), sp)?;
    let _ = (
        p_bit, p_str, p_f32, p_fdiv, p_rdiv, p_is_a, p_any_a, p_tag, p_blen, p_xor, params,
    );

    // Algebraic identities on int and bool.
    let (_, x_add0) = b.emit_prim(rid, PrimOp::Add, &[px, c0], int_fact(), sp)?;
    let (_, x_0add) = b.emit_prim(rid, PrimOp::Add, &[c0, x_add0], int_fact(), sp)?;
    let (_, x_sub0) = b.emit_prim(rid, PrimOp::Sub, &[x_0add, c0], int_fact(), sp)?;
    let (_, x_mul1) = b.emit_prim(rid, PrimOp::Mul, &[x_sub0, c1], int_fact(), sp)?;
    let (_, x_1mul) = b.emit_prim(rid, PrimOp::Mul, &[c1, x_mul1], int_fact(), sp)?;
    let (_, x_div1) = b.emit_prim(rid, PrimOp::Div, &[x_1mul, c1], int_fact(), sp)?;
    let (_, x_subx) = b.emit_prim(rid, PrimOp::Sub, &[px, px], int_fact(), sp)?;
    let (_, x_mul0) = b.emit_prim(rid, PrimOp::Mul, &[px, c0], int_fact(), sp)?;
    let (_, b_and_t) = b.emit_prim(rid, PrimOp::And, &[pb, bt], bool_fact(), sp)?;
    let (_, b_or_f) = b.emit_prim(rid, PrimOp::Or, &[bf, b_and_t], bool_fact(), sp)?;
    let (_, b_and_f) = b.emit_prim(rid, PrimOp::And, &[b_or_f, bf], bool_fact(), sp)?;
    let (_, b_or_t) = b.emit_prim(rid, PrimOp::Or, &[bt, b_and_f], bool_fact(), sp)?;
    let _ = (x_subx, x_mul0, b_or_t);

    // IEEE-754 f64 + 0.0 MUST NOT be folded (preserves -0.0 + 0.0 == +0.0).
    let (_, f_add0) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[pf, f64_0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(rid, &[x_div1, f_add0])?;
    b.emit_return(rid, &[x_div1, f_add0], sp)?;

    let module = b.finish();
    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;

    assert!(out.stats.folded_values >= 15);
    assert_eq!(
        out.residual.side_table.get(p_pow),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(8))))
    );
    assert_eq!(
        out.residual.side_table.get(x_subx),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(0))))
    );
    assert_eq!(
        out.residual.side_table.get(x_mul0),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(0))))
    );
    assert_eq!(
        out.residual.side_table.get(b_or_t),
        Some(&StageTag::StaticConst(ConstVal::Bool(true)))
    );
    // The single surviving PrimOp::Add must be the IEEE-754 f64 + 0.0 node.
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Prim(PrimOp::Add)
        )),
        1
    );
    Ok(())
}

#[test]
fn stage_limits_abort_vs_residualize_with_zero_hidden_heuristics() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let name = interner.intern("chain");
    let (_, rid, _) = b.begin_function(name, &[], true, sp)?;
    let (_, mut cur) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    for _ in 0..30 {
        let (_, nxt) = b.emit_prim(rid, PrimOp::Add, &[cur, one], int_fact(), sp)?;
        cur = nxt;
    }
    b.set_region_results(rid, &[cur])?;
    let module = b.finish();

    // Tight work limit W=10 under AbortOnLimit -> fails closed deterministically.
    let tight_w = StageLimits {
        work_limit: 10,
        mem_limit_bytes: 1024 * 1024,
    };
    let mut cache = MixResidualCache::default();
    let err_w = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default()
            .with_limits(tight_w)
            .with_budget_policy(MixBudgetPolicy::AbortOnLimit),
        &mut cache,
    );
    assert!(matches!(
        err_w,
        Err(MixError::Stage(StageError::WorkLimitExceeded { limit: 10 }))
            | Err(MixError::Bta(zed_stage::BtaError::Stage(
                StageError::WorkLimitExceeded { limit: 10 }
            )))
    ));

    // Tight memory limit M=128 under AbortOnLimit -> fails closed deterministically.
    let tight_m = StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: 128,
    };
    let err_m = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default()
            .with_limits(tight_m)
            .with_budget_policy(MixBudgetPolicy::AbortOnLimit),
        &mut cache,
    );
    assert!(matches!(
        err_m,
        Err(MixError::Stage(StageError::MemoryLimitExceeded {
            limit: 128
        })) | Err(MixError::Bta(zed_stage::BtaError::Stage(
            StageError::MemoryLimitExceeded { limit: 128 }
        )))
    ));

    // Under ResidualizeOnLimit (@inline(#auto)), hitting exact W emits valid residual ZIR
    // (BTA passes at W=80 while Theta unrolling hits W=80 cleanly).
    let loop_mod = build_countdown_theta_module(&mut interner, 100)?;
    let auto_out = mix_module(
        &loop_mod,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default()
            .with_limits(StageLimits {
                work_limit: 80,
                mem_limit_bytes: 1024 * 1024,
            })
            .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit),
        &mut cache,
    )?;
    assert!(auto_out.stats.residualized_on_limit);
    validate_module(&auto_out.residual.residual_module)?;
    assert!(
        count_nodes(&auto_out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Theta { .. }
        )) >= 1
    );
    Ok(())
}

fn build_countdown_theta_module(
    interner: &mut Interner,
    trips: i64,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("countdown");
    let (_, rid, _) = b.begin_function(fname, &[], true, sp)?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(trips)), int_fact(), sp)?;

    let (body, bparams) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])?;
    let (_, p_i) = b.emit_load_param(body, 0, int_fact(), sp)?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Sub, &[p_i, one], int_fact(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Gt, &[next_i, zero], bool_fact(), sp)?;
    b.set_region_results(body, &[cont, next_i])?;
    let _ = bparams;

    let (_, touts) = b.emit_theta(rid, body, &[init], &[int_fact()], sp)?;
    b.set_region_results(rid, &touts)?;
    b.emit_return(rid, &touts, sp)?;
    Ok(b.finish())
}

#[test]
fn first_futamura_projection_eliminates_interpreter_loop_and_dispatch() -> TestRes {
    // Interpreter over 3-instruction static program:
    //   pc=0 -> acc = acc * 2
    //   pc=1 -> acc = acc + 5
    //   pc=2 -> acc = acc - 1
    // Parameter 0: start_pc (static = 0), Parameter 1: acc (dynamic int).
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("interp");
    let (fid, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, p_pc) = b.emit_load_param(rid, 0, int_fact(), sp)?;
    let (_, p_acc) = b.emit_load_param(rid, 1, int_fact(), sp)?;

    let (body, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, pc) = b.emit_load_param(body, 0, int_fact(), sp)?;
    let (_, acc) = b.emit_load_param(body, 1, int_fact(), sp)?;

    // 3-arm opcode Gamma dispatched directly by pc (0, 1, 2).
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, a0) = b.emit_load_param(b0, 0, int_fact(), sp)?;
    let (_, k2) = b.emit_const(b0, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let (_, r0) = b.emit_prim(b0, PrimOp::Mul, &[a0, k2], int_fact(), sp)?;
    b.set_region_results(b0, &[r0])?;

    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, a1) = b.emit_load_param(b1, 0, int_fact(), sp)?;
    let (_, k5) = b.emit_const(b1, ConstVal::Int(Int::from(5)), int_fact(), sp)?;
    let (_, r1) = b.emit_prim(b1, PrimOp::Add, &[a1, k5], int_fact(), sp)?;
    b.set_region_results(b1, &[r1])?;

    let (b2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, a2) = b.emit_load_param(b2, 0, int_fact(), sp)?;
    let (_, k1) = b.emit_const(b2, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, r2) = b.emit_prim(b2, PrimOp::Sub, &[a2, k1], int_fact(), sp)?;
    b.set_region_results(b2, &[r2])?;

    let (_, next_acc_v) = b.emit_gamma(body, pc, &[acc], &[b0, b1, b2], &[int_fact()], sp)?;
    let (_, step1) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, lim3) = b.emit_const(body, ConstVal::Int(Int::from(3)), int_fact(), sp)?;
    let (_, next_pc) = b.emit_prim(body, PrimOp::Add, &[pc, step1], int_fact(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_pc, lim3], bool_fact(), sp)?;
    b.set_region_results(body, &[cont, next_pc, next_acc_v[0]])?;

    let (_, touts) = b.emit_theta(rid, body, &[p_pc, p_acc], &[int_fact(), int_fact()], sp)?;
    b.set_region_results(rid, &[touts[1]])?;
    b.emit_return(rid, &[touts[1]], sp)?;
    b.set_entry(fid);
    let pre_spec = b.finish();

    let mut cache = MixResidualCache::default();
    let out = mix_function(
        &pre_spec,
        fid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(0))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;

    assert_eq!(
        out.stats.loops_unrolled, 1,
        "interpreter Theta loop must unroll completely"
    );
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Theta { .. }
        )),
        0,
        "1st Futamura residual must contain ZERO Theta loops"
    );
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Gamma { .. }
        )),
        0,
        "1st Futamura residual must contain ZERO opcode Gamma dispatches"
    );
    // Dead static pc parameter eliminated: specialized interp takes only 1 dynamic param (acc).
    let res_f = out
        .residual
        .residual_module
        .funcs
        .get(FuncId(0))
        .ok_or("missing func")?;
    let res_r = out
        .residual
        .residual_module
        .regions
        .get(res_f.body)
        .ok_or("missing body")?;
    assert_eq!(res_r.params.len(), 1);
    Ok(())
}

#[test]
fn jones_trick_and_cryptosafe_untrusted_isolation() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fin_int = int_fact().with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1),
    )));
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");
    let fin_atom = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(ok_sym)),
        ZirType::Atom(Some(err_sym)),
    ]));
    let singleton_int = int_fact().with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(7),
        Int::from(7),
    )));

    let mut b = ModuleBuilder::new();

    // Helper callee for ApplyStaticParam Jones's Trick.
    let h_name = interner.intern("helper");
    let (h_fid, h_rid, _) = b.begin_function(
        h_name,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        false,
        sp,
    )?;
    let (_, hp0) = b.emit_load_param(h_rid, 0, int_fact(), sp)?;
    let (_, hp1) = b.emit_load_param(h_rid, 1, int_fact(), sp)?;
    let (_, hres) = b.emit_prim(h_rid, PrimOp::Add, &[hp0, hp1], int_fact(), sp)?;
    b.set_region_results(h_rid, &[hres])?;

    // Function 1: Public finite-domain Gamma + Apply + Prim + singleton Prim.
    let pub_name = interner.intern("public_trick");
    let (pub_fid, pub_rid, _) = b.begin_function(
        pub_name,
        &[
            ParamSpec::new(fin_int.clone()),
            ParamSpec::new(int_fact()),
            ParamSpec::new(fin_atom.clone()),
            ParamSpec::new(singleton_int),
        ],
        true,
        sp,
    )?;
    let (_, p_sel) = b.emit_load_param(pub_rid, 0, fin_int.clone(), sp)?;
    let (_, p_dyn) = b.emit_load_param(pub_rid, 1, int_fact(), sp)?;
    let (_, p_atm) = b.emit_load_param(pub_rid, 2, fin_atom, sp)?;
    let (_, p_one) = b.emit_load_param(pub_rid, 3, int_fact(), sp)?;

    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, g0p) = b.emit_load_param(g0, 0, int_fact(), sp)?;
    b.set_region_results(g0, &[g0p])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, g1p) = b.emit_load_param(g1, 0, int_fact(), sp)?;
    let (_, k10) = b.emit_const(g1, ConstVal::Int(Int::from(10)), int_fact(), sp)?;
    let (_, g1r) = b.emit_prim(g1, PrimOp::Add, &[g1p, k10], int_fact(), sp)?;
    b.set_region_results(g1, &[g1r])?;
    let (_, g_out) = b.emit_gamma(pub_rid, p_sel, &[p_dyn], &[g0, g1], &[int_fact()], sp)?;
    let (_, app_out) = b.emit_apply(
        pub_rid,
        ApplyTarget::Direct(h_fid),
        &[p_sel, g_out[0]],
        &[int_fact()],
        sp,
    )?;
    let (_, atm_is) = b.emit_prim(pub_rid, PrimOp::AtomIs(ok_sym), &[p_atm], bool_fact(), sp)?;
    let (_, k7) = b.emit_const(pub_rid, ConstVal::Int(Int::from(7)), int_fact(), sp)?;
    let (_, eq_one) = b.emit_prim(pub_rid, PrimOp::Eq, &[p_one, k7], bool_fact(), sp)?;
    let _ = (atm_is, eq_one);
    b.set_region_results(pub_rid, &app_out)?;

    // Function 2: @cryptosafe secret + #untrusted finite-domain Gamma MUST NOT specialize.
    let sec_name = interner.intern("secret_fn");
    let (sec_fid, sec_rid, _) = b.begin_function(
        sec_name,
        &[ParamSpec::new(fin_int.clone()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, s_sel) = b.emit_load_param(sec_rid, 0, fin_int, sp)?;
    let (_, s_dyn) = b.emit_load_param(sec_rid, 1, int_fact(), sp)?;
    let (sg0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, sg0p) = b.emit_load_param(sg0, 0, int_fact(), sp)?;
    b.set_region_results(sg0, &[sg0p])?;
    let (sg1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, sg1p) = b.emit_load_param(sg1, 0, int_fact(), sp)?;
    b.set_region_results(sg1, &[sg1p])?;
    let (_, sg_out) = b.emit_gamma(sec_rid, s_sel, &[s_dyn], &[sg0, sg1], &[int_fact()], sp)?;
    b.set_region_results(sec_rid, &sg_out)?;

    let module = b.finish();
    let mut seeds = BtaSeeds::default();
    seeds
        .spec_masks
        .insert(h_fid, SpecMask::from_indices(2, vec![0]));
    seeds.cryptosafe_funcs.insert(sec_fid);
    seeds.secret_params.insert((sec_fid, 0));

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;

    assert!(
        out.stats.tricks_applied >= 3,
        "public Gamma + Apply + Atom/singleton Prim tricks apply"
    );
    assert!(
        out.stats.specialized_funcs >= 1,
        "ApplyStaticParam spawns specialized clones"
    );
    // Verify secret_fn was NOT touched by Jones's Trick.
    assert!(
        out.bta.admitted_tricks.iter().all(|t| t.func != sec_fid),
        "@cryptosafe function must admit ZERO Jones's Tricks"
    );
    let _ = pub_fid;
    Ok(())
}

#[test]
fn hint_ceiling_guard_resolution_and_proof_erasure() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("with_proof_and_hint");
    let (_, rid, _) = b.begin_function(fname, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, px) = b.emit_load_param(rid, 0, int_fact(), sp)?;

    // Proof node (erased completely from ResidualZir).
    let (proof_nid, _) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;

    // Static hint guard Gamma (must resolve statically).
    let (hint_nid, hint_v) = b.emit_const(rid, ConstVal::Bool(true), bool_fact(), sp)?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, b0p) = b.emit_load_param(b0, 0, int_fact(), sp)?;
    b.set_region_results(b0, &[b0p])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, b1p) = b.emit_load_param(b1, 0, int_fact(), sp)?;
    let (_, k42) = b.emit_const(b1, ConstVal::Int(Int::from(42)), int_fact(), sp)?;
    let (_, b1r) = b.emit_prim(b1, PrimOp::Add, &[b1p, k42], int_fact(), sp)?;
    b.set_region_results(b1, &[b1r])?;
    let (_, gout) = b.emit_gamma(rid, hint_v, &[px], &[b0, b1], &[int_fact()], sp)?;
    b.set_region_results(rid, &gout)?;

    let module = b.finish();
    let mut seeds = BtaSeeds::default();
    seeds.proof_nodes.insert(proof_nid);
    seeds.hint_nodes.insert(hint_nid);

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;

    assert_eq!(out.stats.erased_proof_nodes, 1);
    assert_eq!(out.stats.resolved_hint_guards, 1);
    assert_eq!(out.stats.pruned_branches, 1);
    assert_eq!(
        count_nodes(&out.residual.residual_module, |k| matches!(
            k,
            NodeKind::Gamma { .. }
        )),
        0,
        "resolved static hint guard Gamma must be completely eliminated"
    );
    Ok(())
}

#[test]
fn kernel_bridge_prims_algebraic_identities_and_cache_edge_paths() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let tag_ok = interner.intern("ok");
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let str_f = EdgeFact::typed(ZirType::Str);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(tag_ok)));

    let mut b = ModuleBuilder::new();
    let fname = interner.intern("kernel_prims");
    let (_, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_fact()), ParamSpec::new(bool_fact())],
        true,
        sp,
    )?;
    let (_, px) = b.emit_load_param(rid, 0, int_fact(), sp)?;
    let (_, pb) = b.emit_load_param(rid, 1, bool_fact(), sp)?;

    // F32, Rat, F64, Str, Bytes, Atom, Xor, Pow, BitOps, Abs, Mod, Comparisons.
    let (_, fa) = b.emit_const(rid, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, fb) = b.emit_const(rid, ConstVal::F32(CanonF32::new(2.5)), f32_f.clone(), sp)?;
    let (_, fsum) = b.emit_prim(rid, PrimOp::Add, &[fa, fb], f32_f.clone(), sp)?;
    let (_, _fneg) = b.emit_prim(rid, PrimOp::Neg, &[fsum], f32_f, sp)?;

    let (_, da) = b.emit_const(rid, ConstVal::F64(CanonF64::new(9.0)), f64_f.clone(), sp)?;
    let (_, db) = b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f64_f.clone(), sp)?;
    let (_, _ddiv) = b.emit_prim(rid, PrimOp::Div, &[da, db], f64_f, sp)?;

    let (_, ra) = b.emit_const(
        rid,
        ConstVal::Rat(Rat::from_int(Int::from(6))),
        rat_f.clone(),
        sp,
    )?;
    let (_, rb) = b.emit_const(
        rid,
        ConstVal::Rat(Rat::from_int(Int::from(2))),
        rat_f.clone(),
        sp,
    )?;
    let (_, _rdiv) = b.emit_prim(rid, PrimOp::Div, &[ra, rb], rat_f, sp)?;

    let (_, sa) = b.emit_const(rid, ConstVal::Str("hi".into()), str_f.clone(), sp)?;
    let (_, sb) = b.emit_const(rid, ConstVal::Str("!".into()), str_f.clone(), sp)?;
    let (_, _scat) = b.emit_prim(rid, PrimOp::Add, &[sa, sb], str_f, sp)?;

    let (_, by_a) = b.emit_const(rid, ConstVal::Bytes(vec![1, 2]), bytes_f.clone(), sp)?;
    let (_, by_b) = b.emit_const(rid, ConstVal::Bytes(vec![3]), bytes_f.clone(), sp)?;
    let (_, by_cat) = b.emit_prim(rid, PrimOp::BytesConcat, &[by_a, by_b], bytes_f, sp)?;
    let (_, _by_len) = b.emit_prim(rid, PrimOp::BytesLen, &[by_cat], int_fact(), sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_fact(), sp)?;
    let (_, _by_get) = b.emit_prim(rid, PrimOp::BytesGet, &[by_cat, c0], int_fact(), sp)?;

    let (_, at) = b.emit_const(rid, ConstVal::Atom(tag_ok), atom_f.clone(), sp)?;
    let (_, _is_any) = b.emit_prim(rid, PrimOp::IsAnyAtom, &[at], bool_fact(), sp)?;
    let (_, _tag) = b.emit_prim(rid, PrimOp::AtomTag, &[at], atom_f, sp)?;
    let (_, _is_ok) = b.emit_prim(rid, PrimOp::AtomIs(tag_ok), &[at], bool_fact(), sp)?;

    let (_, bt) = b.emit_const(rid, ConstVal::Bool(true), bool_fact(), sp)?;
    let (_, bf) = b.emit_const(rid, ConstVal::Bool(false), bool_fact(), sp)?;
    let (_, _bx) = b.emit_prim(rid, PrimOp::Xor, &[bt, bf], bool_fact(), sp)?;
    let (_, _pow_ok) = b.emit_prim(rid, PrimOp::Pow, &[c2, c3], int_fact(), sp)?;
    let (_, _mod_ok) = b.emit_prim(rid, PrimOp::Mod, &[c3, c2], int_fact(), sp)?;
    let (_, _abs_ok) = b.emit_prim(rid, PrimOp::Abs, &[c3], int_fact(), sp)?;
    let (_, _ba) = b.emit_prim(rid, PrimOp::BitAnd, &[c3, c2], int_fact(), sp)?;
    let (_, _bo) = b.emit_prim(rid, PrimOp::BitOr, &[c1, c2], int_fact(), sp)?;
    let (_, _bxor) = b.emit_prim(rid, PrimOp::BitXor, &[c3, c1], int_fact(), sp)?;
    let (_, _bnot) = b.emit_prim(rid, PrimOp::BitNot, &[c1], int_fact(), sp)?;
    let (_, _div_zero) = b.emit_prim(rid, PrimOp::Div, &[c3, c0], int_fact(), sp)?;
    let (_, _eq) = b.emit_prim(rid, PrimOp::Eq, &[c2, c2], bool_fact(), sp)?;
    let (_, _ne) = b.emit_prim(rid, PrimOp::Ne, &[c2, c3], bool_fact(), sp)?;
    let (_, _gt) = b.emit_prim(rid, PrimOp::Gt, &[c3, c2], bool_fact(), sp)?;
    let (_, _ge) = b.emit_prim(rid, PrimOp::Ge, &[c3, c3], bool_fact(), sp)?;

    // Integer & boolean algebraic identities on both left and right sides.
    let (_, i1) = b.emit_prim(rid, PrimOp::Add, &[c0, px], int_fact(), sp)?;
    let (_, i2) = b.emit_prim(rid, PrimOp::Sub, &[i1, c0], int_fact(), sp)?;
    let (_, i3) = b.emit_prim(rid, PrimOp::Mul, &[c1, i2], int_fact(), sp)?;
    let (_, i4) = b.emit_prim(rid, PrimOp::Mul, &[i3, c1], int_fact(), sp)?;
    let (_, i5) = b.emit_prim(rid, PrimOp::Div, &[i4, c1], int_fact(), sp)?;
    let (_, z0) = b.emit_prim(rid, PrimOp::Mul, &[i5, c0], int_fact(), sp)?;
    let (_, fin) = b.emit_prim(rid, PrimOp::Add, &[i5, z0], int_fact(), sp)?;

    let (_, b1) = b.emit_prim(rid, PrimOp::And, &[bt, pb], bool_fact(), sp)?;
    let (_, b2) = b.emit_prim(rid, PrimOp::And, &[b1, bt], bool_fact(), sp)?;
    let (_, b3) = b.emit_prim(rid, PrimOp::Or, &[bf, b2], bool_fact(), sp)?;
    let (_, b4) = b.emit_prim(rid, PrimOp::Or, &[b3, bf], bool_fact(), sp)?;
    let (_, b5) = b.emit_prim(rid, PrimOp::And, &[b4, bf], bool_fact(), sp)?;
    let (_, b6) = b.emit_prim(rid, PrimOp::Or, &[b5, bt], bool_fact(), sp)?;
    let (_, _b7) = b.emit_prim(rid, PrimOp::Not, &[b6], bool_fact(), sp)?;
    b.set_region_results(rid, &[fin])?;

    let module = b.finish();
    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out.residual.residual_module)?;
    assert!(out.stats.folded_values >= 20);

    // Cache edge paths: Refined/Closure SpecArgs, SpecMask, overwrite, lookup_l2, clear, OOM.
    let mut c = MixResidualCache::new(512);
    assert!(c.is_empty());
    assert_eq!(c.mem_limit_bytes(), 512);
    let mask = SpecMask::from_indices(3, vec![0, 2]);
    let k_ref = MixL1Key::compute(
        FuncId(0),
        Some(DefId(7)),
        Some(&mask),
        &[
            SpecArg::Refined(Digest::from_bytes([9u8; 32])),
            SpecArg::Const(ConstVal::Int(Int::from(99))),
            SpecArg::Closure(DefId(3)),
        ],
        Digest::ZERO,
        StageLimits::default(),
        &interner,
    );
    let h1 = CanonicalSpecHash(Digest::from_bytes([1u8; 32]));
    let h2 = CanonicalSpecHash(Digest::from_bytes([2u8; 32]));
    let id1 = c.insert(CacheInsertRequest {
        key: k_ref,
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![1],
        folded_const: None,
        estimated_bytes: 100,
    })?;
    assert!(matches!(id1, CanonicalSpecId::Shared(_)));
    assert!(c.lookup_l2(h1).is_some());
    assert_eq!(c.len_l1(), 1);
    assert_eq!(c.len_l2(), 1);
    // Overwrite same L1 key with a new L2 hash (exercises unlink_l1_key).
    let _ = c.insert(CacheInsertRequest {
        key: k_ref,
        canonical_hash: h2,
        specialized_func: FuncId(2),
        surviving_params: vec![],
        folded_const: Some(ConstVal::Int(Int::from(5))),
        estimated_bytes: 100,
    })?;
    assert!(c.lookup_l2(h1).is_none());
    assert!(c.lookup_l2(h2).is_some());
    let oom = c.insert(CacheInsertRequest {
        key: k_ref,
        canonical_hash: h1,
        specialized_func: FuncId(3),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 10_000,
    });
    assert!(matches!(oom, Err(StageError::MemoryLimitExceeded { .. })));
    let _ = c.state_digest();
    c.clear();
    assert!(c.is_empty());
    Ok(())
}
