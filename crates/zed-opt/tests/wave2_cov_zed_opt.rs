//! Wave 2 coverage tests for `zed-opt` (`symbolic/zir_lower.rs`, `symbolic/zir.rs`,
//! `laws/compact_plans.rs`).

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::symbolic::{
    BinderAssumptions, SymArena, SymCarrier, from_zir_region_with_math, to_zir_region,
    to_zir_region_with_math,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, JvpMathCatalog, JvpMathOp, ModuleBuilder, ParamSpec, PrimOp,
    ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn symbolic_zir_lower_transcendentals_and_pow_variants() -> TestRes {
    let mut interner = Interner::new();
    let s_fn = interner.intern("sym_fn");

    let mut catalog = JvpMathCatalog::new();
    catalog.register(JvpMathOp::Exp, FuncId(10));
    catalog.register(JvpMathOp::Log, FuncId(11));
    catalog.register(JvpMathOp::Sin, FuncId(12));
    catalog.register(JvpMathOp::Cos, FuncId(13));

    // 1. Transcendentals with math catalog (exp, log, sin + repeated sin for stub cache hit, cos)
    {
        let mut arena = SymArena::new();
        let x = arena.var(0, SymCarrier::F64);
        let e = arena.exp(x);
        let l = arena.log(x);
        let s1 = arena.sin(x);
        let s2 = arena.sin(e); // hits existing math_stubs cache!
        let c = arena.cos(x);
        let sum1 = arena.add(e, l);
        let sum2 = arena.add(s1, s2);
        let sum3 = arena.add(sum1, sum2);
        let root = arena.add(sum3, c);

        let (m, externs) = to_zir_region_with_math(
            &arena,
            root,
            &BinderAssumptions::default(),
            s_fn,
            sp(),
            &catalog,
        )?;
        validate_module(&m)?;
        assert_eq!(externs.len(), 4);

        // Missing math catalog -> UnsupportedZirNode refusal (L286-291)
        assert!(to_zir_region(&arena, root, &BinderAssumptions::default(), s_fn, sp()).is_err());
    }

    // 2. All pow variants in emit_pow_node / exact_int_exp / emit_small_pow_mul:
    //    - small int pow 5 (2..=16, odd+even bits -> hits emit_small_pow_mul L383!)
    //    - large int pow 20 (>16 -> hits PrimOp::Pow with ConstVal::Int L332-336!)
    //    - rational integer pow (3/1) & non-integer rational pow (3/2)
    //    - f64 exact int pow (3.0) & non-integer f64 pow (2.5)
    //    - f32 exact int pow (3.0) & non-integer f32 pow (2.5)
    //    - variable exponent (x ^ y -> exact_int_exp returns None!)
    {
        let mut arena = SymArena::new();
        let x = arena.var(0, SymCarrier::Int);
        let y = arena.var(1, SymCarrier::Int);
        let c5 = arena.int(Int::from(5));
        let c20 = arena.int(Int::from(20));
        let p_small = arena.pow(x, c5);
        let p_large = arena.pow(x, c20);
        let p_var = arena.pow(x, y);
        let s1 = arena.add(p_small, p_large);
        let root_i = arena.add(s1, p_var);
        let m_i = to_zir_region(&arena, root_i, &BinderAssumptions::default(), s_fn, sp())?;
        validate_module(&m_i)?;

        let mut arena_r = SymArena::new();
        let xr = arena_r.var(0, SymCarrier::Rat);
        let r_int = arena_r.rat(Rat::from_int(Int::from(3)));
        let r_frac = arena_r.rat(Rat::new(Int::from(3), Int::from(2))?);
        let pr1 = arena_r.pow(xr, r_int);
        let pr2 = arena_r.pow(xr, r_frac);
        let root_r = arena_r.add(pr1, pr2);
        let m_r = to_zir_region(&arena_r, root_r, &BinderAssumptions::default(), s_fn, sp())?;
        validate_module(&m_r)?;

        let mut arena_f64 = SymArena::new();
        let xf = arena_f64.var(0, SymCarrier::F64);
        let f_int = arena_f64.f64(CanonF64::new(3.0));
        let f_frac = arena_f64.f64(CanonF64::new(2.5));
        let pf1 = arena_f64.pow(xf, f_int);
        let pf2 = arena_f64.pow(xf, f_frac);
        let root_f64 = arena_f64.add(pf1, pf2);
        let m_f64 = to_zir_region(
            &arena_f64,
            root_f64,
            &BinderAssumptions::default(),
            s_fn,
            sp(),
        )?;
        validate_module(&m_f64)?;

        let mut arena_f32 = SymArena::new();
        let xf32 = arena_f32.var(0, SymCarrier::F32);
        let f32_int = arena_f32.f32(CanonF32::new(3.0));
        let f32_frac = arena_f32.f32(CanonF32::new(2.5));
        let pf32_1 = arena_f32.pow(xf32, f32_int);
        let pf32_2 = arena_f32.pow(xf32, f32_frac);
        let root_f32 = arena_f32.add(pf32_1, pf32_2);
        let m_f32 = to_zir_region(
            &arena_f32,
            root_f32,
            &BinderAssumptions::default(),
            s_fn,
            sp(),
        )?;
        validate_module(&m_f32)?;
    }

    // 3. BudgetExceeded on sparse variable index > MAX_ZIR_PARAMS
    {
        let mut arena = SymArena::new();
        let big = arena.var(70_000, SymCarrier::Int);
        assert!(to_zir_region(&arena, big, &BinderAssumptions::default(), s_fn, sp()).is_err());
    }

    Ok(())
}

#[test]
fn symbolic_zir_lift_math_apply_and_error_paths() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut mk_stub = |name: &str| -> Result<FuncId, Box<dyn std::error::Error>> {
        let sym = interner.intern(name);
        let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f64_fact())], false, sp())?;
        b.set_region_results(rid, &[ps[0]])?;
        Ok(fid)
    };
    let f_exp = mk_stub("exp")?;
    let f_log = mk_stub("log")?;
    let f_sin = mk_stub("sin")?;
    let f_cos = mk_stub("cos")?;
    let f_tan = mk_stub("tan")?;
    let f_other = mk_stub("unknown_fn")?;

    let mut catalog = JvpMathCatalog::new();
    catalog.register(JvpMathOp::Exp, f_exp);
    catalog.register(JvpMathOp::Log, f_log);
    catalog.register(JvpMathOp::Sin, f_sin);
    catalog.register(JvpMathOp::Cos, f_cos);
    catalog.register(JvpMathOp::Tan, f_tan);

    // 1. Valid region calling exp, log, sin, cos -> hits lift_math_apply L259-263!
    let (_main_fid, main_rid, ps) = b.begin_function(
        interner.intern("math_ok"),
        &[ParamSpec::new(f64_fact())],
        true,
        sp(),
    )?;
    let (_, e) = b.emit_apply(
        main_rid,
        ApplyTarget::Direct(f_exp),
        &[ps[0]],
        &[f64_fact()],
        sp(),
    )?;
    let (_, l) = b.emit_apply(
        main_rid,
        ApplyTarget::Direct(f_log),
        &[ps[0]],
        &[f64_fact()],
        sp(),
    )?;
    let (_, s) = b.emit_apply(
        main_rid,
        ApplyTarget::Direct(f_sin),
        &[ps[0]],
        &[f64_fact()],
        sp(),
    )?;
    let (_, c) = b.emit_apply(
        main_rid,
        ApplyTarget::Direct(f_cos),
        &[ps[0]],
        &[f64_fact()],
        sp(),
    )?;
    let (_, a1) = b.emit_prim(main_rid, PrimOp::Add, &[e[0], l[0]], f64_fact(), sp())?;
    let (_, a2) = b.emit_prim(main_rid, PrimOp::Add, &[s[0], c[0]], f64_fact(), sp())?;
    let (_, a3) = b.emit_prim(main_rid, PrimOp::Add, &[a1, a2], f64_fact(), sp())?;
    b.set_region_results(main_rid, &[a3])?;

    // 2. Unsupported math op (`tan` -> L264-268)
    let (_, tan_rid, tps) = b.begin_function(
        interner.intern("math_tan"),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, tv) = b.emit_apply(
        tan_rid,
        ApplyTarget::Direct(f_tan),
        &[tps[0]],
        &[f64_fact()],
        sp(),
    )?;
    b.set_region_results(tan_rid, &[tv[0]])?;

    // 3. Direct call not in math catalog (`unknown_fn` -> L247-252)
    let (_, unk_rid, ups) = b.begin_function(
        interner.intern("math_unk"),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, uv) = b.emit_apply(
        unk_rid,
        ApplyTarget::Direct(f_other),
        &[ups[0]],
        &[f64_fact()],
        sp(),
    )?;
    b.set_region_results(unk_rid, &[uv[0]])?;

    // 4. Math call missing unary argument (0 args -> L253-258)
    let (_, zero_rid, _) = b.begin_function(
        interner.intern("math_zero_arg"),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, zv) = b.emit_apply(
        zero_rid,
        ApplyTarget::Direct(f_exp),
        &[],
        &[f64_fact()],
        sp(),
    )?;
    b.set_region_results(zero_rid, &[zv[0]])?;

    // 5. LoadParam carrier mismatch (param 0 is Int, LoadParam output is F64 -> L209!)
    let (_, lp_rid, _) = b.begin_function(
        interner.intern("bad_load_param"),
        &[ParamSpec::new(int_fact())],
        false,
        sp(),
    )?;
    let (_, lpv) = b.emit_load_param(lp_rid, 0, f64_fact(), sp())?;
    b.set_region_results(lp_rid, &[lpv])?;

    let m = b.finish();
    let mut arena = SymArena::new();
    let bundle = from_zir_region_with_math(&m, main_rid, &mut arena, &catalog)?;
    assert_eq!(bundle.assumptions.specs().len(), 1);

    assert!(from_zir_region_with_math(&m, tan_rid, &mut arena, &catalog).is_err());
    assert!(from_zir_region_with_math(&m, unk_rid, &mut arena, &catalog).is_err());
    assert!(from_zir_region_with_math(&m, zero_rid, &mut arena, &catalog).is_err());
    assert!(from_zir_region_with_math(&m, lp_rid, &mut arena, &catalog).is_err());
    Ok(())
}

#[test]
fn compact_plans_dead_ddg_ranks_and_par_fork_compaction() -> TestRes {
    use zed_opt::laws::{LawConfig, optimize_laws};
    use zed_zir::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
    use zed_zir::par_fork::{ForkMode, JoinMode, ParForkEmitSpec, WorkQuantum};
    use zed_zir::{ConstVal, RegionKind};

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("compact_me"),
        &[ParamSpec::new(int_fact())],
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_fact(), sp())?;
    let (_, c_dead) = b.emit_const(rid, ConstVal::Int(Int::from(99)), int_fact(), sp())?;
    // Dead ParFork (not used in region result -> dropped during compaction, hitting remap_par_fork_plans!)
    let (pf0, pf0_p) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(pf0, &[pf0_p[0]])?;
    let (pf1, pf1_p) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(pf1, &[pf1_p[0]])?;
    let (_, _dead_pf) = b.emit_par_fork(
        rid,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[pf0, pf1],
            branch_quanta: vec![
                WorkQuantum::constant(1, 1, 0),
                WorkQuantum::constant(1, 1, 0),
            ],
            out_facts: &[int_fact(), int_fact()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    // x + 0 -> rewritten to x by algebraic identity law, triggering full module compaction!
    let (_, add_zero) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c0], int_fact(), sp())?;
    b.set_region_results(rid, &[add_zero])?;
    b.set_entry(fid);
    let mut m = b.finish();
    // 1. DDG rank on dead value `c_dead` -> hits compact_plans.rs:181 (`continue`)
    m.ddg_ranks.push(ValueDdgRank::new(
        c_dead,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    // 2. DDG rank on live param `ps[0]` with dead source `c_dead` -> hits compact_plans.rs:186 (`continue`)
    m.ddg_ranks.push(ValueDdgRank::new(
        ps[0],
        Some(c_dead),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));

    let res = optimize_laws(&m, &interner, &LawConfig::release())?;
    validate_module(&res.module)?;
    assert!(res.module.ddg_ranks.is_empty());
    assert!(res.module.par_fork_plans.is_empty());
    Ok(())
}
