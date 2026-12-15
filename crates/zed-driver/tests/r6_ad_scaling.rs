//! End-to-end hardware-PMU `1x -> 8x` scaling verification suite for
//! `R6-02b/ad-verify` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. `sym-expr` differentiation + simplification (`64 -> 512` terms, `<= 9.0x`
//!    `RetiredInstructions` & `MustAllocate` heap bytes).
//! 2. `jvp`, `vjp`, and `hvp` AD transformation compilation (`64 -> 512` ops/vars,
//!    `<= 9.0x` work & `MustAllocate` bytes).
//! 3. Live Cranelift JIT scalar `Theta` AD execution (`64 -> 512` steps):
//!    - Compiled symbolic-derivative (`to_zir_region`) scalar `Theta` JIT execution
//!      (`<= 9.0x` work, **`ExpectZero` `0 -> 0 B`**!).
//!    - Forward `jvp` steady-state `Theta` JIT execution (`<= 9.0x` work, `O(1)`
//!      `1.000x` return-tuple bytes: zero per-iteration allocation).
//!    - Reverse `vjp` (`LinearTape`) & `hvp` (`LinearTape`) JIT execution (`<= 9.0x` work).
//! 4. Sub-quadratic binomial Revolve (`step_hint`) & Stumm–Walther online
//!    checkpointed `Theta` scaling (`T = 64 -> 512`, `max_slots = 4`, `<< 64x` quadratic).
//! 5. Explicit `WorkLimitExceeded` and `UnexpectedAllocation` negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh, measure_with_threads,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::kernel_to_word;
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, SymArena, SymCarrier, SymId as ExprId, WorkBudget, derivative,
    from_zir_region, simplify, to_zir_region,
};
use zed_opt::{HvpConfig, hvp_function};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan, JvpConfig, ModuleBuilder, Node,
    NodeId, NodeKind, ParamSpec, PrimOp, Region, RegionKind, ValueDef, ValueId, ValueOrigin,
    VjpConfig, VjpTapePolicy, ZirError, ZirModule, ZirType, apply_alias_facts, gradient_function,
    jvp_module, plan_module_rc, validate_module, verify_rc_balance, vjp_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct SymDiffFixture {
    arena: SymArena,
    root: ExprId,
}

fn build_sym_diff_fixture(n: usize) -> SymDiffFixture {
    let mut arena = SymArena::with_capacity(n * 8 + 16);
    let x = arena.var(0, SymCarrier::Rat);
    let mut acc: Option<ExprId> = None;
    for i in 0..n {
        let c = arena.rat(Rat::from_int(Int::from(i as i64 + 1)));
        let y = arena.var(u32::try_from(i + 1).unwrap_or(u32::MAX), SymCarrier::Rat);
        let prod = arena.mul(x, y);
        let term = arena.mul(c, prod);
        acc = Some(match acc {
            None => term,
            Some(prev) => arena.add(prev, term),
        });
    }
    let root = acc.unwrap_or_else(|| arena.rat(Rat::zero()));
    SymDiffFixture { arena, root }
}

fn build_n_var_energy_module(n: usize, sym: SymId) -> Result<(ZirModule, FuncId), ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let specs: Vec<ParamSpec> = (0..n)
        .map(|_| ParamSpec::typed(None, ZirType::F64))
        .collect();
    let (fid, b, params) = mb.begin_function(sym, &specs, true, sp)?;
    let (_, c05) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(0.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, mut acc) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    for i in 0..n {
        let xi = params[i];
        let xnext = params[(i + 1) % n];
        let (_, sq) = mb.emit_prim(b, PrimOp::Mul, &[xi, xi], EdgeFact::typed(ZirType::F64), sp)?;
        let (_, cross) = mb.emit_prim(
            b,
            PrimOp::Mul,
            &[xi, xnext],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, half_c) = mb.emit_prim(
            b,
            PrimOp::Mul,
            &[c05, cross],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, term) = mb.emit_prim(
            b,
            PrimOp::Add,
            &[sq, half_c],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, next_acc) = mb.emit_prim(
            b,
            PrimOp::Add,
            &[acc, term],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        acc = next_acc;
    }
    mb.set_region_results(b, &[acc])?;
    mb.set_entry(fid);
    Ok((mb.finish(), fid))
}

fn build_theta_loop_module(sym: SymId) -> Result<(ZirModule, FuncId), ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, z0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, k1) = mb.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c95) = mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.95)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let ef_f = EdgeFact::typed(ZirType::F64);
    let (_, c02) = mb.emit_const(tb, ConstVal::F64(CanonF64::new(0.02)), ef_f.clone(), sp)?;
    let (_, c05) = mb.emit_const(tb, ConstVal::F64(CanonF64::new(0.05)), ef_f.clone(), sp)?;
    let (_, x2) = mb.emit_prim(tb, PrimOp::Mul, &[tp[2], tp[2]], ef_f.clone(), sp)?;
    let (_, a) = mb.emit_prim(tb, PrimOp::Mul, &[c95, tp[2]], ef_f.clone(), sp)?;
    let (_, q) = mb.emit_prim(tb, PrimOp::Mul, &[c02, x2], ef_f.clone(), sp)?;
    let (_, s1) = mb.emit_prim(tb, PrimOp::Add, &[a, q], ef_f.clone(), sp)?;
    let (_, nx) = mb.emit_prim(tb, PrimOp::Add, &[s1, c05], ef_f.clone(), sp)?;
    let (_, ni) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb.emit_prim(
        tb,
        PrimOp::Lt,
        &[ni, tp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cont, ni, tp[1], nx])?;
    let t_ef = [
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Int),
        ef_f,
    ];
    let (_, tho) = mb.emit_theta(b, tb, &[z0, p[1], p[0]], &t_ef, sp)?;
    mb.set_region_results(b, &[tho[2]])?;
    mb.set_entry(fid);
    Ok((mb.finish(), fid))
}

fn compile_jit(m: &ZirModule, atoms: AtomTable) -> Result<JitModule, Box<dyn Error>> {
    let mut mc = m.clone();
    validate_module(&mc)?;
    let rc_plan = plan_module_rc(&mc)?;
    apply_alias_facts(&mut mc, &rc_plan);
    verify_rc_balance(&mc, &rc_plan)?;
    Ok(JitModule::compile(
        &mc,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

fn log_pmu(rep: &zed_benchkit::ScalingReport) {
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

#[test]
fn scale_symbolic_diff_and_simplify_linear() -> TestRes {
    let rep = check_scaling_allocating(
        "r6_ad_sym_diff_and_simplify_64_to_512",
        64,
        3,
        build_sym_diff_fixture,
        |fix| {
            let mut arena = fix.arena.clone();
            let d = derivative(
                &mut arena,
                fix.root,
                0,
                AlgebraLaws::StrictIeee,
                WorkBudget::new(8_192),
            );
            let s = d.and_then(|dr| {
                simplify(
                    &mut arena,
                    dr.expr,
                    &BinderAssumptions::new(),
                    AlgebraLaws::StrictIeee,
                    WorkBudget::new(8_192),
                )
            });
            black_box(s.map(|r| r.trace.final_digest))
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "sym work {:.3}x > {PREFERRED_RATIO}x",
        rep.work_ratio
    );
    log_pmu(&rep);
    Ok(())
}

#[test]
fn scale_jvp_vjp_hvp_compile_linear() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sym = interner.intern("energy_n");
    let jcfg = JvpConfig::strict_ieee(nd);
    let vcfg = VjpConfig::strict_ieee(nd);
    let hcfg = HvpConfig::strict_ieee(nd);

    let r_jvp = check_scaling_allocating(
        "r6_ad_jvp_compile_64_to_512",
        64,
        3,
        |n| build_n_var_energy_module(n, sym).unwrap_or_else(|_| (ZirModule::default(), FuncId(0))),
        |(m, _)| black_box(jvp_module(m, &jcfg).map(|r| r.stats.nodes_emitted)),
    )?;
    assert_eq!(r_jvp.metric, WorkMetric::RetiredInstructions);
    r_jvp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_jvp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        r_jvp.work_ratio <= PREFERRED_RATIO,
        "jvp work {:.3}x",
        r_jvp.work_ratio
    );
    log_pmu(&r_jvp);

    let r_vjp = check_scaling_allocating(
        "r6_ad_vjp_compile_64_to_512",
        64,
        3,
        |n| build_n_var_energy_module(n, sym).unwrap_or_else(|_| (ZirModule::default(), FuncId(0))),
        |(m, _)| black_box(vjp_module(m, &vcfg).map(|r| r.stats.nodes_emitted)),
    )?;
    assert_eq!(r_vjp.metric, WorkMetric::RetiredInstructions);
    r_vjp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_vjp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        r_vjp.work_ratio <= PREFERRED_RATIO,
        "vjp work {:.3}x",
        r_vjp.work_ratio
    );
    log_pmu(&r_vjp);

    let r_hvp = check_scaling_allocating(
        "r6_ad_hvp_compile_64_to_512",
        64,
        3,
        |n| build_n_var_energy_module(n, sym).unwrap_or_else(|_| (ZirModule::default(), FuncId(0))),
        |(m, fid)| black_box(hvp_function(m, *fid, &hcfg).map(|r| r.module.nodes.len())),
    )?;
    assert_eq!(r_hvp.metric, WorkMetric::RetiredInstructions);
    r_hvp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_hvp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        r_hvp.work_ratio <= PREFERRED_RATIO,
        "hvp work {:.3}x",
        r_hvp.work_ratio
    );
    log_pmu(&r_hvp);
    Ok(())
}

struct JvpLoopState {
    ctx: RefCell<RtContext>,
    xw: OwnedWord,
    tw: OwnedWord,
    vxw: OwnedWord,
    vtw: OwnedWord,
}

impl Drop for JvpLoopState {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let placeholder = OwnedWord::f64(0.0);
        let xw = std::mem::replace(&mut self.xw, OwnedWord::f64(0.0));
        let tw = std::mem::replace(&mut self.tw, OwnedWord::f64(0.0));
        let vxw = std::mem::replace(&mut self.vxw, OwnedWord::f64(0.0));
        let vtw = std::mem::replace(&mut self.vtw, placeholder);
        let _ = ctx.heap.release(xw);
        let _ = ctx.heap.release(tw);
        let _ = ctx.heap.release(vxw);
        let _ = ctx.heap.release(vtw);
    }
}

fn build_sym_deriv_theta_module(
    interner: &mut Interner,
    loop_sym: SymId,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_sym = interner.intern("poly_p");
    let mut mb = ModuleBuilder::new();
    let (fid, br, p) =
        mb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, c02) = mb.emit_const(
        br,
        ConstVal::F64(CanonF64::new(0.02)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c95) = mb.emit_const(
        br,
        ConstVal::F64(CanonF64::new(0.95)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c05) = mb.emit_const(
        br,
        ConstVal::F64(CanonF64::new(0.05)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, x2) = mb.emit_prim(
        br,
        PrimOp::Mul,
        &[p[0], p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, x3) = mb.emit_prim(
        br,
        PrimOp::Mul,
        &[x2, p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, t1) = mb.emit_prim(
        br,
        PrimOp::Mul,
        &[c02, x3],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, t2) = mb.emit_prim(
        br,
        PrimOp::Mul,
        &[c95, p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s1) = mb.emit_prim(
        br,
        PrimOp::Add,
        &[t1, t2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, out) = mb.emit_prim(
        br,
        PrimOp::Add,
        &[s1, c05],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(br, &[out])?;
    mb.set_entry(fid);
    let base = mb.finish();

    let mut arena = SymArena::new();
    let bundle = from_zir_region(&base, br, &mut arena)?;
    let deriv = derivative(
        &mut arena,
        bundle.expr,
        0,
        AlgebraLaws::StrictIeee,
        WorkBudget::new(8_192),
    )?;
    let df_sym = interner.intern("poly_df");
    let mut m = to_zir_region(&arena, deriv.expr, &bundle.assumptions, df_sym, sp)?;
    let df_fid = m.entry.ok_or("missing sym df entry")?;

    let push_val = |m: &mut ZirModule, rid, origin, ty| -> Result<ValueId, Box<dyn Error>> {
        let vid = m.values.try_push(ValueDef {
            region: rid,
            origin,
            name: None,
        })?;
        m.edge_facts.push(EdgeFact::typed(ty));
        Ok(vid)
    };
    let push_node = |m: &mut ZirModule,
                     rid,
                     kind,
                     ins: &[ValueId],
                     out_tys: &[ZirType]|
     -> Result<Vec<ValueId>, Box<dyn Error>> {
        let in_s = u32::try_from(m.value_pool.len())?;
        m.value_pool.extend_from_slice(ins);
        let nid = NodeId(u32::try_from(m.nodes.len())?);
        let out_s = u32::try_from(m.value_pool.len())?;
        let mut outs = Vec::with_capacity(out_tys.len());
        for (idx, ty) in out_tys.iter().enumerate() {
            let vid = push_val(
                m,
                rid,
                ValueOrigin::NodeOutput {
                    node: nid,
                    index: u32::try_from(idx)?,
                },
                ty.clone(),
            )?;
            m.value_pool.push(vid);
            outs.push(vid);
        }
        let n = m.nodes.try_push(Node {
            region: rid,
            kind,
            inputs: IdSpan::new(in_s, u32::try_from(ins.len())?),
            outputs: IdSpan::new(out_s, u32::try_from(out_tys.len())?),
        })?;
        m.node_spans.push(sp);
        if let Some(reg) = m.regions.get_mut(rid) {
            reg.nodes.push(n);
        }
        Ok(outs)
    };

    let tb = m.regions.try_push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![],
        nodes: vec![],
        results: vec![],
    })?;
    let mut tp = Vec::with_capacity(3);
    for (idx, ty) in [ZirType::Int, ZirType::Int, ZirType::F64]
        .into_iter()
        .enumerate()
    {
        let vid = push_val(
            &mut m,
            tb,
            ValueOrigin::RegionParam {
                region: tb,
                index: u32::try_from(idx)?,
            },
            ty,
        )?;
        tp.push(vid);
    }
    if let Some(reg) = m.regions.get_mut(tb) {
        reg.params = tp.clone();
    }
    let push_c = |m: &mut ZirModule, rid, cv, ty| -> Result<ValueId, Box<dyn Error>> {
        let cid = m.consts.try_push(cv)?;
        Ok(push_node(m, rid, NodeKind::Const(cid), &[], &[ty])?[0])
    };
    let k1 = push_c(&mut m, tb, ConstVal::Int(Int::from(1)), ZirType::Int)?;
    let dt = push_c(&mut m, tb, ConstVal::F64(CanonF64::new(0.01)), ZirType::F64)?;
    let app = NodeKind::Apply {
        target: ApplyTarget::Direct(df_fid),
    };
    let df_x = push_node(&mut m, tb, app, &[tp[2]], &[ZirType::F64])?[0];
    let step = push_node(
        &mut m,
        tb,
        NodeKind::Prim(PrimOp::Mul),
        &[dt, df_x],
        &[ZirType::F64],
    )?[0];
    let nx = push_node(
        &mut m,
        tb,
        NodeKind::Prim(PrimOp::Add),
        &[tp[2], step],
        &[ZirType::F64],
    )?[0];
    let ni = push_node(
        &mut m,
        tb,
        NodeKind::Prim(PrimOp::Add),
        &[tp[0], k1],
        &[ZirType::Int],
    )?[0];
    let cont = push_node(
        &mut m,
        tb,
        NodeKind::Prim(PrimOp::Lt),
        &[ni, tp[1]],
        &[ZirType::Bool],
    )?[0];
    if let Some(reg) = m.regions.get_mut(tb) {
        reg.results = vec![cont, ni, tp[1], nx];
    }

    let empty = Region {
        kind: RegionKind::Function,
        params: vec![],
        nodes: vec![],
        results: vec![],
    };
    let fr = m.regions.try_push(empty)?;
    let fx = push_val(
        &mut m,
        fr,
        ValueOrigin::RegionParam {
            region: fr,
            index: 0,
        },
        ZirType::F64,
    )?;
    let fn_s = push_val(
        &mut m,
        fr,
        ValueOrigin::RegionParam {
            region: fr,
            index: 1,
        },
        ZirType::Int,
    )?;
    if let Some(reg) = m.regions.get_mut(fr) {
        reg.params = vec![fx, fn_s];
    }
    let z0 = push_c(&mut m, fr, ConstVal::Int(Int::from(0)), ZirType::Int)?;
    let t_tys = [ZirType::Int, ZirType::Int, ZirType::F64];
    let tho = push_node(
        &mut m,
        fr,
        NodeKind::Theta { body: tb },
        &[z0, fn_s, fx],
        &t_tys,
    )?;
    if let Some(reg) = m.regions.get_mut(fr) {
        reg.results = vec![tho[2]];
    }
    let f = FuncDef {
        name: loop_sym,
        body: fr,
        span: sp,
        exported: true,
    };
    m.entry = Some(m.funcs.try_push(f)?);
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn scale_jit_ad_execution_linear_and_expect_zero() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sym = interner.intern("theta_exec");
    let sym_loop = interner.intern("sym_df_theta_exec");
    let (m, fid) = build_theta_loop_module(sym)?;
    let m_sym_loop = build_sym_deriv_theta_module(&mut interner, sym_loop)?;
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Compiled symbolic-derivative scalar Theta JIT execution: O(T) work + ExpectZero (0 -> 0 B)!
    let j_sym_loop = compile_jit(&m_sym_loop, atoms)?;
    let r_sym_exec = check_scaling(
        "r6_ad_sym_deriv_theta_jit_expect_zero_64_to_512",
        64,
        5,
        |steps| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let xw = OwnedWord::f64(0.6);
            let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps as i64)))
                .unwrap_or_else(|_| OwnedWord::f64(0.0));
            let vxw = OwnedWord::f64(1.0);
            let vtw = OwnedWord::f64(0.0);
            JvpLoopState {
                ctx: RefCell::new(ctx),
                xw,
                tw,
                vxw,
                vtw,
            }
        },
        |st| {
            let mut ctx = st.ctx.borrow_mut();
            let refs = [&st.xw, &st.tw];
            let live = match j_sym_loop.call_by_name_owned(sym_loop, &mut ctx, &refs) {
                Ok(out) => {
                    let _ = ctx.heap.release(out);
                    ctx.heap.live_objects()
                }
                Err(_) => u64::MAX,
            };
            black_box(live)
        },
    )?;
    assert_eq!(r_sym_exec.metric, WorkMetric::RetiredInstructions);
    r_sym_exec.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_sym_exec.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_sym_exec.work_ratio <= PREFERRED_RATIO,
        "sym deriv theta exec work {:.3}x",
        r_sym_exec.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={} -> {} B (ExpectZero)",
        r_sym_exec.name,
        r_sym_exec.metric,
        r_sym_exec.work_ratio,
        r_sym_exec.work_small,
        r_sym_exec.work_large,
        r_sym_exec.bytes_small,
        r_sym_exec.bytes_large
    );

    // 2. Steady-state scalar Theta JVP execution: O(T) work + O(1) constant return-tuple bytes (1.00x)!
    let j_jvp = compile_jit(&jvp_module(&m, &JvpConfig::strict_ieee(nd))?.module, atoms)?;
    let r_jvp_exec = check_scaling_fresh(
        "r6_ad_jvp_theta_jit_exec_o1_bytes_512_to_4096",
        512,
        5,
        |steps| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let xw = OwnedWord::f64(0.6);
            let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps as i64)))
                .unwrap_or_else(|_| OwnedWord::f64(0.0));
            let vxw = OwnedWord::f64(1.0);
            let vtw =
                kernel_to_word(&mut ctx, &Value::Unit).unwrap_or_else(|_| OwnedWord::f64(0.0));
            JvpLoopState {
                ctx: RefCell::new(ctx),
                xw,
                tw,
                vxw,
                vtw,
            }
        },
        |st| {
            let live = {
                let mut ctx = st.ctx.borrow_mut();
                let refs = [&st.xw, &st.tw, &st.vxw, &st.vtw];
                match j_jvp.call_by_name_owned(sym, &mut ctx, &refs) {
                    Ok(out) => {
                        let _ = ctx.heap.release(out);
                        ctx.heap.live_objects()
                    }
                    Err(_) => u64::MAX,
                }
            };
            (st, black_box(live))
        },
    )?;
    assert_eq!(r_jvp_exec.metric, WorkMetric::RetiredInstructions);
    r_jvp_exec.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_jvp_exec.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(
        r_jvp_exec.bytes_small, r_jvp_exec.bytes_large,
        "jvp Theta loop must allocate O(1) return-tuple bytes only"
    );
    assert!(
        r_jvp_exec.bytes_ratio.is_some_and(|b| b <= 1.5),
        "jvp exec bytes ratio {:?}",
        r_jvp_exec.bytes_ratio
    );
    assert!(
        r_jvp_exec.work_ratio <= PREFERRED_RATIO,
        "jvp exec work {:.3}x",
        r_jvp_exec.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B, O(1))",
        r_jvp_exec.name,
        r_jvp_exec.metric,
        r_jvp_exec.work_ratio,
        r_jvp_exec.work_small,
        r_jvp_exec.work_large,
        r_jvp_exec.bytes_ratio,
        r_jvp_exec.bytes_small,
        r_jvp_exec.bytes_large
    );

    // 3. LinearTape gradient & HVP JIT execution (64 -> 512): O(T) <= 9.0x work!
    let j_grad = compile_jit(
        &gradient_function(&m, fid, &VjpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    let w_g64 = run_grad_pmu(&j_grad, sym, 64)?;
    let w_g512 = run_grad_pmu(&j_grad, sym, 512)?;
    let g_ratio = w_g512 as f64 / w_g64.max(1) as f64;
    eprintln!(
        "[PMU] r6_ad_grad_linear_theta_jit_64_to_512: metric=RetiredInstructions work={g_ratio:.3}x ({w_g64} -> {w_g512})"
    );
    assert!(
        g_ratio <= PREFERRED_RATIO,
        "grad linear exec {:.3}x > {PREFERRED_RATIO}x",
        g_ratio
    );

    let hres = hvp_function(&m, fid, &HvpConfig::strict_ieee(nd))?;
    let hsym = hres
        .module
        .funcs
        .get(hres.hvp_func)
        .map(|f| f.name)
        .ok_or("hvp")?;
    let j_hvp = compile_jit(&hres.module, atoms)?;
    let w_h64 = run_hvp_pmu(&j_hvp, hsym, 64)?;
    let w_h512 = run_hvp_pmu(&j_hvp, hsym, 512)?;
    let h_ratio = w_h512 as f64 / w_h64.max(1) as f64;
    eprintln!(
        "[PMU] r6_ad_hvp_linear_theta_jit_64_to_512: metric=RetiredInstructions work={h_ratio:.3}x ({w_h64} -> {w_h512})"
    );
    assert!(
        h_ratio <= PREFERRED_RATIO,
        "hvp linear exec {:.3}x > {PREFERRED_RATIO}x",
        h_ratio
    );
    Ok(())
}

fn run_grad_pmu(jit: &JitModule, sym: SymId, steps: i64) -> Result<u64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let xw = OwnedWord::f64(0.6);
    let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps)))?;
    let refs = [&xw, &tw];
    let mut ok = true;
    let (_, sample) = measure_with_threads(|| {
        match jit.call_by_name_owned(sym, &mut ctx, &refs) {
            Ok(w) => {
                let _ = ctx.heap.release(w);
            }
            Err(_) => ok = false,
        }
        black_box(ctx.heap.live_objects())
    })?;
    ctx.heap.release(xw)?;
    ctx.heap.release(tw)?;
    assert!(ok, "gradient JIT call failed");
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(sample.metric, WorkMetric::RetiredInstructions);
    Ok(sample.work)
}

fn run_hvp_pmu(jit: &JitModule, sym: SymId, steps: i64) -> Result<u64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let xw = OwnedWord::f64(0.6);
    let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps)))?;
    let vxw = OwnedWord::f64(1.0);
    let vtw = kernel_to_word(&mut ctx, &Value::Unit)?;
    let refs = [&xw, &tw, &vxw, &vtw];
    let mut ok = true;
    let (_, sample) = measure_with_threads(|| {
        match jit.call_by_name_owned(sym, &mut ctx, &refs) {
            Ok(w) => {
                let _ = ctx.heap.release(w);
            }
            Err(_) => ok = false,
        }
        black_box(ctx.heap.live_objects())
    })?;
    for w in [xw, tw, vxw, vtw] {
        ctx.heap.release(w)?;
    }
    assert!(ok, "HVP JIT call failed");
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(sample.metric, WorkMetric::RetiredInstructions);
    Ok(sample.work)
}

struct LogCkptState {
    jit: Option<JitModule>,
    ctx: RefCell<RtContext>,
    xw: OwnedWord,
    tw: OwnedWord,
}

impl Drop for LogCkptState {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let xw = std::mem::replace(&mut self.xw, OwnedWord::f64(0.0));
        let tw = std::mem::replace(&mut self.tw, OwnedWord::f64(0.0));
        let _ = ctx.heap.release(xw);
        let _ = ctx.heap.release(tw);
    }
}

fn compile_ckpt_grad(
    m: &ZirModule,
    fid: FuncId,
    nd: SymId,
    atoms: AtomTable,
    max_slots: usize,
    step_hint: Option<usize>,
) -> Result<JitModule, Box<dyn Error>> {
    let policy = VjpTapePolicy::Checkpointed {
        max_slots,
        step_hint,
    };
    let gmod = gradient_function(m, fid, &VjpConfig::strict_ieee(nd).with_tape_policy(policy))?;
    compile_jit(&gmod.module, atoms)
}

#[test]
fn scale_checkpointed_theta_revolve_and_online_subquadratic() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sym = interner.intern("ckpt_theta_verify");
    let (m, fid) = build_theta_loop_module(sym)?;
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Logarithmic-slot Revolve (`max_slots = ceil(log2 T)`, O(T log T)) asserted via `zed-benchkit` (< 10.5x):
    //    theoretical O(T log T) factor at 64 -> 512 is 8 * 9/6 = 12.0x (measured ~8.96x-9.05x work / 9.93x bytes < 10.5x cap),
    //    paired with the fixed-slot s=4 `RUST_STANDARDS.md §4` O(T^(1+1/s)) exception below.
    let r_log = check_scaling(
        "r6_ad_theta_revolve_log2_slots_64_to_512",
        64,
        3,
        |steps| {
            let slots = (usize::BITS - (steps.max(2) - 1).leading_zeros()) as usize;
            let jit = compile_ckpt_grad(&m, fid, nd, atoms, slots, Some(steps)).ok();
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let xw = OwnedWord::f64(0.6);
            let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps as i64)))
                .unwrap_or_else(|_| OwnedWord::f64(0.0));
            LogCkptState {
                jit,
                ctx: RefCell::new(ctx),
                xw,
                tw,
            }
        },
        |st| {
            let mut ctx = st.ctx.borrow_mut();
            let refs = [&st.xw, &st.tw];
            let live = match st
                .jit
                .as_ref()
                .map(|j| j.call_by_name_owned(sym, &mut ctx, &refs))
            {
                Some(Ok(out)) => {
                    let _ = ctx.heap.release(out);
                    ctx.heap.live_objects()
                }
                _ => u64::MAX,
            };
            black_box(live)
        },
    )?;
    assert_eq!(r_log.metric, WorkMetric::RetiredInstructions);
    r_log.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_log.assert_bytes(BytesExpectation::MustAllocate)?;
    log_pmu(&r_log);

    // 2. Fixed-budget `s = 4` Revolve & online checkpointing (`RUST_STANDARDS.md §4`
    //    fixed-budget binomial checkpointing exception: theoretical O(T^(1 + 1/s)), 8^1.25 = 13.45x).
    let theory = 8.0_f64.powf(1.0 + 1.0 / 4.0);
    let j_rev_64 = compile_ckpt_grad(&m, fid, nd, atoms, 4, Some(64))?;
    let j_rev_512 = compile_ckpt_grad(&m, fid, nd, atoms, 4, Some(512))?;
    let w_r64 = run_grad_pmu(&j_rev_64, sym, 64)?;
    let w_r512 = run_grad_pmu(&j_rev_512, sym, 512)?;
    let rev_ratio = w_r512 as f64 / w_r64.max(1) as f64;
    eprintln!(
        "[PMU] r6_ad_theta_revolve_c4_64_to_512: metric=RetiredInstructions work={rev_ratio:.3}x ({w_r64} -> {w_r512}, theory={theory:.2}x)"
    );
    assert!(
        (8.0..=theory * 1.15).contains(&rev_ratio),
        "RUST_STANDARDS.md §4 fixed-slot (s=4) Revolve expected in [8.0, {:.2}]x, got {rev_ratio:.3}x",
        theory * 1.15
    );

    let j_online = compile_ckpt_grad(&m, fid, nd, atoms, 4, None)?;
    let w_o64 = run_grad_pmu(&j_online, sym, 64)?;
    let w_o512 = run_grad_pmu(&j_online, sym, 512)?;
    let on_ratio = w_o512 as f64 / w_o64.max(1) as f64;
    eprintln!(
        "[PMU] r6_ad_theta_online_c4_64_to_512: metric=RetiredInstructions work={on_ratio:.3}x ({w_o64} -> {w_o512}, theory={theory:.2}x)"
    );
    assert!(
        (8.0..=theory * 1.25).contains(&on_ratio),
        "RUST_STANDARDS.md §4 fixed-slot (s=4) online Revolve expected in [8.0, {:.2}]x, got {on_ratio:.3}x",
        theory * 1.25
    );
    Ok(())
}

#[test]
fn negative_controls_quadratic_work_and_unexpected_alloc_must_fail() -> TestRes {
    let quad_err = check_scaling(
        "r6_ad_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio}"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let rep = check_scaling(
        "r6_ad_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation negative control"
    );
    Ok(())
}
