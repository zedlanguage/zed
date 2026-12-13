//! Exact `zed-opt::symbolic::derivative` parity on exact `Rat` for BOTH 1st
//! derivatives (`gradient`) AND 2nd derivatives (`hvp`), plus full 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `0` compiler symbols, valid DWARF 5, `live_objects() == 0`)
//! for `R6-02b/rev-vjp`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, inspect_dwarf5_lines,
    link_executable,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, format_word_canonical, kernel_to_word, word_to_kernel};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_opt::symbolic::{
    AlgebraLaws, SymArena, WorkBudget, derivative, from_zir_region, to_zir_region,
};
use zed_opt::{HvpConfig, hvp_function};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_span::{BytePos, SourceMap, Span};
use zed_stage::build_residual_zir;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    VjpConfig, VjpError, ZirModule, ZirType, apply_alias_facts, gradient_function, plan_module_rc,
    validate_module, verify_rc_balance, vjp_function, vjp_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r6-vjp-p-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_zir_jit(module: &ZirModule, atoms: AtomTable) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    Ok(JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

fn call_jit(jit: &JitModule, sym: SymId, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for v in args {
        owned.push(kernel_to_word(&mut ctx, v)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out_owned = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let out_val = word_to_kernel(&ctx, out_owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out_owned)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(out_val)
}

fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

#[test]
fn exact_symbolic_first_and_second_derivative_parity_on_rat() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let atoms = AtomTable::from_interner(&mut interner);

    // Exact Rat rational function: f(x, y) = (2*x^3 - 3*x*y + y^2) / (1 + x^2)
    let f_sym = interner.intern("rat_poly");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Rat),
        ],
        true,
        sp,
    )?;
    let (x, y) = (p[0], p[1]);
    let (_, r1) = mb.emit_const(
        b,
        ConstVal::Rat(Rat::one()),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r2) = mb.emit_const(
        b,
        ConstVal::Rat(Rat::from_int(Int::from(2))),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r3) = mb.emit_const(
        b,
        ConstVal::Rat(Rat::from_int(Int::from(3))),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, x2) = mb.emit_prim(b, PrimOp::Mul, &[x, x], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, x3) = mb.emit_prim(b, PrimOp::Mul, &[x2, x], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, t1) = mb.emit_prim(b, PrimOp::Mul, &[r2, x3], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, xy) = mb.emit_prim(b, PrimOp::Mul, &[x, y], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, t2) = mb.emit_prim(b, PrimOp::Mul, &[r3, xy], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, y2) = mb.emit_prim(b, PrimOp::Mul, &[y, y], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, n1) = mb.emit_prim(b, PrimOp::Sub, &[t1, t2], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, num) = mb.emit_prim(b, PrimOp::Add, &[n1, y2], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, den) = mb.emit_prim(b, PrimOp::Add, &[r1, x2], EdgeFact::typed(ZirType::Rat), sp)?;
    let (_, q) = mb.emit_prim(
        b,
        PrimOp::Div,
        &[num, den],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    mb.set_region_results(b, &[q])?;
    mb.set_entry(fid);
    let src_mod = mb.finish();

    // Symbolic 1st & 2nd partial derivatives via zed-opt::symbolic::derivative!
    let mut arena = SymArena::new();
    let bundle = from_zir_region(&src_mod, b, &mut arena)?;
    let budget = WorkBudget::new(100_000);
    let df_dx = derivative(&mut arena, bundle.expr, 0, AlgebraLaws::StrictIeee, budget)?;
    let df_dy = derivative(&mut arena, bundle.expr, 1, AlgebraLaws::StrictIeee, budget)?;
    let d2f_dxx = derivative(&mut arena, df_dx.expr, 0, AlgebraLaws::StrictIeee, budget)?;
    let d2f_dxy = derivative(&mut arena, df_dx.expr, 1, AlgebraLaws::StrictIeee, budget)?;
    let d2f_dyy = derivative(&mut arena, df_dy.expr, 1, AlgebraLaws::StrictIeee, budget)?;

    let sym_names = [
        interner.intern("sym_dx"),
        interner.intern("sym_dy"),
        interner.intern("sym_dxx"),
        interner.intern("sym_dxy"),
        interner.intern("sym_dyy"),
    ];
    let sym_roots = [
        df_dx.expr,
        df_dy.expr,
        d2f_dxx.expr,
        d2f_dxy.expr,
        d2f_dyy.expr,
    ];
    let mut sym_jits = Vec::with_capacity(5);
    for (&nm, &rt) in sym_names.iter().zip(sym_roots.iter()) {
        let sym_zir = to_zir_region(&arena, rt, &bundle.assumptions, nm, sp)?;
        sym_jits.push(compile_zir_jit(&sym_zir, atoms)?);
    }

    let grad_res = gradient_function(&src_mod, fid, &VjpConfig::strict_ieee(nd))?;
    let hvp_res = hvp_function(&src_mod, fid, &HvpConfig::strict_ieee(nd))?;
    let h_sym = hvp_res
        .module
        .funcs
        .get(hvp_res.hvp_func)
        .map(|f| f.name)
        .ok_or("missing hvp")?;
    let jit_grad = compile_zir_jit(&grad_res.module, atoms)?;
    let jit_hvp = compile_zir_jit(&hvp_res.module, atoms)?;

    let mk_rat = |n: i64, d: i64| -> Result<Value, Box<dyn Error>> {
        Ok(Value::Rat(Rat::new(Int::from(n), Int::from(d))?))
    };

    for &(xn, xd, yn, yd) in &[(1, 2, -3, 4), (-2, 3, 5, 2), (3, 1, 1, 3)] {
        let rx = mk_rat(xn, xd)?;
        let ry = mk_rat(yn, yd)?;
        let s_dx = call_jit(&sym_jits[0], sym_names[0], &[rx.clone(), ry.clone()])?;
        let s_dy = call_jit(&sym_jits[1], sym_names[1], &[rx.clone(), ry.clone()])?;
        let s_dxx = call_jit(&sym_jits[2], sym_names[2], &[rx.clone(), ry.clone()])?;
        let s_dxy = call_jit(&sym_jits[3], sym_names[3], &[rx.clone(), ry.clone()])?;
        let s_dyy = call_jit(&sym_jits[4], sym_names[4], &[rx.clone(), ry.clone()])?;

        // Exact Rat gradient parity (ZERO epsilon!)
        let g_out = call_jit(&jit_grad, f_sym, &[rx.clone(), ry.clone()])?;
        assert_eq!(
            g_out,
            Value::Tuple(vec![s_dx, s_dy]),
            "exact Rat gradient != symbolic derivative"
        );

        // Exact Rat HVP parity on basis vectors e_0 = (1, 0) and e_1 = (0, 1) (ZERO epsilon!)
        let r_one = Value::Rat(Rat::one());
        let r_zero = Value::Rat(Rat::zero());
        let hv_e0 = call_jit(
            &jit_hvp,
            h_sym,
            &[rx.clone(), ry.clone(), r_one.clone(), r_zero.clone()],
        )?;
        assert_eq!(
            hv_e0,
            Value::Tuple(vec![s_dxx, s_dxy.clone()]),
            "exact Rat H*e0 != symbolic 2nd deriv"
        );
        let hv_e1 = call_jit(&jit_hvp, h_sym, &[rx, ry, r_zero, r_one])?;
        assert_eq!(
            hv_e1,
            Value::Tuple(vec![s_dxy, s_dyy]),
            "exact Rat H*e1 != symbolic 2nd deriv"
        );
    }
    Ok(())
}

#[test]
fn four_way_differential_parity_vjp_gradient_hvp_and_kink_aot_elf() -> TestRes {
    let mut interner = Interner::new();
    let mut sources = SourceMap::new();
    let fid_src = sources.add_file(
        "r6_ad_vjp.zed".to_owned(),
        "fn f(x, y) { ... }\n".to_owned(),
    )?;
    let sp = Span::new(fid_src, BytePos(0), BytePos(18));
    let nd = interner.intern("notDifferentiable");

    // Build source module with:
    //  f0(x, y) = x^2 * y + 3 * x + y^2   (smooth polynomial)
    //  f1(x)    = abs(x)                  (non-smooth kink)
    let f0_sym = interner.intern("smooth_poly");
    let f1_sym = interner.intern("abs_kink");
    let mut mb = ModuleBuilder::new();
    let (f0, b0, p0) = mb.begin_function(
        f0_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, c3) = mb.emit_const(
        b0,
        ConstVal::F64(CanonF64::new(3.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, x2) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[p0[0], p0[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, x2y) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[x2, p0[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c3x) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[c3, p0[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, y2) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[p0[1], p0[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s1) = mb.emit_prim(
        b0,
        PrimOp::Add,
        &[x2y, c3x],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s2) = mb.emit_prim(
        b0,
        PrimOp::Add,
        &[s1, y2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b0, &[s2])?;

    let (f1, b1, p1) =
        mb.begin_function(f1_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    let (_, ax) = mb.emit_prim(b1, PrimOp::Abs, &[p1[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(b1, &[ax])?;
    mb.set_entry(f0);
    let src_mod = mb.finish();

    // Run VJP on full module, AND HVP on smooth f0!
    // Wait: combine both VJP(f0, f1) and HVP(f0) in separate clean 4-way checks — or pack VJP(f0),
    // VJP(f1 kink) in the VJP module and run a second 4-way check for HVP(f0)!
    let vjp_res = vjp_module(&src_mod, &VjpConfig::strict_ieee(nd))?;
    let vjp_f0 = vjp_res.vjp_func_of(f0).ok_or("missing vjp f0")?;
    let vjp_f1 = vjp_res.vjp_func_of(f1).ok_or("missing vjp f1")?;
    let vjp_wrapped = attach_vjp_main(&vjp_res.module, vjp_f0, vjp_f1, &mut interner, nd, sp)?;

    // Expected values for f0(3.0, 2.0) with u = 2.0:
    //   y = 9*2 + 9 + 4 = 31.0
    //   dx = (2*3*2 + 3) * 2 = 30.0, dy = (9 + 4) * 2 = 26.0
    // Expected for f1(0.0) with u = 1.0: (0.0, #notDifferentiable)
    let mut term_arena = zed_kernel::TermArena::new();
    let mut kenv = BTreeMap::new();
    let kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    let t_lit = |a: &mut zed_kernel::TermArena, v: Value| a.alloc(zed_kernel::Term::Lit(v));
    let k_vjp_p0 = {
        let py = t_lit(&mut term_arena, f64v(31.0));
        let dx = t_lit(&mut term_arena, f64v(30.0));
        let dy = t_lit(&mut term_arena, f64v(26.0));
        let dxy = term_arena.alloc(zed_kernel::Term::Tuple(vec![dx, dy]));
        term_arena.alloc(zed_kernel::Term::Tuple(vec![py, dxy]))
    };
    let k_vjp_p1 = {
        let py = t_lit(&mut term_arena, f64v(0.0));
        let dx = t_lit(
            &mut term_arena,
            Value::Atom {
                name: nd,
                payload: Vec::new(),
            },
        );
        term_arena.alloc(zed_kernel::Term::Tuple(vec![py, dx]))
    };
    let root_vjp = term_arena.alloc(zed_kernel::Term::Tuple(vec![k_vjp_p0, k_vjp_p1]));
    let k_vjp_val = zed_kernel::eval(&term_arena, root_vjp, &mut kenv, kernel_atoms)?;

    // Also verify HVP(f0)(3.0, 2.0; 1.0, -0.5) 4-way parity!
    //   H(3, 2) = [[2*2, 2*3], [2*3, 2]] = [[4, 6], [6, 2]]
    //   H * (1.0, -0.5) = (4 - 3, 6 - 1) = (1.0, 5.0)
    let hvp_res = hvp_function(&src_mod, f0, &HvpConfig::strict_ieee(nd))?;
    let hvp_wrapped = attach_hvp_main(&hvp_res.module, hvp_res.hvp_func, &mut interner, sp)?;
    let k_hvp_val = Value::Tuple(vec![f64v(1.0), f64v(5.0)]);

    let atoms = AtomTable::from_interner(&mut interner);
    verify_four_way_module(
        "vjp_kink",
        &vjp_wrapped,
        &k_vjp_val,
        atoms,
        &sources,
        &interner,
    )?;
    verify_four_way_module(
        "hvp_smooth",
        &hvp_wrapped,
        &k_hvp_val,
        atoms,
        &sources,
        &interner,
    )?;
    Ok(())
}

fn verify_four_way_module(
    tag: &str,
    wrapped: &ZirModule,
    expected_kernel: &Value,
    atoms: AtomTable,
    sources: &SourceMap,
    interner: &Interner,
) -> TestRes {
    let mut k_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_owned = kernel_to_word(&mut k_ctx, expected_kernel)?;
    let kernel_canon = format_word_canonical(&k_ctx, k_owned.as_ref(&k_ctx.heap)?);
    k_ctx.heap.release(k_owned)?;
    assert_eq!(k_ctx.heap.live_objects(), 0);

    let jit_pre = compile_zir_jit(wrapped, atoms)?;
    let mut ctx_pre = RtContext::new(DEFAULT_STACK_LIMIT);
    let pre_owned = jit_pre.call_entry_owned(&mut ctx_pre)?;
    let pre_canon = format_word_canonical(&ctx_pre, pre_owned.as_ref(&ctx_pre.heap)?);
    ctx_pre.heap.release(pre_owned)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "Pre-PE JIT RC leak");

    let residual = build_residual_zir(wrapped, &FastHashMap::default(), interner)?;
    let jit_post = JitModule::compile(
        &residual.residual_module,
        &residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx_post = RtContext::new(DEFAULT_STACK_LIMIT);
    let post_owned = jit_post.call_entry_owned(&mut ctx_post)?;
    let post_canon = format_word_canonical(&ctx_post, post_owned.as_ref(&ctx_post.heap)?);
    ctx_post.heap.release(post_owned)?;
    assert_eq!(ctx_post.heap.live_objects(), 0, "Post-PE JIT RC leak");

    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: true,
        emit_main: true,
        stack_limit: 1024,
        port_caps: PortCaps::default(),
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/zed/src".to_owned(),
        module_name: format!("r6_ad_{tag}"),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        Some(sources),
        Some(interner),
        &aot_cfg,
    )?;
    let obj_lines = inspect_dwarf5_lines(&obj.bytes)?;
    assert!(
        !obj_lines.is_empty(),
        "expected valid DWARF5 lines in AOT .o"
    );

    let tmp = TempDirGuard::new(tag)?;
    let stripped_path = tmp.0.join(format!("r6_{tag}_stripped"));
    let stripped = link_executable(&obj, &LinkConfig::new(&stripped_path))?;
    assert!(stripped.stripped);
    assert!(
        stripped.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes >= 1 MB",
        stripped.size_bytes
    );
    let stripped_bytes = fs::read(&stripped.path)?;
    check_standalone_elf(
        &stripped_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;

    let run_out = Command::new(&stripped.path).output()?;
    assert_eq!(
        run_out.status.code(),
        Some(0),
        "AOT ELF failed: {run_out:?}"
    );
    let aot_canon = String::from_utf8(run_out.stdout)?.trim().to_owned();

    assert_eq!(kernel_canon, pre_canon, "{tag}: zed-kernel != Pre-PE JIT");
    assert_eq!(pre_canon, post_canon, "{tag}: Pre-PE JIT != Post-PE JIT");
    assert_eq!(
        post_canon, aot_canon,
        "{tag}: Post-PE JIT != Stripped AOT ELF"
    );
    eprintln!(
        "[R6-02b/rev-vjp:{tag}] 4-way parity OK ({aot_canon}), stripped AOT ELF = {} bytes ({:.1} KiB), 0 compiler symbols, live_objects=0",
        stripped.size_bytes,
        stripped.size_bytes as f64 / 1024.0
    );
    Ok(())
}

fn attach_vjp_main(
    vjp_mod: &ZirModule,
    f0: FuncId,
    f1: FuncId,
    interner: &mut Interner,
    nd: SymId,
    sp: Span,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut m = vjp_mod.clone();
    let main_sym = interner.intern("main");
    let main_rid = m.regions.try_push(zed_zir::Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;
    let kink_ty = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]);
    let p0_ty = ZirType::Tuple(vec![
        ZirType::F64,
        ZirType::Tuple(vec![kink_ty.clone(), kink_ty.clone()]),
    ]);
    let p1_ty = ZirType::Tuple(vec![ZirType::F64, kink_ty.clone()]);
    let c3 = push_f64_const(&mut m, main_rid, 3.0, ZirType::F64, sp)?;
    let c2 = push_f64_const(&mut m, main_rid, 2.0, ZirType::F64, sp)?;
    let cu2 = push_f64_const(&mut m, main_rid, 2.0, kink_ty.clone(), sp)?;
    let c0 = push_f64_const(&mut m, main_rid, 0.0, ZirType::F64, sp)?;
    let cu1 = push_f64_const(&mut m, main_rid, 1.0, kink_ty, sp)?;

    let r0 = push_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Apply {
            target: ApplyTarget::Direct(f0),
        },
        &[c3, c2, cu2],
        EdgeFact::typed(p0_ty.clone()),
        sp,
    )?;
    let r1 = push_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Apply {
            target: ApplyTarget::Direct(f1),
        },
        &[c0, cu1],
        EdgeFact::typed(p1_ty.clone()),
        sp,
    )?;
    let tup = push_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Prim(PrimOp::TupleMake),
        &[r0, r1],
        EdgeFact::typed(ZirType::Tuple(vec![p0_ty, p1_ty])),
        sp,
    )?;
    if let Some(reg) = m.regions.get_mut(main_rid) {
        reg.results.push(tup);
    }
    let main_fid = m.funcs.try_push(zed_zir::FuncDef {
        name: main_sym,
        body: main_rid,
        exported: true,
        span: sp,
    })?;
    m.entry = Some(main_fid);
    validate_module(&m)?;
    Ok(m)
}

fn attach_hvp_main(
    hvp_mod: &ZirModule,
    hvp_f: FuncId,
    interner: &mut Interner,
    sp: Span,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut m = hvp_mod.clone();
    let main_sym = interner.intern("main_hvp");
    let main_rid = m.regions.try_push(zed_zir::Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;
    let c3 = push_f64_const(&mut m, main_rid, 3.0, ZirType::F64, sp)?;
    let c2 = push_f64_const(&mut m, main_rid, 2.0, ZirType::F64, sp)?;
    let v1 = push_f64_const(&mut m, main_rid, 1.0, ZirType::F64, sp)?;
    let vm05 = push_f64_const(&mut m, main_rid, -0.5, ZirType::F64, sp)?;
    let out_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let res = push_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Apply {
            target: ApplyTarget::Direct(hvp_f),
        },
        &[c3, c2, v1, vm05],
        EdgeFact::typed(out_ty),
        sp,
    )?;
    if let Some(reg) = m.regions.get_mut(main_rid) {
        reg.results.push(res);
    }
    let main_fid = m.funcs.try_push(zed_zir::FuncDef {
        name: main_sym,
        body: main_rid,
        exported: true,
        span: sp,
    })?;
    m.entry = Some(main_fid);
    validate_module(&m)?;
    Ok(m)
}

fn push_f64_const(
    m: &mut ZirModule,
    rid: zed_zir::RegionId,
    v: f64,
    ty: ZirType,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    let cid = m.consts.try_push(ConstVal::F64(CanonF64::new(v)))?;
    push_node(
        m,
        rid,
        zed_zir::NodeKind::Const(cid),
        &[],
        EdgeFact::typed(ty),
        sp,
    )
}

fn push_node(
    m: &mut ZirModule,
    rid: zed_zir::RegionId,
    kind: zed_zir::NodeKind,
    inputs: &[zed_zir::ValueId],
    out_fact: EdgeFact,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    let in_start = u32::try_from(m.value_pool.len())?;
    m.value_pool.extend_from_slice(inputs);
    let in_span = zed_zir::IdSpan::new(in_start, u32::try_from(inputs.len())?);
    let nid = zed_zir::NodeId(u32::try_from(m.nodes.len())?);
    let vid = m.values.try_push(zed_zir::ValueDef {
        region: rid,
        origin: zed_zir::ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    })?;
    m.edge_facts.push(out_fact);
    let out_start = u32::try_from(m.value_pool.len())?;
    m.value_pool.push(vid);
    let out_span = zed_zir::IdSpan::new(out_start, 1);
    let pushed = m.nodes.try_push(zed_zir::Node {
        region: rid,
        kind,
        inputs: in_span,
        outputs: out_span,
    })?;
    m.node_spans.push(sp);
    if let Some(reg) = m.regions.get_mut(rid) {
        reg.nodes.push(pushed);
    }
    Ok(vid)
}

#[test]
fn r2_scoped_lift_ignores_unreachable_port_and_state_sibling() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let io = interner.intern("io");
    let main_sym = interner.intern("main_io");
    let loss_sym = interner.intern("pure_loss");

    let mut mb = ModuleBuilder::new();
    // Unreachable I/O sibling with State(io), PortCall, AND its own &[]-forwarded Gamma outer ref
    let (main_fid, mb_r, mp) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::State(io)),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (mg0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(mg0, &[mp[1]])?;
    let (mg1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(mg1, &[mp[1]])?;
    let (_, mgo) = mb.emit_gamma(
        mb_r,
        mp[2],
        &[],
        &[mg0, mg1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, po) = mb.emit_port_call(
        mb_r,
        io,
        PortOp::Read,
        &[mp[0]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(io)),
        ],
        sp,
    )?;
    let (_, msum) = mb.emit_prim(
        mb_r,
        PrimOp::Add,
        &[mgo[0], po[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(mb_r, &[msum, po[1]])?;
    mb.set_entry(main_fid);

    // Pure loss(a, b) = if a > b { a * a } else { b * b } using &[]-forwarded Gamma outer refs
    let (loss_fid, lb, lp) = mb.begin_function(
        loss_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, aa) = mb.emit_prim(
        lb,
        PrimOp::Mul,
        &[lp[0], lp[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, bb) = mb.emit_prim(
        lb,
        PrimOp::Mul,
        &[lp[1], lp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, gt) = mb.emit_prim(
        lb,
        PrimOp::Gt,
        &[lp[0], lp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (lg0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(lg0, &[bb])?;
    let (lg1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(lg1, &[aa])?;
    let (_, lgo) = mb.emit_gamma(
        lb,
        gt,
        &[],
        &[lg0, lg1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(lb, &[lgo[0]])?;
    let m = mb.finish();

    let cfg = VjpConfig::strict_ieee(nd);
    let atoms = AtomTable::from_interner(&mut interner);

    // Scoped vjp_function & gradient_function MUST succeed and match exact analytical derivatives!
    let vjp_res = vjp_function(&m, loss_fid, &cfg)?;
    let grad_res = gradient_function(&m, loss_fid, &cfg)?;
    let mut vm = vjp_res.module;
    validate_module(&vm)?;
    let vrc = plan_module_rc(&vm)?;
    apply_alias_facts(&mut vm, &vrc);
    verify_rc_balance(&vm, &vrc)?;
    let vjit = JitModule::compile(
        &vm,
        &vrc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (a1, b1, u1) = (
        OwnedWord::f64(3.0),
        OwnedWord::f64(2.0),
        OwnedWord::f64(1.0),
    );
    let out1 = vjit.call_by_name_owned(loss_sym, &mut ctx, &[&a1, &b1, &u1])?;
    let v1 = word_to_kernel(&ctx, out1.as_ref(&ctx.heap)?)?;
    for w in [out1, a1, b1, u1] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(
        v1,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(9.0)),
            Value::Tuple(vec![
                Value::F64(CanonF64::new(6.0)),
                Value::F64(CanonF64::new(0.0))
            ])
        ])
    );

    let mut gm = grad_res.module;
    validate_module(&gm)?;
    let grc = plan_module_rc(&gm)?;
    apply_alias_facts(&mut gm, &grc);
    verify_rc_balance(&gm, &grc)?;
    let gjit = JitModule::compile(
        &gm,
        &grc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let (a2, b2) = (OwnedWord::f64(1.0), OwnedWord::f64(4.0));
    let out2 = gjit.call_by_name_owned(loss_sym, &mut ctx, &[&a2, &b2])?;
    let v2 = word_to_kernel(&ctx, out2.as_ref(&ctx.heap)?)?;
    for w in [out2, a2, b2] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(
        v2,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(0.0)),
            Value::F64(CanonF64::new(8.0))
        ])
    );

    // Whole-module vjp_module MUST still fail closed on reachable main_io PortCall/State!
    assert!(matches!(
        vjp_module(&m, &cfg),
        Err(VjpError::ImpurePortCall { .. } | VjpError::StateTokenNotDifferentiable { .. })
    ));
    Ok(())
}
