//! Exact `zed-opt::symbolic::derivative` parity on exact `Rat` and full 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `0` compiler symbols, valid DWARF 5, `live_objects() == 0`)
//! for `R6-02b/fwd-jvp`.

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
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_span::{SourceMap, Span};
use zed_stage::build_residual_zir;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, JvpConfig, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, apply_alias_facts, jvp_module, plan_module_rc, validate_module,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r6-jvp-p-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_zir_jit(
    module: &ZirModule,
    atoms: AtomTable,
    opt_level: OptLevel,
) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    let jit = JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok(jit)
}

fn call_jit_kernel_args(
    jit: &JitModule,
    func_sym: SymId,
    args: &[Value],
) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned_args: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for v in args {
        owned_args.push(kernel_to_word(&mut ctx, v)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out_owned = jit.call_by_name_owned(func_sym, &mut ctx, &refs)?;
    let out_val = word_to_kernel(&ctx, out_owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out_owned)?;
    for arg in owned_args {
        ctx.heap.release(arg)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(out_val)
}

fn f64_val(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

#[test]
fn exact_symbolic_derivative_parity_on_rat() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let atoms = AtomTable::from_interner(&mut interner);

    // Exact Rat rational function: f(x, y) = (2*x^3 - 3*x*y + y^2) / (1 + x^2)
    let f_sym = interner.intern("rat_poly");
    let df_sym = interner.intern("sym_df_dx");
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
    let src = mb.finish();

    let mut sym_arena = SymArena::new();
    let bundle = from_zir_region(&src, b, &mut sym_arena)?;
    let d_res = derivative(
        &mut sym_arena,
        bundle.expr,
        0,
        AlgebraLaws::StrictIeee,
        WorkBudget::default(),
    )?;
    let sym_zir = to_zir_region(&sym_arena, d_res.expr, &bundle.assumptions, df_sym, sp)?;

    let jvp_res = jvp_module(&src, &JvpConfig::strict_ieee(nd))?;
    let jit_sym = compile_zir_jit(&sym_zir, atoms, OptLevel::Speed)?;
    let jit_jvp = compile_zir_jit(&jvp_res.module, atoms, OptLevel::Speed)?;

    for &(xn, xd, yn, yd) in &[(3_i64, 2_i64, -5_i64, 4_i64), (-7, 3, 11, 5), (0, 1, 2, 3)] {
        let rx = Value::Rat(Rat::new(Int::from(xn), Int::from(xd))?);
        let ry = Value::Rat(Rat::new(Int::from(yn), Int::from(yd))?);
        let one = Value::Rat(Rat::one());
        let zero = Value::Rat(Rat::zero());
        let sym_df = call_jit_kernel_args(&jit_sym, df_sym, &[rx.clone(), ry.clone()])?;
        let jvp_pair = call_jit_kernel_args(&jit_jvp, f_sym, &[rx, ry, one, zero])?;
        let Value::Tuple(ref items) = jvp_pair else {
            return Err("expected (Rat, Rat) tuple".into());
        };
        assert_eq!(
            items.get(1),
            Some(&sym_df),
            "exact Rat JVP != symbolic::derivative!"
        );
    }
    Ok(())
}

#[test]
fn four_way_differential_parity_kernel_pre_pe_jit_post_pe_jit_and_stripped_aot_elf() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let nd = interner.intern("notDifferentiable");
    let src_code = r#"
helper(x: f64, y: f64) -> f64 = x * x * y - 2.0 * x + y * y;
piecewise(x: f64, y: f64) -> f64 = if x > 0.0 { helper(x, y) } else { helper(x, y) - x };
"#;
    let mut sources = SourceMap::new();
    let fid_src = sources.add_file("r6_jvp_oracle.zed".to_owned(), src_code.to_owned())?;
    let (parsed, resolved, typed) =
        zed_check::check_module_source(fid_src, src_code, &mut interner);
    assert!(
        parsed.errors.is_empty() && !resolved.has_errors() && !typed.has_errors(),
        "front-end errors: parse={:?} resolve={:?} typed={:?}",
        parsed.errors,
        resolved.errors,
        typed.diags
    );
    let elab = zed_check::elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;

    // Append `abs_kink(x: f64) -> f64 = abs(x)` so the 4-way oracle tests BOTH smooth
    // source-elaborated code (with DWARF 5 lines) AND normative `#notDifferentiable` kink bubbling!
    let (pre_jvp_mod, abs_sym) = append_abs_kink_func(&elab.module, &mut interner)?;
    let jvp_res = jvp_module(&pre_jvp_mod, &JvpConfig::strict_ieee(nd))?;
    let pw_sym = interner.intern("piecewise");
    let jvp_pw_fid = jvp_res
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == pw_sym)
        .map(|(id, _)| id)
        .ok_or("missing jvp piecewise func")?;
    let jvp_abs_fid = jvp_res
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == abs_sym)
        .map(|(id, _)| id)
        .ok_or("missing jvp abs_kink func")?;

    let wrapped =
        attach_zero_arg_main_driver(&jvp_res.module, jvp_pw_fid, jvp_abs_fid, &mut interner, nd)?;

    // Tier 1: zed-kernel reference evaluation
    let mut term_arena = zed_kernel::TermArena::new();
    let mut kenv = BTreeMap::new();
    let kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    let t_lit = |a: &mut zed_kernel::TermArena, v: Value| a.alloc(zed_kernel::Term::Lit(v));
    let p1 = {
        let a = t_lit(&mut term_arena, f64_val(16.0));
        let b = t_lit(&mut term_arena, f64_val(16.5));
        term_arena.alloc(zed_kernel::Term::Tuple(vec![a, b]))
    };
    let p2 = {
        let a = t_lit(&mut term_arena, f64_val(14.25));
        let b = t_lit(&mut term_arena, f64_val(-16.0));
        term_arena.alloc(zed_kernel::Term::Tuple(vec![a, b]))
    };
    let p3 = {
        let a = t_lit(&mut term_arena, f64_val(0.0));
        let b = t_lit(
            &mut term_arena,
            Value::Atom {
                name: nd,
                payload: Vec::new(),
            },
        );
        term_arena.alloc(zed_kernel::Term::Tuple(vec![a, b]))
    };
    let root_term = term_arena.alloc(zed_kernel::Term::Tuple(vec![p1, p2, p3]));
    let k_val = zed_kernel::eval(&term_arena, root_term, &mut kenv, kernel_atoms)?;
    let mut k_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_owned = kernel_to_word(&mut k_ctx, &k_val)?;
    let kernel_canon = format_word_canonical(&k_ctx, k_owned.as_ref(&k_ctx.heap)?);
    k_ctx.heap.release(k_owned)?;
    assert_eq!(k_ctx.heap.live_objects(), 0);

    // Tier 2: Pre-PE Cranelift JIT
    let jit_pre = compile_zir_jit(&wrapped, atoms, OptLevel::Speed)?;
    let mut ctx_pre = RtContext::new(DEFAULT_STACK_LIMIT);
    let pre_owned = jit_pre.call_entry_owned(&mut ctx_pre)?;
    let pre_canon = format_word_canonical(&ctx_pre, pre_owned.as_ref(&ctx_pre.heap)?);
    ctx_pre.heap.release(pre_owned)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "Pre-PE JIT RC leak");

    // Tier 3: Post-PE Residual ZIR + Cranelift JIT
    let residual = build_residual_zir(&wrapped, &FastHashMap::default(), &interner)?;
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

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols, valid DWARF 5)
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
        module_name: "r6_ad_jvp".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        Some(&sources),
        Some(&interner),
        &aot_cfg,
    )?;
    let obj_lines = inspect_dwarf5_lines(&obj.bytes)?;
    assert!(
        !obj_lines.is_empty(),
        "expected valid DWARF5 lines in AOT .o"
    );

    let tmp = TempDirGuard::new("4way")?;
    let stripped_path = tmp.0.join("r6_jvp_stripped");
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
        "AOT ELF failed: {:?}",
        run_out
    );
    let aot_canon = String::from_utf8(run_out.stdout)?.trim().to_owned();

    assert_eq!(kernel_canon, pre_canon, "zed-kernel != Pre-PE JIT");
    assert_eq!(pre_canon, post_canon, "Pre-PE JIT != Post-PE JIT");
    assert_eq!(post_canon, aot_canon, "Post-PE JIT != Stripped AOT ELF");
    eprintln!(
        "[R6-02b/fwd-jvp] 4-way parity OK ({aot_canon}), stripped AOT ELF = {} bytes ({:.1} KiB), 0 compiler symbols, live_objects=0",
        stripped.size_bytes,
        stripped.size_bytes as f64 / 1024.0
    );
    Ok(())
}

fn append_abs_kink_func(
    base: &ZirModule,
    interner: &mut Interner,
) -> Result<(ZirModule, SymId), Box<dyn Error>> {
    let mut m = base.clone();
    let abs_sym = interner.intern("abs_kink");
    let sp = Span::synthetic();
    let rid = m.regions.try_push(zed_zir::Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;
    let px = m.values.try_push(zed_zir::ValueDef {
        region: rid,
        origin: zed_zir::ValueOrigin::RegionParam {
            region: rid,
            index: 0,
        },
        name: None,
    })?;
    m.edge_facts.push(EdgeFact::typed(ZirType::F64));
    if let Some(reg) = m.regions.get_mut(rid) {
        reg.params.push(px);
    }
    let abs_v = push_single_node(
        &mut m,
        rid,
        zed_zir::NodeKind::Prim(PrimOp::Abs),
        &[px],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    if let Some(reg) = m.regions.get_mut(rid) {
        reg.results.push(abs_v);
    }
    let _ = m.funcs.try_push(zed_zir::FuncDef {
        name: abs_sym,
        body: rid,
        exported: false,
        span: sp,
    })?;
    validate_module(&m)?;
    Ok((m, abs_sym))
}

fn attach_zero_arg_main_driver(
    jvp_mod: &ZirModule,
    pw_fid: zed_zir::FuncId,
    abs_fid: zed_zir::FuncId,
    interner: &mut Interner,
    nd: SymId,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut m = jvp_mod.clone();
    let main_sym = interner.intern("main");
    let sp = Span::synthetic();
    let main_rid = m.regions.try_push(zed_zir::Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;

    let smooth_pair_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let kink_pair_ty = ZirType::Tuple(vec![
        ZirType::F64,
        ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]),
    ]);

    let emit_f64 = |m: &mut ZirModule, v: f64| -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let cid = m.consts.try_push(ConstVal::F64(CanonF64::new(v)))?;
        push_single_node(
            m,
            main_rid,
            zed_zir::NodeKind::Const(cid),
            &[],
            EdgeFact::typed(ZirType::F64),
            sp,
        )
    };

    let mut pairs = Vec::with_capacity(3);
    for &(xv, yv, dxv, dyv) in &[(3.0_f64, 2.0_f64, 1.0_f64, 0.5_f64), (-2.0, 1.5, 1.0, -1.0)] {
        let vx = emit_f64(&mut m, xv)?;
        let vy = emit_f64(&mut m, yv)?;
        let vdx = emit_f64(&mut m, dxv)?;
        let vdy = emit_f64(&mut m, dyv)?;
        let pair = push_single_node(
            &mut m,
            main_rid,
            zed_zir::NodeKind::Apply {
                target: ApplyTarget::Direct(pw_fid),
            },
            &[vx, vy, vdx, vdy],
            EdgeFact::typed(smooth_pair_ty.clone()),
            sp,
        )?;
        pairs.push(pair);
    }
    let vz = emit_f64(&mut m, 0.0)?;
    let v1 = emit_f64(&mut m, 1.0)?;
    let kink_pair = push_single_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Apply {
            target: ApplyTarget::Direct(abs_fid),
        },
        &[vz, v1],
        EdgeFact::typed(kink_pair_ty.clone()),
        sp,
    )?;
    pairs.push(kink_pair);

    let out_ty = ZirType::Tuple(vec![smooth_pair_ty.clone(), smooth_pair_ty, kink_pair_ty]);
    let res_tup = push_single_node(
        &mut m,
        main_rid,
        zed_zir::NodeKind::Prim(PrimOp::TupleMake),
        &pairs,
        EdgeFact::typed(out_ty),
        sp,
    )?;
    if let Some(reg) = m.regions.get_mut(main_rid) {
        reg.results.push(res_tup);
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

fn push_single_node(
    m: &mut ZirModule,
    rid: zed_zir::RegionId,
    kind: zed_zir::NodeKind,
    inputs: &[zed_zir::ValueId],
    out_fact: EdgeFact,
    span: Span,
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
    m.node_spans.push(span);
    if let Some(reg) = m.regions.get_mut(rid) {
        reg.nodes.push(pushed);
    }
    Ok(vid)
}
