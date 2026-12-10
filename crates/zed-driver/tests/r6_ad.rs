//! End-to-end AD conformance suite (`R6-02b/ad-verify`):
//! FD `O(h^2)`/Richardson + 2nd-diff HVP + Hessian symmetry; exact `Rat` 4-oracle parity;
//! transpose identity over arrays/records/closures/`Gamma`/`Theta`; kink/dead-kink &
//! `LinearTape == Revolve == Online` (`c in {2,4,8}`); and 4-way tier parity (`< 1 MB` AOT ELF).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU64, Ordering};
use std::{collections::BTreeMap, error::Error, fs, path::PathBuf, process::Command};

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
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpConfig, JvpMathCatalog, JvpMathOp, ModuleBuilder,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, VjpConfig, VjpTapePolicy, ZirModule, ZirType,
    apply_alias_facts, gradient_function, jvp_function, jvp_module, plan_module_rc,
    validate_module, verify_rc_balance, vjp_function, vjp_module,
};

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;
type RVal = Res<ValueId>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Res<Self> {
        let s = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("zed-r6-ad-{tag}-{}-{s}", std::process::id()));
        fs::create_dir_all(&d)?;
        Ok(Self(d))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn jcfg(atoms: AtomTable) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    }
}
fn compile_jit(module: &ZirModule, atoms: AtomTable) -> Res<JitModule> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc);
    verify_rc_balance(&m, &rc)?;
    Ok(JitModule::compile(&m, &rc, jcfg(atoms))?)
}
fn jit_grad(m: &ZirModule, f: FuncId, c: &VjpConfig, a: AtomTable) -> Res<JitModule> {
    compile_jit(&gradient_function(m, f, c)?.module, a)
}
fn jit_hvp(m: &ZirModule, f: FuncId, c: &HvpConfig, a: AtomTable) -> Res<(SymId, JitModule)> {
    let r = hvp_function(m, f, c)?;
    let sym = r
        .module
        .funcs
        .get(r.hvp_func)
        .map(|x| x.name)
        .ok_or("hvp")?;
    Ok((sym, compile_jit(&r.module, a)?))
}
fn call_jit(jit: &JitModule, sym: SymId, args: &[Value]) -> Res<Value> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<_> = args
        .iter()
        .map(|a| kernel_to_word(&mut ctx, a))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(val)
}
fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}
fn tup(v: &Value) -> Res<&[Value]> {
    match v {
        Value::Tuple(es) => Ok(es),
        o => Err(format!("expected tuple, got {o:?}").into()),
    }
}
fn as_f64(v: &Value) -> Res<f64> {
    match v {
        Value::F64(f) => Ok(f.get()),
        o => Err(format!("expected F64, got {o:?}").into()),
    }
}
fn as_f64_vec(v: &Value) -> Res<Vec<f64>> {
    match v {
        Value::F64(f) => Ok(vec![f.get()]),
        Value::Tuple(es) => es.iter().map(as_f64).collect(),
        Value::Family(m) => m.values().map(as_f64).collect(),
        o => Err(format!("expected vec, got {o:?}").into()),
    }
}
fn ps(tys: &[ZirType]) -> Vec<ParamSpec> {
    tys.iter()
        .cloned()
        .map(|t| ParamSpec::typed(None, t))
        .collect()
}
fn efs(tys: &[ZirType]) -> Vec<EdgeFact> {
    tys.iter().cloned().map(EdgeFact::typed).collect()
}

struct B<'a>(&'a mut ModuleBuilder, RegionId, Span);
impl B<'_> {
    fn p(&mut self, op: PrimOp, ins: &[ValueId], ty: ZirType) -> RVal {
        Ok(self
            .0
            .emit_prim(self.1, op, ins, EdgeFact::typed(ty), self.2)?
            .1)
    }
    fn f(&mut self, op: PrimOp, ins: &[ValueId]) -> RVal {
        self.p(op, ins, ZirType::F64)
    }
    fn r(&mut self, op: PrimOp, ins: &[ValueId]) -> RVal {
        self.p(op, ins, ZirType::Rat)
    }
    fn c(&mut self, v: ConstVal, ty: ZirType) -> RVal {
        Ok(self.0.emit_const(self.1, v, EdgeFact::typed(ty), self.2)?.1)
    }
    fn cr(&mut self, v: i64) -> RVal {
        self.c(ConstVal::Rat(Rat::from_int(Int::from(v))), ZirType::Rat)
    }
    fn cf(&mut self, v: f64) -> RVal {
        self.c(ConstVal::F64(CanonF64::new(v)), ZirType::F64)
    }
    fn ci(&mut self, v: i64) -> RVal {
        self.c(ConstVal::Int(Int::from(v)), ZirType::Int)
    }
    fn call(&mut self, f: FuncId, ins: &[ValueId]) -> RVal {
        let ef = [EdgeFact::typed(ZirType::F64)];
        Ok(self
            .0
            .emit_apply(self.1, ApplyTarget::Direct(f), ins, &ef, self.2)?
            .1[0])
    }
    fn horner(&mut self, x: ValueId, cs: &[f64]) -> RVal {
        let mut acc = self.cf(cs[0])?;
        for &c in &cs[1..] {
            let p = self.f(PrimOp::Mul, &[acc, x])?;
            let k = self.cf(c)?;
            acc = self.f(PrimOp::Add, &[p, k])?;
        }
        Ok(acc)
    }
}

struct ElemMath {
    exp: FuncId,
    sin: FuncId,
    cos: FuncId,
    tan: FuncId,
    sqrt: FuncId,
    ln: FuncId,
    min: FuncId,
    max: FuncId,
    catalog: JvpMathCatalog,
}

fn add_elem_math(mb: &mut ModuleBuilder, interner: &mut Interner, sp: Span) -> Res<ElemMath> {
    use PrimOp::{Add, Div, Ge, Le, Mul, Sub};
    use ZirType::{Bool, F64};
    let mut cat = JvpMathCatalog::new();
    let (f1, f2) = (ps(&[F64]), ps(&[F64, F64]));
    let fact = |n: usize| (1..=n).fold(1.0_f64, |a, k| a * k as f64);
    let mut mk_f1 = |nm, op, build: &dyn Fn(&mut B<'_>, ValueId) -> RVal| -> Res<FuncId> {
        let (f, b, p) = mb.begin_function(interner.intern(nm), &f1, false, sp)?;
        let v = build(&mut B(mb, b, sp), p[0])?;
        mb.set_region_results(b, &[v])?;
        cat.register(op, f);
        Ok(f)
    };
    let exp_c: Vec<f64> = (0..=10).rev().map(|k| 1.0 / fact(k)).collect();
    let exp = mk_f1("ad_exp", JvpMathOp::Exp, &|b, x| b.horner(x, &exp_c))?;
    let sin_c: Vec<f64> = (0..=5)
        .rev()
        .map(|k| if k % 2 == 0 { 1.0 } else { -1.0 } / fact(2 * k + 1))
        .collect();
    let sin = mk_f1("ad_sin", JvpMathOp::Sin, &|b, x| {
        let x2 = b.f(Mul, &[x, x])?;
        let p = b.horner(x2, &sin_c)?;
        b.f(Mul, &[x, p])
    })?;
    let cos_c: Vec<f64> = (0..=5)
        .rev()
        .map(|k| if k % 2 == 0 { 1.0 } else { -1.0 } / fact(2 * k))
        .collect();
    let cos = mk_f1("ad_cos", JvpMathOp::Cos, &|b, x| {
        let x2 = b.f(Mul, &[x, x])?;
        b.horner(x2, &cos_c)
    })?;
    let tan = mk_f1("ad_tan", JvpMathOp::Tan, &|b, x| {
        let (s, c) = (b.call(sin, &[x])?, b.call(cos, &[x])?);
        b.f(Div, &[s, c])
    })?;
    let sqrt = mk_f1("ad_sqrt", JvpMathOp::Sqrt, &|b, x| {
        let (half, mut g) = (b.cf(0.5)?, b.cf(1.0)?);
        for _ in 0..7 {
            let q = b.f(Div, &[x, g])?;
            let sm = b.f(Add, &[g, q])?;
            g = b.f(Mul, &[half, sm])?;
        }
        Ok(g)
    })?;
    let ln_c: Vec<f64> = (0..=6).rev().map(|k| 1.0 / (2 * k + 1) as f64).collect();
    let ln = mk_f1("ad_ln", JvpMathOp::Log, &|b, x| {
        let (c1, c2) = (b.cf(1.0)?, b.cf(2.0)?);
        let (num, den) = (b.f(Sub, &[x, c1])?, b.f(Add, &[x, c1])?);
        let u = b.f(Div, &[num, den])?;
        let u2 = b.f(Mul, &[u, u])?;
        let ser = b.horner(u2, &ln_c)?;
        let u2s = b.f(Mul, &[c2, u])?;
        b.f(Mul, &[u2s, ser])
    })?;

    let mut mk_mm = |nm: &str, is_max: bool| -> Res<FuncId> {
        let (fid, br, p) = mb.begin_function(interner.intern(nm), &f2, false, sp)?;
        let cmp = B(mb, br, sp).p(if is_max { Ge } else { Le }, &[p[0], p[1]], Bool)?;
        let (b0, bp0) = mb.create_region(RegionKind::GammaBranch, &f2)?;
        mb.set_region_results(b0, &[bp0[1]])?;
        let (b1, bp1) = mb.create_region(RegionKind::GammaBranch, &f2)?;
        mb.set_region_results(b1, &[bp1[0]])?;
        let (_, go) = mb.emit_gamma(br, cmp, &[p[0], p[1]], &[b0, b1], &efs(&[F64]), sp)?;
        mb.set_region_results(br, &[go[0]])?;
        Ok(fid)
    };
    let (min, max) = (mk_mm("ad_min", false)?, mk_mm("ad_max", true)?);
    cat.register(JvpMathOp::Min, min);
    cat.register(JvpMathOp::Max, max);
    Ok(ElemMath {
        exp,
        sin,
        cos,
        tan,
        sqrt,
        ln,
        min,
        max,
        catalog: cat,
    })
}

#[test]
fn fd_convergence_o_h2_richardson_hvp_and_hessian_symmetry() -> TestRes {
    use PrimOp::{Add, Div, Mul, Pow};
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let mut mb = ModuleBuilder::new();
    let math = add_elem_math(&mut mb, &mut interner, sp)?;

    // f(x, y) = sin(x)*cos(y) + exp(x*y) + tan(x) + ln(y + 1.1) + sqrt(x + 1.5) + x^3 / (1 + y^2)
    let f_sym = interner.intern("smooth_elem");
    let (fid, br, p) = mb.begin_function(f_sym, &ps(&[ZirType::F64, ZirType::F64]), true, sp)?;
    let (x, y) = (p[0], p[1]);
    let acc = {
        let mut b = B(&mut mb, br, sp);
        let (c1, c11, c15, i3) = (b.cf(1.0)?, b.cf(1.1)?, b.cf(1.5)?, b.ci(3)?);
        let (sx, cy) = (b.call(math.sin, &[x])?, b.call(math.cos, &[y])?);
        let (sc, xy) = (b.f(Mul, &[sx, cy])?, b.f(Mul, &[x, y])?);
        let (exy, tx) = (b.call(math.exp, &[xy])?, b.call(math.tan, &[x])?);
        let (yc, xc) = (b.f(Add, &[y, c11])?, b.f(Add, &[x, c15])?);
        let (lny, sqx) = (b.call(math.ln, &[yc])?, b.call(math.sqrt, &[xc])?);
        let (x3, y2) = (b.f(Pow, &[x, i3])?, b.f(Mul, &[y, y])?);
        let den = b.f(Add, &[c1, y2])?;
        let rat = b.f(Div, &[x3, den])?;
        let mut s = b.f(Add, &[sc, exy])?;
        for term in [tx, lny, sqx, rat] {
            s = b.f(Add, &[s, term])?;
        }
        s
    };
    mb.set_region_results(br, &[acc])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let j_orig = compile_jit(&m, atoms)?;
    let j_cfg = JvpConfig::strict_ieee(nd).with_math(math.catalog.clone());
    let v_cfg = VjpConfig::strict_ieee(nd).with_math(math.catalog.clone());
    let h_cfg = HvpConfig::strict_ieee(nd).with_math(math.catalog);
    let j_jvp = compile_jit(&jvp_function(&m, fid, &j_cfg)?.module, atoms)?;
    let j_grad = jit_grad(&m, fid, &v_cfg, atoms)?;
    let (h_sym, j_hvp) = jit_hvp(&m, fid, &h_cfg, atoms)?;

    let (x0, y0) = (0.35_f64, 0.25_f64);
    let ef = |a, b| as_f64(&call_jit(&j_orig, f_sym, &[f64v(a), f64v(b)])?);
    let c4 = |j, s, a, b, c, d| as_f64_vec(&call_jit(j, s, &[f64v(a), f64v(b), f64v(c), f64v(d)])?);
    let g = as_f64_vec(&call_jit(&j_grad, f_sym, &[f64v(x0), f64v(y0)])?)?;
    let (jx, jy) = (
        c4(&j_jvp, f_sym, x0, y0, 1.0, 0.0)?[1],
        c4(&j_jvp, f_sym, x0, y0, 0.0, 1.0)?[1],
    );
    assert!((g[0] - jx).abs() < 1e-13 && (g[1] - jy).abs() < 1e-13);

    // Central FD O(h^2) convergence + Richardson extrapolation
    let (h1, h2) = (2e-3_f64, 1e-3_f64);
    for (axis, &exact_g) in g.iter().enumerate() {
        let (dx, dy) = if axis == 0 { (1.0, 0.0) } else { (0.0, 1.0) };
        let d1 = (ef(x0 + h1 * dx, y0 + h1 * dy)? - ef(x0 - h1 * dx, y0 - h1 * dy)?) / (2.0 * h1);
        let d2 = (ef(x0 + h2 * dx, y0 + h2 * dy)? - ef(x0 - h2 * dx, y0 - h2 * dy)?) / (2.0 * h2);
        let (e1, e2) = ((d1 - exact_g).abs(), (d2 - exact_g).abs());
        assert!(
            e1 / e2 > 3.7 && e1 / e2 < 4.3,
            "axis {axis}: {:.3}",
            e1 / e2
        );
        let rich = (4.0 * d2 - d1) / 3.0;
        assert!((rich - exact_g).abs() < 1e-9 && (rich - exact_g).abs() < e2 * 0.02);
    }

    // Second central difference convergence to v^T H v + F64 Hessian symmetry e_0^T H e_1 == e_1^T H e_0
    let (vx, vy) = (0.7_f64, -0.5_f64);
    let hv = c4(&j_hvp, h_sym, x0, y0, vx, vy)?;
    let (v_h_v, f0, sh1, sh2) = (vx * hv[0] + vy * hv[1], ef(x0, y0)?, 1e-2_f64, 5e-3_f64);
    let sd = |h| -> Result<f64, Box<dyn Error>> {
        Ok((ef(x0 + h * vx, y0 + h * vy)? - 2.0 * f0 + ef(x0 - h * vx, y0 - h * vy)?) / (h * h))
    };
    let (sd1, sd2) = (sd(sh1)?, sd(sh2)?);
    let sr = (sd1 - v_h_v).abs() / (sd2 - v_h_v).abs();
    assert!(sr > 3.5 && sr < 4.5 && ((4.0 * sd2 - sd1) / 3.0 - v_h_v).abs() < 1e-7);
    let (he0, he1) = (
        c4(&j_hvp, h_sym, x0, y0, 1.0, 0.0)?,
        c4(&j_hvp, h_sym, x0, y0, 0.0, 1.0)?,
    );
    assert!(
        (he0[1] - he1[0]).abs() < 1e-12,
        "F64 Hessian: {} vs {}",
        he0[1],
        he1[0]
    );
    Ok(())
}

#[test]
fn four_oracle_exact_parity_sym_jvp_vjp_hvp() -> TestRes {
    use PrimOp::{Add, Div, Mul, Sub};
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let atoms = AtomTable::from_interner(&mut interner);

    // f(x, y, z) = (2*x^3 - 3*x*y + y^2*z - z^2) / (1 + x^2 + z^2) over exact Rat
    let f_sym = interner.intern("rat3");
    let mut mb = ModuleBuilder::new();
    let (fid, br, p) = mb.begin_function(
        f_sym,
        &ps(&[ZirType::Rat, ZirType::Rat, ZirType::Rat]),
        true,
        sp,
    )?;
    let (x, y, z) = (p[0], p[1], p[2]);
    let q = {
        let mut b = B(&mut mb, br, sp);
        let (r1, r2, r3) = (b.cr(1)?, b.cr(2)?, b.cr(3)?);
        let x2 = b.r(Mul, &[x, x])?;
        let x3 = b.r(Mul, &[x2, x])?;
        let t1 = b.r(Mul, &[r2, x3])?;
        let xy = b.r(Mul, &[x, y])?;
        let t2 = b.r(Mul, &[r3, xy])?;
        let y2 = b.r(Mul, &[y, y])?;
        let y2z = b.r(Mul, &[y2, z])?;
        let z2 = b.r(Mul, &[z, z])?;
        let n1 = b.r(Sub, &[t1, t2])?;
        let n2 = b.r(Add, &[n1, y2z])?;
        let num = b.r(Sub, &[n2, z2])?;
        let d1 = b.r(Add, &[r1, x2])?;
        let den = b.r(Add, &[d1, z2])?;
        b.r(Div, &[num, den])?
    };
    mb.set_region_results(br, &[q])?;
    mb.set_entry(fid);
    let m_rat = mb.finish();

    let mut arena = SymArena::new();
    let bundle = from_zir_region(&m_rat, br, &mut arena)?;
    let bud = WorkBudget::new(200_000);
    let mut sym_d1 = Vec::with_capacity(3);
    let mut sym_d2: [[Option<(SymId, JitModule)>; 3]; 3] =
        std::array::from_fn(|_| std::array::from_fn(|_| None));
    for i in 0..3u32 {
        let di = derivative(&mut arena, bundle.expr, i, AlgebraLaws::StrictIeee, bud)?;
        let nm1 = interner.intern(&format!("sd1_{i}"));
        let zm1 = to_zir_region(&arena, di.expr, &bundle.assumptions, nm1, sp)?;
        sym_d1.push((nm1, compile_jit(&zm1, atoms)?));
        for j in 0..3u32 {
            let dij = derivative(&mut arena, di.expr, j, AlgebraLaws::StrictIeee, bud)?;
            let nm2 = interner.intern(&format!("sd2_{i}_{j}"));
            let zm2 = to_zir_region(&arena, dij.expr, &bundle.assumptions, nm2, sp)?;
            sym_d2[i as usize][j as usize] = Some((nm2, compile_jit(&zm2, atoms)?));
        }
    }

    let j_jvp = compile_jit(
        &jvp_module(&m_rat, &JvpConfig::strict_ieee(nd))?.module,
        atoms,
    )?;
    let vcfg = VjpConfig::strict_ieee(nd);
    let j_grad = jit_grad(&m_rat, fid, &vcfg, atoms)?;
    let j_vjp = compile_jit(&vjp_function(&m_rat, fid, &vcfg)?.module, atoms)?;
    let (h_sym, j_hvp) = jit_hvp(&m_rat, fid, &HvpConfig::strict_ieee(nd), atoms)?;

    let mk_r = |n: i64, d: i64| -> Result<Value, Box<dyn Error>> {
        Ok(Value::Rat(Rat::new(Int::from(n), Int::from(d))?))
    };
    let (r0, r1v) = (Value::Rat(Rat::zero()), Value::Rat(Rat::one()));
    let pts = [
        [mk_r(1, 2)?, mk_r(-3, 4)?, mk_r(2, 3)?],
        [mk_r(-2, 5)?, mk_r(3, 2)?, mk_r(-1, 3)?],
    ];
    let basis = [
        [r1v.clone(), r0.clone(), r0.clone()],
        [r0.clone(), r1v.clone(), r0.clone()],
        [r0.clone(), r0, r1v.clone()],
    ];
    for xyz in pts {
        let s1: Vec<Value> = sym_d1
            .iter()
            .map(|(nm, j)| call_jit(j, *nm, &xyz))
            .collect::<Result<_, _>>()?;
        assert_eq!(call_jit(&j_grad, f_sym, &xyz)?, Value::Tuple(s1.clone()));
        let mut vargs = xyz.to_vec();
        vargs.push(r1v.clone());
        let v_out = call_jit(&j_vjp, f_sym, &vargs)?;
        let vp = tup(&v_out)?;
        assert_eq!(vp[1], Value::Tuple(s1.clone()));
        for (i, bv) in basis.iter().enumerate() {
            let jargs: Vec<Value> = xyz.iter().chain(bv.iter()).cloned().collect();
            let j_out = call_jit(&j_jvp, f_sym, &jargs)?;
            let jp = tup(&j_out)?;
            assert_eq!((&jp[0], &jp[1]), (&vp[0], &s1[i]));
            let h_out = call_jit(&j_hvp, h_sym, &jargs)?;
            let h_col = tup(&h_out)?;
            for j in 0..3 {
                let (n_ij, j_ij) = sym_d2[j][i].as_ref().ok_or("d2")?;
                let (n_ji, j_ji) = sym_d2[i][j].as_ref().ok_or("d2")?;
                let (s_ij, s_ji) = (call_jit(j_ij, *n_ij, &xyz)?, call_jit(j_ji, *n_ji, &xyz)?);
                assert_eq!(s_ij, s_ji);
                assert_eq!(h_col[j], s_ij);
            }
        }
    }
    Ok(())
}

#[test]
fn transpose_identity_across_aggregates_closures_gamma_and_theta() -> TestRes {
    use PrimOp::{
        Add, ArrayConcat, ArrayGet, ArrayPush, ArraySet, ArraySlice, Gt, Lt, Mul, RecordGet,
        TupleMake,
    };
    use ZirType::{Bool, F64, Int as Zi};
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let (kw, kb) = (interner.intern("w"), interner.intern("b"));
    let arr_ty = ZirType::Array(Box::new(F64));
    let rec_ty = ZirType::Record(vec![(kb, F64), (kw, F64)]);
    let fn_ty = ZirType::Function {
        params: vec![F64],
        results: vec![F64],
    };

    let f_sym = interner.intern("rich_pipe");
    let mut mb = ModuleBuilder::new();
    let (fid, br, p) = mb.begin_function(f_sym, &ps(&[arr_ty.clone(), rec_ty, F64]), true, sp)?;
    let (lb, lp) = mb.create_region(RegionKind::Lambda, &ps(&[F64, F64]))?;
    let lsum = {
        let mut b = B(&mut mb, lb, sp);
        let sq = b.f(Mul, &[lp[0], lp[0]])?;
        b.f(Add, &[sq, lp[1]])?
    };
    mb.set_region_results(lb, &[lsum])?;
    let (gf, gfp) = mb.create_region(RegionKind::GammaBranch, &ps(&[F64, F64]))?;
    let gfm = B(&mut mb, gf, sp).f(Add, &[gfp[0], gfp[1]])?;
    mb.set_region_results(gf, &[gfm])?;
    let (gt, gtp) = mb.create_region(RegionKind::GammaBranch, &ps(&[F64, F64]))?;
    let gtm = B(&mut mb, gt, sp).f(Mul, &[gtp[0], gtp[1]])?;
    mb.set_region_results(gt, &[gtm])?;
    let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &ps(&[Zi, F64, F64]))?;
    {
        let mut t = B(&mut mb, tb, sp);
        let (ti1, ti3, c08) = (t.ci(1)?, t.ci(3)?, t.cf(0.8)?);
        let p08 = t.f(Mul, &[tp[1], c08])?;
        let a2 = t.f(Add, &[p08, tp[2]])?;
        let ni = t.p(Add, &[tp[0], ti1], Zi)?;
        let tc = t.p(Lt, &[ni, ti3], Bool)?;
        t.0.set_region_results(tb, &[tc, ni, a2, tp[2]])?;
    }
    let out_tup = {
        let mut b = B(&mut mb, br, sp);
        let (i0, i1, i3) = (b.ci(0)?, b.ci(1)?, b.ci(3)?);
        let (w, bias) = (b.f(RecordGet(kw), &[p[1]])?, b.f(RecordGet(kb), &[p[1]])?);
        let x0 = b.f(ArrayGet, &[p[0], i0])?;
        let pushed = b.p(ArrayPush, &[p[0], p[2]], arr_ty.clone())?;
        let updated = b.p(ArraySet, &[pushed, i1, w], arr_ty.clone())?;
        let cat = b.p(ArrayConcat, &[updated, p[0]], arr_ty.clone())?;
        let sl = b.p(ArraySlice, &[cat, i1, i3], arr_ty)?;
        let (sl0, sl1) = (b.f(ArrayGet, &[sl, i0])?, b.f(ArrayGet, &[sl, i1])?);
        let (_, lam) =
            b.0.emit_lambda(br, lb, 1, 1, &[bias], EdgeFact::typed(fn_ty), sp)?;
        let lo =
            b.0.emit_apply(br, ApplyTarget::Indirect, &[lam, sl0], &efs(&[F64]), sp)?
                .1[0];
        let cmp = b.p(Gt, &[x0, sl1], Bool)?;
        let go =
            b.0.emit_gamma(br, cmp, &[lo, sl1], &[gf, gt], &efs(&[F64]), sp)?
                .1[0];
        let sx0 = b.f(Mul, &[p[2], x0])?;
        let tho =
            b.0.emit_theta(br, tb, &[i0, go, sx0], &efs(&[Zi, F64, F64]), sp)?
                .1;
        b.p(TupleMake, &[tho[1], lo], ZirType::Tuple(vec![F64, F64]))?
    };
    mb.set_region_results(br, &[out_tup])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let j_jvp = compile_jit(&jvp_module(&m, &JvpConfig::strict_ieee(nd))?.module, atoms)?;
    let j_vjp = compile_jit(&vjp_module(&m, &VjpConfig::strict_ieee(nd))?.module, atoms)?;
    let mk_arr = |ctx: &mut RtContext, xs: &[f64]| -> Res<OwnedWord> {
        let es: Vec<_> = xs.iter().map(|&x| OwnedWord::f64(x)).collect();
        let rs: Vec<&_> = es.iter().collect();
        let a = ctx.heap.alloc_array_owned(&rs)?;
        for e in es {
            ctx.heap.release(e)?;
        }
        Ok(a)
    };
    let mk_rec = |ctx: &mut RtContext, a, b| {
        let m = BTreeMap::from([(kb, f64v(a)), (kw, f64v(b))]);
        kernel_to_word(ctx, &Value::Record(m))
    };
    let (xs, vs) = ([1.5, -0.7, 2.2], [0.4, -0.9, 0.3]);
    let (rb, rw, s, vb, vw, vs_s, u0, u1) = (0.6, 1.8, -1.1, -0.5, 0.7, 1.2, 1.3, -0.8);
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (rx, rv) = (mk_rec(&mut ctx, rb, rw)?, mk_rec(&mut ctx, vb, vw)?);
    let (ax, sx_w) = (mk_arr(&mut ctx, &xs)?, OwnedWord::f64(s));
    let (av, sv_w) = (mk_arr(&mut ctx, &vs)?, OwnedWord::f64(vs_s));
    let j_out = j_jvp.call_by_name_owned(f_sym, &mut ctx, &[&ax, &rx, &sx_w, &av, &rv, &sv_w])?;
    let j_val = word_to_kernel(&ctx, j_out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(j_out)?;
    let utup = kernel_to_word(&mut ctx, &Value::Tuple(vec![f64v(u0), f64v(u1)]))?;
    let v_out = j_vjp.call_by_name_owned(f_sym, &mut ctx, &[&ax, &rx, &sx_w, &utup])?;
    let v_val = word_to_kernel(&ctx, v_out.as_ref(&ctx.heap)?)?;
    for w in [v_out, utup, ax, rx, sx_w, av, rv, sv_w] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let (jp, vp) = (tup(&j_val)?, tup(&v_val)?);
    assert_eq!(jp[0], vp[0]);
    let dy = as_f64_vec(&jp[1])?;
    let lhs = u0 * dy[0] + u1 * dy[1];
    let dx_all = tup(&vp[1])?;
    let d_xs = as_f64_vec(&dx_all[0])?;
    let Value::Record(d_rec) = &dx_all[1] else {
        return Err("drec".into());
    };
    let rhs = d_xs.iter().zip(vs.iter()).map(|(a, b)| a * b).sum::<f64>()
        + as_f64(d_rec.get(&kb).ok_or("db")?)? * vb
        + as_f64(d_rec.get(&kw).ok_or("dw")?)? * vw
        + as_f64(&dx_all[2])? * vs_s;
    assert!((lhs - rhs).abs() < 1e-11, "transpose: {lhs} vs {rhs}");
    Ok(())
}

#[test]
fn kink_parity_dead_kink_elision_and_checkpointing_linear_revolve_online_parity() -> TestRes {
    use PrimOp::{Abs, Add, Lt, Mul};
    use ZirType::{Bool, F64, Int as Zi};
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");

    let mut kb = ModuleBuilder::new();
    let math = add_elem_math(&mut kb, &mut interner, sp)?;
    let (k_sym, d_sym) = (interner.intern("kink_live"), interner.intern("kink_dead"));
    let (kf, kr, kp) = kb.begin_function(k_sym, &ps(&[F64, F64]), true, sp)?;
    let ks = {
        let mut b = B(&mut kb, kr, sp);
        let (a0, mn, mx) = (
            b.f(Abs, &[kp[0]])?,
            b.call(math.min, &[kp[0], kp[1]])?,
            b.call(math.max, &[kp[0], kp[1]])?,
        );
        let s1 = b.f(Add, &[a0, mn])?;
        b.f(Add, &[s1, mx])?
    };
    kb.set_region_results(kr, &[ks])?;
    let (df, dr, dp) = kb.begin_function(d_sym, &ps(&[F64, F64]), true, sp)?;
    {
        let mut b = B(&mut kb, dr, sp);
        let _ = (
            b.f(Abs, &[dp[0]])?,
            b.call(math.min, &[dp[0], dp[0]])?,
            b.call(math.max, &[dp[0], dp[0]])?,
        );
    }
    kb.set_region_results(dr, &[dp[1]])?;
    kb.set_entry(kf);
    let mk = kb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let jcfg = JvpConfig::strict_ieee(nd).with_math(math.catalog.clone());
    let vcfg = VjpConfig::strict_ieee(nd).with_math(math.catalog);
    let j_kjvp = compile_jit(&jvp_module(&mk, &jcfg)?.module, atoms)?;
    let j_kvjp = compile_jit(&vjp_module(&mk, &vcfg)?.module, atoms)?;
    let j_dgrad = jit_grad(&mk, df, &vcfg, atoms)?;
    let is_nd = |v: &Value| matches!(v, Value::Atom { name, .. } if *name == nd);
    for &(x0, y0) in &[(0.0, 2.0), (-0.0, 2.0), (2.0, 2.0)] {
        let jv = call_jit(&j_kjvp, k_sym, &[f64v(x0), f64v(y0), f64v(1.0), f64v(0.0)])?;
        assert!(is_nd(&tup(&jv)?[1]));
        let vv = call_jit(&j_kvjp, k_sym, &[f64v(x0), f64v(y0), f64v(1.0)])?;
        assert!(is_nd(&tup(&tup(&vv)?[1])?[0]));
    }
    let dj = call_jit(
        &j_kjvp,
        d_sym,
        &[f64v(0.0), f64v(5.0), f64v(1.0), f64v(0.0)],
    )?;
    assert_eq!(as_f64_vec(&dj)?[1], 0.0);
    assert_eq!(
        as_f64_vec(&call_jit(&j_dgrad, d_sym, &[f64v(0.0), f64v(5.0)])?)?,
        vec![0.0, 1.0]
    );

    // Nonlinear Theta: LinearTape == Revolve(step_hint) == Online(None) for c in {2, 4, 8} on grad & hvp
    let l_sym = interner.intern("nonlin_theta");
    let mut lb = ModuleBuilder::new();
    let (lf, lr, lp) = lb.begin_function(l_sym, &ps(&[F64, Zi]), true, sp)?;
    let (tb, tp) = lb.create_region(RegionKind::ThetaBody, &ps(&[Zi, Zi, F64]))?;
    {
        let mut t = B(&mut lb, tb, sp);
        let (tk1, c09, c005, c01) = (t.ci(1)?, t.cf(0.9)?, t.cf(0.05)?, t.cf(0.1)?);
        let x2 = t.f(Mul, &[tp[2], tp[2]])?;
        let (p1, p2) = (t.f(Mul, &[c09, tp[2]])?, t.f(Mul, &[c005, x2])?);
        let sa = t.f(Add, &[p1, p2])?;
        let nx = t.f(Add, &[sa, c01])?;
        let ni = t.p(Add, &[tp[0], tk1], Zi)?;
        let cont = t.p(Lt, &[ni, tp[1]], Bool)?;
        t.0.set_region_results(tb, &[cont, ni, tp[1], nx])?;
    }
    let to = {
        let mut b = B(&mut lb, lr, sp);
        let z0 = b.ci(0)?;
        b.0.emit_theta(lr, tb, &[z0, lp[1], lp[0]], &efs(&[Zi, Zi, F64]), sp)?
            .1
    };
    lb.set_region_results(lr, &[to[2]])?;
    lb.set_entry(lf);
    let ml = lb.finish();
    let atoms_l = AtomTable::from_interner(&mut interner);

    let j_glin = jit_grad(&ml, lf, &VjpConfig::strict_ieee(nd), atoms_l)?;
    let (hlin_sym, j_hlin) = jit_hvp(&ml, lf, &HvpConfig::strict_ieee(nd), atoms_l)?;
    for &cap in &[2usize, 4, 8] {
        let ckpt = |step_hint| VjpTapePolicy::Checkpointed {
            max_slots: cap,
            step_hint,
        };
        let j_gon = jit_grad(
            &ml,
            lf,
            &VjpConfig::strict_ieee(nd).with_tape_policy(ckpt(None)),
            atoms_l,
        )?;
        let (hon_sym, j_hon) = jit_hvp(
            &ml,
            lf,
            &HvpConfig::strict_ieee(nd).with_tape_policy(ckpt(None)),
            atoms_l,
        )?;
        for &steps in &[1i64, 7, 19, 32] {
            let hp = ckpt(Some(steps as usize));
            let j_gh = jit_grad(
                &ml,
                lf,
                &VjpConfig::strict_ieee(nd).with_tape_policy(hp),
                atoms_l,
            )?;
            let (hh_sym, j_hh) = jit_hvp(
                &ml,
                lf,
                &HvpConfig::strict_ieee(nd).with_tape_policy(hp),
                atoms_l,
            )?;
            let ag = [f64v(0.8), Value::Int(Int::from(steps))];
            let g_lin = call_jit(&j_glin, l_sym, &ag)?;
            assert_eq!(g_lin, call_jit(&j_gh, l_sym, &ag)?);
            assert_eq!(g_lin, call_jit(&j_gon, l_sym, &ag)?);
            let ah = [
                f64v(0.8),
                Value::Int(Int::from(steps)),
                f64v(1.0),
                Value::Unit,
            ];
            let h_lin = call_jit(&j_hlin, hlin_sym, &ah)?;
            assert_eq!(h_lin, call_jit(&j_hh, hh_sym, &ah)?);
            assert_eq!(h_lin, call_jit(&j_hon, hon_sym, &ah)?);
        }
    }
    Ok(())
}

#[test]
fn four_way_execution_tier_parity_jvp_vjp_hvp_and_symbolic() -> TestRes {
    use PrimOp::{Abs, Add, Mul};
    use ZirType::F64;
    let mut interner = Interner::new();
    let mut sources = SourceMap::new();
    let src_txt = "fn f(x, y) { x^2*y + 3*x + y^2 }\n".to_owned();
    let fid_src = sources.add_file("r6_ad.zed".to_owned(), src_txt)?;
    let sp = Span::new(fid_src, BytePos(0), BytePos(32));
    let nd = interner.intern("notDifferentiable");

    let mut mb = ModuleBuilder::new();
    let (f0, b0, p0) = mb.begin_function(interner.intern("poly_s"), &ps(&[F64, F64]), true, sp)?;
    let s2 = {
        let mut b = B(&mut mb, b0, sp);
        let (c3, x2, y2) = (
            b.cf(3.0)?,
            b.f(Mul, &[p0[0], p0[0]])?,
            b.f(Mul, &[p0[1], p0[1]])?,
        );
        let (t1, t2) = (b.f(Mul, &[x2, p0[1]])?, b.f(Mul, &[c3, p0[0]])?);
        let s1 = b.f(Add, &[t1, t2])?;
        b.f(Add, &[s1, y2])?
    };
    mb.set_region_results(b0, &[s2])?;
    let (f1, b1, p1) = mb.begin_function(interner.intern("kink_a"), &ps(&[F64]), false, sp)?;
    let ax = B(&mut mb, b1, sp).f(Abs, &[p1[0]])?;
    mb.set_region_results(b1, &[ax])?;
    mb.set_entry(f0);
    let src_mod = mb.finish();

    let pair2 = ZirType::Tuple(vec![F64, F64]);
    let a4 = [(3.0, F64), (2.0, F64), (1.0, F64), (-0.5, F64)];
    let jvp_res = jvp_function(&src_mod, f0, &JvpConfig::strict_ieee(nd))?;
    let vjp_res = vjp_module(&src_mod, &VjpConfig::strict_ieee(nd))?;
    let hvp_res = hvp_function(&src_mod, f0, &HvpConfig::strict_ieee(nd))?;
    let mut arena = SymArena::new();
    let bundle = from_zir_region(&src_mod, b0, &mut arena)?;
    let bud = WorkBudget::new(50_000);
    let df_dx = derivative(&mut arena, bundle.expr, 0, AlgebraLaws::StrictIeee, bud)?;
    let sym_nm = interner.intern("sym_dx");
    let sym_mod = to_zir_region(&arena, df_dx.expr, &bundle.assumptions, sym_nm, sp)?;
    let main_sym = interner.intern("main");
    let kink_ty = ZirType::Union(vec![F64, ZirType::Atom(Some(nd))]);
    let w = |m, f, a: &[(f64, ZirType)], r| wrap_const_call(m, f, a, r, main_sym, sp);
    let jf = jvp_res.jvp_func_of(f0).ok_or("jvp")?;
    let vf = vjp_res.vjp_func_of(f1).ok_or("vjp")?;
    let jvp_w = w(&jvp_res.module, jf, &a4, pair2.clone())?;
    let vjp_w = w(
        &vjp_res.module,
        vf,
        &[(0.0, F64), (1.0, kink_ty.clone())],
        ZirType::Tuple(vec![F64, kink_ty]),
    )?;
    let hvp_w = w(&hvp_res.module, hvp_res.hvp_func, &a4, pair2)?;
    let sym_w = w(
        &sym_mod,
        sym_mod.entry.ok_or("sym")?,
        &[(3.0, F64), (2.0, F64)],
        F64,
    )?;

    use zed_kernel::{Prim, Term, TermArena, TermId};
    struct K(TermArena);
    impl K {
        fn f(&mut self, v: f64) -> TermId {
            self.0.alloc(Term::Lit(f64v(v)))
        }
        fn b(&mut self, prim: Prim, l: TermId, r: TermId) -> TermId {
            self.0.alloc(Term::Prim {
                prim,
                args: vec![l, r],
            })
        }
        fn a(&mut self, l: TermId, r: TermId) -> TermId {
            self.b(Prim::Add, l, r)
        }
        fn m(&mut self, l: TermId, r: TermId) -> TermId {
            self.b(Prim::Mul, l, r)
        }
        fn dot(&mut self, a: TermId, b: TermId, c: TermId, d: TermId) -> TermId {
            let (p, q) = (self.m(a, b), self.m(c, d));
            self.a(p, q)
        }
        fn p(&mut self, a: TermId, b: TermId) -> TermId {
            self.0.alloc(Term::Tuple(vec![a, b]))
        }
    }
    let mut k = K(TermArena::new());
    let (kx, ky, kdx, kdy) = (k.f(3.0), k.f(2.0), k.f(1.0), k.f(-0.5));
    let (k0, k2, k3) = (k.f(0.0), k.f(2.0), k.f(3.0));
    let (kx2, ky2, k2x, k2y) = (k.m(kx, kx), k.m(ky, ky), k.m(k2, kx), k.m(k2, ky));
    let (k_y1, t2xy) = (k.dot(kx2, ky, k3, kx), k.m(k2x, ky));
    let (k_y, k_dfx, k_dfy) = (k.a(k_y1, ky2), k.a(t2xy, k3), k.a(kx2, k2y));
    let k_dy = k.dot(k_dfx, kdx, k_dfy, kdy);
    let (k_hx, k_hy) = (k.dot(k2y, kdx, k2x, kdy), k.dot(k2x, kdx, k2, kdy));
    let (k_jvp_t, k_hvp_t) = (k.p(k_y, k_dy), k.p(k_hx, k_hy));
    let k_eq0 = k.b(Prim::Eq, k0, k0);
    let k_nd = k.0.alloc(Term::Atom {
        name: nd,
        payload: vec![],
    });
    let k_vg = k.0.alloc(Term::If {
        cond: k_eq0,
        then_br: k_nd,
        else_br: kdx,
    });
    let k_vjp_t = k.p(k0, k_vg);
    let mut kenv = BTreeMap::new();
    let ka = BuiltinAtoms::from_interner(&mut interner);
    let mut ev = |t| zed_kernel::eval(&k.0, t, &mut kenv, ka);
    let cases = [
        ("jvp", jvp_w, ev(k_jvp_t)?),
        ("vjp_kink", vjp_w, ev(k_vjp_t)?),
        ("hvp", hvp_w, ev(k_hvp_t)?),
        ("symbolic", sym_w, ev(k_dfx)?),
    ];
    let atoms = AtomTable::from_interner(&mut interner);
    for (tag, wm, kv) in &cases {
        verify_four_way(tag, wm, kv, atoms, &sources, &interner)?;
    }
    Ok(())
}

fn verify_four_way(
    tag: &str,
    wrapped: &ZirModule,
    expected_kernel: &Value,
    atoms: AtomTable,
    sources: &SourceMap,
    interner: &Interner,
) -> TestRes {
    let run_j = |j: &JitModule| -> Res<String> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let w = j.call_entry_owned(&mut ctx)?;
        let s = format_word_canonical(&ctx, w.as_ref(&ctx.heap)?);
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(s)
    };
    let mut k_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_w = kernel_to_word(&mut k_ctx, expected_kernel)?;
    let k_can = format_word_canonical(&k_ctx, k_w.as_ref(&k_ctx.heap)?);
    k_ctx.heap.release(k_w)?;
    assert_eq!(k_ctx.heap.live_objects(), 0);

    let pre = run_j(&compile_jit(wrapped, atoms)?)?;
    let r = build_residual_zir(wrapped, &FastHashMap::default(), interner)?;
    let post = run_j(&JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        jcfg(atoms),
    )?)?;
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
        module_name: format!("r6_ad_v_{tag}"),
    };
    let obj = emit_module_object(
        &r.residual_module,
        &r.residual_rc_plan,
        Some(sources),
        Some(interner),
        &aot_cfg,
    )?;
    assert!(!inspect_dwarf5_lines(&obj.bytes)?.is_empty());
    let tmp = TempDirGuard::new(tag)?;
    let linked = link_executable(&obj, &LinkConfig::new(tmp.0.join(format!("r6_ad_{tag}"))))?;
    assert!(linked.stripped && linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    check_standalone_elf(
        &fs::read(&linked.path)?,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    let aot = String::from_utf8(run.stdout)?.trim().to_owned();
    assert_eq!((&k_can, &pre, &post), (&pre, &post, &aot), "{tag} parity");
    eprintln!(
        "[R6-02b/ad-verify:{tag}] 4-way OK ({aot}), AOT ELF = {} B ({:.1} KiB), 0 compiler syms, live=0",
        linked.size_bytes,
        linked.size_bytes as f64 / 1024.0
    );
    Ok(())
}

fn wrap_const_call(
    base: &ZirModule,
    target: FuncId,
    args: &[(f64, ZirType)],
    ret_ty: ZirType,
    main_sym: SymId,
    sp: Span,
) -> Res<ZirModule> {
    use zed_zir::{FuncDef, IdSpan, Node, NodeId, NodeKind, Region, ValueDef, ValueOrigin};
    let mut m = base.clone();
    let empty = Region {
        kind: RegionKind::Function,
        params: vec![],
        nodes: vec![],
        results: vec![],
    };
    let rid = m.regions.try_push(empty)?;
    let push = |m: &mut ZirModule, kind: NodeKind, ins: &[ValueId], ty: ZirType| -> RVal {
        let in_s = u32::try_from(m.value_pool.len())?;
        let nid = NodeId(u32::try_from(m.nodes.len())?);
        m.value_pool.extend_from_slice(ins);
        let origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
        let vid = m.values.try_push(ValueDef {
            region: rid,
            origin,
            name: None,
        })?;
        m.edge_facts.push(EdgeFact::typed(ty));
        let out_s = u32::try_from(m.value_pool.len())?;
        m.value_pool.push(vid);
        let inputs = IdSpan::new(in_s, u32::try_from(ins.len())?);
        let outputs = IdSpan::new(out_s, 1);
        let n = m.nodes.try_push(Node {
            region: rid,
            kind,
            inputs,
            outputs,
        })?;
        m.node_spans.push(sp);
        if let Some(reg) = m.regions.get_mut(rid) {
            reg.nodes.push(n);
        }
        Ok(vid)
    };
    let mut vals = Vec::with_capacity(args.len());
    for (v, ty) in args {
        let cid = m.consts.try_push(ConstVal::F64(CanonF64::new(*v)))?;
        vals.push(push(&mut m, NodeKind::Const(cid), &[], ty.clone())?);
    }
    let app = NodeKind::Apply {
        target: ApplyTarget::Direct(target),
    };
    let res = push(&mut m, app, &vals, ret_ty)?;
    if let Some(reg) = m.regions.get_mut(rid) {
        reg.results.push(res);
    }
    let f = FuncDef {
        name: main_sym,
        body: rid,
        span: sp,
        exported: true,
    };
    m.entry = Some(m.funcs.try_push(f)?);
    validate_module(&m)?;
    Ok(m)
}
