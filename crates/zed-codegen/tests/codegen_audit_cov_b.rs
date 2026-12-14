//! Targeted coverage closure for `ssa_flat_else.rs` (`>= 96%` R, `100%` F,
//! `>= 97%` L) plus 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` leaks).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitArg, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-cg-cov-b-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn emit_else_bytes_get(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    oob: SymId,
    sp: Span,
) -> Result<SymId, Box<dyn Error>> {
    let sym = interner.intern("bget_else");
    let res_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(oob))]));
    let (_, r, ps) = b.begin_function(
        sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
            ParamSpec::new(bounded(0, 100)),
        ],
        true,
        sp,
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, g) = b.emit_prim(eb, PrimOp::BytesGet, &[ps[0], ps[1]], res_f, sp)?;
    b.set_region_results(eb, &[g])?;
    let (ha, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    let (_, neg1) = b.emit_const(ha, ConstVal::Int(Int::from(-1)), bounded(-1, -1), sp)?;
    b.set_region_results(ha, &[neg1])?;
    let (_, merged) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        &[bounded(-1, 255)],
        sp,
    )?;
    b.set_region_results(r, &[merged[0]])?;
    Ok(sym)
}

fn emit_else_boxed_set(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    oob: SymId,
    sp: Span,
) -> Result<SymId, Box<dyn Error>> {
    let sym = interner.intern("set_str_else");
    let arr_t = ZirType::Array(Box::new(ZirType::Str));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));
    let (_, r, ps) = b.begin_function(
        sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bounded(0, 10)),
            ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ],
        true,
        sp,
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s_out) = b.emit_prim(eb, PrimOp::ArraySet, &[ps[0], ps[1], ps[2]], set_f, sp)?;
    b.set_region_results(eb, &[s_out])?;
    let (ha, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    b.set_region_results(ha, &[ps[0]])?;
    let (_, merged) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        &[arr_f],
        sp,
    )?;
    b.set_region_results(r, &[merged[0]])?;
    Ok(sym)
}

fn emit_else_fallbacks(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    oob: SymId,
    sp: Span,
) -> TestRes {
    let idx_f = bounded(0, 10);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let bool_u = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Bool,
        ZirType::Atom(Some(oob)),
    ]));
    let sym_b = interner.intern("get_bool_else");
    let (_, rb, pb) = b.begin_function(
        sym_b,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))),
            ParamSpec::new(idx_f.clone()),
        ],
        true,
        sp,
    )?;
    let (ebb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, gb) = b.emit_prim(ebb, PrimOp::ArrayGet, &[pb[0], pb[1]], bool_u, sp)?;
    b.set_region_results(ebb, &[gb])?;
    let (hab, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    let (_, cf) = b.emit_const(hab, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(hab, &[cf])?;
    let (_, mb) = b.emit_else_handle(
        rb,
        ebb,
        &[ElseArm {
            atom: oob,
            handler: hab,
        }],
        None,
        &[],
        &[bool_f],
        sp,
    )?;
    b.set_region_results(rb, &[mb[0]])?;

    let sym_m = interner.intern("multi_out_else");
    let (_, rm, pm) = b.begin_function(sym_m, &[ParamSpec::new(idx_f.clone())], true, sp)?;
    let (ebm, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(ebm, &[pm[0], pm[0]])?;
    let (ham, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    b.set_region_results(ham, &[pm[0], pm[0]])?;
    let (_, mm) = b.emit_else_handle(
        rm,
        ebm,
        &[ElseArm {
            atom: oob,
            handler: ham,
        }],
        None,
        &[],
        &[idx_f.clone(), idx_f],
        sp,
    )?;
    b.set_region_results(rm, &[mm[0]])?;
    Ok(())
}

#[test]
fn ssa_flat_else_bytes_boxed_set_and_fallbacks_compile_and_run() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let sym_bget = emit_else_bytes_get(&mut b, &mut interner, oob, sp)?;
    let _sym_set = emit_else_boxed_set(&mut b, &mut interner, oob, sp)?;
    emit_else_fallbacks(&mut b, &mut interner, oob, sp)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;

    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let _obj = emit_module_object(
        &m,
        &rc,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
            emit_dwarf: false,
            emit_main: false,
            stack_limit: 256,
            ..AotConfig::default()
        },
    )?;

    let mut ctx = RtContext::default();
    let bs = ctx.heap.alloc_bytes_owned(b"Zed!")?;
    let i0 = OwnedWord::int(0);
    let i9 = OwnedWord::int(9);
    let r0 = jit.call_by_name_move(
        sym_bget,
        &mut ctx,
        &mut [JitArg::Borrow(&bs), JitArg::Borrow(&i0)],
    )?;
    assert_eq!(r0.as_int(), Some(i64::from(b'Z')));
    let r9 = jit.call_by_name_move(
        sym_bget,
        &mut ctx,
        &mut [JitArg::Borrow(&bs), JitArg::Borrow(&i9)],
    )?;
    assert_eq!(r9.as_int(), Some(-1));
    ctx.heap.release(r0)?;
    ctx.heap.release(r9)?;
    ctx.heap.release(bs)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn emit_select_gamma_variants(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    sp: Span,
) -> Result<(SymId, SymId), Box<dyn Error>> {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = bounded(-1000, 1000);

    // 1. Range check Gamma: x >= 0 && x < 10 -> hits try_emit_gamma_range_check.
    let sym_rng = interner.intern("in_range");
    let (_, rr, pr) = b.begin_function(sym_rng, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_, c0) = b.emit_const(rr, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, ge0) = b.emit_prim(rr, PrimOp::Ge, &[pr[0], c0], bool_f.clone(), sp)?;
    let (rf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf) = b.emit_const(rf, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(rf, &[cf])?;
    let (rt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c10) = b.emit_const(rt, ConstVal::Int(Int::from(10)), bounded(10, 10), sp)?;
    let (_, lt10) = b.emit_prim(rt, PrimOp::Lt, &[pr[0], c10], bool_f.clone(), sp)?;
    b.set_region_results(rt, &[lt10])?;
    let (_, g_rng) = b.emit_gamma(rr, ge0, &[], &[rf, rt], std::slice::from_ref(&bool_f), sp)?;
    b.set_region_results(rr, &[g_rng[0]])?;

    // 2. Const-folded prefix (1 + 2) + BitAnd prefix -> hits const_fold & BitAnd arms.
    let sym_cf = interner.intern("sel_const_fold");
    let (_, rcf, pcf) = b.begin_function(
        sym_cf,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k1) = b.emit_const(bf, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k2) = b.emit_const(bf, ConstVal::Int(Int::from(2)), bounded(2, 2), sp)?;
    let (_, k3) = b.emit_prim(bf, PrimOp::Add, &[k1, k2], bounded(3, 3), sp)?;
    b.set_region_results(bf, &[k3])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m7) = b.emit_const(bt, ConstVal::Int(Int::from(7)), bounded(7, 7), sp)?;
    let (_, masked) = b.emit_prim(bt, PrimOp::BitAnd, &[pcf[1], m7], bounded(0, 7), sp)?;
    b.set_region_results(bt, &[masked])?;
    let (_, g_cf) = b.emit_gamma(
        rcf,
        pcf[0],
        &[],
        &[bf, bt],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(rcf, &[g_cf[0]])?;

    emit_non_pure_and_f32_gamma(b, interner, sp)?;
    Ok((sym_rng, sym_cf))
}

fn emit_non_pure_and_f32_gamma(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    sp: Span,
) -> TestRes {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = bounded(-1000, 1000);
    let f32_f = EdgeFact::typed(ZirType::F32);
    // 3. Non-pure PrimOp (Div) + F32 select Gamma.
    let sym_div = interner.intern("sel_non_pure_and_f32");
    let (_, rd, pd) = b.begin_function(
        sym_div,
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bounded(1, 10)),
            ParamSpec::new(f32_f.clone()),
        ],
        true,
        sp,
    )?;
    let (df, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dv) = b.emit_prim(df, PrimOp::Div, &[pd[1], pd[2]], int_f.clone(), sp)?;
    b.set_region_results(df, &[dv])?;
    let (dt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(dt, &[pd[1]])?;
    let (_, g_div) = b.emit_gamma(rd, pd[0], &[], &[df, dt], &[int_f], sp)?;
    let (ff, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, f0) = b.emit_const(ff, ConstVal::F64(CanonF64::new(1.5)), f32_f.clone(), sp)?;
    b.set_region_results(ff, &[f0])?;
    let (ft, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ft, &[pd[3]])?;
    let (_, _g_f32) = b.emit_gamma(rd, pd[0], &[], &[ff, ft], &[f32_f], sp)?;
    b.set_region_results(rd, &[g_div[0]])?;
    Ok(())
}

#[test]
fn ssa_flat_else_select_gamma_and_licm_coverage() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (sym_rng, sym_cf) = emit_select_gamma_variants(&mut b, &mut interner, sp)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let x5 = OwnedWord::int(5);
    let x12 = OwnedWord::int(12);
    let b_false = OwnedWord::bool(false);
    let b_true = OwnedWord::bool(true);
    let r5 = jit.call_by_name_move(sym_rng, &mut ctx, &mut [JitArg::Borrow(&x5)])?;
    assert_eq!(r5.as_bool(), Some(true));
    let r12 = jit.call_by_name_move(sym_rng, &mut ctx, &mut [JitArg::Borrow(&x12)])?;
    assert_eq!(r12.as_bool(), Some(false));
    let rcf = jit.call_by_name_move(
        sym_cf,
        &mut ctx,
        &mut [JitArg::Borrow(&b_false), JitArg::Borrow(&x12)],
    )?;
    assert_eq!(rcf.as_int(), Some(3));
    let rbt = jit.call_by_name_move(
        sym_cf,
        &mut ctx,
        &mut [JitArg::Borrow(&b_true), JitArg::Borrow(&x12)],
    )?;
    assert_eq!(rbt.as_int(), Some(4));
    ctx.heap.release(r5)?;
    ctx.heap.release(r12)?;
    ctx.heap.release(rcf)?;
    ctx.heap.release(rbt)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_elf_size() -> TestRes {
    let src = r#"
in_range(x: int) -> bool = x >= 0 && x < 10;

sum_arr(a: [int], i: int, n: int, s: int) -> int =
    if i >= n { s } else {
        v = a[i] else #outOfBounds -> 0;
        add = if in_range(i) { v } else { 0 };
        sum_arr(a, i + 1, n, s + add)
    };

main() -> int = {
    a = [3, 7, 11, 19, 23];
    sum_arr(a, 0, a.len(), 0)
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("parity4.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");

    // 1. zed-kernel oracle
    let expected = 63i64;
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(k_val, zed_kernel::Value::Int(Int::from(expected)));

    // 2. Pre-PE JIT + 3. Post-PE JIT
    for (opt_level, enable_proof_opts) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                opt_level,
                enable_proof_opts,
                atoms,
            },
        )?;
        let mut ctx = RtContext::new(256);
        let w = jit.call_by_name_move(main_sym, &mut ctx, &mut [])?;
        assert_eq!(w.as_int(), Some(expected));
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 4. Stripped AOT ELF (< 1 MB, 0 compiler symbols)
    let tmp = TempDirGuard::new("parity4")?;
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
            emit_dwarf: false,
            emit_main: true,
            stack_limit: 256,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(tmp.0.join("parity4"));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    assert!(elf_bytes.len() < 1_000_000, "ELF={}", elf_bytes.len());
    let elf_str = String::from_utf8_lossy(&elf_bytes);
    for forbidden in ["zed_parse", "zed_check", "cranelift_codegen"] {
        assert!(!elf_str.contains(forbidden), "leaked `{forbidden}`");
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "int:63");
    Ok(())
}
