//! Adversarial soundness and `@cryptosafe` constant-time regression tests for
//! `zed-codegen` (`CG-1`, `CG-2`, `CG-3`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel, ValRepr,
    analyze_module_opts, dump_module_clif, emit_module_object, link_executable,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{CANON_NAN_BITS, MainLimits, OwnedWord, PortCaps, RtContext, tag};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, apply_alias_facts, plan_module_rc, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn tree_union_ty(sentinel: SymId) -> ZirType {
    ZirType::Union(vec![
        ZirType::Atom(Some(sentinel)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ])
}

/// Regression test for `CG-1`: in a `@cryptosafe` function, two adjacent 2-branch
/// `Gamma` nodes testing the same `Bool` selector MUST lower to branchless `select`
/// (`cmov`/`csel`) rather than being fused into a secret-dependent `brif` by
/// `try_emit_fused_same_cond_gammas`.
#[test]
fn cryptosafe_adjacent_same_cond_gammas_do_not_emit_brif() -> Res {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Bool)],
    )?;
    let (_, c1) = mb.emit_const(rid, ConstVal::Int(Int::from(10)), iv_f(10, 10), sp())?;
    let (_, c2) = mb.emit_const(rid, ConstVal::Int(Int::from(20)), iv_f(20, 20), sp())?;
    let (_, c3) = mb.emit_const(rid, ConstVal::Int(Int::from(30)), iv_f(30, 30), sp())?;
    let (_, c4) = mb.emit_const(rid, ConstVal::Int(Int::from(40)), iv_f(40, 40), sp())?;

    let (f1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(f1, &[c1])?;
    let (t1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(t1, &[c2])?;
    let (_, g1) = mb.emit_gamma(rid, params[0], &[], &[f1, t1], &[iv_f(0, 100)], sp())?;

    let (f2, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(f2, &[c3])?;
    let (t2, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(t2, &[c4])?;
    let (_, g2) = mb.emit_gamma(rid, params[0], &[], &[f2, t2], &[iv_f(0, 100)], sp())?;

    let (_, sum) = mb.emit_prim(rid, PrimOp::Add, &[g1[0], g2[0]], iv_f(0, 200), sp())?;
    mb.set_region_results(rid, &[sum])?;
    let fid = mb.add_function(it.intern("ct_dual_select"), rid, true, sp())?;
    mb.set_entry(fid);
    let mut zir = mb.finish();
    zir.cryptosafe_funcs.push(fid);

    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        !clif.contains("brif "),
        "@cryptosafe function emitted secret-dependent brif via ssa_gamma_fuse:\n{clif}"
    );
    assert!(
        clif.contains("select "),
        "expected branchless select in @cryptosafe CLIF:\n{clif}"
    );

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        },
    )?;
    let mut rt = RtContext::default();
    let b_false = OwnedWord::bool(false);
    let b_true = OwnedWord::bool(true);
    let r_false = jit.call_func_owned(fid, &mut rt, &[&b_false])?;
    let r_true = jit.call_func_owned(fid, &mut rt, &[&b_true])?;
    assert_eq!(r_false.as_ref(&rt.heap)?.as_int(), Some(40));
    assert_eq!(r_true.as_ref(&rt.heap)?.as_int(), Some(60));
    rt.heap.release(r_false)?;
    rt.heap.release(r_true)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

/// Regression test for `CG-2a`: a trivial 2-branch `Gamma` returning
/// `ValRepr::NichedPtr(sentinel)` MUST preserve `SsaVal::NichedPtr(chosen, sentinel)`
/// rather than misclassifying it as `SsaVal::Atom(chosen)`.
#[test]
fn select_gamma_preserves_niched_ptr_repr() -> Res {
    let mut it = Interner::new();
    let _dummy = it.intern("dummy");
    let leaf = it.intern("leaf");
    let atoms = AtomTable::from_interner(&mut it);
    let tree_ty = tree_union_ty(leaf);

    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, tree_ty.clone()),
            ParamSpec::typed(None, tree_ty.clone()),
        ],
    )?;
    let (_, a_leaf) = mb.emit_const(
        rid,
        ConstVal::Atom(leaf),
        EdgeFact::typed(ZirType::Atom(Some(leaf))),
        sp(),
    )?;
    let (br_f, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(br_f, &[a_leaf])?;
    let (br_t, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(br_t, &[a_leaf])?;
    let (_, g_out) = mb.emit_gamma(
        rid,
        params[0],
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(tree_ty)],
        sp(),
    )?;
    let (_, is_leaf) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[g_out[0]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, _keep1) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[params[1]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, _keep2) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[params[2]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    mb.set_region_results(rid, &[is_leaf])?;
    let fid = mb.add_function(it.intern("sel_niched"), rid, true, sp())?;
    mb.set_entry(fid);
    let zir = mb.finish();

    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    assert!(
        matches!(opt.repr(g_out[0]), ValRepr::NichedPtr(_)),
        "expected NichedPtr repr for gamma output, got {:?}",
        opt.repr(g_out[0])
    );

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt = RtContext::default();
    let leaf_atom = OwnedWord::atom(leaf.0);
    let pair = rt.heap.alloc_tuple_owned(&[&leaf_atom, &leaf_atom])?;
    let b_false = OwnedWord::bool(false);
    let b_true = OwnedWord::bool(true);
    let r_false = jit.call_func_owned(fid, &mut rt, &[&b_false, &pair, &leaf_atom])?;
    let r_true = jit.call_func_owned(fid, &mut rt, &[&b_true, &pair, &leaf_atom])?;
    assert_eq!(
        r_false.as_ref(&rt.heap)?.as_bool(),
        Some(true),
        "expected #leaf (false branch) to be #leaf"
    );
    assert_eq!(
        r_true.as_ref(&rt.heap)?.as_bool(),
        Some(true),
        "expected #leaf to be #leaf"
    );
    rt.heap.release(r_false)?;
    rt.heap.release(r_true)?;
    rt.heap.release(pair)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

/// Regression test for `CG-2b`: a nested 2-branch `Gamma` returning
/// `ValRepr::NichedPtr(sentinel)` MUST NOT be misclassified as `SsaVal::F64(chosen)`
/// in `try_emit_nested_select_gamma` (which causes a Cranelift IR type mismatch).
#[test]
fn nested_select_gamma_preserves_niched_ptr_repr() -> Res {
    let mut it = Interner::new();
    let _dummy = it.intern("dummy");
    let leaf = it.intern("leaf");
    let atoms = AtomTable::from_interner(&mut it);
    let tree_ty = tree_union_ty(leaf);

    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, tree_ty.clone()),
            ParamSpec::typed(None, tree_ty.clone()),
        ],
    )?;
    let (_, a_leaf) = mb.emit_const(
        rid,
        ConstVal::Atom(leaf),
        EdgeFact::typed(ZirType::Atom(Some(leaf))),
        sp(),
    )?;
    let (outer_f, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (in_f, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(in_f, &[a_leaf])?;
    let (in_t, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(in_t, &[a_leaf])?;
    let (_, inner_g) = mb.emit_gamma(
        outer_f,
        params[1],
        &[],
        &[in_f, in_t],
        &[EdgeFact::typed(tree_ty.clone())],
        sp(),
    )?;
    mb.set_region_results(outer_f, &[inner_g[0]])?;

    let (outer_t, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(outer_t, &[a_leaf])?;

    let (_, g_out) = mb.emit_gamma(
        rid,
        params[0],
        &[],
        &[outer_f, outer_t],
        &[EdgeFact::typed(tree_ty)],
        sp(),
    )?;
    let (_, is_leaf) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[g_out[0]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, _keep1) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[params[2]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, _keep2) = mb.emit_prim(
        rid,
        PrimOp::AtomIs(leaf),
        &[params[3]],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    mb.set_region_results(rid, &[is_leaf])?;
    let fid = mb.add_function(it.intern("nested_sel_niched"), rid, true, sp())?;
    mb.set_entry(fid);
    let zir = mb.finish();

    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    assert!(matches!(opt.repr(g_out[0]), ValRepr::NichedPtr(_)));

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt = RtContext::default();
    let leaf_atom = OwnedWord::atom(leaf.0);
    let pair = rt.heap.alloc_tuple_owned(&[&leaf_atom, &leaf_atom])?;
    let b_false = OwnedWord::bool(false);
    let b_true = OwnedWord::bool(true);
    let r_ff = jit.call_func_owned(fid, &mut rt, &[&b_false, &b_false, &pair, &leaf_atom])?;
    let r_ft = jit.call_func_owned(fid, &mut rt, &[&b_false, &b_true, &pair, &leaf_atom])?;
    assert_eq!(r_ff.as_ref(&rt.heap)?.as_bool(), Some(true));
    assert_eq!(r_ft.as_ref(&rt.heap)?.as_bool(), Some(true));
    rt.heap.release(r_ff)?;
    rt.heap.release(r_ft)?;
    rt.heap.release(pair)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

/// Regression test for `CG-3`: `try_emit_inline_flat_seed_stores` MUST canonicalize
/// `f64` NaN values (such as `0.0 / 0.0`, which yields negative quiet NaN
/// `0xfff8_0000_0000_0000` on x86-64) to `CANON_NAN_BITS` (`0x7ff8_0000_0000_0000`)
/// before writing them into a preallocated `FlatF64` buffer.
#[test]
fn inline_flat_f64_seed_store_canonicalizes_nan_bits() -> Res {
    let mut it = Interner::new();
    let f_f64 = || EdgeFact::typed(ZirType::F64);
    let f_bool = || EdgeFact::typed(ZirType::Bool);
    let f_arr_f = || EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));

    let mut mb = ModuleBuilder::new();
    let (entry, pv) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(iv_f(1, 16)), ParamSpec::new(f_f64())],
    )?;
    let n = pv[0];
    let x = pv[1];
    let (_, c0) = mb.emit_const(entry, ConstVal::Int(Int::from(0)), iv_f(0, 0), sp())?;
    let (_, c1) = mb.emit_const(entry, ConstVal::Int(Int::from(1)), iv_f(1, 1), sp())?;
    let (_, cf1) = mb.emit_const(entry, ConstVal::F64(CanonF64::new(1.5)), f_f64(), sp())?;
    // Runtime `x / x`: when `x = 0.0`, x86-64 `divsd` produces `0xfff8_0000_0000_0000`.
    let (_, nan_val) = mb.emit_prim(entry, PrimOp::Div, &[x, x], f_f64(), sp())?;
    let (_, seed_f) = mb.emit_prim(entry, PrimOp::ArrayMake, &[nan_val], f_arr_f(), sp())?;

    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(iv_f(0, 32)), ParamSpec::new(f_arr_f())],
    )?;
    let (_, arr_next) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], cf1], f_arr_f(), sp())?;
    let (_, j_next) = mb.emit_prim(tb, PrimOp::Add, &[tp[0], c1], iv_f(0, 33), sp())?;
    let (_, cond) = mb.emit_prim(tb, PrimOp::Lt, &[j_next, n], f_bool(), sp())?;
    mb.set_region_results(tb, &[cond, j_next, arr_next])?;
    let (_, th) = mb.emit_theta(entry, tb, &[c0, seed_f], &[iv_f(0, 33), f_arr_f()], sp())?;

    let (_, elem0) = mb.emit_prim(
        entry,
        PrimOp::ArrayGet,
        &[th[1], c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    mb.set_region_results(entry, &[elem0])?;
    let fid = mb.add_function(it.intern("seed_nan_flat_f64"), entry, true, sp())?;
    mb.set_entry(fid);
    let mut zir = mb.finish();
    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    apply_alias_facts(&mut zir, &rc);

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        },
    )?;
    let mut rt = RtContext::default();
    let n_arg = OwnedWord::int(4);
    let x_arg = OwnedWord::f64(0.0);
    let out = jit.call_func_owned(fid, &mut rt, &[&n_arg, &x_arg])?;
    let raw = out.as_ref(&rt.heap)?.as_word();
    assert_eq!(raw.tag(), tag::F64);
    assert_eq!(
        raw.payload(),
        CANON_NAN_BITS,
        "FlatF64 inline seed store leaked non-canonical NaN bits: {:#018x} (expected {:#018x})",
        raw.payload(),
        CANON_NAN_BITS
    );
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

/// End-to-end 4-way differential parity (`zed-kernel == JIT(opt=false) ==
/// JIT(opt=true) == stripped AOT ELF < 1 MB`) covering `@cryptosafe` adjacent
/// same-condition `if`s (`CG-1`) and NaN-seeded `f64` array loops (`CG-3`).
#[test]
fn four_way_parity_cryptosafe_and_nan_seed_aot_elf() -> Res {
    let src = r#"
@cryptosafe
ct_dual(flag: bool) -> int = {
    a = if flag { 10 } else { 20 };
    b = if flag { 30 } else { 40 };
    a + b
};

main() -> int = {
    x = ct_dual(true) + ct_dual(false);
    y = 0.0 / 0.0;
    arr = [y];
    v = arr[0] else #outOfBounds -> 0.0;
    if v != v { x + 1 } else { 0 }
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("cg_audit_parity.zed".to_owned(), src.to_owned())?;
    let mut it = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut it);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &it)?;
    let atoms = AtomTable::from_interner(&mut it);
    let main_sym = it.intern("main");

    // 1. zed-kernel oracle
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut it)?;
    assert_eq!(k_val, zed_kernel::Value::Int(Int::from(101)));

    // 2 & 3. JIT with proof_opts=false and proof_opts=true
    let main_fid = elab.module.entry.ok_or("missing entry func")?;
    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            },
        )?;
        let mut rt = RtContext::default();
        let out = jit.call_func_owned(main_fid, &mut rt, &[])?;
        assert_eq!(out.as_ref(&rt.heap)?.as_int(), Some(101));
        rt.heap.release(out)?;
        assert_eq!(rt.heap.live_objects(), 0);
    }

    // 4. Stripped AOT ELF (< 1 MB)
    let dir = std::env::temp_dir().join(format!("zed-cg-audit-aot-{}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let exe = dir.join("cg_audit_parity");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 4096,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "cg_audit_parity".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(&elab.module, &elab.rc_plan, Some(&sources), Some(&it), &cfg)?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    assert!(
        linked.size_bytes < 1_000_000,
        "AOT ELF >= 1 MB: {}",
        linked.size_bytes
    );
    let run = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        run.status.success(),
        "AOT exited non-zero: {:?}",
        run.status
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "int:101");
    Ok(())
}
