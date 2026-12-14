//! Targeted Wave O21 coverage tests (Part A): `lib.rs`, `ssa_prim_domain.rs`,
//! `ssa_flat_header_licm.rs`, `ssa_lower.rs`, `ssa_prim_small_int.rs`, `ssa_slp.rs`,
//! `ssa_gamma_fuse.rs`, `ssa_flat_else.rs`, and `ssa_ctrl.rs`.

#![forbid(unsafe_code)]

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ValueId, ZirType,
};

use crate::abi_map::AtomTable;
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit_main::define_atoms_rodata;
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_flat_header_licm::is_gamma_invariant_carried;
use crate::ssa_lower::lower_module_aot;
use crate::ssa_prim_domain::{congruence_divisible_by, shl_fits_i64};
use crate::{LinkerKind, OptLevel, host_isa};

fn sp() -> Span {
    Span::synthetic()
}

fn closed_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn run_jit_entry(zir: &zed_zir::ZirModule) -> i64 {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let eng = JitModule::compile(zir, &rc, cfg).expect("jit compile");
    let mut ctx = RtContext::default();
    let w = eng.call_entry_owned(&mut ctx).expect("jit run");
    w.as_int().expect("small int")
}

#[test]
fn covers_linker_lld_prim_domain_and_header_licm() {
    let tmp = std::env::temp_dir().join("zed_o21_lld_probe");
    let _ = std::fs::create_dir_all(&tmp);
    let lld_path = tmp.join("ld.lld");
    std::fs::write(&lld_path, b"").expect("write fake ld.lld");
    assert_eq!(
        LinkerKind::detect_in_paths(Some(tmp.as_os_str())),
        LinkerKind::Lld
    );
    let _ = std::fs::remove_file(&lld_path);
    let _ = std::fs::remove_dir(&tmp);

    assert!(!shl_fits_i64(0, i64::MAX, 2));
    assert!(!shl_fits_i64(i64::MIN, 0, 2));
    assert!(shl_fits_i64(-10, 10, 4));
    let cg = zed_zir::Congruence {
        modulus: Int::from(4),
        rem: Int::from(0),
    };
    assert!(congruence_divisible_by(&cg, 2));
    assert!(!congruence_divisible_by(&cg, 0));

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, rid, ps) = b
        .begin_function(
            it.intern("licm_edge"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, cv) = b
        .emit_const(rid, ConstVal::Int(Int::from(7)), int_f.clone(), sp())
        .expect("c");
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(gb0, &[ps[0]]).expect("r0");
    b.set_region_results(gb1, &[ps[0]]).expect("r1");
    let (_, gouts) = b
        .emit_gamma(
            rid,
            ps[2],
            &[],
            &[gb0, gb1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gm");
    let (_, g_empty) = b
        .emit_gamma(rid, ps[2], &[], &[], std::slice::from_ref(&int_f), sp())
        .expect("ge");
    b.set_region_results(rid, &[gouts[0]]).expect("fres");
    let mut m = b.finish();
    assert!(is_gamma_invariant_carried(&m, ps[0], gouts[0]));
    assert!(!is_gamma_invariant_carried(&m, ps[0], ValueId(9999)));
    assert!(!is_gamma_invariant_carried(&m, ps[0], ps[1]));
    assert!(!is_gamma_invariant_carried(&m, ps[0], cv));
    assert!(!is_gamma_invariant_carried(&m, ps[0], g_empty[0]));
    m.regions.get_mut(gb1).expect("gb1").results.clear();
    assert!(!is_gamma_invariant_carried(&m, ps[0], gouts[0]));
    m.regions.get_mut(gb0).expect("gb0").results = vec![gouts[0]];
    m.regions.get_mut(gb1).expect("gb1").results = vec![gouts[0]];
    assert!(is_gamma_invariant_carried(&m, ps[0], gouts[0]));
}

#[test]
fn covers_lower_module_aot_small_int_slp_and_gamma_fuse() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let u_i64 = closed_int(0, 100);

    let (fid, rid, ps) = b
        .begin_function(
            it.intern("main"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("main");
    let (_, lp0) = b.emit_load_param(rid, 0, int_f.clone(), sp()).expect("lp0");
    let (_, sub_v) = b
        .emit_prim(rid, PrimOp::Sub, &[lp0, ps[1]], int_f.clone(), sp())
        .expect("sub");
    let (_, mul_v) = b
        .emit_prim(rid, PrimOp::Mul, &[sub_v, ps[1]], int_f.clone(), sp())
        .expect("mul");
    let (_, eq_ub) = b
        .emit_prim(rid, PrimOp::Eq, &[mul_v, ps[0]], bool_f.clone(), sp())
        .expect("eq");
    let (_, _lt_box) = b
        .emit_prim(
            rid,
            PrimOp::Lt,
            &[ps[0], ps[1]],
            EdgeFact::typed(ZirType::Unknown),
            sp(),
        )
        .expect("lt_box");
    let (_, x0) = b
        .emit_const(rid, ConstVal::Int(Int::from(5)), u_i64.clone(), sp())
        .expect("x0");
    let (_, x1) = b
        .emit_const(rid, ConstVal::Int(Int::from(9)), u_i64.clone(), sp())
        .expect("x1");
    let (_, bx0) = b
        .emit_prim(rid, PrimOp::BitXor, &[x0, x1], u_i64.clone(), sp())
        .expect("bx0");
    let (_, bx1) = b
        .emit_prim(rid, PrimOp::BitXor, &[x1, x0], u_i64.clone(), sp())
        .expect("bx1");
    let (g1a, g1ap) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_i64.clone())])
        .expect("g1a");
    b.set_region_results(g1a, &[g1ap[0]]).expect("r1a");
    let (g1b, g1bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_i64.clone())])
        .expect("g1b");
    b.set_region_results(g1b, &[g1bp[0]]).expect("r1b");
    let (_, go1) = b
        .emit_gamma(
            rid,
            eq_ub,
            &[bx0],
            &[g1a, g1b],
            std::slice::from_ref(&u_i64),
            sp(),
        )
        .expect("gm1");
    let (g2a, g2ap) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_i64.clone())])
        .expect("g2a");
    b.set_region_results(g2a, &[g2ap[0]]).expect("r2a");
    let (g2b, g2bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_i64.clone())])
        .expect("g2b");
    b.set_region_results(g2b, &[g2bp[0]]).expect("r2b");
    let (_, go2) = b
        .emit_gamma(
            rid,
            eq_ub,
            &[bx1],
            &[g2a, g2b],
            std::slice::from_ref(&u_i64),
            sp(),
        )
        .expect("gm2");
    let (_, sum_v) = b
        .emit_prim(rid, PrimOp::Add, &[go1[0], go2[0]], u_i64.clone(), sp())
        .expect("sum");
    let _ = b.emit_return(rid, &[sum_v], sp()).expect("ret");
    b.set_region_results(rid, &[sum_v]).expect("fres");
    let mut zir = b.finish();
    zir.entry = Some(fid);

    let rc = zed_zir::plan_module_rc(&zir).expect("rc");
    let opt = analyze_module_opts(&zir, &rc, true);
    let isa = host_isa(OptLevel::Speed).expect("isa");
    let obj_b = ObjectBuilder::new(isa, "o21_aot_cov", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(obj_b);
    let rt = declare_rt_symbols(&mut obj).expect("rt");
    let atoms = AtomTable::default();
    let atoms_data = define_atoms_rodata(&mut obj, atoms).expect("ad");
    let lowered = lower_module_aot(
        &zir,
        &rc,
        &opt,
        &mut obj,
        rt,
        atoms,
        atoms_data,
        Some(&it),
        false,
    )
    .expect("lower_module_aot");
    assert!(lowered.funcs.get(fid).is_some());
}

#[test]
fn covers_flat_else_f32_atom_and_load_param() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(it.intern("ok"))));

    let (fid, rid, ps) = b
        .begin_function(
            it.intern("main"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(f32_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("main");
    let (fa, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("fa");
    let (_, c1) = b
        .emit_const(fa, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp())
        .expect("c1");
    b.set_region_results(fa, &[c1]).expect("rfa");
    let (fb, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("fb");
    b.set_region_results(fb, &[ps[1]]).expect("rfb");
    let (_, f32_sel) = b
        .emit_gamma(
            rid,
            ps[0],
            &[],
            &[fa, fb],
            std::slice::from_ref(&f32_f),
            sp(),
        )
        .expect("sel_f32");

    let (aa, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("aa");
    let (_, a1) = b
        .emit_const(aa, ConstVal::Atom(it.intern("ok")), atom_f.clone(), sp())
        .expect("a1");
    b.set_region_results(aa, &[a1]).expect("raa");
    let (ab, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ab");
    let (_, a2) = b
        .emit_const(ab, ConstVal::Atom(it.intern("ok")), atom_f.clone(), sp())
        .expect("a2");
    b.set_region_results(ab, &[a2]).expect("rab");
    let (_, _atom_sel) = b
        .emit_gamma(
            rid,
            ps[0],
            &[],
            &[aa, ab],
            std::slice::from_ref(&atom_f),
            sp(),
        )
        .expect("sel_atom");

    let (eb, _ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f32_f.clone())])
        .expect("eb");
    let (_, elp) = b.emit_load_param(eb, 0, f32_f.clone(), sp()).expect("elp");
    b.set_region_results(eb, &[elp]).expect("reb");
    let err_atom_f = EdgeFact::typed(ZirType::Atom(Some(it.intern("err"))));
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(err_atom_f), ParamSpec::new(f32_f.clone())],
        )
        .expect("eh");
    b.set_region_results(eh, &[ehp[1]]).expect("reh");
    let (_, eouts) = b
        .emit_else_handle(
            rid,
            eb,
            &[ElseArm {
                atom: it.intern("err"),
                handler: eh,
            }],
            None,
            &[f32_sel[0]],
            std::slice::from_ref(&f32_f),
            sp(),
        )
        .expect("eh_node");
    b.set_region_results(rid, &[eouts[0]]).expect("fres");
    let mut zir = b.finish();
    zir.entry = Some(fid);

    let rc = zed_zir::plan_module_rc(&zir).expect("rc");
    let opt = analyze_module_opts(&zir, &rc, true);
    let isa = host_isa(OptLevel::Speed).expect("isa");
    let obj_b = ObjectBuilder::new(isa, "o21_else_cov", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(obj_b);
    let rt = declare_rt_symbols(&mut obj).expect("rt");
    let atoms = AtomTable::default();
    let atoms_data = define_atoms_rodata(&mut obj, atoms).expect("ad");
    let _ = lower_module_aot(
        &zir,
        &rc,
        &opt,
        &mut obj,
        rt,
        atoms,
        atoms_data,
        Some(&it),
        false,
    )
    .expect("lower_else");

    let mut b2 = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (m2, r2, _) = b2
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("m2");
    let (_, v10) = b2
        .emit_const(r2, ConstVal::Int(Int::from(10)), int_f.clone(), sp())
        .expect("v10");
    let (_, v3) = b2
        .emit_const(r2, ConstVal::Int(Int::from(3)), int_f.clone(), sp())
        .expect("v3");
    let (_, vs) = b2
        .emit_prim(r2, PrimOp::Sub, &[v10, v3], int_f.clone(), sp())
        .expect("vs");
    let (_, vm) = b2
        .emit_prim(r2, PrimOp::Mul, &[vs, v3], int_f.clone(), sp())
        .expect("vm");
    let (_, veq) = b2
        .emit_prim(r2, PrimOp::Eq, &[vm, v10], bool_f.clone(), sp())
        .expect("veq");
    let (_, _vlt) = b2
        .emit_prim(
            r2,
            PrimOp::Lt,
            &[v3, vm],
            EdgeFact::typed(ZirType::Unknown),
            sp(),
        )
        .expect("vlt");
    let (ta, _) = b2.create_region(RegionKind::GammaBranch, &[]).expect("ta");
    b2.set_region_results(ta, &[vm]).expect("rta");
    let (tb, _) = b2.create_region(RegionKind::GammaBranch, &[]).expect("tb");
    b2.set_region_results(tb, &[v10]).expect("rtb");
    let (_, go) = b2
        .emit_gamma(r2, veq, &[], &[ta, tb], std::slice::from_ref(&int_f), sp())
        .expect("go");
    b2.set_region_results(r2, &[go[0]]).expect("fres2");
    let mut z2 = b2.finish();
    z2.entry = Some(m2);
    assert_eq!(run_jit_entry(&z2), 21);
}

#[path = "wave_o15_cov_tests.rs"]
mod o15b_part_a;
#[path = "wave_o15_cov_tests_b.rs"]
mod o15b_part_b;
#[path = "wave_o15_cov_tests_c.rs"]
mod o15b_part_c;
#[path = "wave_o15_cov_tests_d.rs"]
mod o15b_part_d;
#[path = "coll_ops_o15c_tests.rs"]
mod o15c_coll_ops;
#[path = "wave_o21_cov_tests_b.rs"]
mod part_b;
#[path = "wave_o21_cov_tests_c.rs"]
mod part_c;
#[path = "wave_o21_cov_tests_d.rs"]
mod part_d;
#[path = "wave_o21_cov_tests_e.rs"]
mod part_e;
