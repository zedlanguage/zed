//! End-to-end soundness, `.o` call-relocation/CLIF elision, poisoned-heap
//! `rc == 1` oracle, fail-closed isolation, and 4-way differential parity
//! (`zed-kernel` == Pre-opt JIT == Post-opt JIT == stripped AOT ELF `< 1 MB`)
//! tests for `UMP-1B-WIRE2` (`zed_codegen::ssa_ump_reuse`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    dump_module_clif, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{MainLimits, OwnedWord, PortCaps, RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    ShareRoots, ValueId, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
const MAX_AOT_ELF_BYTES: u64 = 1_000_000;

const PLANNER_UNIQUE_SHIMS: [&str; 5] = [
    "zed_jit_tuple_reuse_unique_owned",
    "zed_jit_atom_wrap_reuse_unique_owned",
    "zed_jit_tuple_take_unique_owned",
    "zed_jit_record_take_unique_owned",
    "zed_jit_drop_residual_unique_owned",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-ump-wire2-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn tup_arr_arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Array(Box::new(ZirType::Int)),
    ]))
}

fn tup_ii_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

fn rec_arr_arr_f(fx: zed_intern::SymId, fy: zed_intern::SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![
        (fx, ZirType::Array(Box::new(ZirType::Int))),
        (fy, ZirType::Array(Box::new(ZirType::Int))),
    ]))
}

fn rec_ii_f(fx: zed_intern::SymId, fy: zed_intern::SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![
        (fx, ZirType::Int),
        (fy, ZirType::Int),
    ]))
}

struct Wire2Module {
    module: ZirModule,
    main_fn: zed_zir::FuncId,
    reuse_and_take_vids: Vec<ValueId>,
    atoms: AtomTable,
}

fn build_wire2_module(extra_dummy_funcs: usize) -> Result<Wire2Module, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let (f_main, fx, fy) = (it.intern("main"), it.intern("x"), it.intern("y"));
    let (a_ok, a_err) = (it.intern("ok"), it.intern("err"));
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);

    let (_, k1) = mb.emit_const(mr, ConstVal::Int(Int::from(10)), i64_f(), sp)?;
    let (_, k2) = mb.emit_const(mr, ConstVal::Int(Int::from(20)), i64_f(), sp)?;
    let (_, k3) = mb.emit_const(mr, ConstVal::Int(Int::from(30)), i64_f(), sp)?;
    let (_, kx) = mb.emit_const(
        mr,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        mr,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;

    // 1. Tuple dismantle_take (tuple_take_unique) + DropResidual (drop_residual_unique)
    let (_, ta1) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1, k2], arr_i64_f(), sp)?;
    let (_, ta2) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k3], arr_i64_f(), sp)?;
    let (_, t_dis) = mb.emit_prim(mr, PrimOp::TupleMake, &[ta1, ta2], tup_arr_arr_f(), sp)?;
    let (_, t_got) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[t_dis], arr_i64_f(), sp)?;
    let (_, t_got_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[t_got], i64_f(), sp)?;

    // 2. Tuple TryReuse (tuple_reuse_unique)
    let (_, t_old) = mb.emit_prim(mr, PrimOp::TupleMake, &[k1, k2], tup_ii_f(), sp)?;
    let (_, t_v0) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[t_old], i64_f(), sp)?;
    let (_, t_new) = mb.emit_prim(mr, PrimOp::TupleMake, &[t_v0, k3], tup_ii_f(), sp)?;
    let (_, t_v1) = mb.emit_prim(mr, PrimOp::TupleGet(1), &[t_new], i64_f(), sp)?;

    // 3. Record dismantle_take (record_take_unique) + DropResidual (drop_residual_unique)
    let (_, ra1) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1, k2, k3], arr_i64_f(), sp)?;
    let (_, ra2) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k2], arr_i64_f(), sp)?;
    let (_, r_dis) = mb.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, ra1, ky, ra2],
        rec_arr_arr_f(fx, fy),
        sp,
    )?;
    let (_, r_got) = mb.emit_prim(mr, PrimOp::RecordGet(fx), &[r_dis], arr_i64_f(), sp)?;
    let (_, r_got_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[r_got], i64_f(), sp)?;

    // 4. AtomWrap TryReuse (atom_wrap_reuse_unique)
    let aw_f = EdgeFact::unknown();
    let (_, aw_old) = mb.emit_prim(mr, PrimOp::AtomWrap(a_ok), &[k1], aw_f.clone(), sp)?;
    let (_, aw_v0) = mb.emit_prim(mr, PrimOp::AtomPayload, &[aw_old], i64_f(), sp)?;
    let (_, aw_new) = mb.emit_prim(mr, PrimOp::AtomWrap(a_err), &[aw_v0], aw_f, sp)?;
    let (_, aw_v1) = mb.emit_prim(mr, PrimOp::AtomPayload, &[aw_new], i64_f(), sp)?;

    // Sum: t_got_len(2) + t_v1(30) + r_got_len(3) + aw_v1(10) = 45
    let (_, s1) = mb.emit_prim(mr, PrimOp::Add, &[t_got_len, t_v1], i64_f(), sp)?;
    let (_, s2) = mb.emit_prim(mr, PrimOp::Add, &[s1, r_got_len], i64_f(), sp)?;
    let (_, tot) = mb.emit_prim(mr, PrimOp::Add, &[s2, aw_v1], i64_f(), sp)?;
    mb.set_region_results(mr, &[tot])?;

    for i in 0..extra_dummy_funcs {
        let name = it.intern(&format!("dummy_{i}"));
        let (_, dr, _) = mb.begin_function(name, &[], false, sp)?;
        let (_, dk) = mb.emit_const(dr, ConstVal::Int(Int::from(i as i64)), i64_f(), sp)?;
        mb.set_region_results(dr, &[dk])?;
    }

    let atoms = AtomTable::from_interner(&mut it);
    Ok(Wire2Module {
        module: mb.finish(),
        main_fn: mf,
        reuse_and_take_vids: vec![t_dis, t_old, t_new, r_dis, aw_old, aw_new],
        atoms,
    })
}

fn aot_called_symbols(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
) -> Result<BTreeSet<String>, Box<dyn Error>> {
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: false,
        stack_limit: 256,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "ump_wire2_obj".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(m, rc, None, None, &cfg)?;
    let parsed = object::File::parse(obj.bytes.as_slice())?;
    let mut called = BTreeSet::new();
    for sec in parsed.sections() {
        for (_, rel) in sec.relocations() {
            if let RelocationTarget::Symbol(idx) = rel.target()
                && let Ok(sym) = parsed.symbol_by_index(idx)
                && let Ok(name) = sym.name()
            {
                called.insert(name.to_owned());
            }
        }
    }
    Ok(called)
}

fn run_jit_poison(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    enable_proof_opts: bool,
    roots: Option<&ShareRoots>,
) -> Result<(Word, zed_codegen::ssa_lower::UmpElisionStats), Box<dyn Error>> {
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts,
        atoms,
    };
    let jit = match roots {
        Some(r) => JitModule::compile_with_share_roots(m, rc, cfg, r)?,
        None => JitModule::compile(m, rc, cfg)?,
    };
    let stats = jit.ump_stats();
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut ctx)?;
    let raw = out.as_raw_word();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "poison oracle tripped!");
    assert_eq!(ctx.heap.live_objects(), 0, "heap object leak detected!");
    Ok((raw, stats))
}

#[test]
fn planner_unique_shims_fire_in_aot_clif_and_jit_with_zero_poison_trips() -> TestRes {
    // 1. Small module: verifies all 5 planner-emitted unique shims are actually
    //    called via `.o` relocations, CLIF assert_unique, and poisoned-heap JIT.
    let small = build_wire2_module(0)?;
    let rc_small = plan_module_rc(&small.module)?;
    let called_small = aot_called_symbols(&small.module, &rc_small, small.atoms)?;
    for sym in PLANNER_UNIQUE_SHIMS {
        assert!(
            called_small.contains(sym),
            "expected call relocation `{sym}` in small-module AOT `.o`: {called_small:?}"
        );
    }
    let clif_small =
        dump_module_clif(&small.module, &rc_small, small.atoms, OptLevel::Speed, true)?;
    assert!(clif_small.contains("-> i8 system_v"));
    let (raw_small, stats_small) =
        run_jit_poison(&small.module, &rc_small, small.atoms, true, None)?;
    assert_eq!(raw_small.as_int(), Some(45));
    assert!(stats_small.reuse_checks_elided >= 2, "{stats_small:?}");
    assert!(stats_small.dismantle_checks_elided >= 2, "{stats_small:?}");
    assert!(stats_small.drop_residual_elided >= 1, "{stats_small:?}");

    // 2. Large module (>64 funcs): forces direct slow-path RecordGet (`count_ump = true`),
    //    invoking `zed_jit_record_take_unique_owned` directly in JIT execution.
    let large = build_wire2_module(65)?;
    let rc_large = plan_module_rc(&large.module)?;
    let called_large = aot_called_symbols(&large.module, &rc_large, large.atoms)?;
    for sym in PLANNER_UNIQUE_SHIMS {
        assert!(called_large.contains(sym), "missing `{sym}` in large `.o`");
    }
    let (raw_large, stats_large) =
        run_jit_poison(&large.module, &rc_large, large.atoms, true, None)?;
    assert_eq!(raw_large.as_int(), Some(45));
    assert!(stats_large.reuse_checks_elided >= 2);
    assert!(stats_large.dismantle_checks_elided >= 2);
    assert!(stats_large.drop_residual_elided >= 1);

    // 3. Proof-opts disabled: identical result with zero poison trips / zero leaks.
    let (raw_no_opt, _) = run_jit_poison(&small.module, &rc_small, small.atoms, false, None)?;
    assert_eq!(raw_no_opt.as_int(), Some(45));
    Ok(())
}

#[test]
fn fail_closed_fallback_on_cryptosafe_atomic_and_dynamic_inputs() -> TestRes {
    let base = build_wire2_module(0)?;

    // 1. @cryptosafe isolation: ZERO call relocations to unique reuse/take/drop_residual shims!
    let mut m_ct = base.module.clone();
    m_ct.cryptosafe_funcs.push(base.main_fn);
    let rc_ct = plan_module_rc(&m_ct)?;
    let called_ct = aot_called_symbols(&m_ct, &rc_ct, base.atoms)?;
    for sym in PLANNER_UNIQUE_SHIMS {
        assert!(
            !called_ct.contains(sym),
            "@cryptosafe must NOT emit call to `{sym}`"
        );
    }
    let (raw_ct, stats_ct) = run_jit_poison(&m_ct, &rc_ct, base.atoms, true, None)?;
    assert_eq!(raw_ct.as_int(), Some(45));
    assert_eq!(stats_ct.reuse_checks_elided, 0);
    assert_eq!(stats_ct.dismantle_checks_elided, 0);
    assert_eq!(stats_ct.drop_residual_elided, 0);

    // 2. Atomic ShareRoots isolation: ZERO elisions on atomic aggregates!
    let mut roots = ShareRoots::new();
    for &vid in &base.reuse_and_take_vids {
        roots.shared_values.insert(vid);
    }
    let rc_at = plan_module_rc(&base.module)?;
    let (raw_at, stats_at) = run_jit_poison(&base.module, &rc_at, base.atoms, true, Some(&roots))?;
    assert_eq!(raw_at.as_int(), Some(45));
    assert_eq!(stats_at.reuse_checks_elided, 0);
    assert_eq!(stats_at.dismantle_checks_elided, 0);
    assert_eq!(stats_at.drop_residual_elided, 0);

    // 3. Dynamic exported parameter tuple/record: must use dynamic shims.
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let (f_main, fx, fy) = (it.intern("main"), it.intern("x"), it.intern("y"));
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(
        f_main,
        &[ParamSpec::new(tup_ii_f()), ParamSpec::new(rec_ii_f(fx, fy))],
        true,
        sp,
    )?;
    mb.set_entry(mf);
    let (_, k5) = mb.emit_const(mr, ConstVal::Int(Int::from(5)), i64_f(), sp)?;
    let (_, kx) = mb.emit_const(
        mr,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        mr,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let (_, tv) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[mps[0]], i64_f(), sp)?;
    let (_, t2) = mb.emit_prim(mr, PrimOp::TupleMake, &[tv, k5], tup_ii_f(), sp)?;
    let (_, tv2) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[t2], i64_f(), sp)?;
    let (_, rv) = mb.emit_prim(mr, PrimOp::RecordGet(fx), &[mps[1]], i64_f(), sp)?;
    let (_, r2) = mb.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, rv, ky, k5],
        rec_ii_f(fx, fy),
        sp,
    )?;
    let (_, rv2) = mb.emit_prim(mr, PrimOp::RecordGet(fx), &[r2], i64_f(), sp)?;
    let (_, sum) = mb.emit_prim(mr, PrimOp::Add, &[tv2, rv2], i64_f(), sp)?;
    mb.set_region_results(mr, &[sum])?;
    let m_dyn = mb.finish();
    let atoms_dyn = AtomTable::from_interner(&mut it);
    let rc_dyn = plan_module_rc(&m_dyn)?;
    let jit_dyn = JitModule::compile(
        &m_dyn,
        &rc_dyn,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: atoms_dyn,
        },
    )?;
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let (i10, i20) = (OwnedWord::int(10), OwnedWord::int(20));
    let in_tup = ctx.heap.alloc_tuple_owned(&[&i10, &i20])?;
    let in_rec = ctx.heap.alloc_record_owned(&[(fx.0, &i10), (fy.0, &i20)])?;
    let out = jit_dyn.call_func_owned(mf, &mut ctx, &[&in_tup, &in_rec])?;
    assert_eq!(out.as_raw_word().as_int(), Some(20));
    ctx.heap.release(out)?;
    ctx.heap.release(in_tup)?;
    ctx.heap.release(in_rec)?;
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_kernel_pre_post_jit_and_stripped_aot_elf() -> TestRes {
    let src = r#"
swap_pair(p: (int, int)) -> (int, int) = {
    a, b = p;
    (b, a)
};

main() -> int = {
    t0 = ([1, 2], [3, 4, 5]);
    ta, tb = t0;
    p0 = (10, 20);
    p1 = swap_pair(p0);
    p1a, p1b = p1;
    r0 = { x: [10, 20, 30], y: [40] };
    r1 = { a: 7, b: 13 };
    r2 = { a: r1.b, b: r1.a };
    ta.len() + tb.len() + p1a + p1b + r0.x.len() + r2.a + r2.b
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("ump_wire2_parity.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");
    let atoms = AtomTable::from_interner(&mut interner);

    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int did not fit i64")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };
    let expected = format!("int:{k_int}");
    assert_eq!(k_int, 58);

    let (pre_raw, _) = run_jit_poison(&elab.module, &elab.rc_plan, atoms, false, None)?;
    assert_eq!(pre_raw.as_int(), Some(k_int), "Pre-opt JIT != zed-kernel");

    let (post_raw, _) = run_jit_poison(&elab.module, &elab.rc_plan, atoms, true, None)?;
    assert_eq!(post_raw.as_int(), Some(k_int), "Post-opt JIT != zed-kernel");

    let tmp = TempDirGuard::new("parity")?;
    let exe_path = tmp.0.join("ump_wire2_parity");
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 1024,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "ump_wire2_parity".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &aot_cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let _linked = link_executable(&obj, &link_cfg)?;
    let elf_size = fs::metadata(&exe_path)?.len();
    assert!(
        elf_size < MAX_AOT_ELF_BYTES,
        "stripped AOT ELF {elf_size} >= {MAX_AOT_ELF_BYTES}"
    );
    let run = Command::new(&exe_path).output()?;
    assert_eq!(run.status.code(), Some(0), "AOT binary failed");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);

    let elf_bytes = fs::read(&exe_path)?;
    for forbidden in [
        b"cranelift_codegen".as_slice(),
        b"zed_opt".as_slice(),
        b"zed_kernel".as_slice(),
        b"zed_check".as_slice(),
    ] {
        assert!(
            !elf_bytes.windows(forbidden.len()).any(|w| w == forbidden),
            "compiler symbol leaked into stripped ELF"
        );
    }
    Ok(())
}
