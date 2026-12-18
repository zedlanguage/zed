//! Soundness, 4-way differential parity, Core-0 hardware-PMU `1x -> 8x` scaling,
//! and coverage closure for `closure_gen*`, `tail_*`, `ffi_call/**`,
//! `ffi_export/**`, and `dwarf5*`.

#![forbid(unsafe_code)]
#![expect(
    clippy::expect_used,
    reason = "integration test helpers panic on setup failure"
)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::slice::from_ref;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, assert_bytes_ratio,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena, CTypeId};
use zed_codegen::dwarf5::inspect_dwarf5_lines;
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportReturnMode, emit_c_header,
    emit_c_wrappers, plan_c_exports,
};
use zed_codegen::tail_call::analyze_func_tail_calls;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, FuelLimits, JitConfig, JitModule, LinkConfig, OptLevel,
    analyze_module_opts, dump_module_clif, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zed_ctfd_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_zed(src: &str) -> (Interner, AtomTable, zed_check::ElaboratedUnit) {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("audit_ctfd.zed", src).expect("add");
    let mut intr = Interner::new();
    let atoms = AtomTable::from_interner(&mut intr);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut intr);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab =
        zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &intr).expect("elab");
    (intr, atoms, elab)
}

fn ic(mb: &mut ModuleBuilder, r: RegionId, n: i64, f: &EdgeFact) -> ValueId {
    mb.emit_const(r, ConstVal::Int(Int::from(n)), f.clone(), Span::synthetic())
        .expect("c")
        .1
}

fn op(mb: &mut ModuleBuilder, r: RegionId, p: PrimOp, a: &[ValueId], f: &EdgeFact) -> ValueId {
    mb.emit_prim(r, p, a, f.clone(), Span::synthetic())
        .expect("p")
        .1
}

fn ap(mb: &mut ModuleBuilder, r: RegionId, t: ApplyTarget, a: &[ValueId], f: &EdgeFact) -> ValueId {
    mb.emit_apply(r, t, a, from_ref(f), Span::synthetic())
        .expect("a")
        .1[0]
}

fn jcfg(opt_level: OptLevel, enable_proof_opts: bool, atoms: AtomTable) -> JitConfig {
    JitConfig {
        opt_level,
        enable_proof_opts,
        atoms,
    }
}

fn add_non_leaf_dec(mb: &mut ModuleBuilder, intr: &mut Interner, name: &str) -> FuncId {
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let (sp, ps) = (Span::synthetic(), [ParamSpec::new(int_f.clone())]);
    let (fid, rid, p) = mb
        .begin_function(intr.intern(name), &ps, false, sp)
        .expect("f");
    let z0 = ic(mb, rid, 0, &int_f);
    let le = op(mb, rid, PrimOp::Le, &[p[0], z0], &bool_f);
    let (b0, bp0) = mb.create_region(RegionKind::GammaBranch, &ps).expect("b0");
    let one = ic(mb, b0, 1, &int_f);
    let sub = op(mb, b0, PrimOp::Sub, &[bp0[0], one], &int_f);
    let rec = ap(mb, b0, ApplyTarget::Direct(fid), &[sub], &int_f);
    let add = op(mb, b0, PrimOp::Add, &[rec, one], &int_f);
    mb.set_region_results(b0, &[add]).expect("b0r");
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &ps).expect("b1");
    let rz = ic(mb, b1, 0, &int_f);
    mb.set_region_results(b1, &[rz]).expect("b1r");
    let g = mb
        .emit_gamma(rid, le, &[p[0]], &[b0, b1], from_ref(&int_f), sp)
        .expect("g")
        .1;
    mb.set_region_results(rid, &g).expect("res");
    fid
}

#[test]
fn coverage_closure_gen_tail_call_and_tail_return_call() {
    let mut intr = Interner::new();
    let (atoms, sp) = (AtomTable::from_interner(&mut intr), Span::synthetic());
    let (int_f, str_f) = (EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Str));
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. closure_gen: arity > u16::MAX rejected fail-closed.
    let mut mb0 = ModuleBuilder::new();
    let (f0, r0, _) = mb0
        .begin_function(intr.intern("bad_lam"), &[], true, sp)
        .expect("f0");
    let (lr, _) = mb0.create_region(RegionKind::Lambda, &[]).expect("lr");
    let lc = ic(&mut mb0, lr, 1, &int_f);
    mb0.set_region_results(lr, &[lc]).expect("lr");
    let (nid0, lv) = mb0
        .emit_lambda(r0, lr, 0, 1, &[], EdgeFact::unknown(), sp)
        .expect("l");
    mb0.set_region_results(r0, &[lv]).expect("r0");
    mb0.set_entry(f0);
    let mut z0 = mb0.finish();
    let rc0 = plan_module_rc(&z0).expect("rc");
    if let Some(n) = z0.nodes.get_mut(nid0)
        && let NodeKind::Lambda { param_count, .. } = &mut n.kind
    {
        *param_count = u32::from(u16::MAX) + 1;
    }
    assert!(JitModule::compile(&z0, &rc0, jcfg(OptLevel::Fast, true, atoms)).is_err());

    // 2. closure_gen: lambda with non-tail call (needs_stack_guard) + clif_dump.
    let mut mb = ModuleBuilder::new();
    let rec_h = add_non_leaf_dec(&mut mb, &mut intr, "rec_dec");
    let ps_i = [ParamSpec::new(int_f.clone())];
    let (mf, r_m, p_m) = mb
        .begin_function(intr.intern("lam_m"), &ps_i, true, sp)
        .expect("mf");
    let ps_ii = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let (lb, lbp) = mb.create_region(RegionKind::Lambda, &ps_ii).expect("lb");
    let lc = ap(&mut mb, lb, ApplyTarget::Direct(rec_h), &[lbp[0]], &int_f);
    let ls = op(&mut mb, lb, PrimOp::Add, &[lc, lbp[1]], &int_f);
    mb.set_region_results(lb, &[ls]).expect("lb");
    let (_, lam) = mb
        .emit_lambda(r_m, lb, 1, 1, &[p_m[0]], EdgeFact::unknown(), sp)
        .expect("l");
    let res = ap(&mut mb, r_m, ApplyTarget::Indirect, &[lam, p_m[0]], &int_f);
    mb.set_region_results(r_m, &[res]).expect("rm");
    mb.set_entry(mf);
    let z_lam = mb.finish();
    let rc_lam = plan_module_rc(&z_lam).expect("rc_lam");
    let opt_lam = analyze_module_opts(&z_lam, &rc_lam, true);
    let tplan = analyze_func_tail_calls(&z_lam, &rc_lam, &opt_lam, mf, r_m);
    assert_eq!(tplan.direct_tail_count(), 0);
    assert!(tplan.indirect_tail_count() <= 1);
    let clif = dump_module_clif(&z_lam, &rc_lam, atoms, OptLevel::Fast, true).expect("clif");
    assert!(clif.contains("function"));
    let cfg_f = jcfg(OptLevel::Fast, false, atoms);
    let jit_lam = JitModule::compile(&z_lam, &rc_lam, cfg_f).expect("j");
    let mut ctx = RtContext::new(256);
    let out = jit_lam
        .call_func_owned(mf, &mut ctx, &[&OwnedWord::int(3)])
        .expect("run");
    assert_eq!(out.as_int(), Some(6));
    ctx.heap.release(out).expect("rel");
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3. tail_return_call: mutual ping/pong with non-leaf call (needs_stack_guard) + Owned Str.
    let mut mp = ModuleBuilder::new();
    let ndec = add_non_leaf_dec(&mut mp, &mut intr, "ndec");
    let ps_is = [ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())];
    let (ping, r_pi, p_pi) = mp
        .begin_function(intr.intern("ping"), &ps_is, true, sp)
        .expect("pi");
    let (pong, r_po, p_po) = mp
        .begin_function(intr.intern("pong"), &ps_is, false, sp)
        .expect("p");
    for (rcur, pcur, tgt) in [(r_pi, p_pi, pong), (r_po, p_po, ping)] {
        let z0 = ic(&mut mp, rcur, 0, &int_f);
        let le = op(&mut mp, rcur, PrimOp::Le, &[pcur[0], z0], &bool_f);
        let (b0, bp0) = mp
            .create_region(RegionKind::GammaBranch, &ps_is)
            .expect("b0");
        let one = ic(&mut mp, b0, 1, &int_f);
        let prev = op(&mut mp, b0, PrimOp::Sub, &[bp0[0], one], &int_f);
        let step = ap(&mut mp, b0, ApplyTarget::Direct(ndec), &[prev], &int_f);
        let ns = op(&mut mp, b0, PrimOp::StrUpper, &[bp0[1]], &str_f);
        let tc = ap(&mut mp, b0, ApplyTarget::Direct(tgt), &[step, ns], &int_f);
        mp.set_region_results(b0, &[tc]).expect("b0r");
        let (b1, bp1) = mp
            .create_region(RegionKind::GammaBranch, &ps_is)
            .expect("b1");
        let sl = op(&mut mp, b1, PrimOp::StrLen, &[bp1[1]], &int_f);
        mp.set_region_results(b1, &[sl]).expect("b1r");
        let g = mp.emit_gamma(
            rcur,
            le,
            &[pcur[0], pcur[1]],
            &[b0, b1],
            from_ref(&int_f),
            sp,
        );
        mp.set_region_results(rcur, &g.expect("g").1).expect("rc");
    }
    mp.set_entry(ping);
    let z_pp = mp.finish();
    let rc_pp = plan_module_rc(&z_pp).expect("rc_pp");
    let opt_pp = analyze_module_opts(&z_pp, &rc_pp, false);
    assert!(analyze_func_tail_calls(&z_pp, &rc_pp, &opt_pp, ping, r_pi).direct_tail_count() >= 1);
    let jit_pp = JitModule::compile(&z_pp, &rc_pp, cfg_f).expect("jit_pp");
    let (n4, s0) = (
        OwnedWord::int(4),
        ctx.heap.alloc_rope_str_owned("hello_zed").expect("s0"),
    );
    let r = jit_pp
        .call_func_owned(ping, &mut ctx, &[&n4, &s0])
        .expect("pp");
    assert_eq!(r.as_int(), Some(9));
    ctx.heap.release(r).expect("rel");
    ctx.heap.release(s0).expect("rels0");
    assert_eq!(ctx.heap.live_objects(), 0);
    let lim = FuelLimits::new().with_limit(ping, 2);
    let jit_f = JitModule::compile_with_fuel(&z_pp, &rc_pp, cfg_f, &lim).expect("jit_f");
    let (n8, s1) = (
        OwnedWord::int(8),
        ctx.heap.alloc_rope_str_owned("hello_zed").expect("s1"),
    );
    let rf = jit_f
        .call_func_owned(ping, &mut ctx, &[&n8, &s1])
        .expect("ppf");
    assert!(rf.as_atom().is_some());
    ctx.heap.release(rf).expect("relf");
    ctx.heap.release(s1).expect("rels1");
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn fn_spec(sym: &str, zed: &str, params: Vec<ExportParam>, ret_c_ty: CTypeId) -> ExportFnSpec {
    ExportFnSpec {
        c_symbol: sym.into(),
        zed_name: zed.into(),
        kind: ExportKind::C,
        params,
        ret_c_ty,
        ret_mode: ExportReturnMode::DirectValue,
        monomorph_args: vec![],
        failure_atoms: vec![],
    }
}

const SHARED_ZED_SRC: &str = r#"
even(n: int) -> int = if n <= 0 { 1 } else { odd(n - 1) };
odd(n: int) -> int = if n <= 0 { 0 } else { even(n - 1) };
apply_twice(x: int, f: (int) -> int) -> int = f(f(x));
apply_step(x: int, f: (int) -> int) -> int = f(x);
sum_tail(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };
clo_loop(n: int, acc: int) -> int =
    if n <= 0 { acc } else { k = n - 1; clo_loop(n - 1, apply_step(acc, (v: int) -> v + k)) };
run_tco(n: int) -> int = even(n);
run_clo(n: int) -> int = clo_loop(n, 0);
main() -> int = { k = 5; apply_twice(10, (v: int) -> v + k) + even(200) + sum_tail(50, 0) };
"#;

#[test]
fn four_way_parity_and_pmu_tco_closure_zero_alloc_scaling() {
    let (mut intr, atoms, elab) = compile_zed(SHARED_ZED_SRC);
    let main_sym = intr.intern("main");
    let kval = elab
        .kernel
        .eval_call(main_sym, &[], &mut intr)
        .expect("kernel");
    assert_eq!(kval, zed_kernel::Value::Int(Int::from(1296i64)));
    for (opt, proof) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
        let jit =
            JitModule::compile(&elab.module, &elab.rc_plan, jcfg(opt, proof, atoms)).expect("j");
        let mut ctx = RtContext::new(256);
        let w = jit
            .call_by_name_owned(main_sym, &mut ctx, &[])
            .expect("run");
        assert_eq!(w.as_int(), Some(1296));
        ctx.heap.release(w).expect("rel");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    let tmp = TempDirGuard::new("parity4");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 256,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&elab.module, &elab.rc_plan, None, None, &cfg).expect("aot");
    assert_eq!(obj.debug_summary.line_rows, 0);
    let mut link_cfg = LinkConfig::new(tmp.0.join("ctfd_parity"));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg).expect("link");
    let elf_bytes = fs::read(&linked.path).expect("read");
    assert!(elf_bytes.len() < 1_000_000, "ELF={}", elf_bytes.len());
    let elf_str = String::from_utf8_lossy(&elf_bytes);
    for forbidden in ["zed_parse", "zed_check", "cranelift_codegen"] {
        assert!(!elf_str.contains(forbidden), "leaked `{forbidden}`");
    }
    let out = Command::new(&linked.path).output().expect("exec");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "int:1296");

    let (tco_sym, clo_sym) = (intr.intern("run_tco"), intr.intern("run_clo"));
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        jcfg(OptLevel::Speed, true, atoms),
    )
    .expect("j");
    let mut ctx = RtContext::new(256);
    let cases = [
        ("mutual_tco_o1_stack", tco_sym, 2_000),
        ("frame_callable_zero_alloc", clo_sym, 1_000),
    ];
    for (label, sym, n1) in cases {
        let rep = check_scaling(
            label,
            n1,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| {
                let w = jit.call_by_name_owned(sym, &mut ctx, &[arg]).expect("run");
                let v = w.as_int().expect("int");
                ctx.heap.release(w).expect("rel");
                black_box(v)
            },
        )
        .expect("pmu");
        assert_bytes_ratio(&rep, BytesExpectation::ExpectZero).expect("zero alloc");
        assert_eq!(ctx.heap.live_objects(), 0);
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{label} r={}",
            rep.work_ratio
        );
        eprintln!("[bench] {rep:?}");
    }
}

fn build_dw_module(n: usize) -> (ZirModule, zed_zir::ModuleRcPlan, Interner, AtomTable) {
    let (mut intr, sp) = (Interner::new(), Span::synthetic());
    let (atoms, int_f) = (
        AtomTable::from_interner(&mut intr),
        EdgeFact::typed(ZirType::Int),
    );
    let mut mb = ModuleBuilder::new();
    let mut first = None;
    for i in 0..n {
        let ps = [ParamSpec::new(int_f.clone())];
        let (fid, rid, p) = mb
            .begin_function(intr.intern(&format!("df_{i}")), &ps, i == 0, sp)
            .expect("df");
        let k = ic(&mut mb, rid, i as i64, &int_f);
        let s = op(&mut mb, rid, PrimOp::Add, &[p[0], k], &int_f);
        mb.set_region_results(rid, &[s]).expect("res");
        first.get_or_insert(fid);
    }
    mb.set_entry(first.expect("entry"));
    let z = mb.finish();
    let rc = plan_module_rc(&z).expect("rc");
    (z, rc, intr, atoms)
}

#[test]
fn pmu_dwarf5_and_ffi_export_linear_scaling_and_negative_controls() {
    let r_dw = check_scaling_allocating(
        "dwarf5_emit_and_inspect",
        4,
        3,
        build_dw_module,
        |(z, rc, intr, atoms)| {
            let cfg = AotConfig {
                emit_dwarf: true,
                atoms: *atoms,
                opt_level: OptLevel::Fast,
                ..AotConfig::default()
            };
            let obj = emit_module_object(z, rc, None, Some(intr), &cfg).expect("dw");
            black_box(inspect_dwarf5_lines(&obj.bytes).expect("insp").len())
        },
    )
    .expect("dw pmu");
    eprintln!("[bench] {r_dw:?}");

    let r_ffi = check_scaling_allocating(
        "ffi_export_header_and_wrappers",
        8,
        5,
        |n| {
            let mut arena = CTypeArena::new();
            let t_i64 = arena.prim(CPrim::I64);
            let fns = (0..n)
                .map(|i| {
                    let ps = vec![ExportParam::plain("x", t_i64)];
                    fn_spec(&format!("m_f{i}"), &format!("f{i}"), ps, t_i64)
                })
                .collect();
            let spec = ExportModuleSpec {
                prefix: "m".into(),
                version: "0.1.0".into(),
                target: CAbiTarget::SysVAmd64,
                standard: AbiStandard::C11,
                exported_types: vec![],
                functions: fns,
            };
            (arena, spec)
        },
        |(arena, spec)| {
            let (cache, manifest) = plan_c_exports(arena, spec).expect("plan");
            let hdr = emit_c_header(arena, &cache, &manifest).expect("hdr");
            let wrp = emit_c_wrappers(arena, &cache, &manifest).expect("wrp");
            black_box(hdr.len() + wrp.len())
        },
    )
    .expect("ffi pmu");
    eprintln!("[bench] {r_ffi:?}");

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_a = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )
    .expect("alloc rep");
    assert!(matches!(
        assert_bytes_ratio(&rep_a, BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
}
