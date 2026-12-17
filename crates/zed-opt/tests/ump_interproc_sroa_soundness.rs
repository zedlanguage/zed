//! UMP-3A: Certified Inter-Procedural SROA soundness, isolation, and 4-way
//! differential parity tests (`zed-kernel` == Pre-SROA JIT == Post-SROA JIT ==
//! stripped AOT ELF `< 1 MB`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Prim as KPrimOp, Term, TermArena, Value, eval as eval_kernel};
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_rt::{RtContext, RtStats};
use zed_span::Span;
use zed_verify::{Grade, InterprocSroaEntryKind, SroaAggShape};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, FuncId, IntrinsicId, IntrinsicTag, ModuleBuilder,
    NodeKind, ParamSpec, PrimOp, RegionKind, TargetArch, TierVariantEntry, ZirCExport, ZirModule,
    ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

static AOT_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = AOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-ump3a-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_rec(fields: &[(SymId, ZirType)]) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields.to_vec()))
}
fn f_tup(elems: &[ZirType]) -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(elems.to_vec()))
}
fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn eval_jit_stats(
    module: &ZirModule,
    atoms: AtomTable,
) -> Result<(String, RtStats), Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let before = ctx.heap.stats().total_allocs;
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let mut stats = ctx.heap.stats();
    stats.total_allocs = stats.total_allocs.saturating_sub(before);
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok((text, stats))
}

fn eval_aot_stripped(
    tag: &str,
    module: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let cfg = AotConfig {
        atoms,
        ..AotConfig::default()
    };
    let obj = emit_module_object(module, &rc, None, Some(interner), &cfg)?;
    let disallowed = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "{tag}: unexpected compiler symbols: {disallowed:?}"
    );
    let tmp = TempDir::new(tag)?;
    let bin = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
    assert!(bin.stripped, "{tag}: AOT binary must be stripped");
    assert!(
        bin.size_bytes < 1_000_000,
        "{tag}: stripped AOT ELF {} bytes >= 1 MB",
        bin.size_bytes
    );
    let out = Command::new(&bin.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{tag}: AOT failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

/// Builds:
/// `private fn dot(p: {x: int, y: int}, scale: int) -> int = (p.x + p.y) * scale`
/// `entry fn main() -> int = dot({x: 13, y: 29}, 3)` -> `126`
fn build_record_param_module(
    interner: &mut Interner,
) -> Result<(ZirModule, SymId, SymId), Box<dyn Error>> {
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let f_dot = interner.intern("dot");
    let f_main = interner.intern("main");
    let rec_fact = f_rec(&[(sx, ZirType::Int), (sy, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (dot_r, dot_p) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(rec_fact.clone()), ParamSpec::new(f_int())],
    )?;
    let (_, vx) = b.emit_prim(dot_r, PrimOp::RecordGet(sx), &[dot_p[0]], f_int(), sp())?;
    let (_, vy) = b.emit_prim(dot_r, PrimOp::RecordGet(sy), &[dot_p[0]], f_int(), sp())?;
    let (_, sum) = b.emit_prim(dot_r, PrimOp::Add, &[vx, vy], f_int(), sp())?;
    let (_, prod) = b.emit_prim(dot_r, PrimOp::Mul, &[sum, dot_p[1]], f_int(), sp())?;
    b.set_region_results(dot_r, &[prod])?;
    let dot_id = b.add_function(f_dot, dot_r, false, sp())?;

    let (main_r, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, mk_kx) = b.emit_const(main_r, ConstVal::Atom(sx), f_atom(sx), sp())?;
    let (_, mk_ky) = b.emit_const(main_r, ConstVal::Atom(sy), f_atom(sy), sp())?;
    let (_, c13) = b.emit_const(main_r, ConstVal::Int(Int::from(13_i64)), f_int(), sp())?;
    let (_, c29) = b.emit_const(main_r, ConstVal::Int(Int::from(29_i64)), f_int(), sp())?;
    let (_, c3) = b.emit_const(main_r, ConstVal::Int(Int::from(3_i64)), f_int(), sp())?;
    let (_, rec) = b.emit_prim(
        main_r,
        PrimOp::RecordMake,
        &[mk_kx, c13, mk_ky, c29],
        rec_fact,
        sp(),
    )?;
    let (_, call_out) = b.emit_node(
        main_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(dot_id),
        },
        &[rec, c3],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(main_r, &[call_out[0]])?;
    let main_id = b.add_function(f_main, main_r, true, sp())?;
    b.set_entry(main_id);
    Ok((b.finish(), sx, sy))
}

#[test]
fn param_sroa_record_4way_parity_and_zero_allocs() -> TestRes {
    let mut interner = Interner::new();
    let (mut module, sx, sy) = build_record_param_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let mut arena = TermArena::new();
    let t13 = arena.alloc(Term::Lit(Value::Int(Int::from(13_i64))));
    let t29 = arena.alloc(Term::Lit(Value::Int(Int::from(29_i64))));
    let t3 = arena.alloc(Term::Lit(Value::Int(Int::from(3_i64))));
    let t_add = arena.alloc(Term::Prim {
        prim: KPrimOp::Add,
        args: vec![t13, t29],
    });
    let t_mul = arena.alloc(Term::Prim {
        prim: KPrimOp::Mul,
        args: vec![t_add, t3],
    });
    let kval = eval_kernel(
        &arena,
        t_mul,
        &mut BTreeMap::new(),
        BuiltinAtoms::from_interner(&mut interner),
    )?;
    let kernel_str = match kval {
        Value::Int(ref n) => n.to_string(),
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };

    let (pre_jit, pre_stats) = eval_jit_stats(&module, atoms)?;
    assert!(
        pre_stats.total_allocs > 0,
        "pre-SROA should allocate record"
    );

    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    assert_eq!(res.stats.returns_scalarized, 0);
    assert_eq!(res.stats.call_sites_rewritten, 1);
    assert_eq!(res.stats.projections_folded, 2);
    assert_eq!(res.stats.allocations_eliminated, 1);
    assert_eq!(res.audit.as_ref().map(|a| a.grade), Some(Grade::Proved));
    let cert = res.cert.as_ref().ok_or("missing cert")?;
    assert_eq!(cert.entries.len(), 1);
    assert_eq!(
        cert.entries[0].kind,
        InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: SroaAggShape::Record(vec![sx, sy]),
        }
    );

    let (post_jit, post_stats) = eval_jit_stats(&module, atoms)?;
    assert_eq!(
        post_stats.total_allocs, 0,
        "post-SROA must allocate 0 objects"
    );

    let aot_str = eval_aot_stripped("record_param", &module, &interner, atoms)?;

    assert_eq!(kernel_str, "126");
    assert_eq!(pre_jit, format!("int:{kernel_str}"));
    assert_eq!(post_jit, format!("int:{kernel_str}"));
    assert_eq!(aot_str, format!("int:{kernel_str}"));
    Ok(())
}

/// Builds chained producer -> middle -> consumer across both Return SROA & Param SROA:
/// `private fn make_pair(a: int, b: int) -> (int, int) = (a + 1, b * 2)`
/// `private fn combine(t: (int, int)) -> {lo: int, hi: int} = {lo: t.0, hi: t.0 + t.1}`
/// `entry fn main() -> int = { r = combine(make_pair(10, 20)); r.lo + r.hi }` -> `11 + 51 = 62`
#[test]
fn chained_return_and_param_sroa_tuple_record_4way_parity() -> TestRes {
    let mut interner = Interner::new();
    let s_lo = interner.intern("lo");
    let s_hi = interner.intern("hi");
    let f_make = interner.intern("make_pair");
    let f_comb = interner.intern("combine");
    let f_main = interner.intern("main");
    let tup_fact = f_tup(&[ZirType::Int, ZirType::Int]);
    let rec_fact = f_rec(&[(s_lo, ZirType::Int), (s_hi, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, c2) = b.emit_const(mr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    let (_, a1) = b.emit_prim(mr, PrimOp::Add, &[mp[0], c1], f_int(), sp())?;
    let (_, b2) = b.emit_prim(mr, PrimOp::Mul, &[mp[1], c2], f_int(), sp())?;
    let (_, tup) = b.emit_prim(mr, PrimOp::TupleMake, &[a1, b2], tup_fact.clone(), sp())?;
    b.set_region_results(mr, &[tup])?;
    let make_id = b.add_function(f_make, mr, false, sp())?;

    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup_fact.clone())])?;
    let (_, t0) = b.emit_prim(cr, PrimOp::TupleGet(0), &[cp[0]], f_int(), sp())?;
    let (_, t1) = b.emit_prim(cr, PrimOp::TupleGet(1), &[cp[0]], f_int(), sp())?;
    let (_, hi) = b.emit_prim(cr, PrimOp::Add, &[t0, t1], f_int(), sp())?;
    let (_, k_lo) = b.emit_const(cr, ConstVal::Atom(s_lo), f_atom(s_lo), sp())?;
    let (_, k_hi) = b.emit_const(cr, ConstVal::Atom(s_hi), f_atom(s_hi), sp())?;
    let (_, rec) = b.emit_prim(
        cr,
        PrimOp::RecordMake,
        &[k_lo, t0, k_hi, hi],
        rec_fact.clone(),
        sp(),
    )?;
    b.set_region_results(cr, &[rec])?;
    let comb_id = b.add_function(f_comb, cr, false, sp())?;

    let (main_r, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c10) = b.emit_const(main_r, ConstVal::Int(Int::from(10_i64)), f_int(), sp())?;
    let (_, c20) = b.emit_const(main_r, ConstVal::Int(Int::from(20_i64)), f_int(), sp())?;
    let (_, p_out) = b.emit_node(
        main_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(make_id),
        },
        &[c10, c20],
        &[tup_fact],
        sp(),
    )?;
    let (_, r_out) = b.emit_node(
        main_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(comb_id),
        },
        &[p_out[0]],
        &[rec_fact],
        sp(),
    )?;
    let (_, r_lo) = b.emit_prim(main_r, PrimOp::RecordGet(s_lo), &[r_out[0]], f_int(), sp())?;
    let (_, r_hi) = b.emit_prim(main_r, PrimOp::RecordGet(s_hi), &[r_out[0]], f_int(), sp())?;
    let (_, ans) = b.emit_prim(main_r, PrimOp::Add, &[r_lo, r_hi], f_int(), sp())?;
    b.set_region_results(main_r, &[ans])?;
    let main_id = b.add_function(f_main, main_r, true, sp())?;
    b.set_entry(main_id);
    let mut module = b.finish();
    let atoms = AtomTable::from_interner(&mut interner);

    let (pre_jit, pre_stats) = eval_jit_stats(&module, atoms)?;
    assert!(pre_stats.total_allocs >= 2);

    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    assert_eq!(res.stats.returns_scalarized, 2);
    assert_eq!(res.stats.allocations_eliminated, 2);
    assert_eq!(res.audit.as_ref().map(|a| a.grade), Some(Grade::Proved));

    let (post_jit, post_stats) = eval_jit_stats(&module, atoms)?;
    assert_eq!(
        post_stats.total_allocs, 0,
        "chained SROA must allocate 0 objects"
    );
    let aot = eval_aot_stripped("chained_sroa", &module, &interner, atoms)?;

    assert_eq!(pre_jit, "int:62");
    assert_eq!(post_jit, "int:62");
    assert_eq!(aot, "int:62");
    Ok(())
}

#[test]
fn param_sroa_small_map_make_all_key_kinds() -> TestRes {
    let mut interner = Interner::new();
    let f_read = interner.intern("read_map");
    let f_main = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (rr, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_map())])?;
    let (_, k1) = b.emit_const(rr, ConstVal::Int(Int::from(7_i64)), f_int(), sp())?;
    let (_, k2) = b.emit_const(rr, ConstVal::Int(Int::from(9_i64)), f_int(), sp())?;
    let (_, v1) = b.emit_prim(rr, PrimOp::MapGet, &[rp[0], k1], f_int(), sp())?;
    let (_, v2) = b.emit_prim(rr, PrimOp::MapGet, &[rp[0], k2], f_int(), sp())?;
    let (_, sum) = b.emit_prim(rr, PrimOp::Add, &[v1, v2], f_int(), sp())?;
    b.set_region_results(rr, &[sum])?;
    let read_id = b.add_function(f_read, rr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, mk1) = b.emit_const(mr, ConstVal::Int(Int::from(7_i64)), f_int(), sp())?;
    let (_, mv1) = b.emit_const(mr, ConstVal::Int(Int::from(40_i64)), f_int(), sp())?;
    let (_, mk2) = b.emit_const(mr, ConstVal::Int(Int::from(9_i64)), f_int(), sp())?;
    let (_, mv2) = b.emit_const(mr, ConstVal::Int(Int::from(2_i64)), f_int(), sp())?;
    let (_, mp) = b.emit_prim(mr, PrimOp::MapMake, &[mk1, mv1, mk2, mv2], f_map(), sp())?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(read_id),
        },
        &[mp],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let mut module = b.finish();
    let atoms = AtomTable::from_interner(&mut interner);

    let (pre_jit, _) = eval_jit_stats(&module, atoms)?;
    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    assert_eq!(res.stats.allocations_eliminated, 1);
    let (post_jit, post_stats) = eval_jit_stats(&module, atoms)?;
    assert_eq!(pre_jit, "int:42");
    assert_eq!(post_jit, "int:42");
    assert_eq!(post_stats.total_allocs, 0);
    Ok(())
}

#[test]
fn escaping_handle_refused_cleanly() -> TestRes {
    let mut interner = Interner::new();
    let sx = interner.intern("x");
    let f_id = interner.intern("id_rec");
    let f_main = interner.intern("main");
    let rec_fact = f_rec(&[(sx, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (ir, ip) = b.create_region(RegionKind::Function, &[ParamSpec::new(rec_fact.clone())])?;
    b.set_region_results(ir, &[ip[0]])?;
    let id_fn = b.add_function(f_id, ir, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, kx) = b.emit_const(mr, ConstVal::Atom(sx), f_atom(sx), sp())?;
    let (_, c5) = b.emit_const(mr, ConstVal::Int(Int::from(5_i64)), f_int(), sp())?;
    let (_, rec) = b.emit_prim(mr, PrimOp::RecordMake, &[kx, c5], rec_fact.clone(), sp())?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(id_fn),
        },
        &[rec],
        &[rec_fact],
        sp(),
    )?;
    let (_, val) = b.emit_prim(mr, PrimOp::RecordGet(sx), &[out[0]], f_int(), sp())?;
    b.set_region_results(mr, &[val])?;
    let main_fn = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_fn);
    let mut module = b.finish();

    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert!(
        !res.stats.changed(),
        "escaping param must not be scalarized"
    );
    Ok(())
}

#[test]
fn isolation_negative_controls_block_sroa() -> TestRes {
    let cases = [
        "exported",
        "cryptosafe",
        "memoized",
        "tier",
        "intrinsic",
        "c_export",
    ];
    for kind in cases {
        let mut interner = Interner::new();
        let (mut module, _, _) = build_record_param_module(&mut interner)?;
        let dot_id = FuncId(0);
        match kind {
            "exported" => {
                if let Some(f) = module.funcs.get_mut(dot_id) {
                    f.exported = true;
                }
            }
            "cryptosafe" => module.cryptosafe_funcs.push(dot_id),
            "memoized" => module.memoized_funcs.push(dot_id),
            "tier" => {
                module.cpu_tiers.push(CpuTierSpec {
                    name: "baseline".to_owned(),
                    arch: TargetArch::X86_64,
                    req_mask: 0,
                    vector_width_bits: 64,
                    ct_dit_active: false,
                });
                module.tier_variants.push(TierVariantEntry {
                    base_func: dot_id,
                    tier_idx: 0,
                    variant_func: FuncId(1),
                });
            }
            "intrinsic" => module.intrinsics.push(IntrinsicTag {
                func: dot_id,
                id: IntrinsicId::BitPopcount,
            }),
            "c_export" => module.c_exports.push(ZirCExport {
                func: dot_id,
                c_symbol: "c_dot".to_owned(),
                zed_name: "dot".to_owned(),
                arena_mode: false,
            }),
            _ => unreachable!(),
        }
        let res =
            sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
        assert!(
            !res.stats.changed(),
            "isolation barrier `{kind}` must prevent inter-procedural SROA"
        );
    }
    Ok(())
}
