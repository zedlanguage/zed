//! Regression tests for shifted `#allocFailed` atom routing across constant
//! constructors, collection/closure/record/atom-wrap shims, host `rt_owned`
//! conversions, and repeated-slot `proof_taint` propagation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, ValRepr, analyze_module_opts, rt_owned,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{RtContext, RtError, builtin_atom};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

fn shifted_interner_and_atoms() -> (Interner, AtomTable) {
    let mut interner = Interner::new();
    for i in 0..48 {
        let _ = interner.intern(&format!("preload_sym_{i}"));
    }
    let atoms = AtomTable::from_interner(&mut interner);
    assert_ne!(atoms.alloc_failed, builtin_atom::ALLOC_FAILED);
    assert_ne!(atoms.type_mismatch, builtin_atom::TYPE_MISMATCH);
    (interner, atoms)
}

fn run_zero_budget_module(
    module: ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<Option<u32>, Box<dyn Error>> {
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut rt = RtContext::with_limits(64, 0);
    let out = jit.call_entry_owned(&mut rt)?;
    let atom = out.as_atom();
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(atom)
}

fn const_module(
    interner: &mut Interner,
    val: ConstVal,
    ty: ZirType,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, v) = b.emit_const(body, val, EdgeFact::typed(ty), sp)?;
    b.set_region_results(body, &[v])?;
    Ok(b.finish())
}

fn arith_overflow_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, max_v) = b.emit_const(body, ConstVal::Int(Int::from(i64::MAX)), int_f.clone(), sp)?;
    let (_, one_v) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[max_v, one_v], int_f, sp)?;
    b.set_region_results(body, &[sum])?;
    Ok(b.finish())
}

fn alloc_prim_module(
    interner: &mut Interner,
    op: PrimOp,
    args: &[ConstVal],
    out_ty: ZirType,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let mut ins = Vec::with_capacity(args.len());
    for arg in args {
        let ty = match arg {
            ConstVal::Atom(sym) => ZirType::Atom(Some(*sym)),
            _ => ZirType::Int,
        };
        let (_, v) = b.emit_const(body, arg.clone(), EdgeFact::typed(ty), sp)?;
        ins.push(v);
    }
    let (_, out) = b.emit_prim(body, op, &ins, EdgeFact::typed(out_ty), sp)?;
    b.set_region_results(body, &[out])?;
    Ok(b.finish())
}

fn closure_alloc_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (lam_body, lam_ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b.set_region_results(lam_body, &[lam_ps[0]])?;
    let (_, clo) = b.emit_lambda(body, lam_body, 1, 1, &[], EdgeFact::unknown(), sp)?;
    b.set_region_results(body, &[clo])?;
    Ok(b.finish())
}

#[test]
fn shifted_interner_zero_budget_oom_routes_module_alloc_failed_atom() -> Result<(), Box<dyn Error>>
{
    let (mut interner, atoms) = shifted_interner_and_atoms();
    let two_pow_63 = Int::from(i128::from(i64::MAX) + 1);
    let rat_val = Rat::new(Int::from(7), Int::from(3))?;
    let field_sym = interner.intern("field_a");
    let wrap_sym = interner.intern("customErr");

    for enable_proof_opts in [false, true] {
        let cases: Vec<(&str, ZirModule)> = vec![
            (
                "bigint_2_pow_63",
                const_module(
                    &mut interner,
                    ConstVal::Int(two_pow_63.clone()),
                    ZirType::Int,
                )?,
            ),
            (
                "string_const",
                const_module(
                    &mut interner,
                    ConstVal::Str("hello shifted alloc".to_owned()),
                    ZirType::Str,
                )?,
            ),
            (
                "bytes_const",
                const_module(
                    &mut interner,
                    ConstVal::Bytes(vec![
                        0xde, 0xad, 0xbe, 0xef, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
                        0x09, 0x0a, 0x0b, 0x0c,
                    ]),
                    ZirType::Bytes,
                )?,
            ),
            (
                "rat_const",
                const_module(&mut interner, ConstVal::Rat(rat_val.clone()), ZirType::Rat)?,
            ),
            ("arith_overflow", arith_overflow_module(&mut interner)?),
            (
                "tuple_make",
                alloc_prim_module(
                    &mut interner,
                    PrimOp::TupleMake,
                    &[ConstVal::Int(Int::from(1)), ConstVal::Int(Int::from(2))],
                    ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
                )?,
            ),
            (
                "array_make",
                alloc_prim_module(
                    &mut interner,
                    PrimOp::ArrayMake,
                    &[ConstVal::Int(Int::from(1)), ConstVal::Int(Int::from(2))],
                    ZirType::Array(Box::new(ZirType::Int)),
                )?,
            ),
            (
                "record_make",
                alloc_prim_module(
                    &mut interner,
                    PrimOp::RecordMake,
                    &[ConstVal::Atom(field_sym), ConstVal::Int(Int::from(9))],
                    ZirType::Record(vec![(field_sym, ZirType::Int)]),
                )?,
            ),
            (
                "atom_wrap",
                alloc_prim_module(
                    &mut interner,
                    PrimOp::AtomWrap(wrap_sym),
                    &[ConstVal::Int(Int::from(42))],
                    ZirType::Atom(Some(wrap_sym)),
                )?,
            ),
            ("closure_new", closure_alloc_module(&mut interner)?),
        ];

        for (label, module) in cases {
            let got = run_zero_budget_module(module, atoms, enable_proof_opts)?;
            assert_eq!(
                got,
                Some(atoms.alloc_failed),
                "case `{label}` (proof_opts={enable_proof_opts}) returned wrong OOM atom"
            );
        }
    }
    Ok(())
}

#[test]
fn rt_owned_try_and_shifted_atom_helpers_do_not_leak_on_oom() -> Result<(), Box<dyn Error>> {
    let (_, atoms) = shifted_interner_and_atoms();
    let big_num = Int::from(i128::from(i64::MAX) + 7);
    let big_den = Int::from(i128::from(i64::MAX) + 11);
    let big_rat = Rat::new(big_num.clone(), big_den)?;

    // Zero-budget heap fails cleanly on try_* and returns shifted atom on *_with_atom.
    let mut oom = RtContext::with_limits(64, 0);
    assert!(matches!(
        rt_owned::try_int_to_owned_word(&mut oom, &big_num),
        Err(RtError::OutOfMemory { .. })
    ));
    assert!(matches!(
        rt_owned::try_rat_to_owned_word(&mut oom, &big_rat),
        Err(RtError::OutOfMemory { .. })
    ));
    let w_int = rt_owned::int_to_owned_word_with_atom(&mut oom, &big_num, atoms.alloc_failed);
    assert_eq!(w_int.as_atom(), Some(atoms.alloc_failed));
    let w_rat = rt_owned::rat_to_owned_word_with_atom(&mut oom, &big_rat, atoms.alloc_failed);
    assert_eq!(w_rat.as_atom(), Some(atoms.alloc_failed));
    assert_eq!(oom.heap.live_objects(), 0);

    // Partial-budget heap allows numerator BigInt allocation, fails denominator BigInt,
    // and releases the numerator without leaking.
    let mut partial = RtContext::with_limits(64, 48);
    assert!(matches!(
        rt_owned::try_rat_to_owned_word(&mut partial, &big_rat),
        Err(RtError::OutOfMemory { .. })
    ));
    assert_eq!(partial.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn proof_taint_propagates_repeated_input_slots_across_all_control_nodes()
-> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bounded = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));

    let (callee_fid, callee_r, callee_ps) = b.begin_function(
        interner.intern("dup_callee"),
        &[
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
        true,
        sp,
    )?;
    b.set_region_results(callee_r, &[callee_ps[1]])?;

    let (main_fid, root, ps) = b.begin_function(
        interner.intern("dup_main"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    b.set_entry(main_fid);
    let tainted = ps[0];

    // Gamma uses `tainted` as selector (slot 0) AND twice as captures (slots 1 and 2).
    let (br0, br0_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
    )?;
    b.set_region_results(br0, &[br0_ps[1]])?;
    let (br1, br1_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
    )?;
    b.set_region_results(br1, &[br1_ps[0]])?;
    let (_, g_outs) = b.emit_gamma(
        root,
        tainted,
        &[tainted, tainted],
        &[br0, br1],
        std::slice::from_ref(&bounded),
        sp,
    )?;

    // Direct call passes the same tainted value in both argument slots (0 and 1).
    let (_, call_outs) = b.emit_apply(
        root,
        ApplyTarget::Direct(callee_fid),
        &[g_outs[0], g_outs[0]],
        std::slice::from_ref(&bounded),
        sp,
    )?;

    // ElseHandle with arm + default arm captures `tainted` in two slots.
    let (eh_body, eh_body_ps) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
    )?;
    b.set_region_results(eh_body, &[eh_body_ps[1]])?;
    let (eh_arm, eh_arm_ps) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
    )?;
    b.set_region_results(eh_arm, &[eh_arm_ps[2]])?;
    let (eh_def, eh_def_ps) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(bounded.clone()),
            ParamSpec::new(bounded.clone()),
        ],
    )?;
    b.set_region_results(eh_def, &[eh_def_ps[2]])?;
    let err_sym = interner.intern("myErr");
    let (_, eh_outs) = b.emit_else_handle(
        root,
        eh_body,
        &[ElseArm {
            atom: err_sym,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[call_outs[0], call_outs[0]],
        &[bounded],
        sp,
    )?;
    b.set_region_results(root, &[eh_outs[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let plan = analyze_module_opts(&m, &rc, true);
    for vid in [
        br0_ps[0],
        br0_ps[1],
        br1_ps[0],
        br1_ps[1],
        callee_ps[0],
        callee_ps[1],
        eh_body_ps[0],
        eh_body_ps[1],
        eh_arm_ps[1],
        eh_arm_ps[2],
        eh_def_ps[1],
        eh_def_ps[2],
    ] {
        assert_eq!(
            plan.repr(vid),
            ValRepr::BoxedWord,
            "expected repeated-slot consumer {vid:?} to receive BoxedWord taint"
        );
    }
    Ok(())
}
