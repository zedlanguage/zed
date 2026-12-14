//! Targeted unit coverage for `coll_ops` (`RangeContains` type-test/interval-set/range
//! dispatch, `SetMake` arities, `MapSet`/`MapGet`/`MapLen` fast paths, `ArrayPop` restitute
//! + fallback, and `Range*` deferred reuse vs non-reuse lowering).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, INTERVAL_SET_MAKE_MAGIC, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, TestIntervalSetSpec, TypeTestCarrier, TypeTestNode,
    TypeTestSpec, ValueId, ZirInterval, ZirModule, ZirType, apply_alias_facts,
    emit_test_interval_set, plan_module_rc, validate_module,
};

use crate::{
    AtomTable, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_module_codegen,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn i64_f() -> EdgeFact {
    iv_f(0, 100)
}
fn iv_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn unk_f() -> EdgeFact {
    EdgeFact::unknown()
}

fn emit_type_tests(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    ps: &[ValueId],
    atom_v: ValueId,
) -> Result<Vec<ValueId>, Box<dyn Error>> {
    use TypeTestCarrier as C;
    let specs = [
        (TypeTestSpec::carrier(C::Int, false), ps[0]),
        (TypeTestSpec::carrier(C::Bool, true), ps[1]),
        (TypeTestSpec::carrier(C::Float, false), ps[2]),
        (TypeTestSpec::carrier(C::Unit, false), ps[3]),
        (TypeTestSpec::carrier(C::AnyAtom, false), atom_v),
        (TypeTestSpec::carrier(C::Unit, false), ps[4]),
        (TypeTestSpec::carrier(C::Bool, false), ps[4]),
        (TypeTestSpec::carrier(C::Float, false), ps[4]),
        (TypeTestSpec::carrier(C::Any, false), ps[4]),
        (TypeTestSpec::carrier(C::Never, true), ps[4]),
        (
            TypeTestSpec {
                negated: false,
                root: 1,
                nodes: vec![TypeTestNode::Carrier(C::Int), TypeTestNode::Array(0)],
            },
            ps[4],
        ),
    ];
    let u_f = EdgeFact::typed(ZirType::Unit);
    let mut hits = Vec::with_capacity(specs.len());
    for (spec, val) in specs {
        let (_, desc) = b.emit_const(r, ConstVal::Bytes(spec.encode()), u_f.clone(), sp())?;
        hits.push(
            b.emit_prim(r, PrimOp::RangeContains, &[desc, val], bool_f(), sp())?
                .1,
        );
    }
    Ok(hits)
}

fn compile_and_inspect(
    zir: &mut ZirModule,
    it: &mut Interner,
    inspect_both: bool,
) -> Result<JitModule, Box<dyn Error>> {
    validate_module(zir)?;
    let rc = plan_module_rc(zir)?;
    apply_alias_facts(zir, &rc);
    let atoms = AtomTable::from_interner(it);
    if inspect_both {
        for enable_proof_opts in [true, false] {
            let cfg = InspectConfig {
                opt_level: OptLevel::Speed,
                emit: EmitKind::Clif,
                enable_proof_opts,
            };
            let _ = inspect_module_codegen(zir, &rc, atoms, None, cfg)?;
        }
    }
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    Ok(JitModule::compile(zir, &rc, jcfg)?)
}

#[test]
fn coll_ops_range_contains_type_test_interval_set_and_set_make_arities() -> Res {
    let mut it = Interner::new();
    let atom_ok = it.intern("ok");
    let mut b = ModuleBuilder::new();
    let pspecs = [
        ParamSpec::new(i64_f()),
        ParamSpec::new(bool_f()),
        ParamSpec::new(EdgeFact::typed(ZirType::F64)),
        ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
        ParamSpec::new(unk_f()),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("coll_dispatch"), &pspecs, true, sp())?;
    b.set_entry(fid);
    let (_, atom_v) = b.emit_const(
        r,
        ConstVal::Atom(atom_ok),
        EdgeFact::typed(ZirType::Atom(Some(atom_ok))),
        sp(),
    )?;
    let mut hits = emit_type_tests(&mut b, r, &ps, atom_v)?;

    let iv_spec = TestIntervalSetSpec::new(vec![ZirInterval { lo: 1, hi: 10 }], false);
    let (_, iv_hit) = emit_test_interval_set(&mut b, r, ps[0], &iv_spec, sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), i64_f(), sp())?;
    let (_, c5) = b.emit_const(r, ConstVal::Int(Int::from(5)), i64_f(), sp())?;
    let (_, s0) = b.emit_prim(r, PrimOp::SetMake, &[], unk_f(), sp())?;
    let (_, s1) = b.emit_prim(r, PrimOp::SetMake, &[c1], unk_f(), sp())?;
    let (_, s2) = b.emit_prim(r, PrimOp::SetMake, &[c1, c5], unk_f(), sp())?;
    let (_, sl0) = b.emit_prim(r, PrimOp::SetLen, &[s0], i64_f(), sp())?;
    let (_, sl1) = b.emit_prim(r, PrimOp::SetLen, &[s1], i64_f(), sp())?;
    let (_, sl2) = b.emit_prim(r, PrimOp::SetLen, &[s2], i64_f(), sp())?;
    let (_, magic) = b.emit_const(
        r,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, rng) = b.emit_prim(
        r,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c5],
        rng_f,
        sp(),
    )?;
    let (_, iset) = b.emit_prim(r, PrimOp::SetMake, &[magic, rng], unk_f(), sp())?;
    let (_, rc_plain) = b.emit_prim(r, PrimOp::RangeContains, &[iset, ps[0]], bool_f(), sp())?;
    hits.extend([iv_hit, rc_plain, sl0, sl1, sl2]);
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &hits, unk_f(), sp())?;
    b.set_region_results(r, &[out])?;

    let mut zir = b.finish();
    let jit = compile_and_inspect(&mut zir, &mut it, false)?;
    let mut rt = RtContext::default();
    let args = [
        OwnedWord::int(3),
        OwnedWord::bool(false),
        OwnedWord::f64(1.5),
        OwnedWord::unit(),
        OwnedWord::int(7),
    ];
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let res = jit.call_func_owned(fid, &mut rt, &refs)?;
    rt.heap.release(res)?;
    for a in args {
        rt.heap.release(a)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn coll_ops_map_set_fast_array_pop_and_range_reuse_modes() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));

    let pspecs = [ParamSpec::new(i64_f()), ParamSpec::new(unk_f())];
    let (fid, r, ps) = b.begin_function(it.intern("coll_fast"), &pspecs, true, sp())?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), i64_f(), sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), i64_f(), sp())?;
    let (_, c5) = b.emit_const(r, ConstVal::Int(Int::from(5)), i64_f(), sp())?;

    let (_, m0) = b.emit_prim(r, PrimOp::MapMake, &[c0, c1], map_f.clone(), sp())?;
    let (_, m1) = b.emit_prim(r, PrimOp::MapSet, &[m0, c1, ps[0]], map_f, sp())?;
    let (_, m2) = b.emit_prim(r, PrimOp::MapSet, &[m1, ps[1], c5], unk_f(), sp())?;
    let (_, mg) = b.emit_prim(r, PrimOp::MapGet, &[m2, c1], i64_f(), sp())?;
    let (_, ml) = b.emit_prim(r, PrimOp::MapLen, &[m2], i64_f(), sp())?;
    let _ = b.emit_prim(r, PrimOp::MapContains, &[m2, c1], bool_f(), sp())?;
    let _ = b.emit_prim(r, PrimOp::MapKeys, &[m2], unk_f(), sp())?;
    let _ = b.emit_prim(r, PrimOp::MapValues, &[m2], unk_f(), sp())?;
    let _ = b.emit_prim(r, PrimOp::MapRemove, &[m2, c0], unk_f(), sp())?;

    let (_, a0) = b.emit_prim(r, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp())?;
    let (_, a1) = b.emit_prim(r, PrimOp::ArrayPush, &[a0, c5], arr_f.clone(), sp())?;
    let (_, a2) = b.emit_prim(r, PrimOp::ArraySet, &[a1, c0, ps[0]], arr_f.clone(), sp())?;
    let (_, a3) = b.emit_prim(r, PrimOp::ArrayConcat, &[a2, a2], arr_f, sp())?;
    let (_, ap) = b.emit_prim(r, PrimOp::ArrayPop, &[a3], unk_f(), sp())?;
    let (_, ap_v) = b.emit_prim(r, PrimOp::TupleGet(1), &[ap], i64_f(), sp())?;

    let (_, r0) = b.emit_prim(
        r,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        rng_f.clone(),
        sp(),
    )?;
    let (_, r1) = b.emit_prim(r, PrimOp::RangeSlice, &[r0, c1, c5], rng_f.clone(), sp())?;
    let (_, rl) = b.emit_prim(r, PrimOp::RangeLen, &[r1], i64_f(), sp())?;
    let (_, ro) = b.emit_prim(r, PrimOp::RangeMakeOpen, &[c1], rng_f, sp())?;
    let (_, rg) = b.emit_prim(r, PrimOp::RangeGet, &[ro, c1], i64_f(), sp())?;

    let (_, s1) = b.emit_prim(r, PrimOp::Add, &[mg, ml], i64_f(), sp())?;
    let (_, s2) = b.emit_prim(r, PrimOp::Add, &[s1, ap_v], i64_f(), sp())?;
    let (_, s3) = b.emit_prim(r, PrimOp::Add, &[s2, rl], i64_f(), sp())?;
    let (_, tot) = b.emit_prim(r, PrimOp::Add, &[s3, rg], i64_f(), sp())?;
    b.set_region_results(r, &[tot])?;

    let mut zir = b.finish();
    let jit = compile_and_inspect(&mut zir, &mut it, true)?;
    let mut rt = RtContext::default();
    let (a0, a1) = (OwnedWord::int(7), OwnedWord::int(9));
    let out = jit.call_func_owned(fid, &mut rt, &[&a0, &a1])?;
    assert_eq!(out.as_ref(&rt.heap)?.as_int(), Some(21));
    rt.heap.release(out)?;
    rt.heap.release(a0)?;
    rt.heap.release(a1)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn ep(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: EdgeFact,
) -> Result<ValueId, zed_zir::ZirError> {
    Ok(b.emit_prim(r, op, ins, f, sp())?.1)
}

fn call_and_release(jit: &JitModule, fid: zed_zir::FuncId, args: [OwnedWord; 5]) -> Res {
    let mut rt = RtContext::default();
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let res = jit.call_func_owned(fid, &mut rt, &refs)?;
    rt.heap.release(res)?;
    for arg in args {
        rt.heap.release(arg)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn ssa_prim_boxed_covers_all_operand_shapes_and_fallbacks() -> Res {
    use PrimOp as P;
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let wi = EdgeFact::typed(ZirType::Int);
    let pspecs = [
        ParamSpec::new(iv_f(i64::MIN, i64::MAX)),
        ParamSpec::new(iv_f(0, 10)),
        ParamSpec::new(wi.clone()),
        ParamSpec::new(wi.clone()),
        ParamSpec::new(bool_f()),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("boxed_int_all"), &pspecs, true, sp())?;
    b.set_entry(fid);
    let (ia, ib, wa, wb, cond) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let mut outs = Vec::new();
    for op in [P::Add, P::Sub, P::Mul] {
        for pair in [[ia, ib], [wa, ib], [ib, wb], [wa, wb]] {
            outs.push(ep(&mut b, r, op, &pair, wi.clone())?);
        }
    }
    let big = outs[0];
    for (op, pair, f) in [
        (P::Pow, [ia, ib], wi.clone()),
        (P::Pow, [wa, ib], wi.clone()),
        (P::Add, [big, ib], wi.clone()),
        (P::Lt, [big, ib], bool_f()),
        (P::Lt, [ib, big], unk_f()),
    ] {
        outs.push(ep(&mut b, r, op, &pair, f)?);
    }
    for op in [P::Div, P::Mod] {
        for pair in [[wa, ib], [ib, wb], [wa, wb]] {
            outs.push(ep(&mut b, r, op, &pair, wi.clone())?);
        }
    }
    for op in [P::Eq, P::Ne, P::Lt, P::Le, P::Gt, P::Ge] {
        outs.push(ep(&mut b, r, op, &[wa, ib], bool_f())?);
        outs.push(ep(&mut b, r, op, &[ib, wb], unk_f())?);
        outs.push(ep(&mut b, r, op, &[wa, wb], bool_f())?);
    }
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let f32_bad = ep(
        &mut b,
        br_f,
        P::Add,
        &[ia, ia],
        EdgeFact::typed(ZirType::F32),
    )?;
    let f32_eq = ep(&mut b, br_f, P::Eq, &[f32_bad, f32_bad], bool_f())?;
    b.set_region_results(br_f, &[f32_eq])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_t, &[cond])?;
    let g_out = b
        .emit_gamma(r, cond, &[], &[br_f, br_t], &[bool_f()], sp())?
        .1[0];
    outs.push(g_out);
    let tup = ep(&mut b, r, P::TupleMake, &outs, unk_f())?;
    b.set_region_results(r, &[tup])?;

    let mut zir = b.finish();
    let jit = compile_and_inspect(&mut zir, &mut it, true)?;
    for (a, k, x, y) in [(10, 2, 20, 3), (i64::MAX, 2, -7, 0)] {
        let row = [
            OwnedWord::int(a),
            OwnedWord::int(k),
            OwnedWord::int(x),
            OwnedWord::int(y),
            OwnedWord::bool(true),
        ];
        call_and_release(&jit, fid, row)?;
    }
    Ok(())
}

#[test]
fn ssa_prim_euclid_covers_div_mod_small_eq_and_atom_is() -> Res {
    let mut it = Interner::new();
    let tag_sym = it.intern("wrapped");
    let mut b = ModuleBuilder::new();
    let pspecs = [
        ParamSpec::new(iv_f(i64::MIN, i64::MAX)),
        ParamSpec::new(iv_f(-50, 50)),
        ParamSpec::new(iv_f(1, 10)),
        ParamSpec::new(iv_f(-10, 10)),
        ParamSpec::new(unk_f()),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("euclid_all"), &pspecs, true, sp())?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), iv_f(1, 1), sp())?;
    let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), iv_f(2, 2), sp())?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), iv_f(3, 3), sp())?;
    let (_, cn1) = b.emit_const(r, ConstVal::Int(Int::from(-1)), iv_f(-1, -1), sp())?;
    let str_f = EdgeFact::typed(ZirType::Str);
    let byt_f = EdgeFact::typed(ZirType::Bytes);
    let (_, ss) = b.emit_const(r, ConstVal::Str("ab".into()), unk_f(), sp())?;
    let (_, ls) = b.emit_const(
        r,
        ConstVal::Str("0123456789abcdef_heap".into()),
        str_f,
        sp(),
    )?;
    let (_, sb) = b.emit_const(r, ConstVal::Bytes(vec![1, 2]), unk_f(), sp())?;
    let (_, lb) = b.emit_const(r, ConstVal::Bytes(vec![9; 24]), byt_f, sp())?;
    let aw = ep(&mut b, r, PrimOp::AtomWrap(tag_sym), &[c1], unk_f())?;
    let (_, ba) = b.emit_const(r, ConstVal::Atom(tag_sym), unk_f(), sp())?;
    let mut outs = Vec::new();
    for rhs in [c1, c2, c3, ps[2]] {
        outs.push(ep(&mut b, r, PrimOp::Div, &[ps[1], rhs], unk_f())?);
        outs.push(ep(&mut b, r, PrimOp::Mod, &[ps[1], rhs], unk_f())?);
    }
    for (op, pair) in [
        (PrimOp::Div, [ps[1], cn1]),
        (PrimOp::Div, [ps[0], cn1]),
        (PrimOp::Div, [ps[0], ps[3]]),
        (PrimOp::Mod, [ps[0], ps[3]]),
    ] {
        outs.push(ep(&mut b, r, op, &pair, unk_f())?);
    }
    for (op, lhs) in [
        (PrimOp::Eq, ss),
        (PrimOp::Ne, sb),
        (PrimOp::Eq, ls),
        (PrimOp::Ne, lb),
    ] {
        outs.push(ep(&mut b, r, op, &[lhs, ps[4]], bool_f())?);
    }
    for v in [ba, aw, ls, ps[4]] {
        outs.push(ep(&mut b, r, PrimOp::AtomIs(tag_sym), &[v], bool_f())?);
    }
    let tup = ep(&mut b, r, PrimOp::TupleMake, &outs, unk_f())?;
    b.set_region_results(r, &[tup])?;

    let mut zir = b.finish();
    let jit = compile_and_inspect(&mut zir, &mut it, true)?;
    for (big, s, p, d) in [(17, -7, 3, 5), (i64::MIN, 9, 4, -1), (17, -7, 3, 0)] {
        call_and_release(
            &jit,
            fid,
            [
                OwnedWord::int(big),
                OwnedWord::int(s),
                OwnedWord::int(p),
                OwnedWord::int(d),
                OwnedWord::int(1),
            ],
        )?;
    }
    Ok(())
}
