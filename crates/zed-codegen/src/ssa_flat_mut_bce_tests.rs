//! Unit + JIT differential tests for preheader affine mutable flat-vector BCE.

use std::error::Error;

use cranelift_codegen::ir::Value;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::{HoistedMutFlat, HoistedMutFlatTable, affine_offset, collect_flat_accesses};
use crate::{JitConfig, JitModule};

type TestRes = Result<(), Box<dyn Error>>;
type BuildRes<T> = Result<T, Box<dyn Error>>;

const ARR_LEN: usize = 8;

fn sp() -> Span {
    Span::synthetic()
}
fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec::new(f.clone())
}
fn int_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn konst(b: &mut ModuleBuilder, r: RegionId, v: i64) -> BuildRes<ValueId> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), int_f(v, v), sp())?
            .1,
    )
}

#[test]
fn hoisted_mut_flat_table_tracks_proven_indices_per_header() {
    let mut tbl = HoistedMutFlatTable::default();
    let hdr = HoistedMutFlat {
        pre_ptr: Value::from_u32(1),
        obj_tag: Value::from_u32(2),
        len: Value::from_u32(3),
    };
    let other = HoistedMutFlat {
        pre_ptr: Value::from_u32(9),
        ..hdr
    };
    let idx = ValueId(4);
    assert!(!tbl.proves_idx(Some(idx), hdr));
    assert!(tbl.bce.insert((idx, hdr.pre_ptr)));
    assert!(tbl.proves_idx(Some(idx), hdr));
    assert!(!tbl.proves_idx(Some(idx), other));
    assert!(!tbl.proves_idx(None, hdr));
    assert!(tbl.insert(idx, hdr).is_none());
    tbl.restore(vec![(idx, Some(other)), (idx, None)]);
    assert_eq!(tbl.get(idx).map(|h| h.pre_ptr), Some(other.pre_ptr));
}

/// Builds `iv`-relative index shapes across `ElseHandle`, `Gamma`, and `LoadParam`.
#[test]
fn affine_offset_resolves_nested_params_and_rejects_non_affine() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let i_f = int_f(0, 100);
    let (_, r, fp) = b.begin_function(it.intern("aff"), &[ps(&i_f), ps(&i_f)], true, sp())?;
    let (iv, other) = (fp[0], fp[1]);
    let (one, two, huge) = (
        konst(&mut b, r, 1)?,
        konst(&mut b, r, 2)?,
        konst(&mut b, r, 1 << 21)?,
    );
    let (_, plus1) = b.emit_prim(r, PrimOp::Add, &[iv, one], i_f.clone(), sp())?;
    let (_, one_plus) = b.emit_prim(r, PrimOp::Add, &[two, iv], i_f.clone(), sp())?;
    let (_, minus2) = b.emit_prim(r, PrimOp::Sub, &[plus1, two], i_f.clone(), sp())?;
    let (_, far) = b.emit_prim(r, PrimOp::Add, &[iv, huge], i_f.clone(), sp())?;
    let (_, mul) = b.emit_prim(r, PrimOp::Mul, &[iv, two], i_f.clone(), sp())?;
    let (_, dyn_add) = b.emit_prim(r, PrimOp::Add, &[iv, other], i_f.clone(), sp())?;
    let (_, sub_dyn) = b.emit_prim(r, PrimOp::Sub, &[iv, other], i_f.clone(), sp())?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&i_f)])?;
    let (_, lp) = b.emit_load_param(eb, 0, i_f.clone(), sp())?;
    let (_, in_else) = b.emit_prim(eb, PrimOp::Add, &[lp, one], i_f.clone(), sp())?;
    b.set_region_results(eb, &[in_else])?;
    let (_, _eh) =
        b.emit_else_handle(r, eb, &[], None, &[plus1], std::slice::from_ref(&i_f), sp())?;
    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &[ps(&i_f)])?;
    b.set_region_results(br0, &[bp0[0]])?;
    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ps(&i_f)])?;
    b.set_region_results(br1, &[bp1[0]])?;
    let (_, pred) = b.emit_const(r, ConstVal::Bool(true), bool_f(), sp())?;
    b.emit_gamma(
        r,
        pred,
        &[minus2],
        &[br0, br1],
        std::slice::from_ref(&i_f),
        sp(),
    )?;
    // Chain of 9 additions exceeds the 8-hop affine_offset depth cap -> None.
    let mut deep = iv;
    for _ in 0..9 {
        deep = b
            .emit_prim(r, PrimOp::Add, &[deep, one], i_f.clone(), sp())?
            .1;
    }
    // Add with non-Int const (Bool) exercises const_int_of non-Int branch -> None.
    let (_, bad_const) = b.emit_prim(r, PrimOp::Add, &[iv, pred], i_f.clone(), sp())?;
    // Add with non-Const NodeOutput operand exercises const_int_of non-Const -> None.
    let (_, non_const_add) = b.emit_prim(r, PrimOp::Add, &[iv, plus1], i_f.clone(), sp())?;
    // Nested Theta inside r exercises collect_flat_accesses Theta arm.
    let (ntb, ntp) = b.create_region(RegionKind::ThetaBody, &[ps(&i_f)])?;
    b.set_region_results(ntb, &[pred, ntp[0]])?;
    b.emit_theta(r, ntb, &[iv], std::slice::from_ref(&i_f), sp())?;
    b.set_region_results(r, &[iv])?;
    let m = b.finish();
    assert!(collect_flat_accesses(&m, r).is_empty());
    assert!(collect_flat_accesses(&m, RegionId(99_999)).is_empty());
    let off = |v| affine_offset(&m, v, iv);
    assert_eq!(off(iv), Some(0));
    assert_eq!(off(plus1), Some(1));
    assert_eq!(off(one_plus), Some(2));
    assert_eq!(off(minus2), Some(-1));
    assert_eq!(off(ebp[0]), Some(1));
    assert_eq!(off(lp), Some(1));
    assert_eq!(off(in_else), Some(2));
    assert_eq!(off(bp1[0]), Some(-1));
    for bad in [
        far,
        mul,
        dyn_add,
        sub_dyn,
        other,
        one,
        deep,
        bad_const,
        non_const_add,
    ] {
        assert_eq!(off(bad), None);
    }
    assert_eq!(off(ValueId(99_999)), None);
    Ok(())
}

/// Loop continuation shape: `next < n`, `iv < n`, or `next <= n`.
#[derive(Clone, Copy, Debug)]
enum Cont {
    LtNext,
    LtCur,
    LeNext,
}

/// `ElseHandle(ArrayGet(arr, idx)) else _ -> 0`.
fn else_get(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    region: RegionId,
    arr: ValueId,
    idx: ValueId,
) -> BuildRes<ValueId> {
    let val_f = int_f(0, 1_000);
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&arr_f()), ps(&int_f(0, 21))])?;
    let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], val_f.clone(), sp())?;
    b.set_region_results(eb, &[g])?;
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let mut handler = || -> BuildRes<RegionId> {
        let (h, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ps(&atom_f), ps(&arr_f()), ps(&int_f(0, 21))],
        )?;
        let z = konst(b, h, 0)?;
        b.set_region_results(h, &[z])?;
        Ok(h)
    };
    let (ea, ed) = (handler()?, handler()?);
    let arm = ElseArm {
        atom: it.intern("outOfBounds"),
        handler: ea,
    };
    let outs = b.emit_else_handle(region, eb, &[arm], Some(ed), &[arr, idx], &[val_f], sp())?;
    Ok(outs.1[0])
}

/// `bce(s, n)`: `r = [10..=80]`; loop `j = s`: `r[j] = (r[j + 1] else 0) + j`;
/// returns `sum((i + 1) * r[i])`.
fn build_bce_module(it: &mut Interner, cont: Cont) -> BuildRes<ZirModule> {
    let mut b = ModuleBuilder::new();
    let j_f = int_f(0, 20);
    let (fid, r, fp) = b.begin_function(it.intern("bce"), &[ps(&j_f), ps(&j_f)], true, sp())?;
    b.set_entry(fid);
    let (s, n) = (fp[0], fp[1]);
    let mut elems = Vec::with_capacity(ARR_LEN);
    for k in 1..=ARR_LEN {
        elems.push(konst(&mut b, r, i64::try_from(k)? * 10)?);
    }
    let (_, arr0) = b.emit_prim(r, PrimOp::ArrayMake, &elems, arr_f(), sp())?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ps(&j_f), ps(&arr_f())])?;
    let one = konst(&mut b, tb, 1)?;
    let (_, next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(0, 21), sp())?;
    let g = else_get(&mut b, it, tb, tp[1], next)?;
    let (_, v) = b.emit_prim(tb, PrimOp::Add, &[g, tp[0]], int_f(0, 1_100), sp())?;
    let (_, set) = b.emit_prim(tb, PrimOp::ArraySet, &[tp[1], tp[0], v], arr_f(), sp())?;
    let (op, lhs) = match cont {
        Cont::LtNext => (PrimOp::Lt, next),
        Cont::LtCur => (PrimOp::Lt, tp[0]),
        Cont::LeNext => (PrimOp::Le, next),
    };
    let (_, go) = b.emit_prim(tb, op, &[lhs, n], bool_f(), sp())?;
    b.set_region_results(tb, &[go, next, set])?;
    let (_, outs) = b.emit_theta(r, tb, &[s, arr0], &[j_f, arr_f()], sp())?;
    let mut acc = konst(&mut b, r, 0)?;
    for i in 0..ARR_LEN {
        let iv = i64::try_from(i)?;
        let idx = konst(&mut b, r, iv)?;
        let w = konst(&mut b, r, iv + 1)?;
        let (_, x) = b.emit_prim(r, PrimOp::ArrayGet, &[outs[1], idx], int_f(0, 1_100), sp())?;
        let (_, p) = b.emit_prim(r, PrimOp::Mul, &[x, w], int_f(0, 9_000), sp())?;
        acc = b
            .emit_prim(r, PrimOp::Add, &[acc, p], int_f(0, 80_000), sp())?
            .1;
    }
    b.set_region_results(r, &[acc])?;
    Ok(b.finish())
}

fn expected(cont: Cont, s: usize, n: usize) -> i64 {
    let mut r: Vec<i64> = (1..=8).map(|k| k * 10).collect();
    let mut j = s;
    loop {
        let g = r.get(j + 1).copied().unwrap_or(0);
        r[j] = g + i64::try_from(j).unwrap_or(0);
        let go = match cont {
            Cont::LtNext => j + 1 < n,
            Cont::LtCur => j < n,
            Cont::LeNext => j < n,
        };
        if !go {
            break;
        }
        j += 1;
    }
    r.iter().zip(1..).map(|(x, w)| x * w).sum()
}

#[test]
fn affine_bce_loops_match_reference_on_proven_and_failing_preheaders() -> TestRes {
    let cases: [(Cont, &[(usize, usize)]); 3] = [
        (
            Cont::LtNext,
            &[(0, 7), (0, 8), (2, 5), (7, 3), (6, 6), (0, 0)],
        ),
        (Cont::LtCur, &[(0, 6), (0, 7), (3, 1), (7, 0)]),
        (Cont::LeNext, &[(0, 6), (0, 7), (5, 5), (7, 2)]),
    ];
    for (cont, runs) in cases {
        let mut it = Interner::new();
        let m = build_bce_module(&mut it, cont)?;
        let rc = plan_module_rc(&m)?;
        for enable_proof_opts in [true, false] {
            let cfg = JitConfig {
                enable_proof_opts,
                ..JitConfig::default()
            };
            let jit = JitModule::compile(&m, &rc, cfg)?;
            for &(s, n) in runs {
                let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
                let sw = OwnedWord::int(i64::try_from(s)?);
                let nw = OwnedWord::int(i64::try_from(n)?);
                let out = jit.call_by_name_owned(it.intern("bce"), &mut ctx, &[&sw, &nw])?;
                let want = expected(cont, s, n);
                assert_eq!(out.as_int(), Some(want), "{cont:?} s={s} n={n}");
                for w in [out, sw, nw] {
                    let _ = ctx.heap.release(w);
                }
                assert_eq!(ctx.heap.live_objects(), 0);
            }
        }
    }
    Ok(())
}

#[test]
fn collect_flat_accesses_walks_else_gamma_and_theta_bodies() -> TestRes {
    let mut it = Interner::new();
    let m = build_bce_module(&mut it, Cont::LtNext)?;
    let entry = m.entry.and_then(|f| m.funcs.get(f)).map(|f| f.body);
    let body = entry.ok_or("missing entry")?;
    let all = collect_flat_accesses(&m, body);
    assert_eq!(all.len(), ARR_LEN + 2);
    assert!(collect_flat_accesses(&m, RegionId(99_999)).is_empty());
    Ok(())
}
