//! Regression and differential parity tests for `zir_to_kernel` / `zir_to_kernel_coll`
//! when a module mixes automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`)
//! with parallel reductions (`><`), prefix scans (`.scan`), collection/remap
//! primitives, atom payload extraction, and exported sibling functions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::{elaborate_module_source, zir_module_to_kernel_oracle};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_span::{FileId, Span};
use zed_zir::par_fold_flags::{ParFoldFlags, carrier, op, policy};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind,
    ZirAdKind, ZirClassesMode, ZirRemapOp, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

const SHARED_COLL_HELPERS: &str = "\
sum_i(xs: [int]) -> int = xs >< (+) else #empty -> 0;
mul_i(xs: [int]) -> int = xs >< (*) else #empty -> 1;
min_i(xs: [int]) -> int = xs >< min else #empty -> -999;
max_i(xs: [int]) -> int = xs >< max else #empty -> -999;
band_i(xs: [int]) -> int = xs >< bitAnd else #empty -> -1;
bor_i(xs: [int]) -> int = xs >< bitOr else #empty -> 0;
bxor_i(xs: [int]) -> int = xs >< bitXor else #empty -> 0;
all_b(xs: [bool]) -> bool = xs >< (&&) else #empty -> true;
any_b(xs: [bool]) -> bool = xs >< (||) else #empty -> false;
canon_f(xs: [f64]) -> f64 = @canonicalTree xs >< (+) else #empty -> -0.0;
comp_f(xs: [f64]) -> f64 = @compensated xs >< (+) else #empty -> -0.0;
exact_f(xs: [f64]) -> f64 = @exact xs >< (+) else #empty -> -0.0;
fmin_f(xs: [f64]) -> f64 = xs >< min else #empty -> 0.0;
fmax_f(xs: [f64]) -> f64 = xs >< max else #empty -> 0.0;
unwrap_ok(x: #ok(int) | #none) -> int = match x { #ok(v) -> v, #none -> 0 };
sibling_reduce(xs: [int]) -> int = xs >< (+) else #empty -> 0;
sibling_scan(xs: [int]) -> [int] = xs.scan(0, (a, x) -> a + x);
sibling_atom(n: int) -> Utf8String = show(#tag(n));

coll_suite() -> (int, int, int, int, bool, f64, f64, f64, f64, f64, [int], [int], [int], Utf8String) = {
    local xs = [12, 6, 3, 10];
    local cancel = [10000000000000000.0, 1.0, -10000000000000000.0, 1.0];
    local extreme = [1.0e308, 1.0e-308, -1.0e308, 1.0e-308];
    local empty_f: [f64] = [];
    local tup_red = [(1, 10), (2, 20), (3, 30)] >< ((a, b) => (a[0] + b[0], a[1] + b[1])) else #empty -> (0, 0);
    local sc_inc = [1, 2, 3, 4].scan(0, (a, x) -> a + x);
    local sc_exc = [1, 2, 3, 4].scanExclusive(0, (a, x) -> a + x);
    local sc_par = [1, 2, 3].scan(0, (a, x) -> 2 * a + x, #parallel);
    local filt_a = [1, 2, 3, 4].where(x -> x > 2);
    local filt_m = Map((1, 10), (2, 20)).where((k, v) -> k + v > 15);
    local m_has = if (1 in Map((1, 10), (2, 20))) && (3 in Set(2, 3, 5)) && (2 in (1..<5)) { 1 } else { 0 };
    local pb = (true &&& true) && !(true &&& false) && (false ||| true);
    local folds = sum_i(xs) + sum_i([]) + ((1..=5) >< (+))
        + (Set(2, 3, 5) >< (+) else #empty -> 0)
        + (Map((1, 4), (2, 6)) >< (+) else #empty -> 0);
    local bits = band_i(xs) + bor_i(xs) + bxor_i(xs) + mul_i([2, 3, 4]);
    local extrema = min_i(xs) + min_i([]) + max_i(xs) + tup_red[0] + tup_red[1];
    local extras = unwrap_ok(#ok(42)) + unwrap_ok(#none) + m_has + (filt_a[2] else #notFound -> 0) + (filt_m[2] else #notFound -> 0);
    (
        folds, bits, extrema, extras,
        pb && all_b([true, true]) && !all_b([true, false]) && any_b([false, true]) && !any_b([false]),
        canon_f([1.5, 2.5, 3.0]), comp_f(cancel) + comp_f(empty_f), exact_f(extreme) + exact_f(empty_f),
        fmin_f([4.0, -2.0, 1.5]), fmax_f([4.0, -2.0, 1.5]), sc_inc, sc_exc, sc_par, show(#tag(7))
    )
};
";

#[test]
fn mixed_ad_and_collection_reductions_scans_match_non_ad_oracle() -> TestRes {
    let ad_src = format!(
        "\
cubic(x: f64) -> f64 = x * x * x;
deriv(x: f64) -> f64 = grad(cubic, x);
dir_jvp(x: f64, dx: f64) -> (f64, f64) = jvp(cubic, x, dx);
pb_vjp(x: f64, dy: f64) -> (f64, f64) = vjp(cubic, x, dy);
hess_pending(x: f64, v: f64) -> f64 = hvp(cubic, x, v);
{SHARED_COLL_HELPERS}
main() = (deriv(2.0), dir_jvp(2.0, 3.0), pb_vjp(2.0, 3.0), coll_suite());
"
    );
    let plain_src = format!("{SHARED_COLL_HELPERS}\nmain() = coll_suite();\n");

    let mut ad_i = Interner::new();
    let (_, _, _, ad_elab) = elaborate_module_source(FileId(0), &ad_src, &mut ad_i)?;
    for kind in [
        ZirAdKind::Grad,
        ZirAdKind::Jvp,
        ZirAdKind::Vjp,
        ZirAdKind::Hvp,
    ] {
        assert!(ad_elab.module.ad_sites.iter().any(|s| s.kind == kind));
    }

    let mut plain_i = Interner::new();
    let (_, _, _, plain_elab) = elaborate_module_source(FileId(0), &plain_src, &mut plain_i)?;
    assert!(plain_elab.module.ad_sites.is_empty());

    let plain_suite = plain_elab
        .kernel
        .eval_entry(&mut plain_i)?
        .ok_or("missing non-AD entry")?;
    let coll_sym = ad_i.intern("coll_suite");
    assert_eq!(
        ad_elab.kernel.eval_call(coll_sym, &[], &mut ad_i)?,
        plain_suite
    );

    let entry_val = ad_elab
        .kernel
        .eval_entry(&mut ad_i)?
        .ok_or("missing AD entry")?;
    let pair_8_36 = Value::Tuple(vec![
        Value::F64(CanonF64::new(8.0)),
        Value::F64(CanonF64::new(36.0)),
    ]);
    assert_eq!(
        entry_val,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(12.0)),
            pair_8_36.clone(),
            pair_8_36,
            plain_suite,
        ])
    );

    let iv = |n: i64| Value::Int(Int::from(n));
    for (fname, args, want) in [
        (
            "deriv",
            vec![Value::F64(CanonF64::new(3.0))],
            Value::F64(CanonF64::new(27.0)),
        ),
        (
            "sibling_reduce",
            vec![Value::Tuple(vec![iv(4), iv(5), iv(6)])],
            iv(15),
        ),
        (
            "sibling_scan",
            vec![Value::Tuple(vec![iv(2), iv(5)])],
            Value::Tuple(vec![iv(2), iv(7)]),
        ),
        (
            "sibling_atom",
            vec![iv(9)],
            Value::Str("#tag(9)".to_owned()),
        ),
    ] {
        let sym = ad_i.intern(fname);
        assert_eq!(ad_elab.kernel.eval_call(sym, &args, &mut ad_i)?, want);
        let &(_, did, _) = ad_elab
            .kernel
            .functions
            .iter()
            .find(|&&(n, _, _)| n == sym)
            .ok_or("missing exported function in AD KernelOracle")?;
        assert!(ad_elab.func_ids.contains_key(did) && ad_elab.kernel.def_terms.contains_key(did));
        assert_eq!(ad_elab.kernel.eval_call_def(did, &args, &mut ad_i)?, want);
    }
    Ok(())
}

#[test]
fn library_module_without_main_exposes_all_exported_ad_and_collection_siblings() -> TestRes {
    let lib_src = "\
cubic(x: f64) -> f64 = x * x * x;
deriv(x: f64) -> f64 = grad(cubic, x);
dir_jvp(x: f64, dx: f64) -> (f64, f64) = jvp(cubic, x, dx);
pb_vjp(x: f64, dy: f64) -> (f64, f64) = vjp(cubic, x, dy);
hess_pending(x: f64, v: f64) -> f64 = hvp(cubic, x, v);
sum_ints(xs: [int]) -> int = xs >< (+) else #empty -> 0;
running_sums(xs: [int]) -> [int] = xs.scan(0, (a, x) -> a + x);
";
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), lib_src, &mut interner)?;
    assert_eq!(elab.kernel.eval_entry(&mut interner)?, None);

    let d_sym = interner.intern("deriv");
    assert_eq!(
        elab.kernel
            .eval_call(d_sym, &[Value::F64(CanonF64::new(2.0))], &mut interner)?,
        Value::F64(CanonF64::new(12.0))
    );
    let xs = Value::Tuple(vec![
        Value::Int(Int::from(10)),
        Value::Int(Int::from(20)),
        Value::Int(Int::from(30)),
    ]);
    let s_sym = interner.intern("sum_ints");
    assert_eq!(
        elab.kernel
            .eval_call(s_sym, std::slice::from_ref(&xs), &mut interner)?,
        Value::Int(Int::from(60))
    );
    let r_sym = interner.intern("running_sums");
    assert_eq!(
        elab.kernel.eval_call(r_sym, &[xs], &mut interner)?,
        Value::Tuple(vec![
            Value::Int(Int::from(10)),
            Value::Int(Int::from(30)),
            Value::Int(Int::from(60)),
        ])
    );
    Ok(())
}

#[test]
fn zir_to_kernel_coll_covers_par_fold_identities_remaps_atoms_and_fail_closed() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (int_f, f64_f, bool_f, any_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );

    let (f_id, r_id, _) = b.begin_function(interner.intern("pf_identities"), &[], true, sp)?;
    let (_, emp_arr) = b.emit_prim(r_id, PrimOp::ArrayMake, &[], any_f.clone(), sp)?;
    let mut id_outs = Vec::new();
    for (c, o, p) in [
        (carrier::F64, op::ADD, policy::CANONICAL_TREE),
        (carrier::F64, op::MUL, policy::CANONICAL_TREE),
        (carrier::F64, op::MIN, policy::CANONICAL_TREE),
        (carrier::AUTO, op::ADD, policy::COMPENSATED_F64),
        (carrier::INT, op::MUL, policy::CANONICAL_TREE),
        (carrier::INT, op::BIT_AND, policy::CANONICAL_TREE),
        (carrier::INT, op::BIT_OR, policy::CANONICAL_TREE),
        (carrier::BOOL, op::AND, policy::CANONICAL_TREE),
        (carrier::BOOL, op::OR, policy::CANONICAL_TREE),
    ] {
        let flags = ParFoldFlags {
            op: o,
            policy: p,
            carrier: c,
            empty_returns_atom: false,
        };
        let (_, fc) = b.emit_const(
            r_id,
            ConstVal::Int(Int::from(flags.encode())),
            int_f.clone(),
            sp,
        )?;
        id_outs.push(
            b.emit_prim(r_id, PrimOp::ParFold, &[emp_arr, fc], any_f.clone(), sp)?
                .1,
        );
    }
    let (_, id_tup) = b.emit_prim(r_id, PrimOp::TupleMake, &id_outs, any_f.clone(), sp)?;
    b.set_region_results(r_id, &[id_tup])?;
    b.set_entry(f_id);

    let (f_ex, r_ex, _) = b.begin_function(interner.intern("coll_extras"), &[], true, sp)?;
    let (s_bare, s_pair) = (interner.intern("bare"), interner.intern("pair"));
    let (_, c1) = b.emit_const(r_ex, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(r_ex, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
    let (_, a_bare) = b.emit_const(r_ex, ConstVal::Atom(s_bare), any_f.clone(), sp)?;
    let (_, a_pair) = b.emit_prim(r_ex, PrimOp::AtomWrap(s_pair), &[c1, c2], any_f.clone(), sp)?;
    let (_, t_bare) = b.emit_prim(r_ex, PrimOp::AtomTag, &[a_bare], any_f.clone(), sp)?;
    let (_, p_bare) = b.emit_prim(r_ex, PrimOp::AtomPayload, &[a_bare], any_f.clone(), sp)?;
    let (_, t_pair) = b.emit_prim(r_ex, PrimOp::AtomTag, &[a_pair], any_f.clone(), sp)?;
    let (_, p_pair) = b.emit_prim(r_ex, PrimOp::AtomPayload, &[a_pair], any_f.clone(), sp)?;
    let _ = b.emit_prim(r_ex, PrimOp::RangeMakeOpen, &[c1], any_f.clone(), sp)?;
    let (_, r_len) = b.emit_prim(
        r_ex,
        PrimOp::RangeMake { inclusive: false },
        &[c1, c2],
        any_f.clone(),
        sp,
    )?;
    let (_, r_cnt) = b.emit_prim(r_ex, PrimOp::RangeLen, &[r_len], int_f.clone(), sp)?;

    let (_, seq) = b.emit_prim(r_ex, PrimOp::SeqMake, &[c1, c2], any_f.clone(), sp)?;
    let (_, z0) = b.emit_const(r_ex, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, z2) = b.emit_const(r_ex, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, sr_i) = b.emit_prim(
        r_ex,
        PrimOp::SeqRangeSummary,
        &[seq, z0, z2],
        int_f.clone(),
        sp,
    )?;
    for f in [
        EdgeFact::typed(ZirType::Union(vec![ZirType::F64, ZirType::Atom(None)])),
        EdgeFact::typed(ZirType::Rat),
        EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::F64])),
        any_f.clone(),
    ] {
        let _ = b.emit_prim(r_ex, PrimOp::SeqRangeSummary, &[seq, z0, z2], f, sp)?;
    }

    let (_, disc_atom) = b.emit_discard(
        r_ex,
        seq,
        a_bare,
        true,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        any_f.clone(),
        sp,
    )?;
    let (_, pair_tup) = b.emit_prim(r_ex, PrimOp::TupleMake, &[c1, c2], any_f.clone(), sp)?;
    let (_, pair_seq) = b.emit_prim(r_ex, PrimOp::ArrayMake, &[pair_tup], any_f.clone(), sp)?;
    let (_, pair_set) = b.emit_prim(r_ex, PrimOp::SetMake, &[pair_tup], any_f.clone(), sp)?;
    let (_, link_map) = b.emit_prim(r_ex, PrimOp::MapMake, &[c1, c2], any_f.clone(), sp)?;
    let (_, adj_set) = b.emit_prim(r_ex, PrimOp::SetMake, &[c2], any_f.clone(), sp)?;
    let (_, adj_map) = b.emit_prim(r_ex, PrimOp::MapMake, &[c1, adj_set], any_f.clone(), sp)?;
    for (m, inp) in [
        (ZirClassesMode::PairSeq, pair_seq),
        (ZirClassesMode::PairSet, pair_set),
        (ZirClassesMode::LinkMap, link_map),
        (ZirClassesMode::AdjMap, adj_map),
    ] {
        let _ = b.emit_unary_remap(
            r_ex,
            ZirRemapOp::Classes(m),
            inp,
            None,
            false,
            None,
            any_f.clone(),
            sp,
        )?;
    }

    let mut pb_outs = Vec::new();
    for (p_op, full) in [(ParBoolOp::And, false), (ParBoolOp::Or, true)] {
        let (r0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, bt) = b.emit_const(r0, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(r0, &[bt])?;
        let (r1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, bf) = b.emit_const(r1, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(r1, &[bf])?;
        pb_outs.push(
            b.emit_par_bool(r_ex, p_op, full, &[], &[r0, r1], bool_f.clone(), sp)?
                .1,
        );
    }
    let (_, ex_tup) = b.emit_prim(
        r_ex,
        PrimOp::TupleMake,
        &[
            t_bare, p_bare, t_pair, p_pair, r_cnt, sr_i, disc_atom, pb_outs[0], pb_outs[1],
        ],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_ex, &[ex_tup])?;

    let ps4 = vec![ParamSpec::typed(None, ZirType::Int); 4];
    let (_, r_tbl, p_tbl) = b.begin_function(interner.intern("direct_prims"), &ps4, true, sp)?;
    for op1 in [
        PrimOp::MapKeys,
        PrimOp::MapValues,
        PrimOp::MapInverse,
        PrimOp::MapImage,
        PrimOp::SeqOrderedValues,
        PrimOp::KeypathOriginShow,
        PrimOp::KeypathEntries,
        PrimOp::KeypathShow,
    ] {
        let _ = b.emit_prim(r_tbl, op1, &p_tbl[..1], any_f.clone(), sp)?;
    }
    for op2 in [
        PrimOp::SeqConcat,
        PrimOp::SeqSort,
        PrimOp::SeqChunkBy,
        PrimOp::MapGet,
        PrimOp::MapRemove,
        PrimOp::Group,
        PrimOp::SetInsert,
        PrimOp::SetRemove,
        PrimOp::SetUnion,
        PrimOp::SetInter,
        PrimOp::SetDiff,
        PrimOp::RangeGet,
        PrimOp::RangeContains,
        PrimOp::StoreOp,
    ] {
        let _ = b.emit_prim(r_tbl, op2, &p_tbl[..2], any_f.clone(), sp)?;
    }
    for op3 in [
        PrimOp::PrefixScan,
        PrimOp::SeqSlice,
        PrimOp::SeqSliceByKey,
        PrimOp::Join3,
        PrimOp::JoinDiff,
        PrimOp::JoinNWay,
        PrimOp::MapSet,
        PrimOp::RangeSlice,
        PrimOp::KeypathOrigin,
        PrimOp::KeypathShard,
        PrimOp::CodecApply,
        PrimOp::GrammarParse,
        PrimOp::GrammarSerialize,
    ] {
        let _ = b.emit_prim(r_tbl, op3, &p_tbl[..3], any_f.clone(), sp)?;
    }
    for op4 in [
        PrimOp::DbspApply,
        PrimOp::RtCompile,
        PrimOp::GrammarParseRecover,
    ] {
        let _ = b.emit_prim(r_tbl, op4, &p_tbl[..4], any_f.clone(), sp)?;
    }
    b.set_region_results(r_tbl, &p_tbl[..1])?;

    let oracle = zir_module_to_kernel_oracle(&b.finish(), &interner)?;
    let empty_sym = interner.intern("empty");
    assert_eq!(
        oracle.eval_entry(&mut interner)?.ok_or("missing entry")?,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(-0.0)),
            Value::F64(CanonF64::new(1.0)),
            Value::atom(empty_sym),
            Value::F64(CanonF64::new(-0.0)),
            Value::Int(Int::from(1)),
            Value::Int(Int::from(-1)),
            Value::Int(Int::from(0)),
            Value::Bool(true),
            Value::Bool(false),
        ])
    );
    let ex_sym = interner.intern("coll_extras");
    assert_eq!(
        oracle.eval_call(ex_sym, &[], &mut interner)?,
        Value::Tuple(vec![
            Value::atom(s_bare),
            Value::Unit,
            Value::atom(s_pair),
            Value::Tuple(vec![Value::Int(Int::from(3)), Value::Int(Int::from(4))]),
            Value::Int(Int::from(1)),
            Value::Int(Int::from(7)),
            Value::atom(s_bare),
            Value::Bool(false),
            Value::Bool(true),
        ])
    );

    let mk_pf = |o, p, c| {
        ParFoldFlags {
            op: o,
            policy: p,
            carrier: c,
            empty_returns_atom: false,
        }
        .encode()
    };
    for bad in [
        -1,
        mk_pf(op::AND, policy::CANONICAL_TREE, carrier::INT),
        mk_pf(op::BIT_OR, policy::CANONICAL_TREE, carrier::F64),
        mk_pf(op::ADD, policy::CANONICAL_TREE, carrier::BOOL),
        mk_pf(op::ADD, policy::COMPENSATED_F64, carrier::INT),
    ] {
        let mut be = ModuleBuilder::new();
        let (fe, re, pe) = be.begin_function(
            interner.intern("bad_pf"),
            &[ParamSpec::typed(
                None,
                ZirType::Array(Box::new(ZirType::Int)),
            )],
            true,
            sp,
        )?;
        let (_, fc) = be.emit_const(re, ConstVal::Int(Int::from(bad)), f64_f.clone(), sp)?;
        let (_, out) = be.emit_prim(re, PrimOp::ParFold, &[pe[0], fc], any_f.clone(), sp)?;
        be.set_region_results(re, &[out])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    for bad_op in [PrimOp::ParFold, PrimOp::BoxAllocZeroed] {
        let mut be = ModuleBuilder::new();
        let (fe, re, pe) = be.begin_function(
            interner.intern("bad_op"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        let (_, bc) = be.emit_const(re, ConstVal::Bool(true), bool_f.clone(), sp)?;
        let (_, out) = be.emit_prim(re, bad_op, &[pe[0], bc], any_f.clone(), sp)?;
        be.set_region_results(re, &[out])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    Ok(())
}
