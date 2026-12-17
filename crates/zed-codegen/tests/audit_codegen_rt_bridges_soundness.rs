//! Pre-v0.0.1 adversarial soundness & coverage tests for `zed-codegen` Slice C1
//! (`crates/zed-codegen/src/rt_*.rs` runtime trampolines and helper bridges).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::rt_arith::zed_jit_i64_rem_pos;
use zed_codegen::{JitConfig, JitModule, rt_owned};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirLinalgOp, ZirLinalgTag, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
type CompiledSpecs = (JitModule, Vec<(String, FuncId)>);

fn p_unk(name: zed_intern::SymId) -> ParamSpec {
    ParamSpec {
        name: Some(name),
        fact: EdgeFact::unknown(),
    }
}

fn zedty_spec(neg: bool, root: u32, count: u32, body: &[u8], u32s: &[u32]) -> Vec<u8> {
    let mut b = Vec::from(*b"ZEDTY\x01\x00\x00");
    b.push(u8::from(neg));
    for v in [root, count] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b.extend_from_slice(body);
    for &v in u32s {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b
}

fn wrap_not_not(node_bytes: &[u8]) -> Vec<u8> {
    let mut b = zedty_spec(false, 2, 3, node_bytes, &[]);
    for child in [0u32, 1u32] {
        b.push(14);
        b.extend_from_slice(&child.to_le_bytes());
    }
    b
}

fn f64_bound_spec(flags: u8, lo: f64, hi: f64) -> Vec<u8> {
    let mut node = vec![5, flags];
    node.extend_from_slice(&lo.to_bits().to_le_bytes());
    node.extend_from_slice(&hi.to_bits().to_le_bytes());
    wrap_not_not(&node)
}

fn ow_scalar(w: Word) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(OwnedWord::from_scalar(w)?)
}

fn compile_type_test_specs(specs: &[(&str, Vec<u8>)]) -> Result<CompiledSpecs, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut fids = Vec::new();
    for (name, raw) in specs {
        let x = p_unk(interner.intern("x"));
        let (fid, r, ps) = mb.begin_function(interner.intern(name), &[x], true, sp)?;
        let u = EdgeFact::typed(ZirType::Unit);
        let (_, bc) = mb.emit_const(r, ConstVal::Bytes(raw.clone()), u, sp)?;
        let b = EdgeFact::typed(ZirType::Bool);
        let (_, res) = mb.emit_prim(r, PrimOp::RangeContains, &[bc, ps[0]], b, sp)?;
        mb.set_region_results(r, &[res])?;
        fids.push(((*name).to_owned(), fid));
    }
    mb.set_entry(fids[0].1);
    let module = mb.finish();
    let rc = plan_module_rc(&module)?;
    Ok((
        JitModule::compile(&module, &rc, JitConfig::default())?,
        fids,
    ))
}

fn eval_bool(
    jit: &JitModule,
    fids: &[(String, FuncId)],
    ctx: &mut RtContext,
    name: &str,
    arg: &OwnedWord,
) -> Result<bool, Box<dyn Error>> {
    let fid = fids
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, f)| *f)
        .ok_or_else(|| format!("missing {name}"))?;
    let out = jit.call_func_owned(fid, ctx, &[arg])?;
    let b = out.as_raw_word().as_bool().ok_or("expected bool result")?;
    ctx.heap.release(out)?;
    Ok(b)
}

fn build_type_test_specs() -> Vec<(&'static str, Vec<u8>)> {
    let mut heap_bad = zedty_spec(false, 35, 36, &[], &[]);
    for _ in 0..35 {
        heap_bad.extend_from_slice(&[0, 2]);
    }
    heap_bad.push(0xFF);
    let u77 = [6u8]
        .into_iter()
        .chain(77u32.to_le_bytes())
        .collect::<Vec<_>>();
    let e77 = [7u8]
        .into_iter()
        .chain(77u32.to_le_bytes())
        .collect::<Vec<_>>();
    vec![
        ("cyclic", zedty_spec(false, 0, 1, &[14], &[0])),
        ("not_oob", zedty_spec(false, 0, 1, &[14], &[99])),
        ("huge_cnt", zedty_spec(false, 0, 2_000_000, &[0, 2], &[])),
        ("fb_zero", f64_bound_spec(3, 0.0, 0.0)),
        ("fb_nan_lo", f64_bound_spec(1, f64::NAN, 0.0)),
        ("neg_int", zedty_spec(true, 0, 1, &[0, 2], &[])),
        ("bool_true", wrap_not_not(&[1, 1])),
        ("user_atom", wrap_not_not(&u77)),
        ("exact_atom", wrap_not_not(&e77)),
        ("unk_op", wrap_not_not(&[250, 0])),
        ("tup0", zedty_spec(false, 0, 1, &[9], &[0])),
        (
            "tup2",
            zedty_spec(false, 2, 3, &[0, 2, 0, 1, 9], &[2, 0, 1]),
        ),
        ("rec0", zedty_spec(false, 0, 1, &[10, 0], &[0])),
        (
            "rec2",
            zedty_spec(false, 2, 3, &[0, 2, 0, 1, 10, 0], &[2, 1, 0, 2, 1]),
        ),
        (
            "rec_open",
            zedty_spec(false, 1, 2, &[0, 2, 10, 1], &[1, 1, 0]),
        ),
        ("arr_int", zedty_spec(false, 1, 2, &[0, 2, 11], &[0])),
        ("ap77", zedty_spec(false, 1, 2, &[0, 2, 8], &[77, 0])),
        ("heap_bad", heap_bad),
    ]
}

#[test]
fn rt_type_test_adversarial_and_compound_coverage() -> TestRes {
    let specs = build_type_test_specs();
    let (jit, fids) = compile_type_test_specs(&specs)?;
    let mut ctx = RtContext::new(256);

    let w_int = ow_scalar(Word::int(7))?;
    let w_bool = ow_scalar(Word::bool(true))?;
    let w_neg_zero = OwnedWord::f64(-0.0);
    let w_atom77 = ow_scalar(Word::atom(77))?;
    let w_str = ctx.heap.alloc_rope_str_owned("non_array")?;
    let w_tup0 = ctx.heap.alloc_tuple_owned(&[])?;
    let w_tup2_ok = ctx.heap.alloc_tuple_owned(&[&w_int, &w_bool])?;
    let w_tup2_bad = ctx.heap.alloc_tuple_owned(&[&w_int, &w_int])?;
    let w_rec0 = ctx.heap.alloc_record_owned(&[])?;
    let w_rec2_ok = ctx.heap.alloc_record_owned(&[(1, &w_int), (2, &w_bool)])?;
    let w_rec2_bad = ctx.heap.alloc_record_owned(&[(1, &w_int), (2, &w_int)])?;
    let w_rec_miss = ctx.heap.alloc_record_owned(&[(1, &w_int), (9, &w_bool)])?;
    let w_arr0 = ctx.heap.alloc_array_owned(&[])?;
    let w_arr_ok = ctx.heap.alloc_array_owned(&[&w_int, &w_int])?;
    let w_arr_bad = ctx.heap.alloc_array_owned(&[&w_int, &w_bool])?;
    let w_pvec0 = ctx.heap.alloc_pvec_owned(&[])?;
    let w_pvec_ok = ctx.heap.alloc_pvec_owned(&[&w_int, &w_int])?;
    let w_pvec_bad = ctx.heap.alloc_pvec_owned(&[&w_int, &w_bool])?;
    let w_ap_ok = rt_owned::encode_atom_payload_owned(&mut ctx, 77, &[&w_int])?;
    let w_ap_multi = rt_owned::encode_atom_payload_owned(&mut ctx, 77, &[&w_int, &w_bool])?;
    let w_ap_wrong = rt_owned::encode_atom_payload_owned(&mut ctx, 88, &[&w_int])?;

    let cases: &[(&str, &OwnedWord, bool)] = &[
        ("cyclic", &w_int, false),
        ("not_oob", &w_int, true),
        ("huge_cnt", &w_int, false),
        ("fb_zero", &w_neg_zero, true),
        ("fb_nan_lo", &w_neg_zero, false),
        ("neg_int", &w_int, false),
        ("neg_int", &w_bool, true),
        ("bool_true", &w_bool, true),
        ("user_atom", &w_atom77, true),
        ("exact_atom", &w_atom77, true),
        ("unk_op", &w_int, false),
        ("heap_bad", &w_int, false),
        ("tup0", &w_tup0, true),
        ("tup0", &w_int, false),
        ("tup2", &w_tup2_ok, true),
        ("tup2", &w_tup2_bad, false),
        ("tup2", &w_tup0, false),
        ("rec0", &w_rec0, true),
        ("rec0", &w_int, false),
        ("rec2", &w_rec2_ok, true),
        ("rec2", &w_rec2_bad, false),
        ("rec2", &w_rec_miss, false),
        ("rec_open", &w_rec2_ok, true),
        ("rec_open", &w_rec0, false),
        ("arr_int", &w_arr0, true),
        ("arr_int", &w_arr_ok, true),
        ("arr_int", &w_arr_bad, false),
        ("arr_int", &w_pvec0, true),
        ("arr_int", &w_pvec_ok, true),
        ("arr_int", &w_pvec_bad, false),
        ("arr_int", &w_int, false),
        ("arr_int", &w_str, false),
        ("ap77", &w_ap_ok, true),
        ("ap77", &w_ap_multi, false),
        ("ap77", &w_ap_wrong, false),
        ("ap77", &w_atom77, false),
    ];
    for &(name, val, want) in cases {
        assert_eq!(eval_bool(&jit, &fids, &mut ctx, name, val)?, want, "{name}");
    }

    for w in [
        w_str, w_tup0, w_tup2_ok, w_tup2_bad, w_rec0, w_rec2_ok, w_rec2_bad, w_rec_miss, w_arr0,
        w_arr_ok, w_arr_bad, w_pvec0, w_pvec_ok, w_pvec_bad, w_ap_ok, w_ap_multi, w_ap_wrong,
    ] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "zero Perceus RC leaks");
    Ok(())
}

fn add_bin_prim(
    mb: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    op: PrimOp,
    sp: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let x = interner.intern("x");
    let (fid, r, ps) = mb.begin_function(interner.intern(name), &[p_unk(x), p_unk(x)], true, sp)?;
    let (_, out) = mb.emit_prim(r, op, &[ps[0], ps[1]], EdgeFact::unknown(), sp)?;
    mb.set_region_results(r, &[out])?;
    Ok(fid)
}

#[test]
fn rt_cmp_arith_and_owned_closure_scan_soundness() -> TestRes {
    assert_eq!(zed_jit_i64_rem_pos(-7, -3), 2);
    assert_eq!(zed_jit_i64_rem_pos(7, -3), 1);
    assert_eq!(zed_jit_i64_rem_pos(7, 0), 0);
    assert_eq!(zed_jit_i64_rem_pos(i64::MIN, -1), 0);

    let mut ctx = RtContext::new(256);
    let (f1, f2, f0, fnan) = (
        OwnedWord::f64(1.0),
        OwnedWord::f64(2.0),
        OwnedWord::f64(0.0),
        OwnedWord::f64(f64::NAN),
    );
    let (i1, i2, i3) = (
        ow_scalar(Word::int(1))?,
        ow_scalar(Word::int(2))?,
        ow_scalar(Word::int(3))?,
    );
    let sa = ctx.heap.alloc_rope_str_owned("a")?;

    let t_nan_l = ctx.heap.alloc_tuple_owned(&[&f1, &fnan])?;
    let t_nan_r = ctx.heap.alloc_tuple_owned(&[&f2, &f0])?;
    assert_eq!(
        rt_owned::word_ref_ieee_order(&ctx, t_nan_l.as_ref(&ctx.heap)?, t_nan_r.as_ref(&ctx.heap)?),
        Ok(Some(None))
    );
    let t_mis_l = ctx.heap.alloc_tuple_owned(&[&i1, &sa])?;
    let t_mis_r = ctx.heap.alloc_tuple_owned(&[&i2, &i3])?;
    assert_eq!(
        rt_owned::word_ref_ieee_order(&ctx, t_mis_l.as_ref(&ctx.heap)?, t_mis_r.as_ref(&ctx.heap)?),
        Ok(None)
    );

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let f_pow = add_bin_prim(&mut mb, &mut interner, "pow2", PrimOp::Pow, sp)?;
    let f_and = add_bin_prim(&mut mb, &mut interner, "band", PrimOp::And, sp)?;
    let f_or = add_bin_prim(&mut mb, &mut interner, "bor", PrimOp::Or, sp)?;
    let f_xor = add_bin_prim(&mut mb, &mut interner, "bxor", PrimOp::Xor, sp)?;

    let u = EdgeFact::unknown();
    let (f_id, r_id, ps_id) = mb.begin_function(
        interner.intern("id"),
        &[p_unk(interner.intern("x"))],
        true,
        sp,
    )?;
    let (_, c0) = mb.emit_const(
        r_id,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (rb0, pb0) = mb.create_region(RegionKind::GammaBranch, &[p_unk(interner.intern("v"))])?;
    mb.set_region_results(rb0, &[pb0[0]])?;
    let (rb1, pb1) = mb.create_region(RegionKind::GammaBranch, &[p_unk(interner.intern("f"))])?;
    let (_, ind) = mb.emit_apply(
        rb1,
        ApplyTarget::Indirect,
        &[pb1[0]],
        std::slice::from_ref(&u),
        sp,
    )?;
    mb.set_region_results(rb1, &[ind[0]])?;
    let (_, oid) = mb.emit_gamma(r_id, c0, &[ps_id[0]], &[rb0, rb1], &[u], sp)?;
    mb.set_region_results(r_id, &[oid[0]])?;

    mb.set_entry(f_pow);
    let module = mb.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;

    let r_half = rt_owned::try_rat_to_owned_word(&mut ctx, &Rat::new(Int::from(1), Int::from(2))?)?;
    let r_zero = rt_owned::try_rat_to_owned_word(&mut ctx, &Rat::new(Int::from(0), Int::from(1))?)?;
    let (e_neg1, e_3, e_huge) = (
        ow_scalar(Word::int(-1))?,
        ow_scalar(Word::int(3))?,
        ow_scalar(Word::int(2_000_000))?,
    );

    let p_ok = jit.call_func_owned(f_pow, &mut ctx, &[&r_half, &e_3])?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, p_ok.as_ref(&ctx.heap)?),
        Some(Rat::new(Int::from(1), Int::from(8))?)
    );
    ctx.heap.release(p_ok)?;

    for (base, exp) in [(&r_zero, &e_neg1), (&r_half, &e_huge)] {
        let out = jit.call_func_owned(f_pow, &mut ctx, &[base, exp])?;
        assert!(out.as_raw_word().as_atom().is_some());
        ctx.heap.release(out)?;
    }

    let (b_t, b_f) = (ow_scalar(Word::bool(true))?, ow_scalar(Word::bool(false))?);
    for (fid, a, b, want) in [
        (f_and, &b_t, &b_f, false),
        (f_or, &b_t, &b_f, true),
        (f_xor, &b_t, &b_t, false),
    ] {
        let out = jit.call_func_owned(fid, &mut ctx, &[a, b])?;
        assert_eq!(out.as_raw_word().as_bool(), Some(want));
        ctx.heap.release(out)?;
    }

    let w_rec = ctx.heap.alloc_record_owned(&[(1, &sa)])?;
    let w_ap = rt_owned::encode_atom_payload_owned(&mut ctx, 55, &[&sa])?;
    let w_range = ctx.heap.alloc_range_owned(0, 5, 1, false)?;
    let w_clo = ctx.heap.alloc_closure_owned(0, 1, &[])?;
    let w_rec_clo = ctx.heap.alloc_record_owned(&[(1, &w_clo)])?;
    for w in [&w_rec, &w_ap, &w_range] {
        let out = jit.call_func_owned(f_id, &mut ctx, &[w])?;
        ctx.heap.release(out)?;
    }
    assert!(jit.call_func_owned(f_id, &mut ctx, &[&w_rec_clo]).is_err());

    for w in [
        sa, t_nan_l, t_nan_r, t_mis_l, t_mis_r, r_half, r_zero, w_rec, w_ap, w_range, w_clo,
        w_rec_clo,
    ] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "zero Perceus RC leaks");
    Ok(())
}

#[test]
fn rt_coll_map_interval_set_and_linalg_gauss_jordan_inv() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let x = interner.intern("x");
    let u = EdgeFact::unknown();
    let (f_iset, r, ps) = mb.begin_function(
        interner.intern("iset_ops"),
        &[p_unk(x), p_unk(x), p_unk(x)],
        true,
        sp,
    )?;
    let (_, c1) = mb.emit_prim(r, PrimOp::SetContains, &[ps[0], ps[2]], u.clone(), sp)?;
    let (_, n1) = mb.emit_prim(r, PrimOp::SetLen, &[ps[0]], u.clone(), sp)?;
    let (_, u1) = mb.emit_prim(r, PrimOp::SetUnion, &[ps[0], ps[1]], u.clone(), sp)?;
    let (_, i1) = mb.emit_prim(r, PrimOp::SetInter, &[ps[0], ps[1]], u.clone(), sp)?;
    let (_, d1) = mb.emit_prim(r, PrimOp::SetDiff, &[ps[0], ps[1]], u.clone(), sp)?;
    let (_, tup) = mb.emit_prim(r, PrimOp::TupleMake, &[c1, n1, u1, i1, d1], u.clone(), sp)?;
    mb.set_region_results(r, &[tup])?;

    let (f_inv, r_inv, _) = mb.begin_function(
        interner.intern("inv"),
        &[p_unk(interner.intern("a"))],
        true,
        sp,
    )?;
    let (_, inv_z) = mb.emit_const(r_inv, ConstVal::Unit, u, sp)?;
    mb.set_region_results(r_inv, &[inv_z])?;
    mb.record_linalg_tag(ZirLinalgTag {
        func: f_inv,
        op: ZirLinalgOp::Inv,
        layout: None,
        dim_mismatch_atom: interner.intern("dim_mismatch"),
        singular_atom: interner.intern("singular"),
    });

    mb.set_entry(f_iset);
    let module = mb.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;

    let mut ctx = RtContext::new(256);
    let is_a = ctx.heap.alloc_interval_set_owned(&[(1, 5), (10, 15)])?;
    let is_b = ctx.heap.alloc_interval_set_owned(&[(3, 12)])?;
    let big_4 = ctx.heap.alloc_bigint_owned(1, &[4])?;
    assert!(rt_owned::format_word_ref_canonical(&ctx, is_a.as_ref(&ctx.heap)?)?.contains(','));

    let out = jit.call_func_owned(f_iset, &mut ctx, &[&is_a, &is_b, &big_4])?;
    assert!(rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?.contains("true"));
    ctx.heap.release(out)?;

    let mk_mat = |ctx: &mut RtContext, rows: &[&[f64]]| -> Result<OwnedWord, Box<dyn Error>> {
        let mut rws = Vec::with_capacity(rows.len());
        for row in rows {
            let elems: Vec<OwnedWord> = row.iter().map(|&v| OwnedWord::f64(v)).collect();
            let refs: Vec<&OwnedWord> = elems.iter().collect();
            rws.push(ctx.heap.alloc_pvec_owned(&refs)?);
        }
        let rrefs: Vec<&OwnedWord> = rws.iter().collect();
        let mat = ctx.heap.alloc_pvec_owned(&rrefs)?;
        for rw in rws {
            ctx.heap.release(rw)?;
        }
        Ok(mat)
    };
    let m_ok = mk_mat(
        &mut ctx,
        &[&[4.0, 7.0, 2.0], &[3.0, 6.0, 1.0], &[2.0, 5.0, 3.0]],
    )?;
    let inv_ok = jit.call_func_owned(f_inv, &mut ctx, &[&m_ok])?;
    assert!(inv_ok.as_raw_word().as_atom().is_none());
    ctx.heap.release(inv_ok)?;

    let m_inf = mk_mat(&mut ctx, &[&[f64::INFINITY, 1.0], &[0.0, 1.0]])?;
    let inv_inf = jit.call_func_owned(f_inv, &mut ctx, &[&m_inf])?;
    assert!(inv_inf.as_raw_word().as_atom().is_some());
    ctx.heap.release(inv_inf)?;

    for w in [is_a, is_b, big_4, m_ok, m_inf] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "zero Perceus RC leaks");
    Ok(())
}
