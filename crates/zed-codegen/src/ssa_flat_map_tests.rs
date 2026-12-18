#![forbid(unsafe_code)]

use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

fn pspecs(facts: &[EdgeFact]) -> Vec<ParamSpec> {
    facts.iter().cloned().map(ParamSpec::new).collect()
}

fn ep(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: &EdgeFact,
    sp: Span,
) -> ValueId {
    mb.emit_prim(r, op, ins, f.clone(), sp).expect("prim").1
}

fn ci(mb: &mut ModuleBuilder, r: zed_zir::RegionId, n: i64, f: &EdgeFact, sp: Span) -> ValueId {
    mb.emit_const(r, ConstVal::Int(Int::from(n)), f.clone(), sp)
        .expect("ci")
        .1
}

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn run_entry_int(zir: &zed_zir::ZirModule, it: &mut Interner, names: &[&str]) -> Vec<i64> {
    let rc = plan_module_rc(zir).expect("rc");
    let atoms = AtomTable::from_interner(it);
    let jit = JitModule::compile(
        zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut out = Vec::with_capacity(names.len());
    for &name in names {
        let res = jit
            .call_by_name_owned(it.intern(name), &mut ctx, &[])
            .expect("call");
        out.push(res.as_int().expect("int"));
        ctx.heap.release(res).expect("release");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    out
}

#[test]
fn const_mix64_runtime_matches_compile_time_eval() {
    assert_eq!(const_mix64(0), const { const_mix64(0) });
    assert_eq!(const_mix64(1), const { const_mix64(1) });
    assert_ne!(const_mix64(0x517c_c1b7_2722_0a95), 0);
}

fn build_flat_map_test_module(it: &mut Interner, pad_funcs: usize) -> zed_zir::ZirModule {
    let sp = Span::synthetic();
    let i_f = bounded_i64(-1_000_000, 1_000_000);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let s_f = EdgeFact::typed(ZirType::Str);
    let dyn_f = EdgeFact::unknown();
    let m_ii = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let m_si = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();
    for idx in 0..pad_funcs {
        let (_, r_pad, _) = mb
            .begin_function(it.intern(&format!("pad_map_{idx}")), &[], true, sp)
            .expect("pad");
        let z = ci(&mut mb, r_pad, 0, &i_f, sp);
        mb.set_region_results(r_pad, &[z]).expect("pad_res");
    }

    let (main_fid, r, _) = mb
        .begin_function(it.intern("run_map"), &[], true, sp)
        .expect("run_map");
    mb.set_entry(main_fid);
    let k1 = ci(&mut mb, r, 7, &i_f, sp);
    let k2 = ci(&mut mb, r, 99, &i_f, sp);
    let k_miss = ci(&mut mb, r, 12345, &i_f, sp);
    let v10 = ci(&mut mb, r, 10, &i_f, sp);
    let v25 = ci(&mut mb, r, 25, &i_f, sp);
    let m0 = ep(&mut mb, r, PrimOp::MapMake, &[k1, v10], &m_ii, sp);
    let m1 = ep(&mut mb, r, PrimOp::MapSet, &[m0, k1, v25], &m_ii, sp);
    // New key insert into existing FlatMap exercises empty-home insert path.
    let m2 = ep(&mut mb, r, PrimOp::MapSet, &[m1, k2, v10], &m_ii, sp);
    let len_i = ep(&mut mb, r, PrimOp::MapLen, &[m2], &i_f, sp);
    let got_i = ep(&mut mb, r, PrimOp::MapGet, &[m2, k1], &i_f, sp);
    let got_k2 = ep(&mut mb, r, PrimOp::MapGet, &[m2, k2], &i_f, sp);
    // Miss path (`#notFound` inline return) + MapContains hit & miss.
    let _miss_i = ep(&mut mb, r, PrimOp::MapGet, &[m2, k_miss], &dyn_f, sp);
    let _has_hit = ep(&mut mb, r, PrimOp::MapContains, &[m2, k1], &b_f, sp);
    let _has_miss = ep(&mut mb, r, PrimOp::MapContains, &[m2, k_miss], &b_f, sp);

    // Also exercise SmallString key dispatch (`emit_key_hash_dispatch`) on Map(Str, Int).
    let (_, sk) = mb
        .emit_const(r, ConstVal::Str("alpha".to_owned()), s_f.clone(), sp)
        .expect("sk");
    let (_, sk_miss) = mb
        .emit_const(r, ConstVal::Str("omega".to_owned()), s_f, sp)
        .expect("sk_miss");
    let sm0 = ep(&mut mb, r, PrimOp::MapMake, &[sk, v10], &m_si, sp);
    let sm1 = ep(&mut mb, r, PrimOp::MapSet, &[sm0, sk, v25], &m_si, sp);
    let got_s = ep(&mut mb, r, PrimOp::MapGet, &[sm1, sk], &i_f, sp);
    let _has_s = ep(&mut mb, r, PrimOp::MapContains, &[sm1, sk_miss], &b_f, sp);

    let s0 = ep(&mut mb, r, PrimOp::Add, &[len_i, got_i], &i_f, sp);
    let s1 = ep(&mut mb, r, PrimOp::Add, &[s0, got_k2], &i_f, sp);
    let total = ep(&mut mb, r, PrimOp::Add, &[s1, got_s], &i_f, sp);
    mb.set_region_results(r, &[total]).expect("res");
    mb.finish()
}

#[test]
fn flat_map_unboxed_int_str_keys_and_large_module_non_loop_paths() {
    for pad_funcs in [0usize, 65usize] {
        let mut it = Interner::new();
        let zir = build_flat_map_test_module(&mut it, pad_funcs);
        assert_eq!(
            run_entry_int(&zir, &mut it, &["run_map"]),
            [62],
            "pad_funcs={pad_funcs}"
        );
    }
}

#[test]
fn coll_ops_all_map_set_bytes_range_arms_lower_cleanly() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = bounded_i64(-100, 100);
    let dyn_f = EdgeFact::unknown();
    let mut mb = ModuleBuilder::new();
    let (fid, r, _) = mb
        .begin_function(it.intern("coll_arms"), &[], true, sp)
        .expect("fn");
    mb.set_entry(fid);
    let z = ci(&mut mb, r, 0, &i_f, sp);
    let one = ci(&mut mb, r, 1, &i_f, sp);
    let two = ci(&mut mb, r, 2, &i_f, sp);
    let a0 = ep(&mut mb, r, PrimOp::ArrayMake, &[one], &dyn_f, sp);
    let a1 = ep(&mut mb, r, PrimOp::ArrayMake, &[two], &dyn_f, sp);
    let _ac = ep(&mut mb, r, PrimOp::ArrayConcat, &[a0, a1], &dyn_f, sp);
    let m0 = ep(&mut mb, r, PrimOp::MapMake, &[one, two], &dyn_f, sp);
    let _mk = ep(&mut mb, r, PrimOp::MapKeys, &[m0], &dyn_f, sp);
    let _mv = ep(&mut mb, r, PrimOp::MapValues, &[m0], &dyn_f, sp);
    let _mr = ep(&mut mb, r, PrimOp::MapRemove, &[m0, one], &dyn_f, sp);
    let s0 = ep(&mut mb, r, PrimOp::SetMake, &[one], &dyn_f, sp);
    let s1 = ep(&mut mb, r, PrimOp::SetInsert, &[s0, two], &dyn_f, sp);
    let _sc = ep(&mut mb, r, PrimOp::SetContains, &[s1, one], &dyn_f, sp);
    let _sl = ep(&mut mb, r, PrimOp::SetLen, &[s1], &i_f, sp);
    let s2 = ep(&mut mb, r, PrimOp::SetRemove, &[s1, one], &dyn_f, sp);
    let s3 = ep(&mut mb, r, PrimOp::SetMake, &[two], &dyn_f, sp);
    let _su = ep(&mut mb, r, PrimOp::SetUnion, &[s2, s3], &dyn_f, sp);
    let _si = ep(&mut mb, r, PrimOp::SetInter, &[s2, s3], &dyn_f, sp);
    let _sd = ep(&mut mb, r, PrimOp::SetDiff, &[s2, s3], &dyn_f, sp);
    let b0 = ep(&mut mb, r, PrimOp::BytesMake, &[one, two], &dyn_f, sp);
    let _bl = ep(&mut mb, r, PrimOp::BytesLen, &[b0], &i_f, sp);
    let _bg = ep(&mut mb, r, PrimOp::BytesGet, &[b0, z], &dyn_f, sp);
    let _bs = ep(&mut mb, r, PrimOp::BytesSlice, &[b0, z, one], &dyn_f, sp);
    let _bc = ep(&mut mb, r, PrimOp::BytesConcat, &[b0, b0], &dyn_f, sp);
    let (_, rg) = mb
        .emit_prim(
            r,
            PrimOp::RangeMake { inclusive: true },
            &[z, two],
            dyn_f.clone(),
            sp,
        )
        .expect("rg");
    let _ro = ep(&mut mb, r, PrimOp::RangeMakeOpen, &[z], &dyn_f, sp);
    let _rl = ep(&mut mb, r, PrimOp::RangeLen, &[rg], &i_f, sp);
    let _rget = ep(&mut mb, r, PrimOp::RangeGet, &[rg, z], &dyn_f, sp);
    let _rc = ep(&mut mb, r, PrimOp::RangeContains, &[rg, one], &dyn_f, sp);
    let _rs = ep(&mut mb, r, PrimOp::RangeSlice, &[rg, z, one], &dyn_f, sp);
    mb.set_region_results(r, &[one]).expect("res");
    let zir = mb.finish();
    assert_eq!(run_entry_int(&zir, &mut it, &["coll_arms"]), [1]);
}

#[test]
fn flat_map_atom_keys_cryptosafe_and_theta_licm_paths() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = bounded_i64(-1_000_000, 1_000_000);
    let a_f = EdgeFact::typed(ZirType::Atom(None));
    let b_f = EdgeFact::typed(ZirType::Bool);
    let dyn_f = EdgeFact::unknown();
    let m_ai = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Atom(None)),
        Box::new(ZirType::Int),
    ));
    let mut mb = ModuleBuilder::new();

    // Function 1: Atom keys (static Atom + dynamic dispatch) & Theta LICM (carried + captured + mutated).
    let (fid, r, _) = mb
        .begin_function(it.intern("run_atom_licm"), &[], true, sp)
        .expect("fn");
    mb.set_entry(fid);
    let sym_a = it.intern("alpha");
    let sym_b = it.intern("beta");
    let (_, ka) = mb
        .emit_const(r, ConstVal::Atom(sym_a), a_f.clone(), sp)
        .expect("ka");
    let (_, kb_dyn) = mb
        .emit_const(r, ConstVal::Atom(sym_b), dyn_f.clone(), sp)
        .expect("kb");
    let v10 = ci(&mut mb, r, 10, &i_f, sp);
    let v20 = ci(&mut mb, r, 20, &i_f, sp);
    let zero = ci(&mut mb, r, 0, &i_f, sp);
    let lim = ci(&mut mb, r, 4, &i_f, sp);
    let m0 = ep(&mut mb, r, PrimOp::MapMake, &[ka, v10], &m_ai, sp);
    let m1 = ep(&mut mb, r, PrimOp::MapSet, &[m0, kb_dyn, v20], &m_ai, sp);
    let m_cap = ep(&mut mb, r, PrimOp::MapMake, &[ka, v20], &m_ai, sp);

    // Theta: carried (i, acc, carried_map, mut_map), reads carried_map + captured m_cap, mutates mut_map.
    let (body, bp) = mb
        .create_region(
            RegionKind::ThetaBody,
            &pspecs(&[i_f.clone(), i_f.clone(), m_ai.clone(), m_ai.clone()]),
        )
        .expect("body");
    let (pi, pacc, pmap, pmut) = (bp[0], bp[1], bp[2], bp[3]);
    let one = ci(&mut mb, body, 1, &i_f, sp);
    let g1 = ep(&mut mb, body, PrimOp::MapGet, &[pmap, ka], &i_f, sp);
    let g2 = ep(&mut mb, body, PrimOp::MapGet, &[pmap, kb_dyn], &i_f, sp);
    let g3 = ep(&mut mb, body, PrimOp::MapGet, &[m_cap, ka], &i_f, sp);
    let ml = ep(&mut mb, body, PrimOp::MapLen, &[pmap], &i_f, sp);
    let _mc = ep(&mut mb, body, PrimOp::MapContains, &[pmap, ka], &b_f, sp);
    let next_mut = ep(&mut mb, body, PrimOp::MapSet, &[pmut, ka, g1], &m_ai, sp);
    let s0 = ep(&mut mb, body, PrimOp::Add, &[pacc, g1], &i_f, sp);
    let s1 = ep(&mut mb, body, PrimOp::Add, &[s0, g2], &i_f, sp);
    let s2 = ep(&mut mb, body, PrimOp::Add, &[s1, g3], &i_f, sp);
    let nacc = ep(&mut mb, body, PrimOp::Add, &[s2, ml], &i_f, sp);
    let ni = ep(&mut mb, body, PrimOp::Add, &[pi, one], &i_f, sp);
    let cond = ep(&mut mb, body, PrimOp::Lt, &[ni, lim], &b_f, sp);
    mb.set_region_results(body, &[cond, ni, nacc, pmap, next_mut])
        .expect("tres");
    let (_, touts) = mb
        .emit_theta(
            r,
            body,
            &[zero, zero, m1, m1],
            &[i_f.clone(), i_f.clone(), m_ai.clone(), m_ai.clone()],
            sp,
        )
        .expect("theta");
    mb.set_region_results(r, &[touts[1]]).expect("fres");

    // Function 2: @cryptosafe bypass for MapLen/MapGet/MapContains/MapSet.
    let (cfid, cr, _) = mb
        .begin_function(it.intern("crypto_map"), &[], true, sp)
        .expect("cfn");
    let (_, ck) = mb
        .emit_const(cr, ConstVal::Atom(sym_a), a_f, sp)
        .expect("ck");
    let cv = ci(&mut mb, cr, 42, &i_f, sp);
    let cm0 = ep(&mut mb, cr, PrimOp::MapMake, &[ck, cv], &m_ai, sp);
    let cm1 = ep(&mut mb, cr, PrimOp::MapSet, &[cm0, ck, cv], &m_ai, sp);
    let clen = ep(&mut mb, cr, PrimOp::MapLen, &[cm1], &i_f, sp);
    let cget = ep(&mut mb, cr, PrimOp::MapGet, &[cm1, ck], &i_f, sp);
    let _chas = ep(&mut mb, cr, PrimOp::MapContains, &[cm1, ck], &b_f, sp);
    let ctot = ep(&mut mb, cr, PrimOp::Add, &[clen, cget], &i_f, sp);
    mb.set_region_results(cr, &[ctot]).expect("cres");

    mb.record_cryptosafe(cfid);
    let zir = mb.finish();
    assert_eq!(
        run_entry_int(&zir, &mut it, &["run_atom_licm", "crypto_map"]),
        [208, 43]
    );
}

#[test]
fn boxed_array_push_and_filter_prealloc_theta_paths() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let i_f = bounded_i64(-1000, 1000);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let s_f = EdgeFact::typed(ZirType::Str);
    let arr_s = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let mut mb = ModuleBuilder::new();

    let (fid, r, _) = mb
        .begin_function(it.intern("boxed_prealloc"), &[], true, sp)
        .expect("fn");
    mb.set_entry(fid);
    let zero = ci(&mut mb, r, 0, &i_f, sp);
    let lim = ci(&mut mb, r, 8, &i_f, sp);
    let empty_arr = ep(&mut mb, r, PrimOp::ArrayMake, &[], &arr_s, sp);

    // Theta with swapped `Gt(lim, ni)` and conditional filter-push Gamma.
    let (body, bp) = mb
        .create_region(
            RegionKind::ThetaBody,
            &pspecs(&[i_f.clone(), arr_s.clone()]),
        )
        .expect("body");
    let (pi, pout) = (bp[0], bp[1]);
    let one = ci(&mut mb, body, 1, &i_f, sp);
    let two = ci(&mut mb, body, 2, &i_f, sp);
    let rem = ep(&mut mb, body, PrimOp::Mod, &[pi, two], &i_f, sp);
    let is_even = ep(&mut mb, body, PrimOp::Eq, &[rem, zero], &b_f, sp);
    let (br_f, bfp) = mb
        .create_region(
            RegionKind::GammaBranch,
            &pspecs(std::slice::from_ref(&arr_s)),
        )
        .expect("bf");
    mb.set_region_results(br_f, &[bfp[0]]).expect("bf");
    let (br_t, btp) = mb
        .create_region(
            RegionKind::GammaBranch,
            &pspecs(std::slice::from_ref(&arr_s)),
        )
        .expect("bt");
    let (_, sval) = mb
        .emit_const(br_t, ConstVal::Str("ok".to_owned()), s_f, sp)
        .expect("sv");
    let (_, pushed) = mb
        .emit_prim(br_t, PrimOp::ArrayPush, &[btp[0], sval], arr_s.clone(), sp)
        .expect("push");
    mb.set_region_results(br_t, &[pushed]).expect("bt");
    let (_, gouts) = mb
        .emit_gamma(
            body,
            is_even,
            &[pout],
            &[br_f, br_t],
            std::slice::from_ref(&arr_s),
            sp,
        )
        .expect("gamma");
    let ni = ep(&mut mb, body, PrimOp::Add, &[pi, one], &i_f, sp);
    let cond = ep(&mut mb, body, PrimOp::Gt, &[lim, ni], &b_f, sp);
    mb.set_region_results(body, &[cond, ni, gouts[0]])
        .expect("tres");
    let (_, touts) = mb
        .emit_theta(r, body, &[zero, empty_arr], &[i_f.clone(), arr_s], sp)
        .expect("theta");
    let (_, len) = mb
        .emit_prim(r, PrimOp::ArrayLen, &[touts[1]], i_f, sp)
        .expect("len");
    mb.set_region_results(r, &[len]).expect("res");

    let zir = mb.finish();
    assert_eq!(run_entry_int(&zir, &mut it, &["boxed_prealloc"]), [4]);
    let (mut m2, arr_f) = (
        ModuleBuilder::new(),
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
    );
    let (_, r2, _) = m2
        .begin_function(it.intern("mix"), &[], true, sp)
        .expect("f2");
    let ea2 = ep(&mut m2, r2, PrimOp::ArrayMake, &[], &arr_f, sp);
    let (_, c2) = m2
        .emit_const(r2, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)
        .expect("c");
    let (bf2, bfp2) = m2
        .create_region(
            RegionKind::GammaBranch,
            &pspecs(std::slice::from_ref(&arr_f)),
        )
        .expect("bf");
    let iv2 = ci(&mut m2, bf2, 1, &bounded_i64(0, 10), sp);
    let (_, pf2) = m2
        .emit_prim(bf2, PrimOp::ArrayPush, &[bfp2[0], iv2], arr_f.clone(), sp)
        .expect("pf");
    m2.set_region_results(bf2, &[pf2]).expect("bfr");
    let (bt2, _) = m2
        .create_region(
            RegionKind::GammaBranch,
            &pspecs(std::slice::from_ref(&arr_f)),
        )
        .expect("bt");
    let (_, sv2) = m2
        .emit_const(
            bt2,
            ConstVal::Str("x".into()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .expect("s");
    let pt2 = ep(&mut m2, bt2, PrimOp::ArrayPush, &[ea2, sv2], &arr_f, sp);
    m2.set_region_results(bt2, &[pt2]).expect("btr");
    let (_, g2) = m2
        .emit_gamma(r2, c2, &[ea2], &[bf2, bt2], &[arr_f], sp)
        .expect("g");
    m2.set_region_results(r2, &[g2[0]]).expect("r2r");
    let z2 = m2.finish();
    let mut opt2 =
        crate::proof_opts::analyze_module_opts(&z2, &plan_module_rc(&z2).expect("rc2"), true);
    opt2.atom_tainted[sv2.index()] = true;
    assert_eq!(
        crate::ssa_flat_push::extract_push_kind_from_next(&z2, &opt2, ea2, g2[0]),
        Some(zed_rt::ARRAY_PREALLOC_BOXED)
    );
}
