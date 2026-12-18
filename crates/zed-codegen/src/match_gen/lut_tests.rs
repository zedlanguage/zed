use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

use crate::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};

const SP: Span = Span::synthetic();
fn ic(v: i64) -> ConstVal {
    ConstVal::Int(Int::from(v))
}
fn sc(s: &str) -> ConstVal {
    ConstVal::Str(s.to_owned())
}
fn f32c(v: f32) -> ConstVal {
    ConstVal::F32(CanonF32::new(v))
}
fn f64c(v: f64) -> ConstVal {
    ConstVal::F64(CanonF64::new(v))
}
fn bnd_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100),
    )))
}

fn build_word_switch(
    atom_mode: bool,
    wrap_field: Option<bool>,
    param_fact: EdgeFact,
) -> Result<(zed_zir::ZirModule, zed_zir::ModuleRcPlan), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let (bf, inf, unk) = (
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::unknown(),
    );
    let (fid, root, ps) = b.begin_function(SymId(1), &[ParamSpec::new(param_fact)], true, SP)?;
    b.set_entry(fid);
    let (mut cur, mut pend) = (root, Vec::new());
    for (idx, k) in [10i64, 11, 12].into_iter().enumerate() {
        let scrut = match wrap_field {
            Some(true) => {
                b.emit_prim(cur, PrimOp::RecordGet(SymId(1)), &[ps[0]], unk.clone(), SP)?
                    .1
            }
            Some(false) => {
                b.emit_prim(cur, PrimOp::TupleGet(0), &[ps[0]], unk.clone(), SP)?
                    .1
            }
            None => ps[0],
        };
        let pr = if atom_mode {
            b.emit_prim(
                cur,
                PrimOp::AtomIs(SymId(k as u32)),
                &[scrut],
                bf.clone(),
                SP,
            )?
            .1
        } else {
            let ck = b.emit_const(cur, ic(k), inf.clone(), SP)?.1;
            b.emit_prim(cur, PrimOp::Eq, &[scrut, ck], bf.clone(), SP)?
                .1
        };
        let ((th, _), (el, _)) = (
            b.create_region(RegionKind::GammaBranch, &[])?,
            b.create_region(RegionKind::GammaBranch, &[])?,
        );
        let rv = b.emit_const(th, ic(idx as i64 + 1), inf.clone(), SP)?.1;
        b.set_region_results(th, &[rv])?;
        pend.push((cur, pr, el, th));
        cur = el;
    }
    let mut cv = b.emit_const(cur, ic(99), inf.clone(), SP)?.1;
    while let Some((ow, pr, el, th)) = pend.pop() {
        b.set_region_results(el, &[cv])?;
        cv = b
            .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&inf), SP)?
            .1[0];
    }
    b.set_region_results(root, &[cv])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn build_const_switch(
    keys: &[i64],
    arm_vals: &[ConstVal],
    def_val: ConstVal,
    out_fact: EdgeFact,
    boxed_scrut: bool,
) -> Result<(zed_zir::ZirModule, zed_zir::ModuleRcPlan), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let (bf, inf) = (
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Int),
    );
    let pf = if boxed_scrut {
        EdgeFact::unknown()
    } else {
        bnd_int()
    };
    let (fid, root, ps) = b.begin_function(SymId(1), &[ParamSpec::new(pf)], true, SP)?;
    b.set_entry(fid);
    let (mut cur, mut pend) = (root, Vec::new());
    for (&k, val) in keys.iter().zip(arm_vals.iter()) {
        let ck = b.emit_const(cur, ic(k), inf.clone(), SP)?.1;
        let pr = b
            .emit_prim(cur, PrimOp::Eq, &[ps[0], ck], bf.clone(), SP)?
            .1;
        let ((th, _), (el, _)) = (
            b.create_region(RegionKind::GammaBranch, &[])?,
            b.create_region(RegionKind::GammaBranch, &[])?,
        );
        let rv = b.emit_const(th, val.clone(), out_fact.clone(), SP)?.1;
        b.set_region_results(th, &[rv])?;
        pend.push((cur, pr, el, th));
        cur = el;
    }
    let mut cv = b.emit_const(cur, def_val, out_fact.clone(), SP)?.1;
    while let Some((ow, pr, el, th)) = pend.pop() {
        b.set_region_results(el, &[cv])?;
        cv = b
            .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&out_fact), SP)?
            .1[0];
    }
    b.set_region_results(root, &[cv])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

#[test]
fn inline_atom_and_int_word_decoders_cover_all_paths() -> Result<(), Box<dyn std::error::Error>> {
    let (m_atom, rc_atom) = build_word_switch(true, None, EdgeFact::unknown())?;
    assert!(
        !dump_module_clif(
            &m_atom,
            &rc_atom,
            AtomTable::default(),
            OptLevel::Speed,
            true
        )?
        .contains("zed_jit_user_atom_id")
    );
    let jit = JitModule::compile(&m_atom, &rc_atom, JitConfig::default())?;
    let mut ctx = RtContext::new(64);
    for (arg, exp) in [(OwnedWord::atom(10), 1), (OwnedWord::int(10), 99)] {
        let r = jit.call_func_owned(FuncId(0), &mut ctx, &[&arg])?;
        assert_eq!(r.as_int(), Some(exp));
        ctx.heap.release(r)?;
    }
    let ap = ctx.heap.alloc_atom_payload_owned(11, &OwnedWord::int(7))?;
    let r1 = jit.call_func_owned(FuncId(0), &mut ctx, &[&ap])?;
    assert_eq!(r1.as_int(), Some(2));
    ctx.heap.release(r1)?;
    ctx.heap.release(ap)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    for (atom_mode, wrap) in [(true, Some(true)), (true, Some(false)), (false, Some(true))] {
        let (m, rc) = build_word_switch(atom_mode, wrap, EdgeFact::unknown())?;
        assert!(
            !dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?
                .contains("zed_jit_user_atom_id")
        );
    }
    let (m_fb, rc_fb) = build_word_switch(true, None, EdgeFact::typed(ZirType::F64))?;
    let jit_fb = JitModule::compile(&m_fb, &rc_fb, JitConfig::default())?;
    let rf = jit_fb.call_func_owned(FuncId(0), &mut ctx, &[&OwnedWord::f64(1.5)])?;
    assert_eq!(rf.as_int(), Some(99));
    ctx.heap.release(rf)?;
    Ok(())
}

#[test]
fn lut_pack_emit_and_edge_cases_cover_all_paths() -> Result<(), Box<dyn std::error::Error>> {
    let mixed2 = [ic(7), ConstVal::Bool(true)];
    for boxed in [false, true] {
        let (m, rc) = build_const_switch(
            &[10, 500],
            &mixed2,
            ConstVal::Unit,
            EdgeFact::unknown(),
            boxed,
        )?;
        assert!(
            dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?
                .contains("select")
        );
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut ctx = RtContext::new(64);
        let r0 = jit.call_func_owned(FuncId(0), &mut ctx, &[&OwnedWord::int(10)])?;
        assert_eq!(r0.as_int(), Some(7));
        ctx.heap.release(r0)?;
    }
    let (m_u, rc_u) =
        build_const_switch(&[1, 99], &[ic(1), ic(2)], ic(0), EdgeFact::unknown(), true)?;
    assert!(
        dump_module_clif(&m_u, &rc_u, AtomTable::default(), OptLevel::Speed, true)?
            .contains("select")
    );

    let (k5, k5o) = ([0, 1, 2, 3, 4], [10, 11, 12, 13, 14]);
    let (inf, bf, unk) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );
    type LutCase<'a> = (&'a [i64], Vec<ConstVal>, ConstVal, EdgeFact, bool, bool);
    let cases: Vec<LutCase<'_>> = vec![
        (
            &k5,
            (0..5).map(|i| ic(i * 3)).collect(),
            ic(-1),
            inf.clone(),
            false,
            true,
        ),
        (
            &k5o,
            vec![
                ConstVal::Bool(true),
                ConstVal::Bool(false),
                ConstVal::Bool(true),
                ConstVal::Bool(false),
                ConstVal::Bool(true),
            ],
            ConstVal::Bool(false),
            bf.clone(),
            false,
            true,
        ),
        (
            &k5,
            (0..5).map(|i| ConstVal::Atom(SymId(i + 1))).collect(),
            ConstVal::Atom(SymId(9)),
            unk.clone(),
            false,
            true,
        ),
        (
            &k5,
            vec![f32c(1.0), f32c(f32::NAN), f32c(2.0), f32c(3.0), f32c(4.0)],
            f32c(0.0),
            EdgeFact::typed(ZirType::F32),
            false,
            true,
        ),
        (
            &k5o,
            vec![f64c(1.5), f64c(f64::NAN), f64c(2.5), f64c(3.5), f64c(4.5)],
            f64c(0.0),
            EdgeFact::typed(ZirType::F64),
            false,
            true,
        ),
        (
            &k5o,
            vec![
                ConstVal::Unit,
                ConstVal::Bool(true),
                ic(42),
                ConstVal::Atom(SymId(5)),
                f32c(2.5),
            ],
            f64c(9.5),
            unk.clone(),
            true,
            true,
        ),
        (
            &k5,
            vec![sc("a"), sc("b"), sc("a"), sc(""), sc("c")],
            sc("d"),
            unk.clone(),
            false,
            true,
        ),
        (&k5, vec![sc(""); 5], sc(""), unk.clone(), false, true),
        (
            &[0, 1, 2],
            vec![sc("x"), sc("y"), sc("z")],
            sc("w"),
            unk.clone(),
            false,
            true,
        ),
        (
            &[0, 1000, 2000, 3000, 4000],
            (0..5).map(ic).collect(),
            ic(-1),
            inf.clone(),
            false,
            false,
        ),
        (
            &k5,
            vec![ConstVal::Bytes(vec![1, 2]); 5],
            ConstVal::Bytes(vec![]),
            unk.clone(),
            false,
            false,
        ),
        (
            &[0, 1, 2],
            vec![ConstVal::Bytes(vec![1]); 3],
            ConstVal::Bytes(vec![]),
            unk.clone(),
            false,
            false,
        ),
    ];
    for (ks, arms, def, fact, boxed, expect_sym) in cases {
        let (m, rc) = build_const_switch(ks, &arms, def, fact, boxed)?;
        let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
        if expect_sym {
            assert!(clif.contains("symbol_value"));
        }
    }

    // Or-key + const_fold arm + multi-output rejection.
    let bnd = bnd_int();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(SymId(2), &[ParamSpec::new(bnd.clone())], true, SP)?;
    b.set_entry(fid);
    let (c0, c1, c2) = (
        b.emit_const(root, ic(0), inf.clone(), SP)?.1,
        b.emit_const(root, ic(1), inf.clone(), SP)?.1,
        b.emit_const(root, ic(2), inf.clone(), SP)?.1,
    );
    let e0 = b
        .emit_prim(root, PrimOp::Eq, &[ps[0], c0], bf.clone(), SP)?
        .1;
    let e1 = b
        .emit_prim(root, PrimOp::Eq, &[ps[0], c1], bf.clone(), SP)?
        .1;
    let p_or = b.emit_prim(root, PrimOp::Or, &[e0, e1], bf.clone(), SP)?.1;
    let ((a0, _), (el0, _)) = (
        b.create_region(RegionKind::GammaBranch, &[])?,
        b.create_region(RegionKind::GammaBranch, &[])?,
    );
    let (ca, cb) = (
        b.emit_const(a0, ic(10), bnd.clone(), SP)?.1,
        b.emit_const(a0, ic(20), bnd.clone(), SP)?.1,
    );
    let folded = b.emit_prim(a0, PrimOp::Add, &[ca, cb], bnd.clone(), SP)?.1;
    b.set_region_results(a0, &[folded])?;
    let p2 = b
        .emit_prim(el0, PrimOp::Eq, &[ps[0], c2], bf.clone(), SP)?
        .1;
    let ((a1, _), (d0, _)) = (
        b.create_region(RegionKind::GammaBranch, &[])?,
        b.create_region(RegionKind::GammaBranch, &[])?,
    );
    let v1 = b.emit_const(a1, ic(40), inf.clone(), SP)?.1;
    b.set_region_results(a1, &[v1])?;
    let vd = b.emit_const(d0, ic(99), inf.clone(), SP)?.1;
    b.set_region_results(d0, &[vd])?;
    let inner = b
        .emit_gamma(el0, p2, &[], &[d0, a1], std::slice::from_ref(&bnd), SP)?
        .1[0];
    b.set_region_results(el0, &[inner])?;
    let sw = b
        .emit_gamma(root, p_or, &[], &[el0, a0], std::slice::from_ref(&bnd), SP)?
        .1[0];
    b.set_region_results(root, &[sw])?;
    let m_or = b.finish();
    let rc_or = plan_module_rc(&m_or)?;
    assert!(
        dump_module_clif(&m_or, &rc_or, AtomTable::default(), OptLevel::Speed, true)?
            .contains("select")
    );

    let mut b2 = ModuleBuilder::new();
    let (fid2, root2, ps2) = b2.begin_function(SymId(3), &[ParamSpec::new(bnd)], true, SP)?;
    b2.set_entry(fid2);
    let k0 = b2.emit_const(root2, ic(0), inf.clone(), SP)?.1;
    let pr0 = b2
        .emit_prim(root2, PrimOp::Eq, &[ps2[0], k0], bf.clone(), SP)?
        .1;
    let ((th0, _), (el0, _)) = (
        b2.create_region(RegionKind::GammaBranch, &[])?,
        b2.create_region(RegionKind::GammaBranch, &[])?,
    );
    let (t1, t2) = (
        b2.emit_const(th0, ic(1), inf.clone(), SP)?.1,
        b2.emit_const(th0, ic(2), inf.clone(), SP)?.1,
    );
    b2.set_region_results(th0, &[t1, t2])?;
    let k1 = b2.emit_const(el0, ic(1), inf.clone(), SP)?.1;
    let pr1 = b2.emit_prim(el0, PrimOp::Eq, &[ps2[0], k1], bf, SP)?.1;
    let ((th1, _), (el1, _)) = (
        b2.create_region(RegionKind::GammaBranch, &[])?,
        b2.create_region(RegionKind::GammaBranch, &[])?,
    );
    let (u1, u2) = (
        b2.emit_const(th1, ic(3), inf.clone(), SP)?.1,
        b2.emit_const(th1, ic(4), inf.clone(), SP)?.1,
    );
    b2.set_region_results(th1, &[u1, u2])?;
    let (e1, e2) = (
        b2.emit_const(el1, ic(5), inf.clone(), SP)?.1,
        b2.emit_const(el1, ic(6), inf.clone(), SP)?.1,
    );
    b2.set_region_results(el1, &[e1, e2])?;
    let g1 = b2
        .emit_gamma(el0, pr1, &[], &[el1, th1], &[inf.clone(), inf.clone()], SP)?
        .1;
    b2.set_region_results(el0, &[g1[0], g1[1]])?;
    let g2 = b2
        .emit_gamma(
            root2,
            pr0,
            &[],
            &[el0, th0],
            &[inf.clone(), inf.clone()],
            SP,
        )?
        .1;
    let sum2 = b2
        .emit_prim(root2, PrimOp::Add, &[g2[0], g2[1]], inf, SP)?
        .1;
    b2.set_region_results(root2, &[sum2])?;
    let m2 = b2.finish();
    let rc2 = plan_module_rc(&m2)?;
    let _ = dump_module_clif(&m2, &rc2, AtomTable::default(), OptLevel::Speed, true)?;
    Ok(())
}
