//! Direct Cranelift SSA specialization tests for constant `ZUG1` user grammars.

#![forbid(unsafe_code)]

mod user_grammar_clif_spec_common;

fn once(c: Option<u32>, p: u32) -> RtGExpr {
    item(c, p, RtRepeatKind::Once, RtEndian::None)
}

use user_grammar_clif_spec_common::{
    TestRes, add_const_op, compile_pair, is_err, item, mk_prog, rule, unk,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtRepeatKind, RtRuleKind, RtScalarType,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
};

#[test]
fn binary_small_inline_all_scalars_and_captured_bytes_lit() -> TestRes {
    let mut i = Interner::new();
    let s: Vec<u32> = [
        "m0", "m1", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l",
    ]
    .into_iter()
    .map(|n| i.intern(n).0)
    .collect();
    let mut ex = Vec::new();
    let mut p = |e: RtGExpr| -> u32 {
        ex.push(e);
        (ex.len() - 1) as u32
    };
    let lit = p(RtGExpr::BytesLit(vec![0xAB, 0xCD]));
    let cap0 = p(once(Some(s[0]), lit));
    let cap1 = p(once(Some(s[1]), lit));
    let specs = [
        (s[2], RtScalarType::U8, RtEndian::None),
        (s[3], RtScalarType::I8, RtEndian::None),
        (s[4], RtScalarType::U16, RtEndian::Big),
        (s[5], RtScalarType::I16, RtEndian::Little),
        (s[6], RtScalarType::U32, RtEndian::Big),
        (s[7], RtScalarType::I32, RtEndian::Little),
        (s[8], RtScalarType::U64, RtEndian::Big),
        (s[9], RtScalarType::I64, RtEndian::Little),
        (s[10], RtScalarType::Int, RtEndian::Big),
        (s[11], RtScalarType::F32, RtEndian::Big),
        (s[12], RtScalarType::F64, RtEndian::Little),
        (s[13], RtScalarType::Bool, RtEndian::None),
    ];
    let mut r1 = vec![lit];
    for &(sym, sc, end) in &specs {
        let sc_id = p(RtGExpr::Scalar(sc));
        r1.push(p(item(Some(sym), sc_id, RtRepeatKind::Once, end)));
    }
    let (s0, s1, s2) = (
        p(RtGExpr::Seq { start: 0, len: 4 }),
        p(RtGExpr::Seq { start: 4, len: 13 }),
        p(RtGExpr::Seq { start: 17, len: 2 }),
    );
    let mut ch = vec![lit, r1[3], r1[2], r1[12]];
    ch.extend_from_slice(&r1);
    ch.extend_from_slice(&[cap0, cap1]);
    let blob = mk_prog(
        &mut i,
        RtGrammarMode::Binary,
        vec![
            rule(
                "S",
                RtRuleKind::StructBinary,
                false,
                s0,
                vec![s[4], s[3], s[13]],
            ),
            rule("A", RtRuleKind::StructBinary, false, s1, s[2..].to_vec()),
            rule("C", RtRuleKind::StructBinary, false, s2, vec![s[0], s[1]]),
        ],
        ex,
        ch,
    );
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let (j0, p0, ser0_s) = compile_pair(&mut i, blob.clone(), 0)?;
    let raw0 = [0xAB, 0xCD, 0x12, 0x34, 0xFE, 0x01];
    let in0 = ctx.heap.alloc_bytes_owned(&raw0)?;
    let rec0 = j0.call_by_name_owned(p0, &mut ctx, &[&in0])?;
    let out0 = j0.call_by_name_owned(ser0_s, &mut ctx, &[&rec0])?;
    assert_eq!(
        ctx.heap.inspect_bytes(out0.as_ref(&ctx.heap)?)?.as_slice(),
        &raw0[..]
    );
    let bad = ctx
        .heap
        .alloc_bytes_owned(&[0x00, 0xCD, 0x12, 0x34, 0xFE, 0x01])?;
    let short = ctx.heap.alloc_bytes_owned(&[0xAB])?;
    let iv = OwnedWord::int(42);
    for w in [
        j0.call_by_name_owned(p0, &mut ctx, &[&bad])?,
        j0.call_by_name_owned(p0, &mut ctx, &[&short])?,
        j0.call_by_name_owned(p0, &mut ctx, &[&iv])?,
        j0.call_by_name_owned(ser0_s, &mut ctx, &[&iv])?,
    ] {
        assert!(is_err(&ctx, &w)?);
        ctx.heap.release(w)?;
    }
    [in0, rec0, out0, bad, short]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;

    let (j1, p1, ser1_s) = compile_pair(&mut i, blob.clone(), 1)?;
    let mut wire = vec![0xAB, 0xCD, 250u8, (-7i8) as u8];
    wire.extend_from_slice(&0xBEEFu16.to_be_bytes());
    wire.extend_from_slice(&(-1234i16).to_le_bytes());
    wire.extend_from_slice(&0x1234_5678u32.to_be_bytes());
    wire.extend_from_slice(&(-999_999i32).to_le_bytes());
    wire.extend_from_slice(&42u64.to_be_bytes());
    wire.extend_from_slice(&(-42i64).to_le_bytes());
    wire.extend_from_slice(&123_456i64.to_be_bytes());
    wire.extend_from_slice(&f32::NAN.to_be_bytes());
    wire.extend_from_slice(&3.5f64.to_le_bytes());
    wire.push(0u8);
    let in1 = ctx.heap.alloc_bytes_owned(&wire)?;
    let rec1 = j1.call_by_name_owned(p1, &mut ctx, &[&in1])?;
    let out1 = j1.call_by_name_owned(ser1_s, &mut ctx, &[&rec1])?;
    assert_eq!(
        ctx.heap
            .inspect_bytes(out1.as_ref(&ctx.heap)?)?
            .as_slice()
            .len(),
        wire.len()
    );
    [in1, rec1, out1]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;

    let (j2, p2, ser2_s) = compile_pair(&mut i, blob, 2)?;
    let in2 = ctx.heap.alloc_bytes_owned(&[0xAB, 0xCD, 0xAB, 0xCD])?;
    let rec2 = j2.call_by_name_owned(p2, &mut ctx, &[&in2])?;
    let out2 = j2.call_by_name_owned(ser2_s, &mut ctx, &[&rec2])?;
    assert!(!is_err(&ctx, &rec2)? && is_err(&ctx, &out2)?);
    [in2, rec2, out2]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn text_phrase_token_and_fallbacks() -> TestRes {
    let mut i = Interner::new();
    let (fw, fn_, ft) = (i.intern("word").0, i.intern("num").0, i.intern("tag").0);
    let mut ex = Vec::new();
    let mut p = |e: RtGExpr| -> u32 {
        ex.push(e);
        (ex.len() - 1) as u32
    };
    let cc_a = p(RtGExpr::CharClass(RtCharClass::Alpha));
    let r0 = p(item(None, cc_a, RtRepeatKind::OneOrMore, RtEndian::None));
    let cc_d = p(RtGExpr::CharClass(RtCharClass::Digit));
    let r1 = p(item(None, cc_d, RtRepeatKind::ZeroOrMore, RtEndian::None));
    let (cc_an, cc_sp) = (
        p(RtGExpr::CharClass(RtCharClass::Alnum)),
        p(RtGExpr::CharClass(RtCharClass::Space)),
    );
    let r2 = p(RtGExpr::Seq { start: 4, len: 2 });
    let lit = p(RtGExpr::Literal(":".into()));
    let (rf0, rf1, rf2) = (
        p(RtGExpr::RuleRef(0)),
        p(RtGExpr::RuleRef(1)),
        p(RtGExpr::RuleRef(2)),
    );
    let iw = p(once(Some(fw), rf0));
    let in_ = p(once(Some(fn_), rf1));
    let it = p(once(Some(ft), rf2));
    let r3 = p(RtGExpr::Seq { start: 0, len: 4 });
    let blob = mk_prog(
        &mut i,
        RtGrammarMode::Text,
        vec![
            rule("W", RtRuleKind::Token, false, r0, vec![]),
            rule("D", RtRuleKind::Token, false, r1, vec![]),
            rule("T", RtRuleKind::Token, false, r2, vec![]),
            rule("L", RtRuleKind::StructPhrase, false, r3, vec![fw, fn_, ft]),
        ],
        ex,
        vec![iw, lit, in_, it, cc_an, cc_sp],
    );
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let (jt, pt, st) = compile_pair(&mut i, blob.clone(), 0)?;
    let s_ok = ctx.heap.alloc_rope_str_owned("Hello")?;
    let to = jt.call_by_name_owned(pt, &mut ctx, &[&s_ok])?;
    let ts = jt.call_by_name_owned(st, &mut ctx, &[&to])?;
    assert_eq!(
        ctx.heap.inspect_rope_to_string(ts.as_ref(&ctx.heap)?)?,
        "Hello"
    );
    let s_bad = ctx.heap.alloc_rope_str_owned("123")?;
    let te = jt.call_by_name_owned(pt, &mut ctx, &[&s_bad])?;
    let iv = OwnedWord::int(7);
    let tse = jt.call_by_name_owned(st, &mut ctx, &[&iv])?;
    assert!(is_err(&ctx, &te)? && is_err(&ctx, &tse)?);
    [s_ok, to, ts, s_bad, te, tse]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;

    let (jp, pp, sp_fn) = compile_pair(&mut i, blob, 3)?;
    let li = ctx.heap.alloc_rope_str_owned("  abc : 42 x  ")?;
    let lr = jp.call_by_name_owned(pp, &mut ctx, &[&li])?;
    let ls = jp.call_by_name_owned(sp_fn, &mut ctx, &[&lr])?;
    assert_eq!(
        ctx.heap.inspect_rope_to_string(ls.as_ref(&ctx.heap)?)?,
        "abc:42 x "
    );
    let big = "a".repeat(260);
    let bi = ctx.heap.alloc_rope_str_owned(&format!("{big}:9z "))?;
    let br = jp.call_by_name_owned(pp, &mut ctx, &[&bi])?;
    let bs = jp.call_by_name_owned(sp_fn, &mut ctx, &[&br])?;
    assert!(
        ctx.heap
            .inspect_rope_to_string(bs.as_ref(&ctx.heap)?)?
            .starts_with(&big)
    );
    let bl = ctx.heap.alloc_rope_str_owned("abc!42")?;
    let el = jp.call_by_name_owned(pp, &mut ctx, &[&bl])?;
    assert!(is_err(&ctx, &el)?);
    [li, lr, ls, bi, br, bs, bl, el]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn plan_rejections_region_params_and_non_const_fallbacks() -> TestRes {
    let mut i = Interner::new();
    let (fa, fb) = (i.intern("a").0, i.intern("b").0);
    let mut bex = Vec::new();
    let mut bp = |e: RtGExpr| -> u32 {
        bex.push(e);
        (bex.len() - 1) as u32
    };
    let sc_u8 = bp(RtGExpr::Scalar(RtScalarType::U8));
    let ok_it = bp(once(Some(fa), sc_u8));
    let bf = bp(RtGExpr::BitField {
        capture_sym: Some(fa),
        scalar: RtScalarType::U8,
        bits: 4,
        lsb: false,
    });
    let dup_seq = bp(RtGExpr::Seq { start: 0, len: 2 });
    let nested = bp(once(Some(fb), ok_it));
    let rep_it = bp(item(
        Some(fa),
        sc_u8,
        RtRepeatKind::OneOrMore,
        RtEndian::None,
    ));
    let big_lit = bp(RtGExpr::BytesLit(vec![0u8; 4097]));
    let rref = bp(RtGExpr::RuleRef(0));
    let lit4096 = bp(RtGExpr::BytesLit(vec![0u8; 4096]));
    let big_sc = bp(RtGExpr::Seq { start: 2, len: 2 });
    let bblob = mk_prog(
        &mut i,
        RtGrammarMode::Binary,
        vec![
            rule("Ok", RtRuleKind::StructBinary, false, ok_it, vec![fa]),
            rule("Lr", RtRuleKind::StructBinary, true, ok_it, vec![fa]),
            rule("Bf", RtRuleKind::StructBinary, false, bf, vec![fa]),
            rule("Un", RtRuleKind::Union, false, ok_it, vec![]),
            rule("Dup", RtRuleKind::StructBinary, false, dup_seq, vec![fa]),
            rule("Nest", RtRuleKind::StructBinary, false, nested, vec![fb]),
            rule("Rep", RtRuleKind::StructBinary, false, rep_it, vec![fa]),
            rule("Big", RtRuleKind::StructBinary, false, big_lit, vec![]),
            rule("Ref", RtRuleKind::StructBinary, false, rref, vec![]),
            rule("BigSc", RtRuleKind::StructBinary, false, big_sc, vec![fa]),
        ],
        bex,
        vec![ok_it, ok_it, lit4096, ok_it],
    );

    let mut tex = Vec::new();
    let mut tp = |e: RtGExpr| -> u32 {
        tex.push(e);
        (tex.len() - 1) as u32
    };
    let lit = tp(RtGExpr::Literal("x".into()));
    let any = tp(RtGExpr::CharClass(RtCharClass::Any));
    let any_p = tp(item(None, any, RtRepeatKind::OneOrMore, RtEndian::None));
    let opt = tp(item(None, lit, RtRepeatKind::Optional, RtEndian::None));
    let lit_p = tp(item(None, lit, RtRepeatKind::OneOrMore, RtEndian::None));
    let ch = tp(RtGExpr::Choice { start: 0, len: 2 });
    let cap_lit = tp(once(Some(fa), lit));
    let dup_t = tp(RtGExpr::Seq { start: 2, len: 2 });
    let (cyc_r, ph_r) = (tp(RtGExpr::RuleRef(8)), tp(RtGExpr::RuleRef(0)));
    let mut sep_it = once(None, lit);
    if let RtGExpr::Item { ref mut sep, .. } = sep_it {
        *sep = Some(lit);
    }
    let sep_id = tp(sep_it);
    let cc_a = tp(RtGExpr::CharClass(RtCharClass::Alpha));
    let ucc = tp(once(None, cc_a));
    let tblob = mk_prog(
        &mut i,
        RtGrammarMode::Text,
        vec![
            rule("Lr", RtRuleKind::StructPhrase, true, lit, vec![]),
            rule("Un", RtRuleKind::Union, false, lit, vec![]),
            rule("Any", RtRuleKind::Token, false, any, vec![]),
            rule("AnyP", RtRuleKind::Token, false, any_p, vec![]),
            rule("Opt", RtRuleKind::StructPhrase, false, opt, vec![]),
            rule("LitP", RtRuleKind::StructPhrase, false, lit_p, vec![]),
            rule("Ch", RtRuleKind::StructPhrase, false, ch, vec![]),
            rule("Dup", RtRuleKind::StructPhrase, false, dup_t, vec![fa]),
            rule("Cyc", RtRuleKind::Token, false, cyc_r, vec![]),
            rule("PhR", RtRuleKind::StructPhrase, false, ph_r, vec![]),
            rule("CLit", RtRuleKind::StructPhrase, false, cap_lit, vec![fa]),
            rule("Sep", RtRuleKind::StructPhrase, false, sep_id, vec![]),
            rule("Ucc", RtRuleKind::StructPhrase, false, ucc, vec![]),
        ],
        tex,
        vec![lit, lit, cap_lit, cap_lit],
    );

    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let ps3: [_; 3] = std::array::from_fn(|_| ParamSpec::new(unk()));
    // Gamma + Theta + ElseHandle RegionParam resolution.
    let f_gamma = i.intern("gamma_parse");
    let (reg, p) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(unk()),
        ],
    )?;
    let (_, bv) = b.emit_const(reg, ConstVal::Bytes(bblob.clone()), unk(), sp)?;
    let (_, rv0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), unk(), sp)?;
    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &ps3)?;
    let (_, gp0) = b.emit_prim(br0, PrimOp::GrammarParse, &bp0, unk(), sp)?;
    b.set_region_results(br0, &[gp0])?;
    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &ps3)?;
    let (_, gp1) = b.emit_prim(br1, PrimOp::GrammarParse, &bp1, unk(), sp)?;
    b.set_region_results(br1, &[gp1])?;
    let (_, g_outs) = b.emit_gamma(reg, p[0], &[bv, rv0, p[1]], &[br0, br1], &[unk()], sp)?;
    b.set_region_results(reg, &[g_outs[0]])?;
    b.add_function(f_gamma, reg, true, sp)?;

    let f_theta = i.intern("theta_parse");
    let (tr, tp_in) = b.create_region(RegionKind::Function, &[ParamSpec::new(unk())])?;
    let (_, tbv) = b.emit_const(tr, ConstVal::Bytes(bblob.clone()), unk(), sp)?;
    let (_, trv) = b.emit_const(tr, ConstVal::Int(Int::from(0)), unk(), sp)?;
    let (tbody, tbp) = b.create_region(RegionKind::ThetaBody, &ps3)?;
    let (_, tgp) = b.emit_prim(tbody, PrimOp::GrammarParse, &tbp, unk(), sp)?;
    let bty = EdgeFact::typed(ZirType::Bool);
    let (_, tf) = b.emit_const(tbody, ConstVal::Bool(false), bty, sp)?;
    b.set_region_results(tbody, &[tf, tbp[0], tbp[1], tgp])?;
    let (_, t_outs) = b.emit_theta(tr, tbody, &[tbv, trv, tp_in[0]], &[unk(), unk(), unk()], sp)?;
    b.set_region_results(tr, &[t_outs[2]])?;
    b.add_function(f_theta, tr, true, sp)?;

    let f_eh = i.intern("eh_parse");
    let (er, ep) = b.create_region(RegionKind::Function, &[ParamSpec::new(unk())])?;
    let (_, ebv) = b.emit_const(er, ConstVal::Bytes(bblob.clone()), unk(), sp)?;
    let (_, erv) = b.emit_const(er, ConstVal::Int(Int::from(0)), unk(), sp)?;
    let (ebody, ebp) = b.create_region(RegionKind::ElseBody, &ps3)?;
    let (_, egp) = b.emit_prim(ebody, PrimOp::GrammarParse, &ebp, unk(), sp)?;
    b.set_region_results(ebody, &[egp])?;
    let ps4: [_; 4] = std::array::from_fn(|_| ParamSpec::new(unk()));
    let (ehand, ehp) = b.create_region(RegionKind::ElseHandler, &ps4)?;
    b.set_region_results(ehand, &[ehp[3]])?;
    let (_, e_out) = b.emit_else_handle(
        er,
        ebody,
        &[],
        Some(ehand),
        &[ebv, erv, ep[0]],
        &[unk()],
        sp,
    )?;
    b.set_region_results(er, &[e_out[0]])?;
    b.add_function(f_eh, er, true, sp)?;

    for ridx in 1i64..=10 {
        for (tag, op) in [
            ("bp", PrimOp::GrammarParse),
            ("bs", PrimOp::GrammarSerialize),
        ] {
            add_const_op(
                &mut b,
                i.intern(&format!("{tag}_{ridx}")),
                op,
                bblob.clone(),
                ridx,
            )?;
        }
    }
    for ridx in 0i64..=13 {
        for (tag, op) in [
            ("tp", PrimOp::GrammarParse),
            ("ts", PrimOp::GrammarSerialize),
        ] {
            add_const_op(
                &mut b,
                i.intern(&format!("{tag}_{ridx}")),
                op,
                tblob.clone(),
                ridx,
            )?;
        }
    }
    let i0 = ConstVal::Int(Int::from(0));
    let bb = ConstVal::Bytes(bblob.clone());
    for (name, c0, c1) in [
        ("bad_blob_ty", ConstVal::Int(Int::from(1)), i0.clone()),
        ("bad_rule_ty", bb.clone(), ConstVal::Bool(true)),
        ("bad_magic", ConstVal::Bytes(b"NOPE".to_vec()), i0),
        ("neg_rule", bb, ConstVal::Int(Int::from(-1))),
    ] {
        let (r, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(unk())])?;
        let (_, v0) = b.emit_const(r, c0, unk(), sp)?;
        let (_, v1) = b.emit_const(r, c1, unk(), sp)?;
        let (_, res) = b.emit_prim(r, PrimOp::GrammarParse, &[v0, v1, ps[0]], unk(), sp)?;
        b.set_region_results(r, &[res])?;
        b.add_function(i.intern(name), r, true, sp)?;
    }
    for (name, op) in [
        ("dyn_parse", PrimOp::GrammarParse),
        ("dyn_ser", PrimOp::GrammarSerialize),
    ] {
        let (r, ps) = b.create_region(RegionKind::Function, &ps3)?;
        let (_, nc) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], unk(), sp)?;
        let (_, res) = b.emit_prim(r, op, &[nc, ps[1], ps[2]], unk(), sp)?;
        b.set_region_results(r, &[res])?;
        b.add_function(i.intern(name), r, true, sp)?;
    }
    let (r, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk()), ParamSpec::new(unk())],
    )?;
    let (_, cb) = b.emit_const(r, ConstVal::Bytes(bblob.clone()), unk(), sp)?;
    let (_, res) = b.emit_prim(r, PrimOp::GrammarParse, &[cb, ps[0], ps[1]], unk(), sp)?;
    b.set_region_results(r, &[res])?;
    b.add_function(i.intern("dyn_rule"), r, true, sp)?;

    let (r, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(unk())])?;
    let (_, cb) = b.emit_const(r, ConstVal::Bytes(bblob), unk(), sp)?;
    let (_, cr) = b.emit_const(r, ConstVal::Int(Int::from(0)), unk(), sp)?;
    let (_, cm) = b.emit_const(r, ConstVal::Int(Int::from(4)), unk(), sp)?;
    let (_, res) = b.emit_prim(
        r,
        PrimOp::GrammarParseRecover,
        &[cb, cr, ps[0], cm],
        unk(),
        sp,
    )?;
    b.set_region_results(r, &[res])?;
    b.add_function(i.intern("r_recover"), r, true, sp)?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut i),
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let in_b = ctx.heap.alloc_bytes_owned(&[77u8])?;
    let t_arg = OwnedWord::bool(true);
    let o1 = jit.call_by_name_owned(f_gamma, &mut ctx, &[&t_arg, &in_b])?;
    let o2 = jit.call_by_name_owned(f_theta, &mut ctx, &[&in_b])?;
    assert!(!is_err(&ctx, &o1)? && !is_err(&ctx, &o2)?);
    [in_b, o1, o2]
        .into_iter()
        .try_for_each(|w| ctx.heap.release(w))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
