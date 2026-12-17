//! Shared ZUG1 encoding and JIT test helpers for `user_grammar_clif_spec_tests`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarProgram, RtGrammarRule, RtRepeatKind,
    RtRuleKind, RtScalarType, ZUG1_MAGIC,
};
use zed_rt::{ObjTag, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, plan_module_rc};

pub type TestRes = Result<(), Box<dyn Error>>;

pub fn unk() -> EdgeFact {
    EdgeFact::unknown()
}

fn u32_le(o: &mut Vec<u8>, v: u32) {
    o.extend_from_slice(&v.to_le_bytes());
}

fn u16_le(o: &mut Vec<u8>, v: u16) {
    o.extend_from_slice(&v.to_le_bytes());
}

fn scalar_tag(sc: RtScalarType) -> u8 {
    use RtScalarType as S;
    match sc {
        S::Int => 0,
        S::U8 => 1,
        S::U16 => 2,
        S::U32 => 3,
        S::U64 => 4,
        S::I8 => 5,
        S::I16 => 6,
        S::I32 => 7,
        S::I64 => 8,
        S::F32 => 9,
        S::F64 => 10,
        S::Bool => 11,
    }
}

pub fn encode_zug1(prog: &RtGrammarProgram) -> Vec<u8> {
    let mut o = Vec::from(ZUG1_MAGIC);
    o.push(u8::from(prog.mode == RtGrammarMode::Binary));
    for s in [
        prog.syntax_error_sym,
        prog.pos_sym,
        prog.expected_sym,
        prog.none_sym,
    ] {
        u32_le(&mut o, s);
    }
    u32_le(&mut o, prog.rules.len() as u32);
    for r in &prog.rules {
        u16_le(&mut o, r.name.len() as u16);
        o.extend_from_slice(r.name.as_bytes());
        o.push(match r.kind {
            RtRuleKind::StructPhrase => 0,
            RtRuleKind::StructBinary => 1,
            RtRuleKind::Token => 2,
            RtRuleKind::Union => 3,
        });
        o.push(u8::from(r.is_lr));
        u32_le(&mut o, r.root_expr);
        u16_le(&mut o, r.field_syms.len() as u16);
        r.field_syms.iter().for_each(|&fs| u32_le(&mut o, fs));
    }
    u32_le(&mut o, prog.exprs.len() as u32);
    prog.exprs.iter().for_each(|e| encode_expr(&mut o, e));
    u32_le(&mut o, prog.children.len() as u32);
    prog.children.iter().for_each(|&c| u32_le(&mut o, c));
    u32_le(&mut o, prog.tags.len() as u32);
    for &t in &prog.tags {
        o.extend_from_slice(&t.to_le_bytes());
    }
    o
}

fn encode_expr(o: &mut Vec<u8>, e: &RtGExpr) {
    match e {
        RtGExpr::Literal(s) => {
            o.push(0);
            u16_le(o, s.len() as u16);
            o.extend_from_slice(s.as_bytes());
        }
        RtGExpr::BytesLit(b) => {
            o.push(1);
            u16_le(o, b.len() as u16);
            o.extend_from_slice(b);
        }
        RtGExpr::CharClass(cc) => {
            o.push(2);
            o.push(match cc {
                RtCharClass::Alpha => 0,
                RtCharClass::Digit => 1,
                RtCharClass::Alnum => 2,
                RtCharClass::Space => 3,
                RtCharClass::Any => 4,
            });
        }
        RtGExpr::Scalar(sc) => {
            o.push(3);
            o.push(scalar_tag(*sc));
        }
        RtGExpr::RuleRef(r) => {
            o.push(4);
            u32_le(o, *r);
        }
        RtGExpr::Seq { start, len } => {
            o.push(5);
            u32_le(o, *start);
            u16_le(o, *len);
        }
        RtGExpr::Choice { start, len } => {
            o.push(6);
            u32_le(o, *start);
            u16_le(o, *len);
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep,
            endian,
            length_field_sym,
            tagged_field_sym,
            tags_start,
            tags_len,
        } => {
            o.push(7);
            u32_le(o, capture_sym.unwrap_or(u32::MAX));
            u32_le(o, *primary);
            o.push(match repeat {
                RtRepeatKind::Once => 0,
                RtRepeatKind::ZeroOrMore => 1,
                RtRepeatKind::OneOrMore => 2,
                RtRepeatKind::Optional => 3,
            });
            u32_le(o, sep.unwrap_or(u32::MAX));
            o.push(match endian {
                RtEndian::None => 0,
                RtEndian::Big => 1,
                RtEndian::Little => 2,
            });
            u32_le(o, length_field_sym.unwrap_or(u32::MAX));
            u32_le(o, tagged_field_sym.unwrap_or(u32::MAX));
            u32_le(o, *tags_start);
            u16_le(o, *tags_len);
        }
        RtGExpr::BitField {
            capture_sym,
            scalar,
            bits,
            lsb,
        } => {
            o.push(8);
            u32_le(o, capture_sym.unwrap_or(u32::MAX));
            o.push(scalar_tag(*scalar));
            o.push(*bits);
            o.push(u8::from(*lsb));
        }
    }
}

pub fn item(cap: Option<u32>, primary: u32, repeat: RtRepeatKind, endian: RtEndian) -> RtGExpr {
    RtGExpr::Item {
        capture_sym: cap,
        primary,
        repeat,
        sep: None,
        endian,
        length_field_sym: None,
        tagged_field_sym: None,
        tags_start: 0,
        tags_len: 0,
    }
}

pub fn rule(
    name: &str,
    kind: RtRuleKind,
    is_lr: bool,
    root_expr: u32,
    f: Vec<u32>,
) -> RtGrammarRule {
    RtGrammarRule {
        name: name.into(),
        kind,
        is_lr,
        root_expr,
        field_syms: f,
    }
}

pub fn mk_prog(
    i: &mut Interner,
    mode: RtGrammarMode,
    rules: Vec<RtGrammarRule>,
    exprs: Vec<RtGExpr>,
    children: Vec<u32>,
) -> Vec<u8> {
    encode_zug1(&RtGrammarProgram {
        mode,
        syntax_error_sym: i.intern("syntaxError").0,
        pos_sym: i.intern("pos").0,
        expected_sym: i.intern("expected").0,
        none_sym: i.intern("none").0,
        rules,
        exprs,
        children,
        tags: Vec::new(),
    })
}

pub fn is_err(ctx: &RtContext, w: &OwnedWord) -> Result<bool, Box<dyn Error>> {
    let r = w.as_ref(&ctx.heap)?;
    Ok(r.as_atom().is_some() || ctx.heap.inspect_obj_tag(r).ok() == Some(ObjTag::AtomPayload))
}

pub fn add_const_op(
    b: &mut ModuleBuilder,
    sym: SymId,
    op: PrimOp,
    blob: Vec<u8>,
    ridx: i64,
) -> Result<(), Box<dyn Error>> {
    let sp = Span::synthetic();
    let (reg, p) = b.create_region(RegionKind::Function, &[ParamSpec::new(unk())])?;
    let (_, bv) = b.emit_const(reg, ConstVal::Bytes(blob), unk(), sp)?;
    let (_, rv) = b.emit_const(reg, ConstVal::Int(Int::from(ridx)), unk(), sp)?;
    let (_, res) = b.emit_prim(reg, op, &[bv, rv, p[0]], unk(), sp)?;
    b.set_region_results(reg, &[res])?;
    b.add_function(sym, reg, true, sp)?;
    Ok(())
}

pub fn compile_pair(
    i: &mut Interner,
    blob: Vec<u8>,
    ridx: i64,
) -> Result<(JitModule, SymId, SymId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (ps, ss) = (i.intern("do_parse"), i.intern("do_ser"));
    add_const_op(&mut b, ps, PrimOp::GrammarParse, blob.clone(), ridx)?;
    add_const_op(&mut b, ss, PrimOp::GrammarSerialize, blob, ridx)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(i),
    };
    Ok((JitModule::compile(&m, &rc, cfg)?, ps, ss))
}
