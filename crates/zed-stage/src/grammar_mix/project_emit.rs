//! Direct static-offset zero-allocation ZIR emission for projected fixed-width
//! binary `struct ... grammar` decoders (`super::project`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::user_grammar::{
    Endianness, GExpr, GExprId, GrammarFacet, RepeatKind, ScalarType, UserGrammarRule,
    UserGrammarSpec,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use crate::StageLimits;
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::project::ProjectedFieldLayout;
use crate::grammar_mix::{GrammarMixError, GrammarStageBudget};

pub(super) struct MagicCheck {
    pub(super) byte_offset: usize,
    pub(super) bytes: Vec<u8>,
}

pub(super) struct FixedBinaryLayout {
    pub(super) total_bytes: usize,
    pub(super) magic_checks: Vec<MagicCheck>,
    pub(super) live_fields: Vec<ProjectedFieldLayout>,
}

pub(super) fn emit_direct_projected_parser(
    interner: &mut Interner,
    rule_name: &str,
    layout: &FixedBinaryLayout,
) -> Result<ZirModule, GrammarMixError> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fn_sym = interner.intern(&format!("{rule_name}__project_bytes"));
    let syntax_err_sym = interner.intern("syntaxError");
    let (fid, rid, params) = b.begin_function(
        fn_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Bytes))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut budget = GrammarStageBudget::default();
    let mut em = ZirEmitter::new(&mut b, StageLimits::default(), &mut budget);
    let input_val = params[0];
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let blen = em.emit_prim(rid, PrimOp::BytesLen, &[input_val], int_f.clone(), sp);
    let exp_len = em.emit_const(
        rid,
        ConstVal::Int(Int::from(layout.total_bytes as i64)),
        int_f.clone(),
        sp,
    );
    let len_ok = em.emit_prim(rid, PrimOp::Eq, &[blen, exp_len], bool_f, sp);

    let ok_ty = projected_ok_type(interner, &layout.live_fields);
    let res_fact = EdgeFact::typed(ZirType::Union(vec![ok_ty, ZirType::Atom(None)]));
    let ps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
        ParamSpec::new(int_f),
    ];
    let (br_err, bp_err) = em.create_region(RegionKind::GammaBranch, &ps);
    let err_wrap = em.emit_prim(
        br_err,
        PrimOp::AtomWrap(syntax_err_sym),
        &[bp_err[1]],
        EdgeFact::typed(ZirType::Atom(None)),
        sp,
    );
    em.set_results(br_err, &[err_wrap]);

    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &ps);
    let ok_out = emit_magic_and_decode(
        &mut em,
        interner,
        br_ok,
        bp_ok[0],
        layout,
        syntax_err_sym,
        &res_fact,
    );
    em.set_results(br_ok, &[ok_out]);

    let gamma_outs = em.emit_gamma(
        rid,
        len_ok,
        &[input_val, blen],
        &[br_err, br_ok],
        std::slice::from_ref(&res_fact),
        sp,
    );
    em.set_results(rid, &gamma_outs);
    em.finish()?;
    Ok(b.finish())
}

fn projected_ok_type(interner: &mut Interner, fields: &[ProjectedFieldLayout]) -> ZirType {
    match fields {
        [] => ZirType::Bool,
        [single] => single.zir_type.clone(),
        many => {
            let mut rec: Vec<_> = many
                .iter()
                .map(|f| (interner.intern(&f.name), f.zir_type.clone()))
                .collect();
            rec.sort_by_key(|(s, _)| s.0);
            ZirType::Record(rec)
        }
    }
}

fn emit_magic_and_decode(
    em: &mut ZirEmitter<'_>,
    interner: &mut Interner,
    rid: RegionId,
    input_val: ValueId,
    layout: &FixedBinaryLayout,
    syntax_err_sym: SymId,
    res_fact: &EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut magic_ok: Option<ValueId> = None;
    let first_off = layout
        .magic_checks
        .first()
        .map_or(0, |c| c.byte_offset as i64);
    for chk in &layout.magic_checks {
        for (i, &byte) in chk.bytes.iter().enumerate() {
            let off_i = (chk.byte_offset + i) as i64;
            let at = em.emit_const(rid, ConstVal::Int(Int::from(off_i)), int_f.clone(), sp);
            let got = em.emit_prim(rid, PrimOp::BytesGet, &[input_val, at], int_f.clone(), sp);
            let exp = em.emit_const(
                rid,
                ConstVal::Int(Int::from(i64::from(byte))),
                int_f.clone(),
                sp,
            );
            let eq = em.emit_prim(rid, PrimOp::Eq, &[got, exp], bool_f.clone(), sp);
            magic_ok = Some(match magic_ok {
                None => eq,
                Some(prev) => em.emit_prim(rid, PrimOp::And, &[prev, eq], bool_f.clone(), sp),
            });
        }
    }
    let Some(cond) = magic_ok else {
        return emit_projected_fields_val(em, interner, rid, input_val, &layout.live_fields);
    };
    let ps = [ParamSpec::new(EdgeFact::typed(ZirType::Bytes))];
    let (br_err, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let pos_v = em.emit_const(br_err, ConstVal::Int(Int::from(first_off)), int_f, sp);
    let err_v = em.emit_prim(
        br_err,
        PrimOp::AtomWrap(syntax_err_sym),
        &[pos_v],
        EdgeFact::typed(ZirType::Atom(None)),
        sp,
    );
    em.set_results(br_err, &[err_v]);

    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &ps);
    let ok_v = emit_projected_fields_val(em, interner, br_ok, bp_ok[0], &layout.live_fields);
    em.set_results(br_ok, &[ok_v]);

    let outs = em.emit_gamma(
        rid,
        cond,
        &[input_val],
        &[br_err, br_ok],
        std::slice::from_ref(res_fact),
        sp,
    );
    outs[0]
}

fn emit_projected_fields_val(
    em: &mut ZirEmitter<'_>,
    interner: &mut Interner,
    rid: RegionId,
    input_val: ValueId,
    fields: &[ProjectedFieldLayout],
) -> ValueId {
    let sp = Span::synthetic();
    match fields {
        [] => em.emit_const(
            rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        ),
        [single] => emit_decode_fixed_int(em, rid, input_val, single),
        many => {
            let mut rec_inputs = Vec::with_capacity(many.len() * 2);
            let mut rec_ty = Vec::with_capacity(many.len());
            for f in many {
                let fsym = interner.intern(&f.name);
                let k_atom = em.emit_const(
                    rid,
                    ConstVal::Atom(fsym),
                    EdgeFact::typed(ZirType::Atom(Some(fsym))),
                    sp,
                );
                let val = emit_decode_fixed_int(em, rid, input_val, f);
                rec_inputs.push(k_atom);
                rec_inputs.push(val);
                rec_ty.push((fsym, f.zir_type.clone()));
            }
            rec_ty.sort_by_key(|(s, _)| s.0);
            em.emit_prim(
                rid,
                PrimOp::RecordMake,
                &rec_inputs,
                EdgeFact::typed(ZirType::Record(rec_ty)),
                sp,
            )
        }
    }
}

fn emit_decode_fixed_int(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    input_val: ValueId,
    field: &ProjectedFieldLayout,
) -> ValueId {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let c256 = (field.byte_len > 1)
        .then(|| em.emit_const(rid, ConstVal::Int(Int::from(256)), int_f.clone(), sp));
    let mut acc = ValueId(0);
    for k in 0..field.byte_len {
        let rel = if field.big_endian {
            k
        } else {
            field.byte_len - 1 - k
        };
        let at_i = (field.byte_offset + rel) as i64;
        let at = em.emit_const(rid, ConstVal::Int(Int::from(at_i)), int_f.clone(), sp);
        let byte_v = em.emit_prim(rid, PrimOp::BytesGet, &[input_val, at], int_f.clone(), sp);
        acc = if let Some(mul_v) = c256.filter(|_| k > 0) {
            let hi = em.emit_prim(rid, PrimOp::Mul, &[acc, mul_v], int_f.clone(), sp);
            em.emit_prim(rid, PrimOp::Add, &[hi, byte_v], int_f.clone(), sp)
        } else {
            byte_v
        };
    }
    if !field.signed || field.byte_len >= 8 {
        return acc;
    }
    let bits = (field.byte_len * 8) as u32;
    let half = em.emit_const(
        rid,
        ConstVal::Int(Int::from(1i64 << (bits - 1))),
        int_f.clone(),
        sp,
    );
    let full = em.emit_const(
        rid,
        ConstVal::Int(Int::from(1i64 << bits)),
        int_f.clone(),
        sp,
    );
    let is_neg = em.emit_prim(
        rid,
        PrimOp::Ge,
        &[acc, half],
        EdgeFact::typed(ZirType::Bool),
        sp,
    );
    let adj = em.emit_prim(rid, PrimOp::Sub, &[acc, full], int_f.clone(), sp);
    let ps = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let (br_pos, bp_pos) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_pos, &[bp_pos[0]]);
    let (br_neg, bp_neg) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_neg, &[bp_neg[1]]);
    let outs = em.emit_gamma(rid, is_neg, &[acc, adj], &[br_pos, br_neg], &[int_f], sp);
    outs[0]
}

pub(super) fn analyze_fixed_binary_layout(
    spec: &UserGrammarSpec,
    rule: &UserGrammarRule,
    retained: &BTreeSet<String>,
) -> Option<FixedBinaryLayout> {
    let items: &[GExprId] = match spec.exprs[rule.body.0 as usize] {
        GExpr::Seq { start, len } => spec.child_slice(start, len),
        GExpr::Item { .. } => std::slice::from_ref(&rule.body),
        _ => return None,
    };
    let mut offset = 0usize;
    let mut magic_checks = Vec::new();
    let mut live_fields = Vec::new();
    for &eid in items {
        let GExpr::Item {
            capture,
            primary,
            repeat,
            facets_start,
            facets_len,
            ..
        } = spec.exprs[eid.0 as usize]
        else {
            return None;
        };
        if !matches!(repeat, RepeatKind::One) {
            return None;
        }
        let mut big_endian = true;
        for f in spec.item_facets(facets_start, facets_len) {
            match f {
                GrammarFacet::Endian(Endianness::Big) => big_endian = true,
                GrammarFacet::Endian(Endianness::Little) => big_endian = false,
                GrammarFacet::At(off) => {
                    let target = usize::try_from(*off).ok()?;
                    if target < offset {
                        return None;
                    }
                    offset = target;
                }
                _ => return None,
            }
        }
        match &spec.exprs[primary.0 as usize] {
            GExpr::BytesLit(bs) => {
                magic_checks.push(MagicCheck {
                    byte_offset: offset,
                    bytes: bs.clone(),
                });
                offset = offset.checked_add(bs.len())?;
            }
            GExpr::Scalar(st) => {
                let (byte_len, signed) = fixed_int_scalar(*st)?;
                if let Some(sym) = capture {
                    let name = spec.sym_str(sym);
                    if retained.contains(name) {
                        live_fields.push(ProjectedFieldLayout {
                            name: name.to_owned(),
                            byte_offset: offset,
                            byte_len,
                            signed,
                            big_endian,
                            zir_type: ZirType::Int,
                        });
                    }
                }
                offset = offset.checked_add(byte_len)?;
            }
            _ => return None,
        }
    }
    Some(FixedBinaryLayout {
        total_bytes: offset,
        magic_checks,
        live_fields,
    })
}

const fn fixed_int_scalar(st: ScalarType) -> Option<(usize, bool)> {
    match st {
        ScalarType::U8 => Some((1, false)),
        ScalarType::I8 => Some((1, true)),
        ScalarType::U16 => Some((2, false)),
        ScalarType::I16 => Some((2, true)),
        ScalarType::U32 => Some((4, false)),
        ScalarType::I32 => Some((4, true)),
        ScalarType::U64 => Some((8, false)),
        ScalarType::I64 => Some((8, true)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use zed_zir::validate_module;

    use crate::StageLimits;
    use crate::grammar_mix::project::{
        GrammarFieldProjection, stage_user_grammar_source_projected,
    };

    #[test]
    fn covers_all_fixed_int_widths_no_magic_at_offset_and_fallbacks() {
        let src = r#"
            struct Single grammar { x: i8 }
            struct AllWidths grammar {
                a: i8
                b: i32 with endian(#little)
                c: u64 with endian(#big)
                d: i64 with endian(#little)
                e: u8 with at(24)
            }
            struct BackAt grammar {
                a: u32 with endian(#big)
                b: u8 with at(0)
            }
            struct ChoiceBin grammar { t: u8 body: (u8 | u16 with endian(#big)) with tagged(t, 1, 2) }
            struct RepBin grammar { n: u8 xs: u8* with length(n) }
            struct BitBin grammar {
                f: u8 with bits(4) with bitorder(#msb)
                g: u8 with bits(4) with bitorder(#msb)
            }
        "#;
        for (rule, field, exp_total) in [
            ("Single", "x", Some(1)),
            ("AllWidths", "a", Some(25)),
            ("AllWidths", "b", Some(25)),
            ("AllWidths", "c", Some(25)),
            ("AllWidths", "d", Some(25)),
            ("BackAt", "a", None),
            ("ChoiceBin", "t", None),
            ("RepBin", "xs", None),
            ("BitBin", "f", None),
        ] {
            let plan = stage_user_grammar_source_projected(
                src,
                &GrammarFieldProjection::new(rule, [field]),
                StageLimits::default(),
            );
            assert!(plan.is_ok(), "failed for {rule}.{field}: {plan:?}");
            if let Ok(p) = plan {
                assert_eq!(p.total_fixed_bytes, exp_total, "{rule}.{field}");
                assert!(validate_module(&p.parser_zir).is_ok());
            }
        }
    }
}
