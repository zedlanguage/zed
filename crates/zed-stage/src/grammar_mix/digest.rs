//! Canonical, declaration-order-invariant, and interning-order-invariant BLAKE3
//! content addressing for staged user grammars (`DOM_USER_GRAMMAR_PLAN`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_syntax::user_grammar::{
    BitOrder, CharClass, Endianness, GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind,
    RuleKind, ScalarType, UserGrammarSpec,
};
use zed_zir::{ApplyTarget, EdgeFact, FuncId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::grammar_mix::DOM_USER_GRAMMAR_PLAN;
use crate::grammar_mix::lower::BYTES_PER_ZIR_NODE;
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_i, emit_select_int, int_fact, nth_or,
};

pub(super) const SCAN_PACK_BASE: i64 = 1i64 << 28;

const TAG_RULE: u8 = 0x11;
const TAG_CHOICE: u8 = 0x21;
const TAG_SEQ: u8 = 0x22;
const TAG_ITEM: u8 = 0x23;
const TAG_LITERAL: u8 = 0x24;
const TAG_BYTES_LIT: u8 = 0x25;
const TAG_CHAR_CLASS: u8 = 0x26;
const TAG_SCALAR: u8 = 0x27;
const TAG_RULE_REF: u8 = 0x28;

/// Computes a canonical BLAKE3 digest of `spec` independent of top-level rule
/// declaration order and symbol interning IDs, while preserving ordered-choice
/// alternative order inside each rule (`design/02-02 §2.1`).
#[must_use]
pub fn compute_spec_digest(spec: &UserGrammarSpec, mode: GrammarMode) -> Digest {
    let mut rule_digests: Vec<Digest> = spec
        .rules
        .iter()
        .map(|rule| hash_single_rule(spec, rule.name, rule.kind, rule.body))
        .collect();
    rule_digests.sort_unstable();

    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DOM_USER_GRAMMAR_PLAN);
    h.write_tag(match mode {
        GrammarMode::Text => 0x01,
        GrammarMode::Binary => 0x02,
    });
    h.write_u64(rule_digests.len() as u64);
    for d in rule_digests {
        h.write_digest(d);
    }
    h.finish()
}

/// Combines mode, canonical spec digest, parser ZIR digest, and printer ZIR digest
/// into a single authoritative staged-plan BLAKE3 digest.
#[must_use]
pub fn compute_combined_plan_digest(
    mode: GrammarMode,
    spec_digest: Digest,
    parser_zir_digest: Digest,
    printer_zir_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DOM_USER_GRAMMAR_PLAN);
    h.write_tag(0xFF);
    h.write_tag(match mode {
        GrammarMode::Text => 0x01,
        GrammarMode::Binary => 0x02,
    });
    h.write_digest(spec_digest);
    h.write_digest(parser_zir_digest);
    h.write_digest(printer_zir_digest);
    h.finish()
}

fn hash_single_rule(
    spec: &UserGrammarSpec,
    name: zed_intern::SymId,
    kind: RuleKind,
    body: GExprId,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_RULE);
    h.write_str(spec.sym_str(name));
    h.write_tag(match kind {
        RuleKind::StructPhrase => 0x01,
        RuleKind::Token => 0x02,
        RuleKind::Union => 0x03,
        RuleKind::BinaryStruct => 0x04,
    });
    hash_expr_iterative(spec, body, &mut h);
    h.finish()
}

fn hash_expr_iterative(spec: &UserGrammarSpec, root: GExprId, h: &mut Hasher) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => {
                h.write_tag(TAG_CHOICE);
                h.write_u32(*len);
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Seq { start, len } => {
                h.write_tag(TAG_SEQ);
                h.write_u32(*len);
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item {
                capture,
                primary,
                repeat,
                sep,
                facets_start,
                facets_len,
            } => {
                hash_item_header(
                    spec,
                    *capture,
                    *repeat,
                    sep.is_some(),
                    *facets_start,
                    *facets_len,
                    h,
                );
                if let Some(s) = sep {
                    stack.push(*s);
                }
                stack.push(*primary);
            }
            GExpr::Literal(s) => {
                h.write_tag(TAG_LITERAL);
                h.write_str(s);
            }
            GExpr::BytesLit(b) => {
                h.write_tag(TAG_BYTES_LIT);
                h.write_bytes(b);
            }
            GExpr::CharClass(cc) => {
                h.write_tag(TAG_CHAR_CLASS);
                h.write_tag(char_class_tag(*cc));
            }
            GExpr::Scalar(sc) => {
                h.write_tag(TAG_SCALAR);
                h.write_tag(scalar_type_tag(*sc));
            }
            GExpr::RuleRef(sym) => {
                h.write_tag(TAG_RULE_REF);
                h.write_str(spec.sym_str(*sym));
            }
        }
    }
}

fn hash_item_header(
    spec: &UserGrammarSpec,
    capture: Option<zed_intern::SymId>,
    repeat: RepeatKind,
    has_sep: bool,
    facets_start: u32,
    facets_len: u32,
    h: &mut Hasher,
) {
    h.write_tag(TAG_ITEM);
    match capture {
        Some(sym) => {
            h.write_bool(true);
            h.write_str(spec.sym_str(sym));
        }
        None => h.write_bool(false),
    }
    h.write_tag(match repeat {
        RepeatKind::One => 0x01,
        RepeatKind::ZeroOrMore => 0x02,
        RepeatKind::OneOrMore => 0x03,
        RepeatKind::Optional => 0x04,
    });
    h.write_bool(has_sep);
    let facets = spec.item_facets(facets_start, facets_len);
    h.write_u32(u32::try_from(facets.len()).unwrap_or(u32::MAX));
    for f in facets {
        hash_facet(spec, f, h);
    }
}

const fn char_class_tag(cc: CharClass) -> u8 {
    match cc {
        CharClass::Alpha => 0x01,
        CharClass::Digit => 0x02,
        CharClass::Alnum => 0x03,
        CharClass::Space => 0x04,
        CharClass::Any => 0x05,
    }
}

const fn scalar_type_tag(sc: ScalarType) -> u8 {
    match sc {
        ScalarType::Int => 0x01,
        ScalarType::Bool => 0x02,
        ScalarType::F64 => 0x03,
        ScalarType::F32 => 0x04,
        ScalarType::U8 => 0x05,
        ScalarType::U16 => 0x06,
        ScalarType::U32 => 0x07,
        ScalarType::U64 => 0x08,
        ScalarType::I8 => 0x09,
        ScalarType::I16 => 0x0A,
        ScalarType::I32 => 0x0B,
        ScalarType::I64 => 0x0C,
    }
}

fn hash_facet(spec: &UserGrammarSpec, facet: &GrammarFacet, h: &mut Hasher) {
    match facet {
        GrammarFacet::Bits(b) => {
            h.write_tag(0x41);
            h.write_u32(u32::from(*b));
        }
        GrammarFacet::Endian(e) => {
            h.write_tag(0x42);
            h.write_tag(match e {
                Endianness::Big => 0x01,
                Endianness::Little => 0x02,
            });
        }
        GrammarFacet::BitOrder(bo) => {
            h.write_tag(0x43);
            h.write_tag(match bo {
                BitOrder::Msb => 0x01,
                BitOrder::Lsb => 0x02,
            });
        }
        GrammarFacet::Length(f) => {
            h.write_tag(0x44);
            h.write_str(spec.sym_str(*f));
        }
        GrammarFacet::Tagged { tag_field, tags } => {
            h.write_tag(0x45);
            h.write_str(spec.sym_str(*tag_field));
            h.write_u64(tags.len() as u64);
            for &t in tags {
                h.write_i64(t);
            }
        }
        GrammarFacet::At(off) => {
            h.write_tag(0x46);
            h.write_u64(*off);
        }
        GrammarFacet::Terminated(b) => {
            h.write_tag(0x47);
            h.write_tag(*b);
        }
        GrammarFacet::HintAlt(w) => {
            h.write_tag(0x48);
            h.write_str(spec.sym_str(*w));
        }
    }
}

pub(super) fn push_env_ins(env: &ScanEnv, ins: &mut Vec<ValueId>) {
    ins.extend([env.input, env.len, env.depth]);
    if let Some(spos) = env.scc_start {
        ins.push(spos);
        ins.extend_from_slice(&env.scc_bests);
    }
}

pub(super) fn env_params_and_ins(
    env: &ScanEnv,
    extra: &[ValueId],
) -> (Vec<ParamSpec>, Vec<ValueId>) {
    let mut ins = Vec::new();
    push_env_ins(env, &mut ins);
    ins.extend_from_slice(extra);
    let mut ps = Vec::with_capacity(ins.len());
    ps.push(ParamSpec::new(bytes_fact()));
    for _ in 1..ins.len() {
        ps.push(ParamSpec::new(int_fact()));
    }
    (ps, ins)
}

pub(super) fn env_from_params(template: &ScanEnv, bp: &[ValueId]) -> (ScanEnv, usize) {
    let mut env = ScanEnv::plain(
        nth_or(bp, 0, template.input),
        nth_or(bp, 1, template.len),
        nth_or(bp, 2, template.depth),
    );
    let mut off = 3;
    if let Some(spos) = template.scc_start {
        env.scc_start = Some(nth_or(bp, off, spos));
        off += 1;
        env.scc_bests = template
            .scc_bests
            .iter()
            .enumerate()
            .map(|(j, &def)| nth_or(bp, off + j, def))
            .collect();
        off += template.scc_bests.len();
    }
    (env, off)
}

pub(super) fn env_facts(env: &ScanEnv, extra_ints: usize) -> Vec<EdgeFact> {
    let total = 2 + usize::from(env.scc_start.is_some()) + env.scc_bests.len() + extra_ints;
    let mut out = Vec::with_capacity(1 + total);
    out.push(bytes_fact());
    out.resize(1 + total, int_fact());
    out
}

pub(super) fn emit_max_int(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    a: ValueId,
    b: ValueId,
) -> ValueId {
    let gt = em.emit_prim(
        rid,
        PrimOp::Gt,
        &[b, a],
        bool_fact(),
        zed_span::Span::synthetic(),
    );
    emit_select_int(em, rid, gt, a, b)
}

pub(super) fn finish_leaf_far(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    pos: ValueId,
    far: ValueId,
    next: ValueId,
) -> (ValueId, ValueId) {
    let zero = emit_i(em, rid, 0);
    let ok = em.emit_prim(
        rid,
        PrimOp::Ge,
        &[next, zero],
        bool_fact(),
        zed_span::Span::synthetic(),
    );
    let bumped = emit_max_int(em, rid, far, pos);
    let out_far = emit_select_int(em, rid, ok, bumped, far);
    (next, out_far)
}

pub(super) fn emit_pack_pos_far(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    pos: ValueId,
    far: ValueId,
) -> ValueId {
    let sp = zed_span::Span::synthetic();
    let one = emit_i(em, rid, 1);
    let base = emit_i(em, rid, SCAN_PACK_BASE);
    let enc = em.emit_prim(rid, PrimOp::Add, &[pos, one], int_fact(), sp);
    let hi = em.emit_prim(rid, PrimOp::Mul, &[enc, base], int_fact(), sp);
    em.emit_prim(rid, PrimOp::Add, &[hi, far], int_fact(), sp)
}

pub(super) fn emit_unpack_pos_far(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    packed: ValueId,
) -> (ValueId, ValueId) {
    let sp = zed_span::Span::synthetic();
    let one = emit_i(em, rid, 1);
    let base = emit_i(em, rid, SCAN_PACK_BASE);
    let enc = em.emit_prim(rid, PrimOp::Div, &[packed, base], int_fact(), sp);
    let pos = em.emit_prim(rid, PrimOp::Sub, &[enc, one], int_fact(), sp);
    let far = em.emit_prim(rid, PrimOp::Mod, &[packed, base], int_fact(), sp);
    (pos, far)
}

/// Counts UTF-8 Unicode scalar values in `input[0..byte_pos]` (exact parity
/// with `byte_to_codepoint_offset` for `#syntaxError(pos)`).
pub(super) fn emit_utf8_cp_offset(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    input: ValueId,
    byte_pos: ValueId,
) -> ValueId {
    let sp = zed_span::Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let pos_gt0 = em.emit_prim(rid, PrimOp::Gt, &[byte_pos, zero], bool_fact(), sp);
    let ps = [ParamSpec::new(bytes_fact()), ParamSpec::new(int_fact())];
    let (br_z, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let z_out = emit_i(em, br_z, 0);
    em.set_results(br_z, &[z_out]);
    let (br_nz, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_in, b_lim) = (nth_or(&bp, 0, input), nth_or(&bp, 1, byte_pos));
    let t_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let (ti, tlim, tidx, tcp) = (
        nth_or(&tp, 0, b_in),
        nth_or(&tp, 1, b_lim),
        nth_or(&tp, 2, zero),
        nth_or(&tp, 3, zero),
    );
    let b = em.emit_prim(tbody, PrimOp::BytesGet, &[ti, tidx], int_fact(), sp);
    let c128 = emit_i(em, tbody, 128);
    let c192 = emit_i(em, tbody, 192);
    let lt128 = em.emit_prim(tbody, PrimOp::Lt, &[b, c128], bool_fact(), sp);
    let ge192 = em.emit_prim(tbody, PrimOp::Ge, &[b, c192], bool_fact(), sp);
    let is_lead = em.emit_prim(tbody, PrimOp::Or, &[lt128, ge192], bool_fact(), sp);
    let one = emit_i(em, tbody, 1);
    let cp_plus = em.emit_prim(tbody, PrimOp::Add, &[tcp, one], int_fact(), sp);
    let next_cp = emit_select_int(em, tbody, is_lead, tcp, cp_plus);
    let next_i = em.emit_prim(tbody, PrimOp::Add, &[tidx, one], int_fact(), sp);
    let cont = em.emit_prim(tbody, PrimOp::Lt, &[next_i, tlim], bool_fact(), sp);
    em.set_results(tbody, &[cont, ti, tlim, next_i, next_cp]);
    let z_in = emit_i(em, br_nz, 0);
    let t_outs = em.emit_theta(
        br_nz,
        tbody,
        &[b_in, b_lim, z_in, z_in],
        &[bytes_fact(), int_fact(), int_fact(), int_fact()],
        sp,
    );
    em.set_results(br_nz, &[nth_or(&t_outs, 3, z_in)]);
    let g = em.emit_gamma(
        rid,
        pos_gt0,
        &[input, byte_pos],
        &[br_z, br_nz],
        &[int_fact()],
        sp,
    );
    nth_or(&g, 0, zero)
}

pub(super) fn emit_direct_rule_call(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    input: ValueId,
    depth: ValueId,
    pos: ValueId,
    far: ValueId,
    target_fid: FuncId,
) -> (ValueId, ValueId) {
    let sp = zed_span::Span::synthetic();
    let one = emit_i(em, rid, 1);
    let next_depth = em.emit_prim(rid, PrimOp::Sub, &[depth, one], int_fact(), sp);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let outs = em.emit_apply(
        rid,
        ApplyTarget::Direct(target_fid),
        &[input, pos, next_depth, far],
        &[int_fact()],
        sp,
    );
    emit_unpack_pos_far(em, rid, nth_or(&outs, 0, far))
}

pub(super) fn emit_lr_apply(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    spos: ValueId,
    far: ValueId,
    lr_fid: FuncId,
) -> (ValueId, ValueId) {
    let sp = zed_span::Span::synthetic();
    let one = emit_i(em, rid, 1);
    let next_dep = em.emit_prim(rid, PrimOp::Sub, &[env.depth, one], int_fact(), sp);
    let mut args = vec![
        env.input,
        env.len,
        next_dep,
        env.scc_start.unwrap_or(spos),
        far,
    ];
    args.extend_from_slice(&env.scc_bests);
    let outs = em.emit_apply(rid, ApplyTarget::Direct(lr_fid), &args, &[int_fact()], sp);
    emit_unpack_pos_far(em, rid, nth_or(&outs, 0, far))
}
