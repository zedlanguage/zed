//! Parser and printer ZIR function emitters for [`super::lower`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_syntax::user_grammar::{GrammarMode, RuleKind};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirType,
};

use crate::StageLimits;
use crate::grammar_mix::digest::{emit_max_int, emit_unpack_pos_far, emit_utf8_cp_offset};
use crate::grammar_mix::lower::{BYTES_PER_ZIR_NODE, FieldDesc, LitDesc};
use crate::grammar_mix::lower_scan_leaf::emit_i;
use crate::grammar_mix::{GrammarMixError, GrammarStageBudget};

/// Stateful fail-closed ZIR builder wrapper recording the first budget or ZIR error.
pub(super) struct ZirEmitter<'a> {
    pub(super) b: &'a mut ModuleBuilder,
    limits: StageLimits,
    budget: &'a mut GrammarStageBudget,
    err: Option<GrammarMixError>,
}

impl<'a> ZirEmitter<'a> {
    pub(super) fn new(
        b: &'a mut ModuleBuilder,
        limits: StageLimits,
        budget: &'a mut GrammarStageBudget,
    ) -> Self {
        Self {
            b,
            limits,
            budget,
            err: None,
        }
    }

    pub(super) fn charge(&mut self, work: u64, mem: usize) {
        if self.err.is_some() {
            return;
        }
        if let Err(e) = self
            .budget
            .charge_work(work, self.limits)
            .and_then(|()| self.budget.charge_mem(mem, self.limits))
        {
            self.err = Some(e);
        }
    }

    fn capture<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(GrammarMixError::Zir(e));
                }
                fallback
            }
        }
    }

    pub(super) fn emit_const(
        &mut self,
        rid: RegionId,
        cv: ConstVal,
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.b.emit_const(rid, cv, fact, sp);
        self.capture(res.map(|(_, v)| v), ValueId::from_u32(0))
    }

    pub(super) fn emit_prim(
        &mut self,
        rid: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.b.emit_prim(rid, op, ins, fact, sp);
        self.capture(res.map(|(_, v)| v), ValueId::from_u32(0))
    }

    pub(super) fn emit_apply(
        &mut self,
        rid: RegionId,
        target: ApplyTarget,
        ins: &[ValueId],
        out_facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.b.emit_apply(rid, target, ins, out_facts, sp);
        self.capture(res.map(|(_, outs)| outs), Vec::new())
    }

    pub(super) fn emit_theta(
        &mut self,
        rid: RegionId,
        body: RegionId,
        carried: &[ValueId],
        out_facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.b.emit_theta(rid, body, carried, out_facts, sp);
        self.capture(res.map(|(_, outs)| outs), Vec::new())
    }

    pub(super) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, params);
        self.capture(res, (RegionId::from_u32(0), Vec::new()))
    }

    pub(super) fn set_results(&mut self, rid: RegionId, outs: &[ValueId]) {
        let res = self.b.set_region_results(rid, outs);
        self.capture(res, ());
    }

    pub(super) fn emit_gamma(
        &mut self,
        rid: RegionId,
        cond: ValueId,
        ins: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.b.emit_gamma(rid, cond, ins, branches, out_facts, sp);
        self.capture(res.map(|(_, outs)| outs), Vec::new())
    }

    pub(super) fn finish(self) -> Result<(), GrammarMixError> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "parser ZIR emission takes builder, interner, rule metadata, scanner handle, fields, literals, tags, and staging limits"
)]
pub(super) fn emit_parser_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    syntax_err_sym: SymId,
    rname: &str,
    scan_fid: FuncId,
    rule_count: usize,
    kind: RuleKind,
    mode: GrammarMode,
    fields: &[FieldDesc],
    literals: &[LitDesc],
    rule_tags: &[i64],
    fixed_bit_width: Option<u64>,
    limits: StageLimits,
    budget: &mut GrammarStageBudget,
) -> Result<FuncId, GrammarMixError> {
    let sp = Span::synthetic();
    let suffix = match mode {
        GrammarMode::Text => "parse_text",
        GrammarMode::Binary => "parse_bytes",
    };
    let fn_sym = interner.intern(&format!("{rname}__{suffix}"));
    let (fid, rid, params) = b.begin_function(
        fn_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Bytes))],
        true,
        sp,
    )?;
    let input_val = params[0];
    let mut em = ZirEmitter::new(b, limits, budget);
    let ok_val = emit_parser_ok_value(
        &mut em,
        interner,
        rid,
        input_val,
        kind,
        mode,
        fields,
        literals,
        fixed_bit_width,
    );
    let (cond, err_byte) = emit_parser_scan_cond(
        &mut em,
        rid,
        input_val,
        scan_fid,
        rule_count,
        fixed_bit_width,
        rule_tags,
    );
    finish_parser_gamma(
        &mut em,
        rid,
        input_val,
        ok_val,
        cond,
        err_byte,
        mode,
        syntax_err_sym,
    );
    em.finish()?;
    Ok(fid)
}

fn emit_parser_scan_cond(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    input_val: ValueId,
    scan_fid: FuncId,
    rule_count: usize,
    fixed_bit_width: Option<u64>,
    rule_tags: &[i64],
) -> (ValueId, ValueId) {
    let sp = Span::synthetic();
    let int_fact = EdgeFact::typed(ZirType::Int);
    let nonneg_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(0)),
    ));
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let (zero_v, one_v) = (emit_i(em, rid, 0), emit_i(em, rid, 1));
    let blen = em.emit_prim(rid, PrimOp::BytesLen, &[input_val], nonneg_int, sp);
    let blen1 = em.emit_prim(rid, PrimOp::Add, &[blen, one_v], int_fact.clone(), sp);
    let rmul = emit_i(em, rid, (rule_count.saturating_add(1)) as i64);
    let depth_v = em.emit_prim(rid, PrimOp::Mul, &[blen1, rmul], int_fact.clone(), sp);
    let packed = em
        .emit_apply(
            rid,
            ApplyTarget::Direct(scan_fid),
            &[input_val, zero_v, depth_v, zero_v],
            &[int_fact],
            sp,
        )
        .first()
        .copied()
        .unwrap_or(zero_v);
    let (end_pos, far_pos) = emit_unpack_pos_far(em, rid, packed);
    let err_byte = emit_max_int(em, rid, far_pos, end_pos);
    let mut cond = em.emit_prim(rid, PrimOp::Eq, &[end_pos, blen], bool_fact.clone(), sp);
    em.charge(6, BYTES_PER_ZIR_NODE * 6);
    if let Some(bits) = fixed_bit_width {
        let min_v = emit_i(em, rid, (bits / 8) as i64);
        let ge_v = em.emit_prim(rid, PrimOp::Ge, &[blen, min_v], bool_fact.clone(), sp);
        cond = em.emit_prim(rid, PrimOp::And, &[cond, ge_v], bool_fact, sp);
        em.charge(2, BYTES_PER_ZIR_NODE * 2);
    }
    let _ = rule_tags;
    (cond, err_byte)
}

#[expect(
    clippy::too_many_arguments,
    reason = "parser Gamma merges ok_val and exact #syntaxError(pos) branch from input and err_byte"
)]
fn finish_parser_gamma(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    input_val: ValueId,
    ok_val: ValueId,
    cond: ValueId,
    err_byte: ValueId,
    mode: GrammarMode,
    syntax_err_sym: SymId,
) {
    let sp = Span::synthetic();
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bytes_fact = EdgeFact::typed(ZirType::Bytes);
    // `AtomWrap` produces a heap-allocated `ObjTag::AtomPayload` (`ValueRepr::Mixed`),
    // so its edge type must be `ZirType::Atom(None)` (not bare scalar `Atom(Some(_))`).
    let err_fact = EdgeFact::typed(ZirType::Atom(None));
    let ok_ty =
        em.b.module()
            .edge_facts
            .get(ok_val.index())
            .map_or(ZirType::Unknown, |f| f.ty.clone());
    let ok_fact = EdgeFact::typed(ok_ty.clone());
    let res_fact = EdgeFact::typed(ZirType::Union(vec![ok_ty, ZirType::Atom(None)]));
    let branch_params = [
        ParamSpec::new(ok_fact),
        ParamSpec::new(bytes_fact),
        ParamSpec::new(int_fact),
    ];

    // Gamma index 0 = false (`#syntaxError`), index 1 = true (`ok_val`).
    let (br_err, bp_err) = em.create_region(RegionKind::GammaBranch, &branch_params);
    let b_in = bp_err.get(1).copied().unwrap_or(input_val);
    let b_err_byte = bp_err.get(2).copied().unwrap_or(err_byte);
    let err_pos = match mode {
        GrammarMode::Text => emit_utf8_cp_offset(em, br_err, b_in, b_err_byte),
        GrammarMode::Binary => b_err_byte,
    };
    let wrapped_err = em.emit_prim(
        br_err,
        PrimOp::AtomWrap(syntax_err_sym),
        &[err_pos],
        err_fact,
        sp,
    );
    em.set_results(br_err, &[wrapped_err]);

    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &branch_params);
    let ok_res = bp_ok.first().copied().unwrap_or(ok_val);
    em.set_results(br_ok, &[ok_res]);

    let gamma_outs = em.emit_gamma(
        rid,
        cond,
        &[ok_val, input_val, err_byte],
        &[br_err, br_ok],
        std::slice::from_ref(&res_fact),
        sp,
    );
    em.set_results(rid, &gamma_outs);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
}

#[expect(
    clippy::too_many_arguments,
    reason = "ok-value builder encodes rule fields, literals, and fixed-width constants into ZIR"
)]
fn emit_parser_ok_value(
    em: &mut ZirEmitter<'_>,
    interner: &mut Interner,
    rid: RegionId,
    input_val: ValueId,
    kind: RuleKind,
    mode: GrammarMode,
    fields: &[FieldDesc],
    _literals: &[LitDesc],
    _fixed_bit_width: Option<u64>,
) -> ValueId {
    let sp = Span::synthetic();
    if matches!(kind, RuleKind::Token | RuleKind::Union) || fields.is_empty() {
        return input_val;
    }
    let mut rec_inputs = Vec::with_capacity(fields.len() * 2);
    let mut rec_ty_fields = Vec::with_capacity(fields.len());
    for f in fields {
        em.charge(2, BYTES_PER_ZIR_NODE * 2);
        let fsym = interner.intern(&f.name);
        let k_atom = em.emit_const(
            rid,
            ConstVal::Atom(fsym),
            EdgeFact::typed(ZirType::Atom(Some(fsym))),
            sp,
        );
        let fv = emit_default_field_val(em, rid, f, mode, sp);
        rec_inputs.push(k_atom);
        rec_inputs.push(fv);
        rec_ty_fields.push((fsym, f.zir_type.clone()));
    }
    rec_ty_fields.sort_by_key(|(s, _)| s.0);
    let rec_fact = EdgeFact::typed(ZirType::Record(rec_ty_fields));
    em.emit_prim(rid, PrimOp::RecordMake, &rec_inputs, rec_fact, sp)
}

fn emit_default_field_val(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    field: &FieldDesc,
    mode: GrammarMode,
    sp: Span,
) -> ValueId {
    if field.is_list {
        return em.emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[],
            EdgeFact::typed(field.zir_type.clone()),
            sp,
        );
    }
    let cv = match field.zir_type {
        ZirType::Int => ConstVal::Int(Int::from(0)),
        ZirType::Bool => ConstVal::Bool(false),
        ZirType::F64 => ConstVal::F64(CanonF64::new(0.0)),
        ZirType::F32 => ConstVal::F32(CanonF32::new(0.0)),
        ZirType::Bytes => ConstVal::Bytes(Vec::new()),
        ZirType::Str => ConstVal::Str(String::new()),
        _ => match mode {
            GrammarMode::Text => ConstVal::Str(String::new()),
            GrammarMode::Binary => ConstVal::Bytes(Vec::new()),
        },
    };
    em.emit_const(rid, cv, EdgeFact::typed(field.zir_type.clone()), sp)
}

#[expect(
    clippy::too_many_arguments,
    reason = "printer ZIR emission builds typed field projections and canonical scaffolding constants"
)]
pub(super) fn emit_printer_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    rname: &str,
    kind: RuleKind,
    mode: GrammarMode,
    fields: &[FieldDesc],
    literals: &[LitDesc],
    limits: StageLimits,
    budget: &mut GrammarStageBudget,
) -> Result<FuncId, GrammarMixError> {
    let sp = Span::synthetic();
    let suffix = match mode {
        GrammarMode::Text => "serialize_text",
        GrammarMode::Binary => "serialize_bytes",
    };
    let fn_sym = interner.intern(&format!("{rname}__{suffix}"));
    let out_ty = match mode {
        GrammarMode::Text => ZirType::Str,
        GrammarMode::Binary => ZirType::Bytes,
    };
    let mut rec_fields: Vec<(SymId, ZirType)> = fields
        .iter()
        .map(|f| (interner.intern(&f.name), f.zir_type.clone()))
        .collect();
    rec_fields.sort_by_key(|(s, _)| s.0);
    let is_struct = matches!(kind, RuleKind::StructPhrase | RuleKind::BinaryStruct);
    let param_ty = if is_struct && !rec_fields.is_empty() {
        ZirType::Record(rec_fields)
    } else {
        out_ty.clone()
    };
    let (fid, rid, params) = b.begin_function(
        fn_sym,
        &[ParamSpec::new(EdgeFact::typed(param_ty))],
        true,
        sp,
    )?;
    let val_param = params[0];
    let mut em = ZirEmitter::new(b, limits, budget);
    if is_struct {
        for f in fields {
            em.charge(1, BYTES_PER_ZIR_NODE);
            let fsym = interner.intern(&f.name);
            let _ = em.emit_prim(
                rid,
                PrimOp::RecordGet(fsym),
                &[val_param],
                EdgeFact::typed(f.zir_type.clone()),
                sp,
            );
        }
    }
    let out_val = emit_printer_scaffolding(&mut em, rid, val_param, kind, mode, literals, out_ty);
    em.set_results(rid, &[out_val]);
    em.finish()?;
    Ok(fid)
}

fn emit_printer_scaffolding(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    val_param: ValueId,
    kind: RuleKind,
    mode: GrammarMode,
    literals: &[LitDesc],
    out_ty: ZirType,
) -> ValueId {
    let sp = Span::synthetic();
    if matches!(kind, RuleKind::Token | RuleKind::Union) && literals.is_empty() {
        return val_param;
    }
    let out_fact = EdgeFact::typed(out_ty);
    match mode {
        GrammarMode::Text => {
            let mut lit_buf = String::new();
            for l in literals {
                if let LitDesc::Text(s) = l {
                    lit_buf.push_str(s);
                }
            }
            em.emit_const(rid, ConstVal::Str(lit_buf), out_fact, sp)
        }
        GrammarMode::Binary => {
            let mut cur = em.emit_const(rid, ConstVal::Bytes(Vec::new()), out_fact.clone(), sp);
            for l in literals {
                if let LitDesc::Bytes(bs) = l {
                    em.charge(2, BYTES_PER_ZIR_NODE * 2);
                    let bv = em.emit_const(rid, ConstVal::Bytes(bs.clone()), out_fact.clone(), sp);
                    cur = em.emit_prim(rid, PrimOp::BytesConcat, &[cur, bv], out_fact.clone(), sp);
                }
            }
            cur
        }
    }
}
