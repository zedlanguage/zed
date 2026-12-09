//! State structures, worklist frames, and `O(edits)` undo-log scoping for [`ZirLowerer`].

use std::collections::BTreeSet;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, ElseArm as AstElseArm, ExprId, MatchArm as AstMatchArm, Param,
    PatId, StmtId, UnaryOp,
};
use zed_types::FloatKind;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm as ZirElseArm, FuncId, ModuleBuilder, RegionId, ValueId, ZirModule,
    ZirType,
};

use crate::elab::block_elab::TypeFactCache;
use crate::elab::block_plan::{BlockStmtSlice, BranchSpec};
use crate::elab::lower_expr_coll::CollStep;
use crate::elab::lower_expr_record::RecordStep;
use crate::elab::lower_local_decl::LocalFuncStep;
use crate::elab::lower_r3_ops::R3Step;
use crate::elab::lower_remap::RemapStep;
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::elab::{ArgSource, CaptureScratch, ElabError, build_binder_index};
use crate::env::TypedUnit;
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

pub(crate) struct FuncMeta {
    pub(crate) func_id: FuncId,
    pub(crate) body_rid: RegionId,
    pub(crate) param_vids: Vec<ValueId>,
    pub(crate) param_facts: Vec<EdgeFact>,
    pub(crate) ret_fact: EdgeFact,
    pub(crate) ast_params: Vec<Param>,
    pub(crate) is_method: bool,
    pub(crate) body_expr: ExprId,
}

#[derive(Clone)]
pub(crate) struct TopBindInfo {
    pub(crate) value_expr: ExprId,
    pub(crate) tuple_slot: Option<u32>,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) struct SavedLambdaEnv {
    pub(crate) region: RegionId,
    pub(crate) def_values: FastHashMap<DefId, ValueId>,
    pub(crate) scope_syms: FastHashMap<SymId, DefId>,
    pub(crate) def_undo: Vec<(DefId, Option<ValueId>)>,
    pub(crate) sym_undo: Vec<(SymId, Option<DefId>)>,
    pub(crate) this_val: Option<ValueId>,
    pub(crate) non_tail_depth: u32,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ScopeMark {
    pub(crate) def_undo_len: usize,
    pub(crate) sym_undo_len: usize,
}

pub(crate) enum CallFinishKind {
    Direct(FuncId),
    LocalClosure(ValueId, bool),
    Indirect,
    AtomWrap(SymId),
    TargetHasIntrinsic(zed_zir::IntrinsicId),
    Prelude {
        name: SymId,
        arg_is_str: bool,
        cast_kind: Option<crate::elab::lower_cast::PreludeCastKind>,
    },
}

pub(crate) struct PendingElseTag {
    pub(crate) tag: SymId,
    pub(crate) payload_binders: Vec<(PatId, SymId)>,
    pub(crate) body: ExprId,
}

pub(crate) struct ElseBuildState {
    pub(crate) parent: RegionId,
    pub(crate) body_rid: RegionId,
    pub(crate) body_mark: ScopeMark,
    pub(crate) base_ty: zed_types::TypeId,
    pub(crate) base_done: bool,
    pub(crate) arms: Vec<AstElseArm>,
    pub(crate) pending_tags: Vec<PendingElseTag>,
    pub(crate) arm_idx: usize,
    pub(crate) seen_atoms: BTreeSet<SymId>,
    pub(crate) zir_arms: Vec<ZirElseArm>,
    pub(crate) default_arm: Option<RegionId>,
    pub(crate) active_handler: Option<(RegionId, Option<SymId>, ScopeMark)>,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) struct MatchGuardState {
    pub(crate) owner: RegionId,
    pub(crate) pat_pred: ValueId,
    pub(crate) guard_rid: RegionId,
    pub(crate) mark: ScopeMark,
    pub(crate) arm: AstMatchArm,
    pub(crate) st: MatchBuildState,
}

pub(crate) struct MatchBuildState {
    pub(crate) parent: RegionId,
    pub(crate) scrutinee: ValueId,
    pub(crate) scrutinee_ty: zed_types::TypeId,
    pub(crate) arms: Vec<AstMatchArm>,
    pub(crate) idx: usize,
    pub(crate) pending_gammas: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    pub(crate) active_then: Option<(RegionId, ScopeMark)>,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) enum LowerStep {
    EnterExpr(ExprId),
    UnitRw(crate::elab::lower_unit_rw::UnitRwStep),
    EvalArg(ArgSource),
    PopNonTail,
    FinishUnary {
        op: UnaryOp,
        fact: EdgeFact,
        span: Span,
    },
    FinishBinary {
        op: BinOp,
        fact: EdgeFact,
        span: Span,
    },
    FinishTuple {
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    FinishArray {
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    FinishIs {
        negated: bool,
        kind: crate::interval_set::IsTestKind,
        fact: EdgeFact,
        span: Span,
    },
    FinishTopBind {
        def_id: DefId,
        tuple_slot: Option<u32>,
        fact: EdgeFact,
        span: Span,
    },
    FinishCall {
        call_id: ExprId,
        kind: CallFinishKind,
        arg_count: usize,
        ret_fact: EdgeFact,
        span: Span,
    },
    CallArgs(Box<crate::elab::lower_call_args::ZirCallArgsState>),
    EnterBlock {
        stmts: BlockStmtSlice,
        tail: Option<ExprId>,
        prefix_discard: Option<ExprId>,
        fact: EdgeFact,
        span: Span,
    },
    ExecStmt(StmtId),
    FinishBindStmt {
        targets: Vec<BindTarget>,
        span: Span,
    },
    BindLocalDef {
        def_id: DefId,
        name: SymId,
    },
    FinishLocalFunc(Box<LocalFuncStep>),
    FinishReturnStmt {
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    PopDiscard,
    FinishBlock {
        block_expr: ExprId,
        has_result: bool,
        fact: EdgeFact,
        mark: ScopeMark,
        span: Span,
    },
    AfterShortCircuitLhs {
        is_and: bool,
        rhs: ExprId,
        fact: EdgeFact,
        span: Span,
    },
    FinishShortCircuitBranch {
        parent: RegionId,
        branch_rid: RegionId,
        mark: ScopeMark,
        is_and: bool,
        lhs_val: ValueId,
        fact: EdgeFact,
        span: Span,
    },
    ParBool(Box<crate::elab::lower_par_bool::ZirParBoolStep>),
    Reduce(Box<crate::elab::lower_reduce::ZirReduceStep>),
    AfterIfCond {
        then_br: BranchSpec,
        else_br: BranchSpec,
        fact: EdgeFact,
        span: Span,
    },
    AfterIfThen {
        parent: RegionId,
        cond_val: ValueId,
        then_rid: RegionId,
        then_mark: ScopeMark,
        else_br: BranchSpec,
        fact: EdgeFact,
        span: Span,
    },
    FinishIfElse {
        parent: RegionId,
        cond_val: ValueId,
        then_rid: RegionId,
        else_rid: RegionId,
        else_mark: ScopeMark,
        fact: EdgeFact,
        span: Span,
    },
    EnterLambda {
        params: Vec<Param>,
        body: ExprId,
        fn_fact: EdgeFact,
        span: Span,
    },
    FinishLambda {
        saved: SavedLambdaEnv,
        body_rid: RegionId,
        param_count: u32,
        captures: Vec<ValueId>,
        fn_fact: EdgeFact,
        span: Span,
    },
    EnterElse {
        base: ExprId,
        arms: Vec<AstElseArm>,
        out_fact: EdgeFact,
        span: Span,
    },
    StepElse(ElseBuildState),
    EnterMatch {
        scrutinee: ExprId,
        arms: Vec<AstMatchArm>,
        out_fact: EdgeFact,
        span: Span,
    },
    StepMatch(MatchBuildState),
    AfterMatchGuard(Box<MatchGuardState>),
    Record(RecordStep),
    Coll(CollStep),
    Remap(Box<RemapStep>),
    R3(Box<R3Step>),
    FinishStringInterp(crate::elab::lower_interp::ZirInterpStep),
    DiscardGuard(Box<crate::elab::lower_discard::DiscardGuardStep>),
    FinishMustConsume(SymId, Span),
    FinishPortPush(SymId, Span),
}

pub(crate) struct ZirLowerer<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) builder: ModuleBuilder,
    pub(crate) binder_defs: FastHashMap<(SymId, Span), DefId>,
    pub(crate) func_ids: DenseMap<DefId, FuncId>,
    pub(crate) func_meta: FastHashMap<DefId, FuncMeta>,
    pub(crate) local_fn_params: FastHashMap<DefId, Vec<Param>>,
    pub(crate) top_binds: FastHashMap<DefId, TopBindInfo>,
    pub(crate) top_syms: FastHashMap<SymId, DefId>,
    pub(crate) cur_region: RegionId,
    pub(crate) def_values: FastHashMap<DefId, ValueId>,
    pub(crate) scope_syms: FastHashMap<SymId, DefId>,
    pub(crate) def_undo: Vec<(DefId, Option<ValueId>)>,
    pub(crate) sym_undo: Vec<(SymId, Option<DefId>)>,
    pub(crate) this_val: Option<ValueId>,
    pub(crate) capture_scratch: CaptureScratch,
    pub(crate) block_returns: Vec<Option<ValueId>>,
    pub(crate) saved_block_vals: Vec<(ExprId, ValueId)>,
    pub(crate) non_tail_depth: u32,
    pub(crate) overload_alias_defs: FastHashSet<DefId>,
    pub(crate) must_consume_seeds: Vec<(ValueId, SymId)>,
    pub(crate) port_states: FastHashMap<(RegionId, SymId), ValueId>,
    pub(crate) ty_cache: TypeFactCache,
    pub(crate) first_err: Option<ElabError>,
}

impl<'a> ZirLowerer<'a> {
    pub(crate) fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        typed: &'a TypedUnit,
        interner: &'a Interner,
    ) -> Self {
        Self {
            ast,
            resolved,
            typed,
            interner,
            builder: ModuleBuilder::new(),
            binder_defs: build_binder_index(resolved),
            func_ids: DenseMap::with_capacity(resolved.defs.len()),
            func_meta: FastHashMap::default(),
            local_fn_params: FastHashMap::default(),
            top_binds: FastHashMap::default(),
            top_syms: FastHashMap::default(),
            cur_region: RegionId(0),
            def_values: FastHashMap::default(),
            scope_syms: FastHashMap::default(),
            def_undo: Vec::new(),
            sym_undo: Vec::new(),
            this_val: None,
            capture_scratch: CaptureScratch::with_defs(resolved.defs.len()),
            block_returns: Vec::new(),
            saved_block_vals: Vec::new(),
            non_tail_depth: 0,
            overload_alias_defs: FastHashSet::default(),
            must_consume_seeds: Vec::new(),
            port_states: FastHashMap::default(),
            ty_cache: TypeFactCache::new(),
            first_err: None,
        }
    }

    pub(crate) fn finish(self) -> (ZirModule, DenseMap<DefId, FuncId>) {
        (self.builder.finish(), self.func_ids)
    }

    pub(crate) fn expr_fact(&mut self, eid: ExprId) -> EdgeFact {
        self.ty_cache
            .lower_opt(&self.typed.arena, self.typed.expr_type(eid))
    }

    pub(crate) fn def_fact(&self, def_id: DefId) -> EdgeFact {
        self.ty_cache
            .lower_opt_readonly(&self.typed.arena, self.typed.def_type(def_id))
    }

    pub(crate) fn mark_scope(&self) -> ScopeMark {
        ScopeMark {
            def_undo_len: self.def_undo.len(),
            sym_undo_len: self.sym_undo.len(),
        }
    }

    pub(crate) fn rollback_scope(&mut self, mark: ScopeMark) {
        while self.def_undo.len() > mark.def_undo_len {
            if let Some((def_id, prev)) = self.def_undo.pop() {
                let _ = match prev {
                    Some(v) => self.def_values.insert(def_id, v),
                    None => self.def_values.remove(&def_id),
                };
            }
        }
        while self.sym_undo.len() > mark.sym_undo_len {
            if let Some((sym, prev)) = self.sym_undo.pop() {
                let _ = match prev {
                    Some(d) => self.scope_syms.insert(sym, d),
                    None => self.scope_syms.remove(&sym),
                };
            }
        }
    }

    pub(crate) fn bind_local(&mut self, def_id: DefId, sym: Option<SymId>, val: ValueId) {
        let prev_v = self.def_values.insert(def_id, val);
        self.def_undo.push((def_id, prev_v));
        if let Some(s) = sym {
            let prev_s = self.scope_syms.insert(s, def_id);
            self.sym_undo.push((s, prev_s));
        }
    }
}

pub(crate) fn pop_val(vals: &mut Vec<ValueId>) -> ValueId {
    vals.pop().unwrap_or(ValueId(0))
}

pub(crate) fn drain_vals(vals: &mut Vec<ValueId>, count: usize) -> Vec<ValueId> {
    let start = vals.len().saturating_sub(count);
    vals.drain(start..).collect()
}

pub(crate) fn emit_int_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let n = parse_int_lexeme(raw, false).ok_or(ElabError::InvalidLiteral { kind: "int", span })?;
    let v = ctx.emit_const(ctx.cur_region, ConstVal::Int(n), fact, span);
    vals.push(v);
    Ok(())
}

pub(crate) fn emit_rat_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let r = parse_rat_lit(raw).ok_or(ElabError::InvalidLiteral { kind: "rat", span })?;
    let v = ctx.emit_const(ctx.cur_region, ConstVal::Rat(r), fact, span);
    vals.push(v);
    Ok(())
}

pub(crate) fn emit_float_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let err = |kind| ElabError::InvalidLiteral { kind, span };
    let (val, kind) = parse_float_lexeme(raw, false).ok_or_else(|| err("float"))?;
    let c = match kind {
        FloatKind::F64 => ConstVal::F64(CanonF64::new(val)),
        FloatKind::F32 | FloatKind::F16 | FloatKind::Bf16 => {
            ConstVal::F32(CanonF32::new(val as f32))
        }
    };
    vals.push(ctx.emit_const(ctx.cur_region, c, fact, span));
    Ok(())
}

pub(crate) fn emit_str_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let text = unescape_string_lit(raw).ok_or(ElabError::InvalidLiteral {
        kind: "string",
        span,
    })?;
    let c = if fact.ty == ZirType::Bytes {
        ConstVal::Bytes(text.into_bytes())
    } else {
        ConstVal::Str(text)
    };
    vals.push(ctx.emit_const(ctx.cur_region, c, fact, span));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use zed_span::FileId;
    use zed_zir::RegionKind;

    #[test]
    fn literal_emitters_and_scope_rollback_cover_bytes_and_invalid_lits() {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), "f() -> int = 1;\n", &mut interner);
        let (bad, ok_str) = (interner.intern("not_a_num"), interner.intern("\"ab\""));
        let mut ctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
        ctx.cur_region = ctx.create_region(RegionKind::Function, &[]).0;
        let (mut vals, sp) = (Vec::new(), Span::synthetic());
        assert!(emit_int_lit(&mut ctx, bad, EdgeFact::unknown(), sp, &mut vals).is_err());
        assert!(emit_rat_lit(&mut ctx, bad, EdgeFact::unknown(), sp, &mut vals).is_err());
        assert!(emit_float_lit(&mut ctx, bad, EdgeFact::unknown(), sp, &mut vals).is_err());
        let bytes_fact = EdgeFact::typed(ZirType::Bytes);
        assert!(emit_str_lit(&mut ctx, ok_str, bytes_fact, sp, &mut vals).is_ok());
        ctx.bind_local(DefId(0), Some(ok_str), ValueId(1));
        let mark = ctx.mark_scope();
        ctx.bind_local(DefId(0), Some(ok_str), ValueId(2));
        ctx.rollback_scope(mark);
        assert_eq!(ctx.def_values.get(&DefId(0)), Some(&ValueId(1)));
    }
}
