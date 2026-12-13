//! Non-identity numeric and string type-application cast lowering (`A1`) and
//! ambient stdio rejection (`C4`) shared between ZIR and `zed-kernel`
//! elaboration (`R9-04c`).

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_types::{Carrier, TypeArena, TypeId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::{ArgSource, ElabError};
use crate::env::TypedUnit;
use crate::infer_step::PunSite;

/// Packed metadata carried by `CallFinishKind::Prelude`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PreludeCallMeta {
    pub(crate) arg_is_str: bool,
    pub(crate) cast_kind: Option<PreludeCastKind>,
    pub(crate) arg_ty: Option<TypeId>,
}

/// Lowering classification for a prelude type-application cast (`int(x)`,
/// `f64(x)`, `f32(x)`, `Utf8String(x)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PreludeCastKind {
    /// Source carrier is already guaranteed equal to target carrier (zero-cost identity).
    Identity,
    /// Runtime conversion to `int | #notFinite` (`PrimOp::CastToInt`).
    CastToInt,
    /// Runtime conversion to `f64` (`PrimOp::CastToF64`).
    CastToF64,
    /// Runtime conversion to `f32` (`PrimOp::CastToF32`).
    CastToF32,
    /// Full GPU/CPU float-format cast (`PrimOp::CastFloatFormat` with packed format tag).
    CastFloatFormat(u8),
    /// Runtime conversion to `Utf8String` (`PrimOp::CastToStr`).
    CastToStr,
    /// Runtime conversion from `f32` to `Utf8String` (`PrimOp::CastF32ToStr`).
    CastF32ToStr,
}

/// Resolves the static [`TypeId`] of an [`ArgSource`], including label-punned
/// call arguments (`Utf8String(x:)`, `int(x:)`).
#[must_use]
pub(crate) fn resolve_arg_source_type(
    typed: &TypedUnit,
    resolved: &ResolvedUnit,
    src: &ArgSource,
) -> Option<TypeId> {
    match *src {
        ArgSource::Expr(eid) | ArgSource::Default(eid) => typed.expr_type(eid),
        ArgSource::PreEvalZir(_, ty) | ArgSource::PreEvalKernel(_, ty) => ty,
        ArgSource::Pun { site, .. } => {
            let def_id = site
                .and_then(|st| typed.selected_pun_entry(st))
                .flatten()
                .or_else(|| match site {
                    Some(PunSite::CallArg(cid, idx)) => {
                        match resolved.call_arg_pun_resolution(cid, idx as usize) {
                            Some(Resolution::Single(d)) => Some(*d),
                            _ => None,
                        }
                    }
                    _ => None,
                })?;
            typed.def_type(def_id)
        }
    }
}

/// Classifies a prelude cast call after stripping failure-atom carriers from `arg_ty`.
#[must_use]
pub(crate) fn classify_prelude_cast(
    arena: &TypeArena,
    name: &str,
    arg_ty: Option<TypeId>,
) -> Option<PreludeCastKind> {
    let non_atom = arg_ty.map(|ty| arena.carriers(ty).diff(Carrier::Atom.mask()));
    match name {
        "int" => Some(
            if non_atom.is_some_and(|m| m.diff(Carrier::Int.mask()).is_empty()) {
                PreludeCastKind::Identity
            } else {
                PreludeCastKind::CastToInt
            },
        ),
        "f64" => Some(
            if non_atom.is_some_and(|m| m.diff(Carrier::F64.mask()).is_empty()) {
                PreludeCastKind::Identity
            } else {
                PreludeCastKind::CastToF64
            },
        ),
        "f32" => Some(
            if non_atom.is_some_and(|m| m.diff(Carrier::F32.mask()).is_empty()) {
                PreludeCastKind::Identity
            } else {
                PreludeCastKind::CastToF32
            },
        ),
        "Utf8String" => Some(
            if non_atom.is_some_and(|m| m.diff(Carrier::Utf8String.mask()).is_empty()) {
                PreludeCastKind::Identity
            } else if non_atom
                .is_some_and(|m| !m.is_empty() && m.diff(Carrier::F32.mask()).is_empty())
            {
                PreludeCastKind::CastF32ToStr
            } else {
                PreludeCastKind::CastToStr
            },
        ),
        _ => crate::numeric_family::classify_extended_float_cast(name)
            .map(PreludeCastKind::CastFloatFormat),
    }
}

/// Emits a ZIR prelude cast node (or returns `arg` unchanged on identity casts).
pub(crate) fn emit_zir_prelude_cast(
    ctx: &mut ZirLowerer<'_>,
    kind: PreludeCastKind,
    arg: ValueId,
    ret_fact: EdgeFact,
    span: Span,
) -> ValueId {
    let op = match kind {
        PreludeCastKind::Identity => return arg,
        PreludeCastKind::CastFloatFormat(tag) => {
            let tv = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Int(Int::from(tag)),
                EdgeFact::typed(ZirType::Int),
                span,
            );
            return ctx.emit_prim(
                ctx.cur_region,
                PrimOp::CastFloatFormat,
                &[arg, tv],
                ret_fact,
                span,
            );
        }
        PreludeCastKind::CastToInt => PrimOp::CastToInt,
        PreludeCastKind::CastToF64 => PrimOp::CastToF64,
        PreludeCastKind::CastToF32 => PrimOp::CastToF32,
        PreludeCastKind::CastToStr => PrimOp::CastToStr,
        PreludeCastKind::CastF32ToStr => PrimOp::CastF32ToStr,
    };
    ctx.emit_prim(ctx.cur_region, op, &[arg], ret_fact, span)
}

/// Emits a `zed-kernel` prelude cast term (or returns `arg` unchanged on identity casts).
pub(crate) fn emit_kernel_prelude_cast(
    ctx: &mut KernelLowerer<'_>,
    kind: PreludeCastKind,
    arg: TermId,
    span: Span,
) -> TermId {
    let (prim, args) = match kind {
        PreludeCastKind::Identity => return arg,
        PreludeCastKind::CastFloatFormat(tag) => {
            let tv = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::from(tag))), span);
            (Prim::CastFloatFormat, vec![arg, tv])
        }
        PreludeCastKind::CastToInt => (Prim::CastToInt, vec![arg]),
        PreludeCastKind::CastToF64 => (Prim::CastToF64, vec![arg]),
        PreludeCastKind::CastToF32 => (Prim::CastToF32, vec![arg]),
        PreludeCastKind::CastToStr => (Prim::CastToStr, vec![arg]),
        PreludeCastKind::CastF32ToStr => (Prim::CastF32ToStr, vec![arg]),
    };
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

/// Rejects ambient stdio calls (`print`, `println`, `eprint`, `eprintln`) with a
/// capability diagnostic pointing to explicit `m.stdout <-` / `m.stderr <-` (`C4`).
pub(crate) fn reject_if_ambient_stdio(name: &str, span: Span) -> Result<(), ElabError> {
    if matches!(name, "print" | "println" | "eprint" | "eprintln") {
        return Err(ElabError::AmbientStdioCapability {
            name: name.to_owned(),
            span,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_cast_distinguishes_identity_f32_and_non_identity_and_rejects_stdio() {
        let mut arena = TypeArena::new();
        let (int_t, f64_t, f32_t, str_t, bool_t) = (
            arena.int_ty,
            arena.f64_ty,
            arena.f32_ty,
            arena.str_ty,
            arena.bool_ty,
        );
        assert_eq!(
            classify_prelude_cast(&arena, "int", Some(int_t)),
            Some(PreludeCastKind::Identity)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "int", Some(f64_t)),
            Some(PreludeCastKind::CastToInt)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "f64", Some(f64_t)),
            Some(PreludeCastKind::Identity)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "f64", Some(int_t)),
            Some(PreludeCastKind::CastToF64)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "f32", Some(f32_t)),
            Some(PreludeCastKind::Identity)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "f32", Some(f64_t)),
            Some(PreludeCastKind::CastToF32)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "Utf8String", Some(str_t)),
            Some(PreludeCastKind::Identity)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "Utf8String", Some(f32_t)),
            Some(PreludeCastKind::CastF32ToStr)
        );
        assert_eq!(
            classify_prelude_cast(&arena, "Utf8String", Some(bool_t)),
            Some(PreludeCastKind::CastToStr)
        );
        let union_f32_f64 = arena.union([f32_t, f64_t]);
        assert_eq!(
            classify_prelude_cast(&arena, "Utf8String", Some(union_f32_f64)),
            Some(PreludeCastKind::CastToStr)
        );
        assert_eq!(classify_prelude_cast(&arena, "abs", Some(int_t)), None);

        let sp = Span::synthetic();
        assert!(reject_if_ambient_stdio("abs", sp).is_ok());
        for bad in ["print", "println", "eprint", "eprintln"] {
            assert!(matches!(
                reject_if_ambient_stdio(bad, sp),
                Err(ElabError::AmbientStdioCapability { ref name, .. }) if name == bad
            ));
        }
    }

    #[test]
    fn resolve_arg_source_type_handles_expr_and_punned_call_args() {
        let mut interner = zed_intern::Interner::new();
        let src = "id_f(x: f32) -> f32 = x;\nmain() -> f32 = { local x = f32(0.1); id_f(x:) };\n";
        let (parsed, resolved, typed) =
            crate::check_module_source(zed_span::FileId(0), src, &mut interner);
        let mut found_pun = false;
        let mut found_expr = false;
        for idx in 0..parsed.arena.expr_count() {
            let eid = zed_syntax::ast::ExprId(idx as u32);
            if let Some(zed_syntax::ast::Expr::Call { args, .. }) = parsed.arena.expr(eid) {
                for (i, a) in args.iter().enumerate() {
                    if let Some(val_e) = a.value {
                        let t = resolve_arg_source_type(&typed, &resolved, &ArgSource::Expr(val_e));
                        assert!(t.is_some());
                        found_expr = true;
                    } else if let Some(lbl) = a.label {
                        let pun = ArgSource::Pun {
                            sym: lbl,
                            span: a.span,
                            site: Some(PunSite::CallArg(eid, i as u32)),
                        };
                        let ty = resolve_arg_source_type(&typed, &resolved, &pun);
                        assert_eq!(ty, Some(typed.arena.f32_ty));
                        let none_pun = ArgSource::Pun {
                            sym: lbl,
                            span: a.span,
                            site: None,
                        };
                        assert_eq!(resolve_arg_source_type(&typed, &resolved, &none_pun), None);
                        found_pun = true;
                    }
                }
            }
        }
        assert!(found_expr && found_pun);
    }

    #[test]
    fn kernel_oracle_empty_entry_unbound_call_and_pun_arg_matching() {
        let mut interner = zed_intern::Interner::new();
        let res = crate::elab::elaborate_module_source(
            zed_span::FileId(0),
            "inc(x: int) -> int = x + 1;\n",
            &mut interner,
        );
        assert!(res.is_ok());
        if let Ok((_, _, _, unit)) = res {
            assert_eq!(unit.kernel.eval_entry(&mut interner), Ok(None));
            let missing = interner.intern("no_such_fn");
            assert!(unit.kernel.eval_call(missing, &[], &mut interner).is_err());
        }

        let (a_sym, b_sym) = (interner.intern("a"), interner.intern("b"));
        let sp = Span::synthetic();
        let params = vec![
            zed_syntax::ast::Param {
                name: a_sym,
                ty: None,
                default: None,
                span: sp,
            },
            zed_syntax::ast::Param {
                name: b_sym,
                ty: None,
                default: None,
                span: sp,
            },
        ];
        let args = vec![
            zed_syntax::ast::CallArg {
                label: Some(a_sym),
                value: None,
                span: sp,
            },
            zed_syntax::ast::CallArg {
                label: None,
                value: None,
                span: sp,
            },
        ];
        let matched = crate::elab::match_call_args_at(
            Some(zed_syntax::ast::ExprId(0)),
            0,
            &params,
            false,
            None,
            &args,
        );
        assert_eq!(matched.len(), 1);
        assert!(matches!(matched[0], ArgSource::Pun { sym, .. } if sym == a_sym));
    }

    #[test]
    fn block_elab_stmt_only_and_implicit_exit0_main_helpers() {
        let mut interner = zed_intern::Interner::new();
        let (p2, r2, t2) = crate::check_module_source(
            zed_span::FileId(1),
            "main() -> int { \"hi\".print(); 0 }\n",
            &mut interner,
        );
        assert!(!crate::elab::block_elab::is_stmt_only_expr(
            &p2.arena,
            &r2,
            &t2,
            &interner,
            zed_syntax::ast::ExprId(u32::MAX),
        ));
        let hit_method = (0..p2.arena.expr_count())
            .map(|i| zed_syntax::ast::ExprId(i as u32))
            .any(|eid| {
                matches!(
                    p2.arena.expr(eid),
                    Some(zed_syntax::ast::Expr::MethodCall { .. })
                ) && crate::elab::block_elab::is_stmt_only_expr(&p2.arena, &r2, &t2, &interner, eid)
            });
        assert!(hit_method);

        let main_sym = interner.intern("main");
        let other_sym = interner.intern("other");
        let zero_eid = zed_syntax::ast::ExprId(0);
        assert!(!crate::elab::block_elab::is_implicit_exit0_main(
            &t2, &interner, main_sym, true, zero_eid
        ));
        assert!(!crate::elab::block_elab::is_implicit_exit0_main(
            &t2, &interner, other_sym, false, zero_eid
        ));
        assert!(!crate::elab::block_elab::is_implicit_exit0_main(
            &t2, &interner, main_sym, false, zero_eid
        ));

        let ov_src = concat!(
            "log_only(x: int) { }\n",
            "log_only(x: Utf8String) { }\n",
            "mix(x: int) { }\n",
            "mix(x: Utf8String) -> int = 1;\n",
            "main() -> int = { log_only(true); mix(true); 0 };\n",
        );
        let (po, ro, to) = crate::check_module_source(zed_span::FileId(2), ov_src, &mut interner);
        let mut saw_empty_ov = false;
        let mut saw_mixed_ov = false;
        for i in 0..po.arena.expr_count() {
            let eid = zed_syntax::ast::ExprId(i as u32);
            if let Some(zed_syntax::ast::Expr::Call { callee, .. }) = po.arena.expr(eid)
                && let Some(zed_syntax::ast::Expr::Name(sym)) = po.arena.expr(*callee)
            {
                let res =
                    crate::elab::block_elab::is_stmt_only_expr(&po.arena, &ro, &to, &interner, eid);
                match interner.resolve(*sym) {
                    Some("log_only") => {
                        assert!(res);
                        saw_empty_ov = true;
                    }
                    Some("mix") => {
                        assert!(!res);
                        saw_mixed_ov = true;
                    }
                    _ => {}
                }
            }
        }
        assert!(saw_empty_ov && saw_mixed_ov);
        let mut ksteps = Vec::new();
        crate::elab::block_elab::push_kbranch_spec(
            crate::elab::block_plan::BranchSpec::Unit,
            &mut ksteps,
        );
        assert!(ksteps.is_empty());
    }

    #[test]
    fn kernel_coll_carrier_hint_and_forward_pun_top_bind() {
        use crate::elab::kernel_bridge_coll::{coll_elem_carrier_hint, scalar_carrier_hint};
        use zed_types::{TypeArena, TypeNode};

        let mut a = TypeArena::new();
        let atom = a.intern(TypeNode::Atom(zed_intern::SymId(1)));
        let arr_i = a.intern(TypeNode::Array {
            elem: a.int_ty,
            len: None,
        });
        let arr_b = a.intern(TypeNode::Array {
            elem: a.bool_ty,
            len: None,
        });
        let set_i = a.intern(TypeNode::Set(a.int_ty));
        let set_f = a.intern(TypeNode::Set(a.f64_ty));
        let morph_r = a.intern(TypeNode::Morphism {
            guarantee: a.str_ty,
            permission: a.str_ty,
            val: a.rat_ty,
            finite: true,
        });
        let u_same = a.intern(TypeNode::Union(vec![arr_i, set_i, atom].into_boxed_slice()));
        let u_mix = a.intern(TypeNode::Union(vec![arr_i, set_f].into_boxed_slice()));
        let sc_same = a.intern(TypeNode::Union(
            vec![a.f32_ty, a.f64_ty, atom].into_boxed_slice(),
        ));
        let sc_mix = a.intern(TypeNode::Union(vec![a.int_ty, a.f64_ty].into_boxed_slice()));

        assert_eq!(coll_elem_carrier_hint(&a, morph_r), 3);
        assert_eq!(coll_elem_carrier_hint(&a, u_same), 1);
        assert_eq!(coll_elem_carrier_hint(&a, u_mix), 0);
        assert_eq!(coll_elem_carrier_hint(&a, arr_b), 0);
        assert_eq!(coll_elem_carrier_hint(&a, a.bool_ty), 0);
        assert_eq!(scalar_carrier_hint(&a, sc_same), 2);
        assert_eq!(scalar_carrier_hint(&a, sc_mix), 0);
        assert_eq!(scalar_carrier_hint(&a, a.bool_ty), 0);

        let mut interner = zed_intern::Interner::new();
        let fwd_src = "main() -> int = Map(top_p:, (\"d\", 4)).len;\ntop_p = (\"c\", 3);\n";
        assert!(
            crate::elab::elaborate_module_source(zed_span::FileId(3), fwd_src, &mut interner)
                .is_ok()
        );
        let guarded_stdio = "may_s(b: bool) -> Utf8String | #e = if b { #e } else { \"hi\" };\nmain() -> int { print(may_s(false)); 0 }\n";
        assert!(matches!(
            crate::elab::elaborate_module_source(zed_span::FileId(4), guarded_stdio, &mut interner),
            Err(ElabError::AmbientStdioCapability { .. })
        ));
        let unresolved_pun =
            "take(missing: int) -> int = missing;\nmain() -> int = take(missing:);\n";
        let (pu, ru, tu) =
            crate::check_module_source(zed_span::FileId(5), unresolved_pun, &mut interner);
        assert!(matches!(
            crate::elab::lower_unit_to_zir(&pu.arena, &pu.top_decls, &ru, &tu, &interner),
            Err(ElabError::UnresolvedBinding { .. })
        ));
        let ov_pun = "ov(x: int) -> int = x;\nov(x: Utf8String) -> int = 1;\ntake(ov: int) -> int = ov;\nmain() -> int = take(ov:);\n";
        let (po, ro, to) = crate::check_module_source(zed_span::FileId(6), ov_pun, &mut interner);
        assert!(matches!(
            crate::elab::lower_unit_to_zir(&po.arena, &po.top_decls, &ro, &to, &interner),
            Err(ElabError::UnsupportedExpr { .. })
        ));
        let empty_atom = "main() -> #ok = #ok();\n";
        assert!(
            crate::elab::elaborate_module_source(zed_span::FileId(7), empty_atom, &mut interner)
                .is_ok()
        );
    }
}
