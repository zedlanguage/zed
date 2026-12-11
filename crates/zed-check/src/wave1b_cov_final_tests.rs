//! Final Wave 1B branch-coverage unit tests for `zed-check` modules
//! (`effects::idempotent_wire`, `elab::lower_ports`, `elab::lower_stream`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, Expr, ExprId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_zir::{EdgeFact, RegionKind, ValueId, ZirType};

use crate::check_unit;
use crate::effects::ExternalEffects;
use crate::effects::idempotent_wire::check_unit_idempotent_contracts;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_ports::{
    emit_prelude_call, try_emit_kernel_port_prelude, try_emit_zir_port_prelude,
};
use crate::elab::lower_stream::{
    KStreamStep, StreamStep, enter_stream_op, run_kstream_step, run_stream_step,
};
use crate::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use crate::env::TypeEnv;
use crate::standard_prelude_with_collections;
use crate::stream_ops::{StreamOpKind, StreamOpPlan};
use crate::{E_IDEMPOTENT_WRITE_CONTRACT, E_RESOURCE_MISSING_CLOSE};

type TestRes = Result<(), Box<dyn Error>>;

fn run_check(
    src: &str,
) -> (
    Interner,
    zed_syntax::ParseOutput,
    ResolvedUnit,
    crate::env::TypedUnit,
) {
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut syms, SyntaxMode::Legacy);
    let prel = standard_prelude_with_collections(&mut syms);
    for dom in [
        "stdin", "fs", "clock", "net", "proc", "log", "store", "policy", "StoreTxn",
    ] {
        let _ = syms.intern(dom);
    }
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &syms, &prel);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut syms,
        Some(src),
    );
    (syms, parsed, resolved, typed)
}

#[test]
fn idempotent_wire_pure_paths_retry_only_hedge_only_and_direct_ast_edges() {
    // 1. Retry-only and hedge-only units (idemp_sym is None, res_sym is None)
    let (_s1, _p1, _r1, t1) = run_check(
        r#"
retry(x: int) -> int = x;
pure_op(x: int) -> int = x + 1;
f() -> int = retry(pure_op(1));
main() -> int = 0;
"#,
    );
    assert!(!t1.has_errors(), "{:?}", t1.diags);

    let (_s2, _p2, _r2, t2) = run_check(
        r#"
hedge(x: int) -> int = x;
pure_op(x: int) -> int = x + 1;
f() -> int = hedge(pure_op(1));
main() -> int = 0;
"#,
    );
    assert!(!t2.has_errors(), "{:?}", t2.diags);

    // 2. Pure @idempotentWrite decl & expr, pure @resource.close, @resource struct missing close,
    //    non-Name callee in call expression, and retry(pure_name)
    let (_s3, _p3, _r3, t3) = run_check(
        r#"
@idempotentWrite
pure_decl(x: int) -> int = x + 1;

@resource
struct PureCloseRes { id: int }
PureCloseRes.close(self: PureCloseRes) -> unit = ();

@resource
struct MissingCloseStruct { id: int }

use_all(f: (int) -> int) -> int = {
    local a = @idempotentWrite (1 + 2);
    local b = ((x: int) -> x + 1)(a);
    local c = retry(f);
    b + c(0)
};

main() -> int = 0;
"#,
    );
    let codes: Vec<&str> = t3
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_RESOURCE_MISSING_CLOSE));
    assert!(!codes.contains(&E_IDEMPOTENT_WRITE_CONTRACT));

    // 3. Direct AST test with unresolved decls, writes_external on Lambda/Block/unresolved Call/Expr::Int,
    //    and non-Name callee op labels.
    let mut syms = Interner::new();
    let idemp_sym = syms.intern("idempotentWrite");
    let retry_sym = syms.intern("retry");
    let res_sym = syms.intern("resource");
    let close_sym = syms.intern("close");
    let recv_sym = syms.intern("Ghost");
    let fn_sym = syms.intern("ghost_fn");
    let sp = Span::synthetic();

    let mut ast = AstArena::new();
    let e_int = ast.alloc_expr(Expr::Bool(true), sp);
    let e_unresolved_callee = ast.alloc_expr(Expr::Name(fn_sym), sp);
    let e_unresolved_call = ast.alloc_expr(
        Expr::Call {
            callee: e_unresolved_callee,
            args: Vec::new(),
        },
        sp,
    );
    let e_dyn_call = ast.alloc_expr(
        Expr::Call {
            callee: e_int,
            args: Vec::new(),
        },
        sp,
    );
    let e_empty_blk = ast.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: None,
        },
        sp,
    );
    let e_tail_blk = ast.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: Some(e_unresolved_call),
        },
        sp,
    );
    let e_lam = ast.alloc_expr(
        Expr::Lambda {
            params: Vec::new(),
            body: e_tail_blk,
        },
        sp,
    );
    let idemp_annot = Annot {
        name: idemp_sym,
        args: Vec::new(),
        has_parens: false,
        span: sp,
    };
    let _e_ann_lam = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![idemp_annot.clone()],
            expr: e_lam,
        },
        sp,
    );
    let _e_ann_empty = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![idemp_annot.clone()],
            expr: e_empty_blk,
        },
        sp,
    );
    let _e_ann_int = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![idemp_annot.clone()],
            expr: e_int,
        },
        sp,
    );
    let retry_callee = ast.alloc_expr(Expr::Name(retry_sym), sp);
    let _retry_dyn = ast.alloc_expr(
        Expr::Call {
            callee: retry_callee,
            args: vec![CallArg {
                label: None,
                value: Some(e_dyn_call),
                span: sp,
            }],
        },
        sp,
    );
    let _retry_name = ast.alloc_expr(
        Expr::Call {
            callee: retry_callee,
            args: vec![CallArg {
                label: None,
                value: Some(e_unresolved_callee),
                span: sp,
            }],
        },
        sp,
    );
    let _retry_lit = ast.alloc_expr(
        Expr::Call {
            callee: retry_callee,
            args: vec![CallArg {
                label: None,
                value: Some(e_int),
                span: sp,
            }],
        },
        sp,
    );

    let d_fn = ast.alloc_decl(
        Decl::Function {
            local: false,
            name: fn_sym,
            params: Vec::new(),
            ret_ty: None,
            body: e_int,
            tests: Vec::new(),
        },
        sp,
    );
    let d_ann_fn = ast.alloc_decl(
        Decl::Annotated {
            annots: vec![idemp_annot],
            decl: d_fn,
        },
        sp,
    );
    let d_close = ast.alloc_decl(
        Decl::Method {
            local: false,
            receiver: recv_sym,
            name: close_sym,
            params: Vec::new(),
            ret_ty: None,
            body: e_int,
            tests: Vec::new(),
        },
        sp,
    );
    let _ = res_sym;

    let empty_ast = AstArena::new();
    let resolved = resolve_unit(&empty_ast, &[], &syms, &PreludeConfig::default());
    let mut env = TypeEnv::new(&resolved, &mut syms);
    for eid in [
        e_int,
        e_unresolved_callee,
        e_unresolved_call,
        e_dyn_call,
        e_empty_blk,
        e_tail_blk,
        e_lam,
    ] {
        env.effects
            .expr_effects
            .insert(eid.0, ExternalEffects::WRITES);
    }
    check_unit_idempotent_contracts(&mut env, &ast, &[d_ann_fn, d_close], &resolved, &syms);
    assert!(
        env.diags
            .iter()
            .any(|d| d.code.as_str() == E_IDEMPOTENT_WRITE_CONTRACT)
    );
}

#[test]
fn lower_ports_read_op_store_new_txn_bitops_casts_and_error_paths() -> TestRes {
    let src = r#"
ports_and_bits(a: int, b: int) -> int = {
    local _line = readLine() else _ -> "";
    @after(_line) local _clk = clockNow() else _ -> (0, 0);
    @after(_clk) local st = storeNew() else _ -> 0;
    @after(st) local tx = storeBegin(st) else _ -> 0;
    @after(tx) local _c = storeCommit(st, tx) else _ -> 0;
    local bx = bitXor(a, b);
    local ba = bitAnd(a, b);
    local bo = bitOr(a, b);
    local bs = shl(a, 1);
    local br = shr(b, 1);
    local fl = f64(a);
    local fl_ok = if fl == fl then 0 else 1;
    bx + ba + bo + bs + br + fl_ok
};

main() -> int = 0;
"#;
    let (syms, parsed, resolved, typed) = run_check(src);
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    let zir = lower_unit_to_zir(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;
    assert!(!zir.0.funcs.is_empty());
    let _kern = lower_unit_to_kernel(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;

    // Direct ZirLowerer / KernelLowerer checks: wrong arity, missing port domain sym,
    // PreludeCastKind, codec_apply, and unsupported prelude name.
    let mut empty_syms = Interner::new();
    let sp = Span::synthetic();
    let ast = AstArena::new();
    let empty_res = resolve_unit(&ast, &[], &empty_syms, &PreludeConfig::default());
    let empty_typed = TypeEnv::new(&empty_res, &mut empty_syms).into_typed_unit();
    let mut barren_syms = Interner::new();
    let codec_sym = barren_syms.intern("codec_apply");
    let bad_sym = barren_syms.intern("not_a_prelude");

    let mut zl = ZirLowerer::new(&ast, &empty_res, &empty_typed, &barren_syms);
    let (rid, _) = zl.create_region(RegionKind::Lambda, &[]);
    zl.cur_region = rid;
    let v0 = zl.emit_const(
        rid,
        zed_zir::ConstVal::Int(zed_num::Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    );
    // Wrong arity -> None
    assert!(
        try_emit_zir_port_prelude(&mut zl, "readFile", &[], EdgeFact::typed(ZirType::Int), sp)
            .is_none()
    );
    // Missing interned port domain symbol ("fs") -> Some(Err(...))
    assert!(
        try_emit_zir_port_prelude(
            &mut zl,
            "readFile",
            &[v0],
            EdgeFact::typed(ZirType::Int),
            sp
        )
        .is_some_and(|r| r.is_err())
    );
    // codec_apply (3 args)
    assert!(
        emit_prelude_call(
            &mut zl,
            codec_sym,
            false,
            None,
            None,
            &[v0, v0, v0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .is_ok()
    );
    // Unsupported prelude name -> Err
    assert!(
        emit_prelude_call(
            &mut zl,
            bad_sym,
            false,
            None,
            None,
            &[ValueId(0)],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .is_err()
    );

    let mut kl = KernelLowerer::new(&ast, &empty_res, &empty_typed, &barren_syms);
    let t0 = kl
        .arena
        .alloc_spanned(zed_kernel::Term::Lit(zed_kernel::Value::Unit), sp);
    // Wrong arity -> None
    assert!(try_emit_kernel_port_prelude(&mut kl, "readFile", &[], sp).is_none());
    // Missing interned port domain symbol -> Some(Err(...))
    assert!(
        try_emit_kernel_port_prelude(&mut kl, "readFile", &[t0], sp).is_some_and(|r| r.is_err())
    );
    Ok(())
}

#[test]
fn lower_stream_full_zir_and_kernel_paths_including_zero_arg_and_error() -> TestRes {
    let src = r#"
stream_ops(xs: [int]) -> int | #invalid = {
    local z = zset(xs);
    local d = delay(xs, 1);
    local w1 = xs.window(2);
    local w2 = xs.sliding_window(2, 1);
    local _z_ok = if z == z then 0 else 1;
    len(d) + len(w1) + len(w2) + _z_ok
};

main() -> int = 0;
"#;
    let (syms, parsed, resolved, typed) = run_check(src);
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    let zir = lower_unit_to_zir(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;
    assert!(!zir.0.funcs.is_empty());
    let _kern = lower_unit_to_kernel(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;

    // Direct enter_stream_op error branch (line 47) + 0-arg run_stream_step / run_kstream_step (lines 82, 140)
    let mut zl = ZirLowerer::new(&parsed.arena, &resolved, &typed, &syms);
    let (rid, _) = zl.create_region(RegionKind::Lambda, &[]);
    zl.cur_region = rid;
    let mut work = Vec::new();
    let plan = StreamOpPlan {
        kind: StreamOpKind::StreamWindow,
        is_method: false,
        static_arg1: None,
        static_arg2: None,
    };
    assert!(
        enter_stream_op(
            &mut zl,
            plan,
            Expr::Bool(false),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
            &mut work,
        )
        .is_err()
    );
    let mut zvals = Vec::new();
    run_stream_step(
        &mut zl,
        StreamStep {
            plan: StreamOpPlan {
                kind: StreamOpKind::StreamDelay,
                is_method: false,
                static_arg1: None,
                static_arg2: None,
            },
            count: 0,
            fact: EdgeFact::typed(ZirType::Int),
            span: Span::synthetic(),
        },
        &mut zvals,
    )?;
    assert_eq!(zvals.len(), 1);

    let mut kl = KernelLowerer::new(&parsed.arena, &resolved, &typed, &syms);
    let mut kvals = Vec::new();
    run_kstream_step(
        &mut kl,
        KStreamStep {
            plan: StreamOpPlan {
                kind: StreamOpKind::StreamDelay,
                is_method: false,
                static_arg1: None,
                static_arg2: None,
            },
            count: 0,
            span: Span::synthetic(),
        },
        &mut kvals,
    )?;
    assert_eq!(kvals.len(), 1);
    let _ = ExprId(0);
    Ok(())
}

#[test]
fn phase_c_atom_fields_table_rank_and_slot_payload_edges() {
    use crate::atom_fields::{
        AtomFieldSlotPlan, AtomFieldTable, PayloadShape, build_atom_slot_pat_payload,
        compatibility_rank, inspect_payload_shape, pat_has_named_atom_fields,
        project_atom_field_ty,
    };
    use crate::calls::ResolvedCallArg;
    use zed_syntax::ast::{PatField, PatId};
    use zed_types::{PatArena, TypeArena};

    let (mut i, mut a, mut pa, sp) = (
        Interner::new(),
        TypeArena::new(),
        PatArena::new(),
        Span::synthetic(),
    );
    let mut tbl = AtomFieldTable::new(&mut i);
    let (tag, fa, fb) = (i.intern("dup"), i.intern("a"), i.intern("b"));
    tbl.register_type_fields(tag, &[Some(fa), Some(fa)]);
    let arg = ResolvedCallArg {
        label: Some(fa),
        ty: a.int_ty,
        span: sp,
    };
    assert!(
        tbl.canonicalize_ctor_args(&a, ExprId(0), tag, &[arg, arg])
            .is_none()
    );
    assert!(
        tbl.resolve_pat_slot_plan(&a, PatId(0), tag, &[], a.int_ty)
            .is_none()
    );
    let pfa = PatField {
        name: fa,
        pat: None,
        span: sp,
    };
    let se = i.intern("syntaxError");
    let pf_pos = PatField {
        name: i.intern("pos"),
        pat: None,
        span: sp,
    };
    let tup_se = a.tuple([a.int_ty, a.str_ty, a.int_ty]);
    let tup1 = a.tuple([a.int_ty]);
    let u_se = a.union([tup_se, tup1]);
    assert!(
        tbl.resolve_pat_slot_plan(&a, PatId(1), se, &[pf_pos], u_se)
            .is_some()
    );
    assert!(
        tbl.resolve_pat_slot_plan(&a, PatId(2), se, &[pf_pos, pf_pos], a.any)
            .is_none()
    );
    let plan2 = AtomFieldSlotPlan {
        total_arity: 2,
        field_slots: vec![0, 1],
    };
    let (int_ty, any_ty) = (a.int_ty, a.any);
    assert_eq!(
        project_atom_field_ty(&mut a, int_ty, fb, 9, Some(&plan2)),
        any_ty
    );
    assert!(
        build_atom_slot_pat_payload(
            &mut pa,
            vec![],
            AtomFieldSlotPlan {
                total_arity: 0,
                field_slots: vec![],
            },
        )
        .is_none()
    );
    assert!(
        build_atom_slot_pat_payload(
            &mut pa,
            vec![],
            AtomFieldSlotPlan {
                total_arity: 1,
                field_slots: vec![0],
            },
        )
        .is_some()
    );
    let _ = inspect_payload_shape(&a, a.never, &[pfa]);
    let s1 = PayloadShape {
        is_any: false,
        tuple_arities: vec![1],
        has_non_tuple: false,
        has_record: false,
    };
    let s0 = PayloadShape {
        is_any: false,
        tuple_arities: vec![],
        has_non_tuple: false,
        has_record: false,
    };
    assert_eq!(
        (
            compatibility_rank(1, 1, &s1),
            compatibility_rank(1, 1, &s0),
            compatibility_rank(0, 0, &s0),
        ),
        (Some(3), Some(1), None)
    );
    assert!(!pat_has_named_atom_fields(&AstArena::new(), PatId(99)));

    // Cover `keypath_check` defensive missing-ExprId / non-ReadFacet / None-facet / `Expr::ReadFacet(missing)` edges.
    let mut kast = AstArena::new();
    let origin_sym = i.intern("origin");
    let rf_missing = kast.alloc_expr(
        zed_syntax::ast::Expr::ReadFacet {
            receiver: ExprId(999),
            facet: origin_sym,
        },
        sp,
    );
    let empty_res = resolve_unit(&kast, &[], &i, &PreludeConfig::default());
    let mut kenv = TypeEnv::new(&empty_res, &mut i);
    let extra_sym = i.intern("extra");
    let int_t = kenv.arena.int_ty;
    let extra_rec = kenv.arena.record([(extra_sym, int_t)]);
    let orig_t = kenv.remaps.wire.origin_ty;
    let inter_orig = kenv.arena.inter([orig_t, extra_rec]);
    assert!(crate::keypath_check::is_origin_ty(&mut kenv, inter_orig));
    let kinputs = crate::infer::CheckInputs {
        ast: &kast,
        resolved: &empty_res,
        interner: &i,
        source: None,
    };
    assert!(
        crate::keypath_check::try_check_origin_field(
            &mut kenv,
            &kinputs,
            ExprId(999),
            extra_sym,
            orig_t,
            sp,
        )
        .is_none()
    );
    assert!(
        crate::keypath_check::try_check_keypath_read_facet(
            &mut kenv,
            &kinputs,
            ExprId(999),
            orig_t,
            None,
        )
        .is_none()
    );
    assert!(
        crate::keypath_check::try_check_keypath_read_facet(
            &mut kenv,
            &kinputs,
            ExprId(999),
            orig_t,
            Some(origin_sym),
        )
        .is_none()
    );
    assert!(
        crate::keypath_check::try_check_keypath_read_facet(
            &mut kenv,
            &kinputs,
            rf_missing,
            orig_t,
            Some(origin_sym),
        )
        .is_some()
    );
    crate::keypath_check::propagate_def_level_names(
        &mut kenv,
        &kinputs,
        zed_resolve::DefId(0),
        ExprId(999),
    );
}
