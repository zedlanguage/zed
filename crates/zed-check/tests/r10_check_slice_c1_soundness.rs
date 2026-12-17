//! Adversarial soundness and coverage closure tests for `zed-check` Slice C1
//! Group A: `facet_wire::user_eval`, `codec`, `rec`, `rec_fold`, `introspect`,
//! `arrow_names`, `typed_holes`, and `join`.

#![forbid(unsafe_code)]

use zed_check::arrow_names::{
    finish_staged_bind_arrow_shape, propagate_staged_if_shape, seed_staged_decl_shapes,
    set_expected_bind_ast_shape, verify_staged_fn_ret_shape,
};
use zed_check::codec::{CodecErrorMask, check_staged_port_views};
use zed_check::env::TypeEnv;
use zed_check::typed_holes::{E_TYPED_HOLE, TypedHoleKind};
use zed_check::{
    CheckConfig, CheckInputs, E_HALF_NAMED_ARROW, ZirView, check_module_source,
    check_module_source_with_config, check_unit, elaborate_module_source,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{ArrowParam, AstArena, BindTarget, Decl, Expr, ExprId, Type as AstType};
use zed_syntax::parse_module;
use zed_zir::{
    ForkMode, FuncDef, IdSpan, JoinMode, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
    ZirModule,
};

fn check_src(src: &str) -> (zed_syntax::ParseOutput, zed_check::TypedUnit, Interner) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, typed, interner)
}

#[test]
fn user_eval_deep_nesting_and_match_guard_error_fail_closed() {
    let deep_not = format!("{}true", "!".repeat(265));
    let src_expr = format!(
        "f: Facet(int, int) = Facet(\n\
            kind: #evidence,\n\
            lattice: flat([#a], top: #t),\n\
            holds: (e, x) -> match e {{ #a -> {deep_not}, _ -> true }},\n\
        );\n"
    );
    let (p1, t1, _i1) = check_src(&src_expr);
    assert!(p1.errors.is_empty(), "parse errors: {:?}", p1.errors);
    assert!(
        t1.diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("depth limit")),
        "expected depth limit diagnostic, got {:?}",
        t1.diags
    );

    let src_match = "\
f1: Facet(int, int) = Facet(
    kind: #evidence,
    lattice: flat([#a], top: #t),
    holds: (e, x) -> match x {
        n where n + 1 -> true,
        _ -> false,
    },
);
f2: Facet(int, int) = Facet(
    kind: #evidence,
    lattice: flat([#a], top: #t),
    holds: (e, x) -> match x {
        n where n div 0 == 0 -> true,
        _ -> false,
    },
);
f3: Facet(int, int) = Facet(
    kind: #evidence,
    lattice: flat([#a], top: #t),
    holds: (e, x) -> match (x, e) {
        (k, \"bad\") -> true,
        _ -> false,
    },
);
";
    let (p2, t2, _i2) = check_src(src_match);
    assert!(p2.errors.is_empty(), "parse errors: {:?}", p2.errors);
    assert!(
        t2.diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("guard must be a bool")),
        "expected non-bool guard diagnostic, got {:?}",
        t2.diags
    );
    assert!(t2.diags.len() >= 3);
}

#[test]
fn codec_staged_port_views_and_syntax_error_atom() {
    let mut interner = Interner::new();
    let mut syms = Vec::new();
    let mask = CodecErrorMask::BAD_ENCODING
        .union(CodecErrorMask::SYNTAX_ERROR)
        .union(CodecErrorMask::PARSE_ERROR);
    mask.push_syms(&mut interner, &mut syms);
    let names: Vec<&str> = syms.iter().filter_map(|&s| interner.resolve(s)).collect();
    assert!(names.contains(&"badEncoding"));
    assert!(names.contains(&"syntaxError"));
    assert!(names.contains(&"parseError"));

    let src = "x: int = 1;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    check_staged_port_views(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
    );
}

#[test]
fn rec_selected_pun_queries_and_typed_struct_fields() {
    let src = "\
type Node = { val: int, next: Node | #nil };
struct Tree { val: int, left: Tree | #leaf, right: Tree | #leaf }
mk(val: int, next: Node | #nil) -> Node = { val: val, next: next };
wrap(val: int) -> Node = { val:, next: #nil };
call_pun(val: int) -> Node = mk(val:, next: #nil);
sum_tree(t: Tree) -> int =
    t.fold((n: { val: int, left: int | #leaf, right: int | #leaf }) -> n.val);
";
    let (parsed, typed, _interner) = check_src(src);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut saw_call = false;
    let mut saw_rec = false;
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(idx as u32);
        match parsed.arena.expr(eid) {
            Some(Expr::Call { .. }) => {
                let _ = typed.selected_call_arg_pun(eid, 0);
                let _ = typed.selected_call_arg_pun(eid, usize::MAX);
                saw_call = true;
            }
            Some(Expr::Record(_)) => {
                let _ = typed.selected_record_field_pun(eid, 0);
                let _ = typed.selected_record_field_pun(eid, usize::MAX);
                saw_rec = true;
            }
            _ => {}
        }
    }
    assert!(saw_call && saw_rec);
    let fold_src = "\
struct Node { val: int, next: Node | #nil }
type Box(A) = #box(A);
sum_node(n: Node) -> int = n.fold((r: { val: int, next: int | #nil }) -> r.val);
map_box(b: Box(int)) = b.map(A: (x: int) -> x + 1);
";
    let mut i2 = Interner::new();
    let _ = elaborate_module_source(FileId(0), fold_src, &mut i2);
}

#[test]
fn introspect_zir_view_hash_par_fork_and_dag_schedule() {
    let mut interner = Interner::new();
    let mut m = ZirModule::new();
    let r_br0 = RegionId(m.regions.len() as u32);
    m.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let r_br1 = RegionId(m.regions.len() as u32);
    m.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let br_start = m.region_pool.len() as u32;
    m.region_pool.push(r_br0);
    m.region_pool.push(r_br1);
    let branches = IdSpan::new(br_start, 2);

    let r_main = RegionId(m.regions.len() as u32);
    m.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });

    let n_fork = NodeId(m.nodes.len() as u32);
    m.nodes.push(Node {
        kind: NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            branches,
        },
        region: r_main,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    let n_dag = NodeId(m.nodes.len() as u32);
    m.nodes.push(Node {
        kind: NodeKind::DagSchedule {
            fork_mode: ForkMode::Guarded,
            chunks: branches,
            schedule_idx: 0,
        },
        region: r_main,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    if let Some(r) = m.regions.get_mut(r_main) {
        r.nodes.extend([n_fork, n_dag]);
    }
    let fname = interner.intern("par_main");
    m.funcs.push(FuncDef {
        name: fname,
        body: r_main,
        exported: true,
        span: Span::synthetic(),
    });

    let v1 = ZirView::build(&m, &interner, Vec::new());
    let v2 = ZirView::build(&m, &interner, Vec::new());
    assert_eq!(v1.node_digest(n_fork), v2.node_digest(n_fork));
    assert_eq!(v1.node_digest(n_dag), v2.node_digest(n_dag));
    assert_ne!(v1.node_digest(n_fork), v1.node_digest(n_dag));
}

#[test]
fn arrow_names_staged_api_and_half_named_shapes() {
    let mut interner = Interner::new();
    let mut ast = AstArena::new();
    let sp = Span::synthetic();
    let int_sym = interner.intern("int");
    let int_ty = ast.alloc_type(AstType::Name(vec![int_sym]), sp);
    let a_sym = interner.intern("a");
    let half_ty = ast.alloc_type(
        AstType::Arrow {
            params: vec![
                ArrowParam {
                    name: Some(a_sym),
                    ty: int_ty,
                },
                ArrowParam {
                    name: None,
                    ty: int_ty,
                },
            ],
            ret: int_ty,
            partial: false,
        },
        sp,
    );
    let decl = ast.alloc_decl(
        Decl::Signature {
            local: false,
            name: interner.intern("bad_half"),
            ty: half_ty,
        },
        sp,
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&ast, &[decl], &interner, &prelude);
    let typed = check_unit(&ast, &[decl], &resolved, &mut interner, None);
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_HALF_NAMED_ARROW),
        "expected E_HALF_NAMED_ARROW, got {:?}",
        typed.diags
    );

    // Exercise staged arrow-shape hooks directly on a parsed module.
    let src = "\
id_a(x: int) -> int = x;
g: (a: int) -> int = (a: int) -> a;
h: (a: int) -> int = (a: int) -> a + 1;
int.apply_named(self, f: (a: int) -> int) -> int = f(a: self);
type Alias = int;
pick(flag: bool) -> ((a: int) -> int) = if flag { g } else { h };
pick_inf(flag: bool) = if flag { g } else { h };
(pair_a, pair_b) = (g, h);
rec_arrow: { f: (a: int) -> int } = { f: g };
tup_arrow: ((a: int) -> int, int) = (g, 1);
dup_arrow: (a: int, a: int) -> int = (a: int, b: int) -> a + b;
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved2 = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved2, &mut interner);

    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved2,
        interner: &interner,
        source: Some(src),
    };
    for (idx, &d) in parsed.top_decls.iter().enumerate() {
        let def_id = DefId(idx as u32);
        if let Some(decl_node) = parsed.arena.decl(d) {
            seed_staged_decl_shapes(&mut env, decl_node, def_id);
            if let Decl::Bind {
                targets, ty, value, ..
            } = decl_node
            {
                set_expected_bind_ast_shape(&mut env, *ty, *value);
                finish_staged_bind_arrow_shape(
                    &mut env,
                    &inputs,
                    targets,
                    Some(def_id),
                    *ty,
                    *value,
                    sp,
                    Some(sp),
                );
                finish_staged_bind_arrow_shape(
                    &mut env, &inputs, targets, None, *ty, *value, sp, None,
                );
            }
            if let Decl::Function { body, ret_ty, .. } = decl_node {
                verify_staged_fn_ret_shape(
                    &mut env,
                    &inputs,
                    Some(def_id),
                    *body,
                    ret_ty.is_some(),
                    Some(sp),
                );
            }
        }
    }
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(idx as u32);
        if let Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) = parsed.arena.expr(eid)
        {
            propagate_staged_if_shape(
                &mut env,
                &inputs,
                eid,
                *then_branch,
                *else_branch,
                &[eid],
                None,
            );
            propagate_staged_if_shape(
                &mut env,
                &inputs,
                eid,
                *then_branch,
                *else_branch,
                &[],
                Some(true),
            );
        }
    }
    let _ = BindTarget::Wild;
    let _ = check_src(src);
}

#[test]
fn typed_holes_all_literal_repairs_and_candidate_rankings() {
    assert_eq!(TypedHoleKind::Expr.as_str(), "expr");
    assert_eq!(TypedHoleKind::Type.as_str(), "type");

    let src = "\
top_val: int = 10;
multi_val: int | Utf8String = 5;
h_bool(x: int) -> bool = ?;
h_true() -> true = ?;
h_f64(x: int) -> f64 = ?;
h_f32(x: int) -> f32 = ?;
h_rat(x: int) -> rat = ?;
h_str(x: int) -> Utf8String = ?;
h_unit() -> () = ?;
h_arr() -> [int] = ?;
h_atom() -> #ok = ?;
h_rng() -> int[3..=10] = ?;
h_hi() -> int[-10..=-5] = ?;
h_rec() -> { a: int } = ?;
h_int(x: int, y: int) -> int = ?;
t_rec: ? = { a: 1 };
t_even(x: int) -> ? = x * 2;
t_bool: ? = true;
t_f64: ? = 1.5;
t_f32: ? = 1.5f32;
t_rat: ? = 1r;
t_str: ? = \"hi\";
t_unit: ? = ();
local_holes(x: int) -> int = {
    lr: ? = { a: 1 };
    le: ? = x * 2;
    lb: ? = true;
    lf64: ? = 1.5;
    lf32: ? = 1.5f32;
    lrat: ? = 1r;
    lstr: ? = \"hi\";
    li: ? = x + 1;
    li + lr.a + le
};
";
    let mut interner = Interner::new();
    let cfg = CheckConfig::default();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, cfg);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let hole_count = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_TYPED_HOLE)
        .count();
    assert!(
        hole_count >= 12,
        "expected >= 12 typed hole diagnostics, got {hole_count}"
    );
    let src_many = "\
__zed_hidden: int = 0;
ov(x: int) -> int = x;
ov(x: Utf8String) -> Utf8String = x;
main() -> int = ?;
a1: int = 1; a2: int = 2; a3: int = 3; a4: int = 4; a5: int = 5;
a6: int = 6; a7: int = 7; a8: int = 8; a9: int = 9; a10: int = 10;
h_false() -> false = ?;
h_many(p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int, p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int, p16: int, p17: int) -> int = ?;
";
    let mut i_none = Interner::new();
    let p_none = parse_module(FileId(0), src_many, &mut i_none);
    let pre = standard_prelude_with_collections(&mut i_none);
    let r_none = resolve_unit(&p_none.arena, &p_none.top_decls, &i_none, &pre);
    let _ = check_unit(
        &p_none.arena,
        &p_none.top_decls,
        &r_none,
        &mut i_none,
        Some("x"),
    );
    let t_none = check_unit(&p_none.arena, &p_none.top_decls, &r_none, &mut i_none, None);
    assert!(
        t_none
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPED_HOLE)
    );
    let mut ast_syn = AstArena::new();
    let sp = Span::synthetic();
    let int_t = ast_syn.alloc_type(AstType::Name(vec![i_none.intern("int")]), sp);
    let hole_e = ast_syn.alloc_expr(Expr::Hole, sp);
    let bd = ast_syn.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(i_none.intern("sh"))],
            ty: Some(int_t),
            value: hole_e,
        },
        sp,
    );
    let rsyn = resolve_unit(&ast_syn, &[bd], &i_none, &pre);
    let tsyn = check_unit(&ast_syn, &[bd], &rsyn, &mut i_none, Some(""));
    assert!(tsyn.diags.as_slice().iter().any(|d| d.code == E_TYPED_HOLE));
}
