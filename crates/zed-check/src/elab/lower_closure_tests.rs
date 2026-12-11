use super::*;
use crate::check_module_source;
use crate::elab::build_binder_index;
use zed_intern::Interner;
use zed_span::FileId;

#[test]
fn capture_analysis_handles_nested_default_param_and_missing_ids() {
    let mut interner = Interner::new();
    let src = "host(cap: int, x: int) -> int = { local f = (a: int) -> { local g = (y: int = cap) -> y + a; g(x) }; f(1) };\n";
    let (p, r, _t) = check_module_source(FileId(0), src, &mut interner);
    let binder_defs = build_binder_index(&r);
    let inputs = CaptureInputs {
        ast: &p.arena,
        resolved: &r,
        binder_defs: &binder_defs,
        outer_locals: &FastHashMap::default(),
        outer_scope_syms: &FastHashMap::default(),
        has_this: false,
    };
    let mut scratch = CaptureScratch::with_defs(r.defs.len());
    let cap = compute_lambda_captures(&inputs, &[], ExprId(999_999), &mut scratch);
    assert!(cap.free_defs.is_empty());
    assert!(!cap.captures_this);
    let mut i2 = Interner::new();
    assert!(crate::elaborate_module_source(FileId(0), src, &mut i2).is_ok());
}

fn collect_param_env(r: &ResolvedUnit) -> (FastHashMap<DefId, ValueId>, FastHashMap<SymId, DefId>) {
    let (mut locals, mut syms) = (FastHashMap::default(), FastHashMap::default());
    for (did, def) in r.defs.iter_enumerated() {
        if matches!(def.kind, zed_resolve::DefKind::Param) {
            locals.insert(did, ValueId(0));
            syms.insert(def.name, did);
        }
    }
    (locals, syms)
}

#[test]
fn closure_walk_handles_missing_ids_and_captures_generation_constructs() {
    let mut interner = Interner::new();
    let src = "type Unused = int;\n\
f(xs: [int], r: { a: int }, c1: int, c2: int, c3: int, c4: int, c5: int, c6: int) -> int = {\n\
    local g = () -> { ; @checked k_annot = c1; local k = 1; h(z: int) -> int = k + z;\n\
        _ = match r { { a } -> a }; _ = match xs { [x, y] -> x + y, [hd, ...tl] -> hd + tl.len(), _ -> 0 };\n\
        local w = loop t { initial x: int = c1; initial w::frames[c2].x = 0; initial a[c3] = 0;\n\
            x' = x + t; a[c4] <- x; x*.bump(c5);\n\
            local loc_arr[j in 0..<c6] = loc_arr[j - 1] + j with loc_arr[-1] = c1; until x' > 10; };\n\
        _ = w::frames with bound(c5); h(1) }; g() };\n";
    let (p, r, _t) = check_module_source(FileId(0), src, &mut interner);
    let binder_defs = build_binder_index(&r);
    let (outer_locals, outer_scope_syms) = collect_param_env(&r);
    let inputs = CaptureInputs {
        ast: &p.arena,
        resolved: &r,
        binder_defs: &binder_defs,
        outer_locals: &outer_locals,
        outer_scope_syms: &outer_scope_syms,
        has_this: false,
    };
    let mut scratch = CaptureScratch::with_defs(r.defs.len());
    let mut bound = Vec::new();
    bind_lambda_params(&inputs, ExprId(999_999), &mut bound, &mut scratch);
    bind_decl_params(&inputs, DeclId(999_999), &mut bound, &mut scratch);
    bind_stmt_targets(&inputs, StmtId(999_999), &mut bound, &mut scratch);
    bind_decl_targets(&inputs, DeclId(999_999), &mut bound, &mut scratch);
    visit_stmt(&inputs, StmtId(999_999), &mut bound, &mut scratch);
    visit_pat(&inputs, PatId(999_999), &mut bound, &mut scratch);
    assert!(bound.is_empty());
    let body = (0..p.arena.expr_count())
        .find_map(|i| match p.arena.expr(ExprId(i as u32)) {
            Some(Expr::Lambda { body, .. }) => Some(*body),
            _ => None,
        })
        .expect("lambda body");
    let cap = compute_lambda_captures(&inputs, &[], body, &mut scratch);
    let captured: Vec<&str> = cap
        .free_defs
        .iter()
        .filter_map(|d| r.def(*d).and_then(|i| interner.resolve(i.name)))
        .collect();
    for expected in ["c1", "c2", "c3", "c4", "c5", "c6"] {
        assert!(captured.contains(&expected), "missing `{expected}`");
    }
}
