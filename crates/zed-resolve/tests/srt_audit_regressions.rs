//! Adversarial regression tests for `crates/zed-resolve`:
//! - Bug #2: `Expr::MutMethodCall` must set `allow_method = true` in `grants_scan`
//!   so user-defined `#dkMethod` definitions shadow builtin capability names.
//! - Bug #3: `Work::PropagateCall` must NOT propagate `Expr::MutMethodCall` inner
//!   method resolution onto an outer `Expr::Call` (`obj*.take_fn()(arg)`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::StringInterner;
use zed_resolve::{
    GrantPolicy, PreludeConfig, UnitGrantInput, UnitGraph, WorkspaceUnitInput,
    check_package_grants, resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn prelude_standard(interner: &mut StringInterner) -> PreludeConfig {
    PreludeConfig::standard(interner)
}

#[test]
fn mut_method_call_user_method_shadows_builtin_capability() -> TestRes {
    let dep_src = r#"
struct Counter { v: int }
Counter.run(self, delta: int) -> Counter = Counter(v: self.v + delta);
go() -> int {
  c = Counter(v: 0);
  c*.run(1);
  0
}
"#;
    let root_src = "import dep;\nmain() -> int = dep.go();\n";

    let mut interner = StringInterner::new();
    let dep_p = parse_module(FileId(0), dep_src, &mut interner);
    assert!(dep_p.errors.is_empty(), "dep errors: {:?}", dep_p.errors);
    let root_p = parse_module(FileId(1), root_src, &mut interner);
    assert!(root_p.errors.is_empty(), "root errors: {:?}", root_p.errors);

    let mut graph = UnitGraph::new();
    let u_dep = graph.add_unit(vec![interner.intern("dep")]);
    let u_root = graph.add_unit(vec![interner.intern("main")]);
    let prelude = prelude_standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: u_dep,
                arena: &dep_p.arena,
                top_decls: &dep_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: u_root,
                arena: &root_p.arena,
                top_decls: &root_p.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    let dep_path = vec!["dep".to_owned()];
    let root_path = vec!["main".to_owned()];
    let inputs = [
        UnitGrantInput {
            unit: u_dep,
            path: &dep_path,
            arena: &dep_p.arena,
            top_decls: &dep_p.top_decls,
            package_id: 1,
            own_manifest: None,
            is_dependency: true,
            is_prelude: false,
        },
        UnitGrantInput {
            unit: u_root,
            path: &root_path,
            arena: &root_p.arena,
            top_decls: &root_p.top_decls,
            package_id: 0,
            own_manifest: None,
            is_dependency: false,
            is_prelude: false,
        },
    ];
    let violations = check_package_grants(
        u_root,
        None,
        GrantPolicy::DependenciesOnly,
        &graph,
        &ws,
        &inputs,
        &interner,
    );
    assert!(
        violations.is_empty(),
        "user method Counter.run invoked via `*.` must shadow builtin `run` capability, got: {violations:?}"
    );
    Ok(())
}

#[test]
fn propagate_call_does_not_copy_mut_method_call_resolution_to_outer_call() -> TestRes {
    let src = r#"
struct Maker { x: int }
Maker.take_fn(self) -> int -> int = (y: int) -> y + self.x;
main() -> int {
  m = Maker(x: 1);
  m*.take_fn()(2)
}
"#;
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let mut graph = UnitGraph::new();
    let u = graph.add_unit(vec![interner.intern("main")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[WorkspaceUnitInput {
            unit: u,
            arena: &parsed.arena,
            top_decls: &parsed.top_decls,
        }],
        &interner,
        &prelude,
    );
    let ures = ws.units.get(u).ok_or("missing unit resolution for main")?;

    let mut checked_outer = false;
    let mut idx = 0u32;
    while let Some(expr) = parsed.arena.expr(ExprId(idx)) {
        if let Expr::Call { callee, .. } = expr
            && matches!(parsed.arena.expr(*callee), Some(Expr::MutMethodCall { .. }))
        {
            let call_id = ExprId(idx);
            assert!(
                ures.expr_resolution(call_id).is_none(),
                "outer call on MutMethodCall result must not inherit inner method resolution"
            );
            checked_outer = true;
        }
        idx += 1;
    }
    assert!(
        checked_outer,
        "expected outer Call over MutMethodCall callee"
    );
    Ok(())
}
