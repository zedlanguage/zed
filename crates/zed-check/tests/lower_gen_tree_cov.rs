//! Regression and coverage tests for `zed_check::elab::lower_gen_tree`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::lower_gen_unit_to_zir;
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_zir::{NodeKind, PrimOp, ZirModule, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn elaborate_ok(src: &str) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        !typed.diags.has_errors(),
        "check: {:?}",
        typed.diags.as_slice()
    );
    let lowered = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok(lowered.module)
}

#[test]
fn step_local_tuple_proj_uses_base_ty_and_covers_guard_and_direct_else() -> TestRes {
    let src = r#"
step_pair(p: int[0..=100], f: bool) -> (int[0..=101], bool) = (p + 1, !f);

main(limit: int[0..=50]) -> int {
  r1 = loop {
    initial .p: int[0..=100] = 0;
    initial .b: bool = false;
    while p < limit;
    (np, nb) = step_pair(p, b);
    p' = if np <= 100 then np else 100;
    b' = nb;
  };
  r2 = loop i {
    initial .acc = 0;
    initial .other = 0;
    initial .third = 0;
    while i < limit;
    match i {
      v where v > 20 -> { other' = other + 1; },
      v where v > 5 -> { acc' = acc + v; },
      _ -> { other' = other + 2; },
    };
    if i < 10 { third' = third + 3; } else { break; };
  }.acc;
  r2 + (if r1.p > 0 then 1 else 0)
}
"#;
    let zir = elaborate_ok(src)?;
    let mut saw_bool_tuple_get = false;
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Prim(PrimOp::TupleGet(1))) {
            for &ovid in zir.node_outputs(nid).unwrap_or(&[]) {
                let fact = zir.edge_fact(ovid).ok_or("missing TupleGet(1) edge fact")?;
                assert_eq!(
                    fact.ty,
                    ZirType::Bool,
                    "in-loop TupleGet(1) must use base_ty Bool (not result_ty union with #outOfBounds)"
                );
                saw_bool_tuple_get = true;
            }
        }
    }
    assert!(saw_bool_tuple_get, "expected TupleGet(1) in elaborated ZIR");
    Ok(())
}

#[test]
fn covers_primed_buf_slots_and_indexed_step_local() -> TestRes {
    let src = r#"
main(limit: int[1..=20]) -> int {
  r = loop i {
    initial .acc = 0;
    while i < limit;
    if i == 15 { break; };
    f[k in 0..<3] = k + i;
    acc' = acc + f[1];
    if acc' == 999 { break; };
    .seen = acc';
    until acc' > 50;
  };
  r.acc
}
"#;
    let zir = elaborate_ok(src)?;
    assert!(!zir.funcs.is_empty());
    Ok(())
}
