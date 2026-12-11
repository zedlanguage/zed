//! Regression test for `elab_nested_loop_carry.md`: partial `if ... else if ...`
//! (no trailing `else`) inside a `loop` assigning different subsets of primed
//! carry-forward state variables with nested `if ... then ... else ...` using
//! arm-local bindings.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::lower_gen_unit_to_zir;
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const REPRO_DOT: &str = r#"
struct IrFunc { num_blocks: int, block_start: [int], block_len: [int], ops: [int], a0: [int], a1: [int], a2: [int] }
struct CfgSuccs { s0: [int], s1: [int] }
IR_JMP = 10;
IR_BR_IF = 11;
gi(xs: [int], i: int, d: int) -> int = xs[i] else #outOfBounds -> d;
si(xs: [int], i: int, v: int) -> [int] = xs.patch({ i -> #set(v) }) else _ -> xs;
fill_ints(n: int, v: int) -> [int] = for i in 0..<n { v };

cfg_succs(fn: IrFunc) -> CfgSuccs | #invalidIr {
  nb = fn.num_blocks;
  st = loop b {
    initial .s0 = fill_ints(nb, -1);
    initial .s1 = fill_ints(nb, -1);
    initial .ok = true;
    while b < nb && ok;
    tidx = gi(fn.block_start, b, 0) + gi(fn.block_len, b, 0) - 1;
    op = gi(fn.ops, tidx, -1);
    if op == IR_JMP {
      t = gi(fn.a0, tidx, -1);
      ok' = t >= 0 && t < nb;
      s0' = if t >= 0 && t < nb then si(s0, b, t) else s0;
    } else if op == IR_BR_IF {
      tb0 = gi(fn.a1, tidx, -1);
      tb1 = gi(fn.a2, tidx, -1);
      valid = tb0 >= 0 && tb0 < nb && tb1 >= 0 && tb1 < nb;
      ok' = valid;
      s0' = if valid then si(s0, b, tb0) else s0;
      s1' = if valid then si(s1, b, if tb1 == tb0 then -1 else tb1) else s1;
    };
  };
  if st.ok then CfgSuccs(s0: st.s0, s1: st.s1) else #invalidIr
}

main() -> int {
  f = IrFunc(
    num_blocks: 3,
    block_start: [0, 1, 2],
    block_len: [1, 1, 1],
    ops: [IR_JMP, IR_BR_IF, 0],
    a0: [1, 0, 0],
    a1: [0, 2, 0],
    a2: [0, 0, 0],
  );
  match cfg_succs(f) {
    #invalidIr -> -1,
    c -> gi(c.s0, 0, -9) * 100 + gi(c.s0, 1, -9) * 10 + gi(c.s1, 1, -9),
  }
}
"#;

#[test]
fn elab_partial_else_if_loop_carry_validates_zir() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), REPRO_DOT, &mut interner, SyntaxMode::DotAssign);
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
    assert!(!lowered.module.funcs.is_empty());
    Ok(())
}
