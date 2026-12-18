//! Unit and elaboration tests for Bug 1 (UFCS non-shadowing of built-in `.inv`
//! and collection fields) and Bug 2 (`BiMap` `K <-> V` ZIR + `zed-kernel`
//! lowering, `.inv.inv` involution, static swapped `MapMake`, and methods).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::{ElaboratedUnit, elaborate_module_source};

type TestRes = Result<(), Box<dyn Error>>;
use zed_intern::Interner;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp};

fn elab_clean(src: &str) -> Result<(Interner, ElaboratedUnit), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(
        !typed.diags.has_errors(),
        "unexpected check errors: {:#?}",
        typed.diags
    );
    Ok((interner, elab))
}

fn count_zir_map_inverse(elab: &ElaboratedUnit) -> usize {
    elab.module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapInverse)))
        .count()
}

fn count_kernel_map_inverse(elab: &ElaboratedUnit) -> usize {
    (0..elab.kernel.arena.len())
        .filter(|&i| {
            matches!(
                elab.kernel.arena.get(TermId(u32::try_from(i).unwrap_or(0))),
                Some(Term::Prim {
                    prim: Prim::MapInverse,
                    ..
                })
            )
        })
        .count()
}

#[test]
fn ufcs_unrelated_user_inv_does_not_shadow_bimap_and_matching_ufcs_wins() -> TestRes {
    let src = r#"
struct Boxed { v: int }
inv(b: Boxed) -> int = b.v + 1;
inv(b: Boxed, bias: int = 10) -> int = b.v + bias;
len(b: Boxed, extra: int) -> int = b.v + extra;

OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3 };

check_bimap_inv(code: 1 | 2 | 3) -> #add | #sub | #mul = OPS.inv[code];
check_box_ufcs(b: Boxed) -> int = b.inv;
check_arr_len(xs: [int]) -> int = xs.len;

main() -> int {
  op = check_bimap_inv(2);
  v = match op { #add -> 10, #sub -> 20, #mul -> 30 };
  v + check_box_ufcs(Boxed(v: 5)) + check_arr_len([1, 2, 3])
}
"#;
    let (mut interner, elab) = elab_clean(src)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing entry value")?;
    assert_eq!(val, Value::Int(29.into()));
    Ok(())
}

#[test]
fn ufcs_active_fn_self_name_does_not_block_bimap_inv() -> TestRes {
    let src = r#"
OPS = { #a <-> 10, #b <-> 20 };
inv(x: 10 | 20) -> #a | #b = OPS.inv[x];
main() -> int = match inv(20) { #a -> 1, #b -> 2 };
"#;
    let (mut interner, elab) = elab_clean(src)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing entry value")?;
    assert_eq!(val, Value::Int(2.into()));
    Ok(())
}

#[test]
fn static_bimap_inv_folds_to_swapped_map_make_and_even_inv_is_identity() -> TestRes {
    let src = r#"
OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3 };

decode_top(code: 1 | 2 | 3) -> #add | #sub | #mul = OPS.inv[code];
decode_lit(code: 1 | 2) -> #a | #b = ({ #a <-> 1, #b <-> 2 }).inv[code];
double_inv(op: #add | #sub | #mul) -> 1 | 2 | 3 = OPS.inv.inv[op];

main() -> int {
  a = match decode_top(3) { #add -> 1, #sub -> 2, #mul -> 3 };
  b = match decode_lit(1) { #a -> 10, #b -> 20 };
  a + b + double_inv(#sub)
}
"#;
    let (mut interner, elab) = elab_clean(src)?;
    assert_eq!(
        count_zir_map_inverse(&elab),
        0,
        "static BiMap .inv and .inv.inv must not emit runtime PrimOp::MapInverse"
    );
    assert_eq!(
        count_kernel_map_inverse(&elab),
        0,
        "static BiMap .inv and .inv.inv must not emit runtime Prim::MapInverse"
    );
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing entry value")?;
    assert_eq!(val, Value::Int(15.into()));
    Ok(())
}

#[test]
fn dynamic_bimap_inv_emits_single_inverse_and_collapses_triple_and_double() -> TestRes {
    let src = r#"
dyn_inv(x: int, y: int) -> #a | #b | #notFound = {
  m = { #a <-> x, #b <-> y };
  m.inv[x]
};
dyn_double_inv(x: int, y: int) -> int | #notFound = {
  m = { #a <-> x, #b <-> y };
  m.inv.inv[#a]
};
dyn_triple_inv(x: int, y: int) -> #a | #b | #notFound = {
  m = { #a <-> x, #b <-> y };
  m.inv.inv.inv[y]
};
main() -> int {
  a = match dyn_inv(10, 20) { #a -> 1, #b -> 2, #notFound -> 0 };
  b = dyn_double_inv(10, 20) else #notFound -> 0;
  c = match dyn_triple_inv(10, 20) { #a -> 100, #b -> 200, #notFound -> 0 };
  a + b + c
}
"#;
    let (mut interner, elab) = elab_clean(src)?;
    assert_eq!(
        count_zir_map_inverse(&elab),
        2,
        "expected 2 PrimOp::MapInverse (1 for dyn_inv, 0 for dyn_double_inv, 1 for dyn_triple_inv)"
    );
    assert_eq!(
        count_kernel_map_inverse(&elab),
        2,
        "expected 2 Prim::MapInverse in kernel lowering"
    );
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing entry value")?;
    assert_eq!(val, Value::Int(211.into()));
    Ok(())
}

#[test]
fn bimap_methods_subtyping_and_atom_union_inv_typecheck_and_lower() -> TestRes {
    let src = r#"
OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3 };

take_morphism(m: Map(#add | #sub | #mul, 1 | 2 | 3)) -> 1 | 2 | 3 | #notFound = m[#add];

maybe_bimap(ok: bool) -> ((#a | #b) <-> (1 | 2)) | #empty =
  if ok then { #a <-> 1, #b <-> 2 } else #empty;

use_all(ok: bool) -> int = {
  c1 = if OPS.contains(#add) then 1 else 0;
  c2 = if OPS.inv.contains(2) then 1 else 0;
  c3 = take_morphism(OPS) else #notFound -> 0;
  c4 = OPS.len + OPS.count + OPS.keys.len + OPS.values.len;
  mb = maybe_bimap(ok);
  c5 = match mb.inv { #empty -> 0, inv_m -> inv_m.len };
  c1 + c2 + c3 + c4 + c5
};

main() -> int = use_all(true) + use_all(false);
"#;
    let (mut interner, elab) = elab_clean(src)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing entry value")?;
    // use_all(true) = 1+1+1+12+2 = 17; use_all(false) = 1+1+1+12+0 = 15; sum = 32
    assert_eq!(val, Value::Int(32.into()));
    Ok(())
}

#[test]
fn bimap_annotated_union_and_coll_edge_coverage() -> TestRes {
    let src = r#"
make_top(x: int) = { #a <-> x, #b <-> x + 1 };
DYN_TOP = make_top(10);

ann_bimap() -> int {
  m = { (@note #a) <-> (@note 1), #b <-> 2 };
  inv_m = (@note m).inv;
  inv_lit = (@note { #a <-> 1, #b <-> 2 }).inv;
  a = match inv_m[1] { #a -> 1, #b -> 2 };
  c = match inv_lit[2] { #a -> 1, #b -> 2 };
  b = match DYN_TOP.inv[10] { #a -> 10, #b -> 20, #notFound -> 0 };
  a + b + c
}

union_coll_len(flag: bool) -> int {
  xs: [int] | [Utf8String] = if flag then [1, 2] else ["a", "b", "c"];
  ok = if "abc".isEmpty() then 0 else 1;
  xs.len() + xs.count() + ok
}

set_and_range_summary(xs: [int], fs: [f64], rs: [rat], y: int) -> (int, f64, rat) {
  s: Set(int) = { 1, 2, 3 };
  e: Set(int) = {};
  si: int = xs.rangeSummary(0..=1);
  sf: f64 = fs.rangeSummary(0..=1);
  sr: rat = rs.rangeSummary(0, 1);
  fallible = Seq(1, 1 div y);
  sd: int = fallible.rangeSummary(0, 2) else #divByZero -> 0;
  (s.len + e.len + si + sd, sf, sr)
}

main() -> int = ann_bimap() + union_coll_len(true);
"#;
    let (_interner, _elab) = elab_clean(src)?;

    let err_src = r#"
bad_str_arg() -> bool = "abc".startsWith(123);
bad_str_arity() -> bool = "abc".startsWith();
bad_union(x: ((#a <-> 1) | int)) -> int = x.inv;
"#;
    let mut interner2 = Interner::new();
    let (_p2, _r2, typed2) = zed_check::check_module_source(FileId(1), err_src, &mut interner2);
    assert!(typed2.diags.has_errors(), "expected type errors");
    Ok(())
}
