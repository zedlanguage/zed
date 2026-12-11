//! Unit tests covering all `@fuel` `Theta`-loop lowering paths in `patch_fuel`
//! and `patch_splice_fuel` (ranked/unranked `Map.patch`, checked/unchecked
//! `Array.patch`, ranked/unranked/`array_edits` checked/unchecked `Array.splice`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp, validate_module};

use crate::check_module_source;
use crate::elab::elaborate_unit_checked;

fn elaborate_ok(src: &str) -> zed_zir::ZirModule {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "type errors: {:?}",
        typed.diags.as_slice()
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate_unit_checked");
    validate_module(&elab.module).expect("validate_module");
    elab.module
}

#[test]
fn fueled_map_array_patch_and_splice_emit_valid_theta_loops_all_variants() {
    let src = r#"
@fuel(20) fueled_map_unranked() -> int | #fuelExhausted = {
    m = Map((1, 10), (2, 20)).patch({ 1 -> #set(100), 2 -> #update((v: int) -> v + 1), 3 -> #insert(30), 4 -> #delete });
    m[1] else #notFound -> 0 else #exists -> -1 else #missing -> -2
};

@fuel(20) fueled_map_ranked() -> int | #fuelExhausted = {
    m = Map((1, 10)).patch({ 1 -> { 0 -> #update((v: int) -> v + 5), 1 -> #set(99) } });
    m[1] else #notFound -> 0 else #missing -> -2
};

@fuel(20) fueled_arr_patch_checked(k: int) -> int | #fuelExhausted = {
    xs: [int] = [10, 20, 30].patch({ k -> #set(77) }) else #outOfBounds -> [0];
    xs[0] else #outOfBounds -> -1
};

@fuel(20) fueled_arr_patch_ranked_unchecked() -> int | #fuelExhausted = {
    xs: [int] = [10, 20].patch({ 0 -> { 0 -> #update((v: int) -> v + 1), 1 -> #set(55) } });
    xs[0] else #outOfBounds -> -1
};

@fuel(20) fueled_arr_patch_unchecked_const() -> int | #fuelExhausted = {
    xs: [int] = [10, 20].patch({ 0 -> #set(42) });
    xs[0] else #outOfBounds -> -1
};

@fuel(20) fueled_splice_all_modes(k: int) -> int | #fuelExhausted = {
    a: [int] = [1, 2].splice({ 0 -> #set(10), 1 -> #delete });
    b: [int] = [1, 2].splice({ 0 -> [#insert(9), #update((v: int) -> v + 1)] });
    c: [int] = [1, 2].splice({ k -> { 0 -> #insert(3), 1 -> #set(4) } }) else #outOfBounds -> [0];
    (a[0] else #outOfBounds -> 0) + (b[0] else #outOfBounds -> 0) + (c[0] else #outOfBounds -> 0)
};

main() -> int =
    (fueled_map_unranked() else #fuelExhausted -> 0)
    + (fueled_map_ranked() else #fuelExhausted -> 0)
    + (fueled_arr_patch_checked(0) else #fuelExhausted -> 0)
    + (fueled_arr_patch_ranked_unchecked() else #fuelExhausted -> 0)
    + (fueled_arr_patch_unchecked_const() else #fuelExhausted -> 0)
    + (fueled_splice_all_modes(0) else #fuelExhausted -> 0);
"#;
    let module = elaborate_ok(src);
    let theta_count = module
        .nodes
        .as_slice()
        .iter()
        .filter(|n| matches!(n.kind, NodeKind::Theta { .. }))
        .count();
    let coll_patch_count = module
        .nodes
        .as_slice()
        .iter()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::CollPatch)))
        .count();
    assert!(
        theta_count >= 10,
        "expected fueled patch/splice to lower via Theta loops, got {theta_count}"
    );
    assert_eq!(
        coll_patch_count, 0,
        "fueled patch/splice must not bypass Theta fuel checks via CollPatch"
    );

    // Non-fueled `.splice` across ranked, array_edits, checked, and unchecked modes must
    // continue lowering directly via `O(|Delta| log n)` `PrimOp::CollPatch`, alongside
    // `@memoized` and `@cryptosafe` declaration metadata lowering.
    let non_fueled_src = r#"
@memoized memo_inc(x: int) -> int = x + 1;
@cryptosafe cs_inc(x: int) -> int = x + 1;
nf_splice(k: int) -> int = {
    a: [int] = [1, 2].splice({ 0 -> #set(10), 1 -> #delete });
    b: [int] = [1, 2].splice({ 0 -> [#insert(9), #update((v: int) -> v + 1)] });
    c: [int] = [1, 2].splice({ k -> { 0 -> #insert(3), 1 -> #set(4) } }) else #outOfBounds -> [0];
    memo_inc(0) + cs_inc(0) + (a[0] else #outOfBounds -> 0) + (b[0] else #outOfBounds -> 0) + (c[0] else #outOfBounds -> 0)
};
main() -> int = nf_splice(0);
"#;
    let nf_mod = elaborate_ok(non_fueled_src);
    let nf_coll_patch = nf_mod
        .nodes
        .as_slice()
        .iter()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::CollPatch)))
        .count();
    assert_eq!(nf_coll_patch, 3);

    // Implicit-exit0 `main(m: MainArgs) { ... }` exercises `implicit_exit0` decl/body lowering paths.
    let _exit0_mod = elaborate_ok("main(m: MainArgs) { m.stdout <- \"ok\"; }\n");
}
