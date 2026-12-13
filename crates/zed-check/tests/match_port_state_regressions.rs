//! Regression tests for linear port-state threading through `match` arms/guards
//! (`lower_expr_else.rs`) and non-`main` helper port-domain selection (`lower_intrinsic.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::lower_gen_unit_to_zir;
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn elab_and_validate(src: &str) -> TestRes {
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
    assert!(!lowered.module.funcs.is_empty());
    Ok(())
}

#[test]
fn match_arm_port_helper_without_main_threads_linearly() -> TestRes {
    // Reproduces the exact `libzed` `src/sys/fs.zed` (`os_fs_read` + `os_fs_file_digest`)
    // failure AND the first-function `entry_def` exclusion bug when `main` is absent.
    let src = r#"
helper(x: #ok | #a, p: Utf8String) -> Utf8String | #notFound | #permissionDenied | #invalidUtf8 | #ioError | #timeout | #a = match x {
  #ok -> readFile(p),
  #a -> #a,
};

caller(x: #ok | #a, p: Utf8String) -> int | #notFound | #permissionDenied | #invalidUtf8 | #ioError | #timeout | #a = match helper(x, p) {
  #notFound -> #notFound,
  #permissionDenied -> #permissionDenied,
  #invalidUtf8 -> #invalidUtf8,
  #ioError -> #ioError,
  #timeout -> #timeout,
  #a -> #a,
  s -> s.byte_len,
};

test_it() -> bool = match caller(#a, "x") {
  #a -> true,
  _ -> false,
};
"#;
    elab_and_validate(src)
}

#[test]
fn sequential_matches_touching_same_port_thread_linearly() -> TestRes {
    let src = r#"
check_twice(a: #ok | #skip, b: #ok | #skip, p: Utf8String) -> bool {
  r1 = match a {
    #ok -> fileExists(p) else #permissionDenied -> false else #ioError -> false else #timeout -> false,
    #skip -> false,
  };
  r2 = match b {
    #ok -> fileExists(p) else #permissionDenied -> false else #ioError -> false else #timeout -> false,
    #skip -> true,
  };
  r1 || r2
}

main() -> bool = check_twice(#skip, #ok, "a");
"#;
    elab_and_validate(src)
}

#[test]
fn match_guard_touching_port_threads_linearly() -> TestRes {
    let src = r#"
guarded(x: int, p: Utf8String) -> int {
  a = match x {
    n where (fileExists(p) else #permissionDenied -> false else #ioError -> false else #timeout -> false) -> n + 1,
    n -> n,
  };
  b = match x {
    0 -> if (fileExists(p) else #permissionDenied -> false else #ioError -> false else #timeout -> false) then 1 else 0,
    _ -> a,
  };
  b
}

main() -> int = guarded(2, "a");
"#;
    elab_and_validate(src)
}

#[test]
fn multi_arm_match_port_helper_with_main_threads_linearly() -> TestRes {
    let src = r#"
read_or_write(op: #rd | #wr | #noop, p: Utf8String) -> bool {
  match op {
    #rd -> fileExists(p) else #permissionDenied -> false else #ioError -> false else #timeout -> false,
    #wr -> match writeFile(p, "ok") {
      #permissionDenied -> false,
      #ioError -> false,
      #timeout -> false,
      () -> true,
    },
    #noop -> false,
  }
}

main() -> bool = read_or_write(#rd, "a") && read_or_write(#wr, "b") && !read_or_write(#noop, "c");
"#;
    elab_and_validate(src)
}

#[test]
fn else_pruned_and_multi_tag_return_paths() -> TestRes {
    let src = r#"
may_fail(x: int) -> int | #a | #b = if x == 0 { #a } else if x == 1 { #b } else { x };

handle_multi(x: int) -> int {
  w = (x + 1) else #a -> 2;
  if x < 0 { w } else { may_fail(x) else (#a | #b) -> { return -1; } }
}

main() -> int = handle_multi(0) + handle_multi(2);
"#;
    elab_and_validate(src)
}

#[test]
fn intrinsic_and_port_branch_helper_paths() -> TestRes {
    let src = r#"
@cryptosafe
ct_id(x: int) -> int = x;

ct_expr(x: int) -> int = @cryptosafe (x + 1);

ct_nested(x: int) -> int {
  @cryptosafe
  inner(y: int) -> int = y;
  inner(ct_expr(x))
}

struct PBox { path: Utf8String }
probe(self: PBox, cond: bool) -> bool {
  if cond {
    fileExists(self.path) else #permissionDenied -> false else #ioError -> false else #timeout -> false
  } else {
    false
  }
}

log_msg(msg: Utf8String) -> int {
  stdout <- msg;
  1
}

main() -> int {
  b = PBox(path: "a");
  ok = ((b.probe(true) && b.probe(false)) else #permissionDenied -> false);
  n = log_msg("hi");
  h = @equivalent(inputs: [], cases: []) if target::has_intrinsic("bit.popcount") { 1 } else { 0 };
  ct_id(ct_nested(if ok then n + h else h))
}
"#;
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
    let lowered = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(!lowered.module.funcs.is_empty());
    let _ = zed_check::elab::lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;

    // Also exercise invalid `target::has_intrinsic` error path in ZIR + kernel lowering.
    let bad_src = r#"
main() -> int = @equivalent(inputs: [], cases: []) if target::has_intrinsic("not_a_real_intrinsic_xyz") { 1 } else { 0 };
"#;
    let mut interner2 = Interner::new();
    let parsed2 = parse_module_with_mode(FileId(0), bad_src, &mut interner2, SyntaxMode::DotAssign);
    let prelude2 = standard_prelude_with_collections(&mut interner2);
    let resolved2 = resolve_unit(&parsed2.arena, &parsed2.top_decls, &interner2, &prelude2);
    let typed2 = check_unit_with_config(
        &parsed2.arena,
        &parsed2.top_decls,
        &resolved2,
        &mut interner2,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        lower_gen_unit_to_zir(
            &parsed2.arena,
            &parsed2.top_decls,
            &resolved2,
            &typed2,
            &interner2,
        )
        .is_err()
    );
    assert!(
        zed_check::elab::lower_unit_to_kernel(
            &parsed2.arena,
            &parsed2.top_decls,
            &resolved2,
            &typed2,
            &interner2,
        )
        .is_err()
    );
    Ok(())
}
