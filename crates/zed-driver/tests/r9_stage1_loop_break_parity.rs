//! Regression parity suite for `stage1_driver` Form 2/3 loop `break;` rollback, penultimate vs
//! post-update Form 3 tails, inner-block lexical shadowing across `break;`, and Form 2 `.x'`
//! exposure (`I2.1`, `I2.2`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::fs;

use real_stage1::{
    Stage1Config, TempDirGuard, ensure_native_stage1_exe, eval_host_zedc_i64, link_and_run_user_hw,
    run_hermetic_emit,
};

const LOOP_PARITY_PROGS: &[(&str, &str)] = &[
    (
        "f3_while",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc * 2;\n  acc * 1000 + acc'\n};\nmain() -> int = f(4) * 100000 + f(0);\n",
    ),
    (
        "f3_until",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc * 2;\n  until acc' >= 16;\n  acc * 1000 + acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f3_break_before",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  if i == 3 { break; };\n  acc' = acc * 2;\n  acc * 1000 + acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f3_break_after",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc * 2;\n  if i == 3 { break; };\n  acc * 1000 + acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f3_break_primed_only",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  if i == 3 { break; };\n  acc' = acc * 2;\n  acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f3_break_bare_only",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  if i == 3 { break; };\n  acc' = acc * 2;\n  acc\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f3_nested",
        "g(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc + 1;\n  acc * 10 + acc'\n};\nf(n: int) -> int = loop i {\n  initial s = 0;\n  while i < n;\n  s' = s + g(i);\n  s * 1000 + s'\n};\nmain() -> int = f(4);\n",
    ),
    (
        "f3_break_after_primed",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc * 2;\n  if i == 3 { break; };\n  acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f2_break_after",
        "f(n: int) -> int {\n  r = loop i {\n    initial .acc = 1;\n    while i < n;\n    acc' = acc * 2;\n    if i == 3 { break; };\n  };\n  r.acc\n}\nmain() -> int = f(10);\n",
    ),
    (
        "f2_break_before",
        "f(n: int) -> int {\n  r = loop i {\n    initial .acc = 1;\n    while i < n;\n    if i == 3 { break; };\n    acc' = acc * 2;\n  };\n  r.acc\n}\nmain() -> int = f(10);\n",
    ),
    (
        "f3_break_primed_guard",
        "f(n: int) -> int = loop i {\n  initial acc = 1;\n  while i < n;\n  acc' = acc * 2;\n  if acc' > 10 { break; };\n  acc * 1000 + acc'\n};\nmain() -> int = f(10);\n",
    ),
    (
        "f2_inner_shadow_break",
        "main() -> int {\n  r = loop i {\n    initial .acc = 10;\n    while i < 5;\n    if i == 2 {\n      acc = 999;\n      if acc > 0 { break; };\n    };\n    acc' = acc + 100;\n  };\n  r.acc\n}\n",
    ),
    (
        "f2_only_dot_primed",
        "main() -> int {\n  r = loop i {\n    initial acc = 0;\n    while i < 3;\n    .acc' = acc + 10;\n  };\n  r.acc'\n}\n",
    ),
    (
        "f2_dual_dot_primed",
        "main() -> int {\n  r = loop i {\n    initial .acc = 0;\n    while i < 3;\n    .acc' = acc + 10;\n  };\n  r.acc * 100 + r.acc'\n}\n",
    ),
];

#[test]
fn stage1_form2_and_form3_loop_break_and_dot_primed_match_host()
-> Result<(), Box<dyn std::error::Error>> {
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let work = TempDirGuard::new("r9_s1_loop_break")?;
    for &(tag, src) in LOOP_PARITY_PROGS {
        let host = eval_host_zedc_i64(tag, src)?;
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, &s1.path, work.path(), &src_p, &obj_p)?;
        let (hw, _) = link_and_run_user_hw(work.path(), tag, &obj_p, true)?;
        assert_eq!(
            hw, host,
            "[{tag}] stage1 native ({hw}) != host zedc ({host})"
        );
    }
    Ok(())
}
