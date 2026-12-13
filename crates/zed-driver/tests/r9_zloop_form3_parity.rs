//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) regression suite for Form-3 `loop` lowering
//! (`design/03-05b §2.2`, `design/ZED_AUTHORING_PROMPT.md` Sections 6 & 9):
//!
//! 1. Post-`Theta` Form-3 loops (`sum_evens`, `popcount_loop8`, `sum_positive`,
//!    compound `initial` expressions, outer captures, zero `gen_vars`, early
//!    `break;`, `::frames` + `with bound(k)`, `until`-only loops, and fallible
//!    guards with and without frame tracking).
//! 2. Post-commit per-step Form-3 loops (`step_sum` reading committed `acc'`
//!    plus step-local `bonus`, step index `i` plus committed `acc'`, `break;`,
//!    zero-step `#outOfBounds`, `until` rollback, and heap RC balance).
//! 3. Live execution of the verbatim `design/ZED_AUTHORING_PROMPT.md` Section 6
//!    (`sum_evens(6) + sum_record(6).total == 18`) and Section 9
//!    (`bit_weight(181) == 5` and direct `popcount_loop8(181) == 5`) blocks.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::gen_check::checkpoint::E_GEN_BREAK_CHECKPOINT_CYCLE;
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r9-zloop-form3-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn eval_kernel_canonical(
    elab: &zed_check::elab::ElaboratedUnit,
    interner: &mut Interner,
    tag: &str,
) -> Result<String, Box<dyn Error>> {
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, interner);
    let k_atoms = BuiltinAtoms::from_interner(interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel leak");
    Ok(canon)
}

fn verify_aot_elf(
    tag: &str,
    res_mod: &zed_zir::ZirModule,
    res_rc: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let obj = emit_module_object(
        res_mod,
        res_rc,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    for sym in elf.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] leaked compiler symbol `{sym}`"
            );
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "[{tag}] AOT stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let aot_canon = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(aot_canon, expected, "[{tag}] AOT mismatch");
    Ok(())
}

fn assert_four_way_dot(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<(zed_zir::ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "[{tag}] type: {:?}", typed.diags);

    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let k_canon = eval_kernel_canonical(&elab, &mut interner, tag)?;
    assert_eq!(k_canon, expected, "[{tag}] kernel mismatch");

    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let post = run_zir_jit(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre.canonical, expected, "[{tag}] Pre-PE JIT mismatch");
    assert_eq!(post.canonical, expected, "[{tag}] Post-PE JIT mismatch");
    verify_aot_elf(
        tag,
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        expected,
    )?;
    Ok((elab.module, interner))
}

#[test]
fn t01_post_theta_sum_evens_popcount_and_sum_positive_four_way_parity() -> TestRes {
    let src = r#"
sum_evens(n: int) -> int = loop i {
    initial acc = 0;
    while i < n;
    if i mod 2 == 0 {
        acc' = acc + i;
    };
    acc'
};

popcount_loop8(x: int[0..=255]) -> int = loop i {
    initial acc = 0;
    while i < 8;
    acc' = acc + bitAnd(shr(x, i), 1);
    acc'
};

sum_positive(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = if v > 0 { acc + v } else { acc };
    acc'
};

main() -> int {
    e0 = sum_evens(0);
    e1 = sum_evens(1);
    e6 = sum_evens(6);
    e7 = sum_evens(7);
    p0 = popcount_loop8(0);
    p1 = popcount_loop8(1);
    p128 = popcount_loop8(128);
    p181 = popcount_loop8(181);
    p255 = popcount_loop8(255);
    s0 = sum_positive([]);
    sn = sum_positive([-5, -2]);
    sp = sum_positive([3, -1, 4]);
    s1 = sum_positive([10]);
    e0 * 1000000
        + e1 * 100000
        + e6 * 10000
        + e7 * 1000
        + (p0 + p1 + p128 + p181 + p255) * 100
        + (s0 + sn + sp + s1)
}
"#;
    // e0=0, e1=0, e6=6, e7=12 -> 60000 + 12000 = 72000
    // popcounts: 0 + 1 + 1 + 5 + 8 = 15 -> 1500
    // sum_positive: 0 + 0 + 7 + 10 = 17 -> 73517
    let (zir, interner) = assert_four_way_dot("post_theta_core_regressions", src, "int:73517")?;
    assert_popcount_theta_has_no_bare_slot(&zir, &interner)
}

fn assert_popcount_theta_has_no_bare_slot(
    zir: &zed_zir::ZirModule,
    interner: &Interner,
) -> TestRes {
    let (_, pop_fn) = zir
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some("popcount_loop8"))
        .ok_or("missing popcount_loop8 in ZIR")?;
    let mut regions = vec![pop_fn.body];
    let mut theta_count = 0usize;
    let mut theta_array_sets = 0usize;
    let mut theta_array_makes = 0usize;
    while let Some(reg) = regions.pop() {
        for (_, node) in zir.nodes.iter_enumerated() {
            if node.region != reg {
                continue;
            }
            match &node.kind {
                NodeKind::Gamma { branches } => {
                    if let Some(brs) = zir.gamma_branches(*branches) {
                        regions.extend(brs.iter().copied());
                    }
                }
                NodeKind::Theta { body } => {
                    theta_count += 1;
                    for (_, inner) in zir.nodes.iter_enumerated() {
                        if inner.region == *body {
                            match inner.kind {
                                NodeKind::Prim(PrimOp::ArraySet) => theta_array_sets += 1,
                                NodeKind::Prim(PrimOp::ArrayMake) => theta_array_makes += 1,
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    assert_eq!(theta_count, 1, "expected 1 Theta in popcount_loop8");
    assert_eq!(
        theta_array_sets, 0,
        "PostTheta popcount_loop8 uses direct Theta params (zero gen_state ArraySet and zero bare locals slot)"
    );
    assert_eq!(
        theta_array_makes, 0,
        "PostTheta popcount_loop8 uses direct Theta params (zero gen_state ArrayMake and zero bare locals slot)"
    );
    Ok(())
}

#[test]
fn t02a_post_theta_compound_break_frames_and_zero_gv_parity() -> TestRes {
    let src = r#"
finalize(a: int, c: int) -> int = a * 10 + c;

compound_outer(n: int, bias: int) -> int = loop i {
    initial acc = 0;
    initial cnt = 0;
    while i < n;
    acc' = acc + i + 1;
    cnt' = cnt + 1;
    finalize(acc', cnt') + bias
};

zero_gv_const(n: int) -> int = loop i {
    while i < n;
    42
};

break_post_theta(limit: int, stop_at: int) -> int {
    r = loop i {
        initial acc = 10;
        while i < limit;
        if i == stop_at {
            break;
        };
        acc' = acc + i + 1;
        acc'
    };
    f0 = r::frames[0] else #notFound -> 0;
    f2 = r::frames[2] else #notFound -> 0;
    r * 1000 + f0 * 10 + (f2 mod 10)
}

bounded_break_frames() -> int {
    r = loop i {
        initial acc = 1;
        while i < 6;
        if i == 4 {
            break;
        };
        acc' = acc + 2;
        acc'
    };
    recent = r::frames with bound(2);
    f3 = recent[3];
    f4 = recent[4];
    r * 100 + f3 * 10 + f4
}

main() -> int {
    compound_outer(0, 7)
        + compound_outer(4, 7)
        + zero_gv_const(0)
        + zero_gv_const(3)
        + break_post_theta(0, 5)
        + break_post_theta(5, 2)
        + bounded_break_frames()
}
"#;
    // 7 + 111 + 42 + 42 + 10000 + 13113 + 999 = 24314
    let _ = assert_four_way_dot("post_theta_compound_break_frames", src, "int:24314")?;
    Ok(())
}

#[test]
fn t02b_post_theta_until_and_fallible_guards_parity() -> TestRes {
    let src = r#"
until_only_fixpoint() -> int = loop {
    initial x = 1;
    x' = if x < 5 { x + 1 } else { x };
    until x' == x;
    x'
};

maybe_lt(i: int, n: int, fail_at: int) -> bool | #stop =
    if i == fail_at { #stop } else { i < n };

fallible_no_frames(n: int, fail_at: int) -> int | #stop = loop i {
    initial acc = 5;
    while maybe_lt(i, n, fail_at);
    acc' = acc + 3;
    acc'
};

fallible_with_frames(n: int, fail_at: int) -> int | #stop {
    r = loop i {
        initial acc = 2;
        while maybe_lt(i, n, fail_at);
        if i == 3 { break; };
        acc' = acc + 4;
        acc'
    };
    f1 = r::frames[1] else #notFound -> 0;
    r + f1
}

main() -> int {
    uf = until_only_fixpoint();
    g1 = fallible_no_frames(0, 9) else #stop -> 0;
    g2 = fallible_no_frames(3, 1) else #stop -> 99;
    g3 = fallible_no_frames(3, 9) else #stop -> 0;
    gf1 = fallible_with_frames(4, 1) else #stop -> 88;
    gf2 = fallible_with_frames(4, 9) else #stop -> 0;
    uf + g1 + g2 + g3 + gf1 + gf2
}
"#;
    // 5 + 5 + 99 + 14 + 88 + 24 = 235
    let _ = assert_four_way_dot("post_theta_until_fallible_guards", src, "int:235")?;
    Ok(())
}

#[test]
fn t03a_per_step_post_commit_step_sum_and_index_frames_parity() -> TestRes {
    let src = r#"
step_sum(xs: [int]) -> int | #outOfBounds = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    bonus = if v > 10 {
        acc' = acc + v;
        v - 10
    } else {
        0
    };
    acc' + bonus
};

step_sum_or_oob(xs: [int]) -> int | #outOfBounds = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    bonus = if v > 10 {
        acc' = acc + v;
        v - 10
    } else {
        0
    };
    acc' + bonus
};

idx_and_frames() -> int {
    r = loop i {
        initial acc = 0;
        while i < 3;
        acc' = acc + i + 1;
        acc' * 10 + i
    };
    f0 = r::frames[0] else #outOfBounds -> 0;
    f1 = r::frames[1] else #outOfBounds -> 0;
    f2 = r::frames[2] else #outOfBounds -> 0;
    r * 1000 + f0 + f1 + f2
}

main() -> int {
    s1 = step_sum([15]) else #outOfBounds -> 0;
    s2 = step_sum([15, 20]) else #outOfBounds -> 0;
    s3 = step_sum([5, 12, 3]) else #outOfBounds -> 0;
    s0 = step_sum_or_oob([]) else #outOfBounds -> 99;
    s1 + s2 + s3 + s0 + idx_and_frames()
}
"#;
    // 20 + 45 + 12 + 99 + 62103 = 62279
    let _ = assert_four_way_dot("per_step_step_sum_and_frames", src, "int:62279")?;
    Ok(())
}

#[test]
fn t03b_per_step_break_until_and_heap_rc_parity() -> TestRes {
    let src = r#"
per_step_break_and_until() -> int {
    rb = loop i {
        initial acc = 1;
        while i < 5;
        if i == 2 { break; };
        acc' = acc + 3;
        acc' + i
    };
    b_val = rb else #skippedByBreak -> 77 else #outOfBounds -> 0;
    bf1 = rb::frames[1] else #outOfBounds -> 0;
    ru = loop i {
        initial acc = 1;
        acc' = if acc < 4 { acc + 1 } else { acc };
        until acc' == acc;
        acc' * 10 + i
    };
    b_val + bf1 + ru
}

heap_post_theta_and_per_step() -> int {
    xs = loop i {
        initial out = [1];
        while i < 3;
        out' = out.push(i + 2);
        out'
    };
    ys_len = loop i {
        initial buf = [10];
        while i < 2;
        buf' = buf.push(i + 20);
        buf'.len() + i
    };
    xs.len() * 10 + ys_len
}

main() -> int = per_step_break_and_until() + heap_post_theta_and_per_step();
"#;
    // (77 + 8 + 43) + 44 = 172
    let _ = assert_four_way_dot("per_step_break_until_heap_rc", src, "int:172")?;
    Ok(())
}

fn extract_prompt_zed_block_containing(needle: &str) -> Result<String, Box<dyn Error>> {
    let prompt_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../design/ZED_AUTHORING_PROMPT.md");
    let text = fs::read_to_string(&prompt_path)?;
    let mut in_zed = false;
    let mut cur = String::new();
    for line in text.lines() {
        if !in_zed && line.trim() == "```zed" {
            in_zed = true;
            cur.clear();
            continue;
        }
        if in_zed && line.trim() == "```" {
            in_zed = false;
            if cur.contains(needle) {
                return Ok(cur);
            }
            continue;
        }
        if in_zed {
            cur.push_str(line);
            cur.push('\n');
        }
    }
    Err(format!("missing ```zed block containing `{needle}` in ZED_AUTHORING_PROMPT.md").into())
}

#[test]
fn t04_live_authoring_prompt_sections_6_and_9_four_way_parity() -> TestRes {
    // Section 6 verbatim block: `sum_evens(6) + sum_record(6).total == 6 + 12 == 18`.
    let sec6 = extract_prompt_zed_block_containing("sum_evens(n: int)")?;
    let _ = assert_four_way_dot("prompt_sec6_sum_evens_and_record", &sec6, "int:18")?;

    // Section 9 verbatim block: `bit_weight(181) == 5`.
    let sec9 = extract_prompt_zed_block_containing("popcount_loop8(x: int[0..=255])")?;
    let _ = assert_four_way_dot("prompt_sec9_bit_weight", &sec9, "int:5")?;

    // Also invoke `popcount_loop8(181)` directly (bypassing `@equivalent` dispatch)
    // to prove the Form-3 portable loop itself returns `int:5` across all 4 tiers.
    let sec9_direct = sec9.replace(
        "main() -> int = bit_weight(181);",
        "main() -> int = popcount_loop8(181);",
    );
    assert_ne!(
        sec9_direct, sec9,
        "expected main() replacement in Section 9 block"
    );
    let _ = assert_four_way_dot("prompt_sec9_popcount_loop8_direct", &sec9_direct, "int:5")?;
    Ok(())
}

#[test]
fn t05_post_theta_facet_slots_aliasing_and_branch_scope_parity() -> TestRes {
    let src = r#"
outer_alias_len_and_frames() -> int {
    k = 7;
    w1 = loop i { while i < 2; k };
    w2 = loop j { while j < 5; k };
    f1 = w1::frames[1];
    f1_oob = w1::frames[3] else #notFound -> 9;
    f2 = w2::frames[4];
    w1::len * 1000 + w2::len * 100 + f1 * 10 + f1_oob + f2
}

nested_loop_binding_alias() -> int {
    w1 = loop i { while i < 2; 10 };
    w2 = loop j { while j < 5; w1 };
    f1_ok = w1::frames[1];
    f1_oob = w1::frames[4] else #notFound -> 3;
    f2_ok = w2::frames[4];
    w1::len * 100 + w2::len * 10 + f1_ok + f1_oob + f2_ok
}

branch_scoped_alias_dominance() -> int {
    k = 7;
    w1 = loop i { while i < 2; k };
    _ = if false {
        w2 = loop j { while j < 5; k };
        w2
    } else {
        0
    };
    w1::len
}

heap_outer_alias_rc() -> int {
    xs = [1, 2, 3];
    a = loop i { while i < 2; xs };
    b = loop j { while j < 4; xs };
    a.len() * 100 + b.len() * 10 + a::len + b::len
}

main() -> int {
    outer_alias_len_and_frames()
        + nested_loop_binding_alias()
        + branch_scoped_alias_dominance()
        + heap_outer_alias_rc()
}
"#;
    // outer_alias: 2000 + 500 + 70 + 9 + 7 = 2586
    // nested_loop_binding_alias: 200 + 50 + 10 + 3 + 10 = 273
    // branch_scoped_alias_dominance: 2
    // heap_outer_alias_rc: 300 + 30 + 2 + 4 = 336
    // total = 2586 + 273 + 2 + 336 = 3197
    let _ = assert_four_way_dot("post_theta_facet_aliasing_and_scope", src, "int:3197")?;
    Ok(())
}

#[test]
fn t06_bare_site_nesting_break_and_pun_classification_parity() -> TestRes {
    let src = r#"
add1(i: int) -> int = i + 1;
nested_loop_bare(n: int) -> int = loop i {
    initial acc = 10;
    while i < n;
    acc' = acc + 1;
    loop j { initial s = acc'; while j < 2; s' = s + 1; until s' >= 12; s' }
};
nested_fn_and_lambda_ret(n: int) -> int = loop i {
    initial acc = 4;
    while i < n;
    acc' = acc + 3;
    {
        helper(x: int) -> int { return x + acc'; }
        lam = (y: int) -> { return y + acc'; };
        helper(1) + lam(2)
    }
};
punned_post_theta_and_per_step(n: int) -> int {
    a = loop i { initial acc = 5; while i < n; acc' = acc + 2; { acc: acc' }.acc };
    b = loop i { initial acc = 1; while i < 3; acc' = acc + 2; add1(i:) + { i: }.i + acc' };
    a * 100 + b
}
nested_loop_capturing_step_var() -> int = loop i {
    initial acc = 1;
    while i < 3;
    acc' = acc + 1;
    loop j { initial s = acc'; while j < 2; s' = s + i; s' }
};
main() -> int {
    nested_loop_bare(0) + nested_loop_bare(3)
        + nested_fn_and_lambda_ret(0) + nested_fn_and_lambda_ret(2)
        + punned_post_theta_and_per_step(0) + punned_post_theta_and_per_step(2)
        + nested_loop_capturing_step_var()
}
"#;
    // 12 + 14 + 11 + 23 + 512 + 912 + 8 = 1492
    let _ = assert_four_way_dot("bare_site_nesting_and_puns", src, "int:1492")?;
    Ok(())
}

#[test]
fn t07_primed_unification_penultimate_dag_break_and_form2_dot_primed_parity() -> TestRes {
    let src = r#"
// 1. Bare `acc` ALWAYS reads the pre-update value of step `i` -> returns PENULTIMATE value!
sum_penultimate(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    acc
};

// 2. Trailing `acc'` returns the FINAL updated value (0-step returns sentinel 0).
sum_final(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
};

// 3. Returning `(acc, acc')` returns `(penultimate, final)` on N >= 1 and `(0, 0)` on N = 0!
sum_pair(xs: [int]) -> (int, int) = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    (acc, acc')
};

// 4. Form 2 dot-exposed `.acc'` exposes field `.acc'` directly.
sum_form2_dot_primed(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    .acc' = acc + v;
}.acc';

// 5. Intra-step DAG scheduling: forward step-local & chained primed reads (`b' = a' * 2; a' = a + 1;`).
dag_primed_reads(n: int) -> int {
    r = loop i {
        initial .a = 0;
        initial .b = 0;
        while i < n;
        .doubled = a' * 2;
        b' = a' * 2 + 1;
        a' = a + 1;
    };
    d = r.doubled else #outOfBounds -> 0;
    r.a * 100 + r.b * 10 + d
}

// 6. Primed read inside `break;` guard with atomic rollback (preserves pre-break committed value!).
break_on_primed_rollback(xs: [int], limit: int) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    if acc' > limit {
        break;
    };
    acc'
};

// 7. Conditional primed update read by downstream step-local & string interpolation `${acc'}`.
cond_primed_and_interp(xs: [int]) -> int | #outOfBounds = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    if v > 2 {
        acc' = acc + v;
    };
    tag = "v=${acc'}";
    acc' + tag.len()
};

// 8. Nested loop assigned to primed update (`acc' = loop j { ... }`), bare `break;`,
//    and record/call field punning `{ acc: }` / `pick(acc:)`.
pick(acc: int) -> int = acc;
nested_primed_loop_and_puns() -> int {
    nested = loop i {
        initial acc = 0;
        while i < 2;
        acc' = loop j {
            initial s = acc;
            while j < 3;
            s' = s + 1;
            s'
        };
        acc'
    };
    bare_brk = loop i {
        initial acc = 5;
        while i < 4;
        break;
        acc' = acc + 1;
        acc'
    };
    p_rec = loop i {
        initial acc = 1;
        while i < 2;
        acc' = acc + 2;
        { acc: }
    };
    p_call = loop i {
        initial acc = 2;
        while i < 2;
        acc' = acc + 3;
        pick(acc:)
    };
    stmt_brk = loop i {
        initial acc = 0;
        while i < 5;
        if i == 2 {
            tmp = acc + 1;
            _ = tmp;
            break;
        };
        acc' = acc + i + 1;
        acc'
    };
    nested + bare_brk + p_rec.acc + p_call + stmt_brk
}

main() -> int {
    // sum_penultimate: [1,2,3,4] -> 6, [5] -> 0, [] -> 0
    p4 = sum_penultimate([1, 2, 3, 4]);
    p1 = sum_penultimate([5]);
    p0 = sum_penultimate([]);
    // sum_final: [1,2,3,4] -> 10, [5] -> 5, [] -> 0
    f4 = sum_final([1, 2, 3, 4]);
    f1 = sum_final([5]);
    f0 = sum_final([]);
    // sum_pair: [1,2,3,4] -> (6, 10), [5] -> (0, 5), [] -> (0, 0)
    (pa4, pb4) = sum_pair([1, 2, 3, 4]);
    (pa1, pb1) = sum_pair([5]);
    (pa0, pb0) = sum_pair([]);
    // Form 2 .acc': [1,2,3,4] -> 10, [] -> 0
    d4 = sum_form2_dot_primed([1, 2, 3, 4]);
    d0 = sum_form2_dot_primed([]);
    // dag_primed_reads(3): step 2 has a'=3, b'=7, doubled=6 -> 300 + 70 + 6 = 376
    dg = dag_primed_reads(3);
    // break_on_primed_rollback([1,2,3,4], 6): breaks on step 3 (acc'=10 > 6), rolls back to 6!
    bk = break_on_primed_rollback([1, 2, 3, 4], 6);
    // cond_primed_and_interp([1, 3, 4]): final acc'=7, tag="v=7" (len 3) -> 10
    ci = cond_primed_and_interp([1, 3, 4]) else #outOfBounds -> 0;
    // nested_primed_loop_and_puns(): nested=6, bare_brk=5, p_rec.acc=3, p_call=5, stmt_brk=3 -> 22
    np = nested_primed_loop_and_puns();
    p4 * 10000 + (p1 + p0 + f0 + pa0 + pb0 + d0) * 1000
        + f4 * 100 + f1 * 10
        + pa4 + pb4 + pa1 + pb1 + d4 + dg + bk + ci + np
}
"#;
    // p4*10000 = 60000, zeros=0, f4*100 = 1000, f1*10 = 50
    // pa4+pb4+pa1+pb1+d4+dg+bk+ci+np = 6 + 10 + 0 + 5 + 10 + 376 + 6 + 10 + 22 = 445
    // total = 61495
    let _ = assert_four_way_dot("primed_unification_all_cases", src, "int:61495")?;

    // 9. Cover live `stdout <- "${acc'}\n"` + legacy `stdout <- acc'`, multi-var break-after-primed,
    //    and Legacy/for/nested primed-loop resolver paths.
    {
        let mut bi = Interner::new();
        let (p_io, r_io, t_io) = check_module_source_with_config(
            FileId(0),
            concat!(
                "main() -> int {\n",
                "    s1 = loop i { initial acc = 0; while i < 2; acc' = acc + 1; stdout <- acc'; stdout <- \"${acc'}\\n\"; acc' };\n",
                "    s2 = loop i { initial a = 0; initial b = 0; while i < 5; a' = a + 1; if a' == 3 { break; }; b' = b + a'; a' + b' };\n",
                "    s1 + s2\n",
                "}\n",
            ),
            &mut bi,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            p_io.errors.is_empty() && !t_io.has_errors(),
            "{:?}",
            t_io.diags
        );
        let _ = zed_check::elaborate_unit_checked(&p_io.arena, &p_io.top_decls, &r_io, &t_io, &bi)?;
        for (mode, src_res) in [
            (
                CheckConfig::LEGACY_BLOCKS,
                "main() -> int { local r = loop i { initial acc = 0; while i < 2; acc' = loop j { initial k = 0; while j < 2; k' = k + 1; }; }; r.acc }\n",
            ),
            (
                CheckConfig::LEGACY_BLOCKS,
                "main() -> int { local r = loop i { initial a = 0; while i < 2; local inner = loop j { while j < 1; a' = a + 1; }; a' = a + 1; }; r.a }\n",
            ),
            (
                CheckConfig::DOT_ASSIGN,
                "main() -> int { xs = [1, 2]; out = for x in xs { tmp' = loop j { initial k = 0; while j < 1; k' = k + x; k' }; tmp' }; out[0] else #outOfBounds -> 0 }\n",
            ),
            (
                CheckConfig::DOT_ASSIGN,
                "main() -> int { top' = loop j { initial k = 0; while j < 1; k' = k + 1; k' }; top' }\n",
            ),
        ] {
            let mut li = Interner::new();
            let (p_leg, _r_leg, _t_leg) =
                check_module_source_with_config(FileId(0), src_res, &mut li, mode);
            assert!(p_leg.errors.is_empty(), "{:?}", p_leg.errors);
        }
    }

    // 8. Negative compile-time controls: `while x'` -> E_GEN_PRIMED_READ; cycles -> E_GEN_BREAK_CHECKPOINT_CYCLE.
    for (label, bad_src, expected_code) in [
        (
            "while_primed",
            "f() -> int = loop i { initial x = 0; while x' < 3; x' = x + 1; x' };",
            zed_check::E_GEN_PRIMED_READ,
        ),
        (
            "mutual_primed_cycle",
            "f() -> int = loop i { initial a = 0; initial b = 0; while i < 3; a' = b' + 1; b' = a' + 1; a' };",
            E_GEN_BREAK_CHECKPOINT_CYCLE,
        ),
        (
            "self_primed_cycle",
            "f() -> int = loop i { initial a = 0; while i < 3; a' = a' + 1; a' };",
            E_GEN_BREAK_CHECKPOINT_CYCLE,
        ),
        (
            "local_primed_cycle",
            "f() -> int = loop i { initial a = 0; while i < 3; y = a' + 1; a' = y + 1; a' };",
            E_GEN_BREAK_CHECKPOINT_CYCLE,
        ),
        (
            "cond_primed_cycle",
            "f() -> int = loop i { initial a = 0; while i < 3; flag = a' > 0; if flag { a' = 1; }; a' };",
            E_GEN_BREAK_CHECKPOINT_CYCLE,
        ),
    ] {
        let mut interner = Interner::new();
        let (parsed, _, typed) = check_module_source_with_config(
            FileId(0),
            bad_src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty(),
            "[{label}] parse: {:?}",
            parsed.errors
        );
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == expected_code),
            "[{label}] expected `{expected_code}`, got: {:?}",
            typed.diags
        );
    }
    Ok(())
}

#[test]
fn t08_cond_tree_batch_dead_locals_and_tuple_rhs_dedup_parity() -> TestRes {
    let src = r#"
mk_pair(i: int) -> (int, int) = (i + 1, i * 2);

batch_cond(n: int) -> int {
    lp = loop i {
        initial .a, .b, .c, .d = (0, 0, 0, 0);
        while i < n;
        (p0, p1) = mk_pair(i);
        if i mod 2 == 0 {
            (a', b') = (a + p0, b + p1);
            c' = c + 1;
        } else {
            d' = d + p0 + p1;
        };
    };
    lp.a * 1000 + lp.b * 100 + lp.c * 10 + lp.d
}

ordered_cond_primed(n: int) -> int = loop i {
    initial x, y = (1, 0);
    while i < n;
    if i mod 2 == 0 {
        y' = x' + 1;
        x' = x + 2;
    };
    x' * 100 + y'
};

per_step_private_locals(n: int) -> int | #outOfBounds = loop i {
    initial s = 0;
    while i < n;
    t1 = i * 3;
    t2 = t1 + 1;
    s' = s + t2;
    s' + i
};

dot_exposed_local(n: int) -> int = loop i {
    initial s = 0;
    while i < n;
    priv = i * 2;
    .last_priv = priv + 1 + s;
    s' = s + priv;
}.last_priv else #outOfBounds -> 0;

guarded_match_cond(n: int) -> int | #outOfBounds = loop i {
    initial a = 0;
    while i < n;
    hit = match i {
        k where k mod 2 == 0 -> { a' = a + k + 1; 1 },
        _ -> 0,
    };
    a' + hit
};

main() -> int {
    ps = per_step_private_locals(4) else #outOfBounds -> 0;
    gm = guarded_match_cond(5) else #outOfBounds -> 0;
    batch_cond(6) + ordered_cond_primed(4) + ps + dot_exposed_local(4) + gm
}
"#;
    // guarded_match_cond(5): i=0 (+1), i=2 (+3), i=4 (+5, hit=1) => 10; 10804 + 10 = 10814.
    let _ = assert_four_way_dot("cond_tree_batch_and_dead_locals", src, "int:10814")?;

    // Structural ZIR invariants on `batch_cond`:
    // 1) Multi-target `if/else` lowers to a single batched `Gamma` (not 4).
    // 2) Tuple-destructured `(p0, p1) = mk_pair(i)` emits exactly 1 `Apply` (not 2).
    // 3) Private bare step-locals without barriers emit 0 `ArrayMake` for `locals_buf`.
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let batch_sym = interner.get("batch_cond").ok_or("missing batch_cond")?;
    let batch_fn = elab
        .module
        .funcs
        .iter_enumerated()
        .find_map(|(_, f)| (f.name == batch_sym).then_some(f))
        .ok_or("batch_cond ZIR fn missing")?;
    let mut theta_body = None;
    let mut stack = vec![batch_fn.body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = elab.module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = elab.module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches } => {
                    if let Some(brs) = elab.module.gamma_branches(branches) {
                        stack.extend(brs.iter().copied());
                    }
                }
                NodeKind::Theta { body } => {
                    theta_body = Some(body);
                }
                _ => {}
            }
        }
    }
    let tb = theta_body.ok_or("batch_cond ThetaBody missing")?;
    let mut gammas = 0usize;
    let mut applies = 0usize;
    let mut array_makes = 0usize;
    let mut array_sets = 0usize;
    if let Some(reg) = elab.module.regions.get(tb) {
        for &nid in &reg.nodes {
            match elab.module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Gamma { .. }) => gammas += 1,
                Some(NodeKind::Apply { .. }) => applies += 1,
                Some(NodeKind::Prim(PrimOp::ArrayMake)) => array_makes += 1,
                Some(NodeKind::Prim(PrimOp::ArraySet)) => array_sets += 1,
                _ => {}
            }
        }
    }
    assert_eq!(
        gammas, 1,
        "expected 1 batched Gamma in batch_cond, got {gammas}"
    );
    assert_eq!(
        applies, 1,
        "expected 1 deduped mk_pair Apply in batch_cond, got {applies}"
    );
    assert_eq!(
        array_sets, 0,
        "expected 0 ArraySet (zero locals_buf) in batch_cond, got {array_sets}"
    );
    assert_eq!(
        array_makes, 0,
        "W2 unpacked Theta emits 0 ArrayMake (direct params, zero gen_state/locals_buf) in batch_cond, got {array_makes}"
    );
    Ok(())
}

#[test]
fn t11_batched_condtree_nested_primed_in_primed_rhs_4way_parity() -> TestRes {
    let src = r#"
nested_primed(k: int) -> int {
    r = loop i {
        initial .a = 0;
        initial .b = 0;
        while i < 1;
        if k >= 0 {
            b' = if k == 0 {
                a' = 10;
                100
            } else {
                a' = 20;
                200
            };
        };
    };
    r.a * 1000 + r.b
}

main() -> int {
    nested_primed(0) + nested_primed(1) * 100000 + nested_primed(-1)
}
"#;
    // nested_primed(0) = 10*1000 + 100 = 10100
    // nested_primed(1) = 20*1000 + 200 = 20200 -> * 100000 = 2020000000
    // nested_primed(-1) = 0
    let _ = assert_four_way_dot("batched_condtree_nested_primed", src, "int:2020010100")?;
    Ok(())
}

#[test]
fn t12_condtree_deps_annotated_match_local_fn_and_mixed_branches_4way_parity() -> TestRes {
    let src = r#"
deps_branches(mode: int) -> int {
    r = loop i {
        initial .a = 0;
        initial .b = 0;
        initial .c = 0;
        while i < 3;
        if mode == 0 {
            c' = c + 1;
        } else {
            @inline {
                type LocalVal = int;
                @pure add_d(v: LocalVal, d: int = 3) -> int = v + d;
                _unused_fn(v: int) -> int = v * 9;
                if i == 2 { break; };
                tmp = match mode {
                    1 -> { 5 },
                    _ -> {
                        a' = add_d(a + i);
                        10
                    },
                };
                b' = b + tmp;
            };
        };
    };
    r.a * 100 + r.b + r.c
}

main() -> int {
    deps_branches(0) + deps_branches(1) * 1000 + deps_branches(2)
}
"#;
    // mode=0: i=0,1,2 -> c=3, a=0, b=0 -> 3
    // mode=1: i=0 -> b=5; i=1 -> b=10; i=2 -> break => a=0, b=10, c=0 -> *1000 = 10000
    // mode=2: i=0 -> a=3, b=10; i=1 -> a=7, b=20; i=2 -> break => 7*100 + 20 = 720
    // total = 10723
    let _ = assert_four_way_dot("condtree_deps_annotated_match_local_fn", src, "int:10723")?;
    Ok(())
}

#[test]
fn t13_checkpoint_cycles_destruct_and_nested_primed_parity() -> TestRes {
    // 1. Nested-block primed cycle, multi-target destructuring cycle, and branch-local alias chain cycle.
    for (tag, bad_src) in [
        (
            "nested_primed_cycle",
            r#"main() -> int {
    r = loop i {
        initial .a = 0;
        initial .b = 0;
        while i < 2;
        if i == 0 {
            a' = b' + 1;
            b' = a' + 1;
        };
    };
    r.a + r.b
}"#,
        ),
        (
            "multi_target_destruct_cycle",
            r#"main() -> int {
    r = loop i {
        initial .a = 0;
        while i < 2;
        x, a' = (a' + 1, x + 1);
        if x > 0 { break; };
    };
    r.a
}"#,
        ),
        (
            "branch_alias_chain_cycle",
            r#"main() -> int {
    r = loop i {
        initial .a = 0;
        while i < 2;
        if i == 0 {
            t1 = a';
            t2 = t1 + 1;
            a' = t2 + 1;
        };
    };
    r.a
}"#,
        ),
    ] {
        let mut interner = Interner::new();
        let (parsed, _res, typed) = check_module_source_with_config(
            FileId(0),
            bad_src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{tag} parse: {:?}", parsed.errors);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == E_GEN_BREAK_CHECKPOINT_CYCLE),
            "{tag}: expected {E_GEN_BREAK_CHECKPOINT_CYCLE}, got: {:?}",
            typed.diags
        );
    }

    // 2. Illegal primed read nested inside a `while` guard block (`E_GEN_PRIMED_READ`).
    let bad_while_src = r#"main() -> int {
    r = loop i {
        initial .a = 0;
        while { t = a'; t < 3 };
        a' = a + 1;
    };
    r.a
}"#;
    let mut interner = Interner::new();
    let (parsed, _res, typed) = check_module_source_with_config(
        FileId(0),
        bad_while_src,
        &mut interner,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_GEN_PRIMED_READ"),
        "expected E_GEN_PRIMED_READ for nested while block, got: {:?}",
        typed.diags
    );

    // 3. Valid multi-target destructuring across `break;` + nested primed block (`42099`) 4-way parity.
    let ok_src = r#"
step_pair(i: int, cur: int) -> (int, int) = (i, cur + i + 1);

destruct_break() -> int {
    r = loop i {
        initial .b = 0;
        while i < 5;
        x, b' = step_pair(i, b);
        if x == 3 { break; };
    };
    r.b
}

nested_primed_b2() -> int {
    (fa, fb) = loop i {
        initial a = 0;
        initial b = 0;
        while i < 1;
        if i == 0 {
            a' = {
                b' = 99;
                42
            };
        };
        (a', b')
    };
    fa * 1000 + fb
}

inner_shadow_step_local() -> int {
    r = loop i {
        initial .acc = 0;
        while i < 3;
        pair = match i {
            0 -> {
                (s2, _) = (acc + 10, 0);
                (s2, 1)
            },
            s2 -> (acc + s2, 1),
        };
        (s2, tag) = pair;
        acc' = s2 + tag;
    };
    r.acc
}

main() -> int = destruct_break() * 100000 + nested_primed_b2() + inner_shadow_step_local();
"#;
    // destruct_break: i=0 -> b=1, i=1 -> b=3, i=2 -> b=6, i=3 -> break => 6 -> *100000 = 600000
    // nested_primed_b2: 42099
    // inner_shadow_step_local: i=0 -> 11, i=1 -> 13, i=2 -> 16 => 16
    // total = 642115
    let _ = assert_four_way_dot(
        "b1_b2_destruct_break_and_nested_primed",
        ok_src,
        "int:642115",
    )?;
    Ok(())
}

#[test]
fn t14_mut_method_call_4way_parity() -> TestRes {
    let src_part1 = r#"
struct Counter { n: int }
struct Pair { a: Counter, b: Counter }

Counter.bump(d: int) -> Counter = Counter(n: this.n + d);
Counter.bump_get(d: int) -> (Counter, int) = (Counter(n: this.n + d), this.n);

run_direct() -> int {
    r = loop i {
        initial .c = Counter(n: 10);
        while i < 3;
        c*.bump(d: i);
    };
    r.c.n
}

run_field() -> int {
    r = loop i {
        initial .p = Pair(a: Counter(n: 2), b: Counter(n: 5));
        while i < 3;
        p.a*.bump(d: i + 1);
    };
    r.p.a.n * 10 + r.p.b.n
}

run_index() -> int {
    r = loop i {
        initial .grid = [Counter(n: 10), Counter(n: 20), Counter(n: 30)];
        while i < 3;
        grid[i]*.bump(d: i + 1);
    };
    g0 = r.grid[0] else #outOfBounds -> Counter(n: 0);
    g1 = r.grid[1] else #outOfBounds -> Counter(n: 0);
    g2 = r.grid[2] else #outOfBounds -> Counter(n: 0);
    g0.n + g1.n + g2.n
}

run_pair_ret() -> int {
    r = loop i {
        initial .c = Counter(n: 10);
        initial .acc = 0;
        while i < 3;
        prev = c*.bump_get(d: i + 1);
        acc' = acc + prev;
    };
    r.c.n * 100 + r.acc
}

main() -> int = run_direct() * 100000000 + run_field() * 1000000 + run_index() * 10000 + run_pair_ret();
"#;
    // direct=13, field=85, index=66, pair=1634 -> 1385661634
    let _ = assert_four_way_dot(
        "b3_mut_method_direct_field_index_pair",
        src_part1,
        "int:1385661634",
    )?;

    let src_part2 = r#"
struct Counter { n: int }

Counter.bump(d: int) -> Counter = Counter(n: this.n + d);

run_cond() -> int {
    r = loop i {
        initial .c = Counter(n: 1);
        while i < 4;
        if i mod 2 == 0 {
            c*.bump(d: 10);
        } else {
            c*.bump(d: 1);
        };
    };
    r.c.n
}

run_for_wave() -> int {
    r = loop step {
        initial .grid = [Counter(n: 1), Counter(n: 2), Counter(n: 3)];
        while step < 2;
        for j in 0..<3 {
            grid[j]*.bump(d: step + 1);
        };
    };
    g0 = r.grid[0] else #outOfBounds -> Counter(n: 0);
    g1 = r.grid[1] else #outOfBounds -> Counter(n: 0);
    g2 = r.grid[2] else #outOfBounds -> Counter(n: 0);
    g0.n + g1.n + g2.n
}

run_push() -> int {
    r = loop i {
        initial .xs = [1];
        while i < 3;
        xs*.push(i + 2);
    };
    last = r.xs[3] else #outOfBounds -> 0;
    r.xs.len() * 10 + last
}

run_standalone() -> int = Counter(n: 5)*.bump(d: 7).n;

main() -> int = run_cond() * 1000000 + run_for_wave() * 10000 + run_push() * 100 + run_standalone();
"#;
    // cond=23, for_wave=15, push=44, standalone=12 -> 23154412
    let _ = assert_four_way_dot(
        "b3_mut_method_cond_for_wave_push_standalone",
        src_part2,
        "int:23154412",
    )?;

    let src_part3 = r#"
struct Counter { n: int }

Counter.bump(d: int) -> Counter = Counter(n: this.n + d);
Counter.bump_get(d: int) -> (Counter, int) = (Counter(n: this.n + d), this.n);
step_pair(p: (int, int), d: int) -> (int, int) = (p[0] + d, p[1] + 1);

run_map_index() -> int {
    r = loop i {
        initial .m = Map().set("a", Counter(n: 10)).set("b", Counter(n: 20));
        while i < 2;
        m["a"]*.bump(d: i + 1);
    };
    ca = r.m["a"] else #notFound -> Counter(n: 0);
    cb = r.m["b"] else #notFound -> Counter(n: 0);
    ca.n * 100 + cb.n
}

run_standalone_pair() -> int = Counter(n: 5)*.bump_get(d: 7);

run_tuple_carrier() -> int {
    r = loop i {
        initial .p = (1, 0);
        while i < 3;
        p*.step_pair(i + 1);
    };
    r.p[0] * 10 + r.p[1]
}

run_one_arm_and_annot() -> int {
    r = loop i {
        initial .c = Counter(n: 1);
        while i < 4;
        if i mod 2 == 0 {
            @inline c*.bump(d: 5);
        };
    };
    r.c.n
}

run_for_multi_stmt() -> int {
    r = loop step {
        initial .grid = [Counter(n: 2), Counter(n: 4)];
        while step < 2;
        for j in 0..<2 {
            delta = step + j + 1;
            grid[j]*.bump(d: delta);
        };
    };
    g0 = r.grid[0] else #outOfBounds -> Counter(n: 0);
    g1 = r.grid[1] else #outOfBounds -> Counter(n: 0);
    g0.n + g1.n
}

main() -> int = run_map_index() * 1000000 + run_standalone_pair() * 100000
    + run_tuple_carrier() * 1000 + run_one_arm_and_annot() * 10 + run_for_multi_stmt();
"#;
    // map_index: a=13, b=20 -> 1320 (*1e6 = 1320000000)
    // standalone_pair: 5 (*1e5 = 500000)
    // tuple_carrier: p=(7, 3) -> 73 (*1e3 = 73000)
    // one_arm_and_annot: 1 + 5 + 5 = 11 (*10 = 110)
    // for_multi_stmt: step=0 -> [3, 6], step=1 -> [5, 9] -> 14
    // total = 1320573124
    let _ = assert_four_way_dot(
        "b3_mut_method_map_pair_tuple_annot_for_stmts",
        src_part3,
        "int:1320573124",
    )?;

    // Part 4: default parameter referencing Phase-1 param via call-arg pun & record-field pun
    // alongside atom-bubbling argument (exercises `collect_default_dep_slots` punning paths).
    let src_part4 = r#"
id_x(x: int) -> int = x;
use_pun_def(x: int, y: int = id_x(x:) + { x: }.x) -> int = x + y;
maybe_val(flag: bool) -> int | #bad = if flag then 7 else #bad;
main() -> int {
    ok = use_pun_def(maybe_val(true)) else #bad -> 0;
    err = use_pun_def(maybe_val(false)) else #bad -> 100;
    ok + err
}
"#;
    let _ = assert_four_way_dot("b3_default_param_pun_bubble", src_part4, "int:121")?;
    Ok(())
}

/// A Form 3 bare expression that reads a step-local, the step index, or performs
/// depth-0 per-step mutation/control has no value when no step ran and is skipped
/// when `break;` ends the final step. The loop type must carry `#outOfBounds` /
/// `#skippedByBreak`, so a plain `-> int` annotation is rejected; state-only bare
/// expressions stay `int`.
#[test]
fn t15_step_dependent_bare_expr_carries_zero_step_and_break_atoms() -> TestRes {
    for (label, src, rejected) in [
        (
            "step_local",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; t = 5; acc' = acc + t; t };",
            true,
        ),
        (
            "step_index",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; acc' = acc + 1; acc + i };",
            true,
        ),
        (
            "primed_plus_step_local",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; t = acc + 1; acc' = t; acc' + t };",
            true,
        ),
        (
            "break_skips_step_local",
            "f() -> int = loop i { initial acc = 0; t = acc + 1; if i == 1 { break; }; acc' = t; until acc' > 5; t };",
            true,
        ),
        (
            "call_pun_step_local",
            "id_t(t: int) -> int = t;\nf(n: int) -> int = loop i { initial acc = 0; while i < n; t = acc + 1; acc' = t; id_t(t:) };",
            true,
        ),
        (
            "record_pun_step_local",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; t = acc + 1; acc' = t; { t: }.t };",
            true,
        ),
        (
            "bare_block_primed_taint",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; { acc' = acc + 1; acc' } };",
            true,
        ),
        (
            "bare_mut_method_taint",
            "struct C { n: int }\nC.inc() -> (C, int) = (C(n: this.n + 1), this.n);\nf(n: int) -> int = loop i { initial c = C(n: 0); while i < n; { c*.inc(); c.n } };",
            true,
        ),
        (
            "bare_nested_mut_method_pun",
            "struct C { n: int }\nC.add(t: int) -> (C, int) = (C(n: this.n + t), this.n);\nf(n: int) -> int = loop i { initial acc = 0; while i < n; t = 5; acc' = acc + t; loop j { initial c = C(n: 0); while j < 1; { c*.add(t:); c.n } } };",
            true,
        ),
        (
            "bare_block_decl_primed_taint",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; { @pure acc' = acc + 1; acc' } };",
            true,
        ),
        (
            "state_only_nested_fn_return",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; acc' = acc + 1; { h(x: int = 1) -> int { return x + acc'; } h(2) } };",
            false,
        ),
        (
            "state_only_bare",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; t = 5; acc' = acc + t; acc };",
            false,
        ),
        (
            "state_only_primed",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; t = 5; acc' = acc + t; acc' };",
            false,
        ),
        (
            "state_only_nested_loop_and_lambda",
            "f(n: int) -> int = loop i { initial acc = 0; while i < n; acc' = acc + 1; ((k: int = 1) -> loop j { initial s = k; while j < 2; s' = s + 1; s' })(acc') };",
            false,
        ),
        (
            "state_only_nested_for",
            "f(n: int) -> [int] = loop i { initial acc = 0; while i < n; acc' = acc + 1; for k in 0..<2 where k >= 0 { acc' + k } };",
            false,
        ),
        (
            "until_only_step_local",
            "f(n: int) -> int = loop i { initial acc = 0; t = acc + 1; acc' = t; until acc' >= n; t };",
            false,
        ),
        (
            "loop_push_effect_with_step_bare_requires_oob",
            "f(n: int, out: OutStream(int)) -> int = loop i {\n\
                 while i < n;\n\
                 out <- i;\n\
                 i\n\
             };\n",
            true,
        ),
    ] {
        let mut interner = Interner::new();
        let (parsed, _, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
        assert!(
            parsed.errors.is_empty(),
            "[{label}] parse: {:?}",
            parsed.errors
        );
        let unhandled = typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::diag::E_UNHANDLED_FAILURE);
        assert_eq!(unhandled, rejected, "[{label}] diags: {:?}", typed.diags);
        assert_eq!(
            typed.has_errors(),
            rejected,
            "[{label}] diags: {:?}",
            typed.diags
        );
    }

    let src = r#"
zero_or_last(n: int) -> int | #outOfBounds = loop i {
    initial acc = 0;
    while i < n;
    t = 5;
    acc' = acc + t;
    t
};

skipped(n: int) -> int | #outOfBounds | #skippedByBreak = loop i {
    initial acc = 0;
    while i < n;
    if i == 1 { break; };
    t = acc + 1;
    acc' = t;
    t
};

main() -> int {
    z0 = zero_or_last(0) else #outOfBounds -> 70;
    z3 = zero_or_last(3) else #outOfBounds -> 70;
    s0 = skipped(0) else #outOfBounds -> 100 else #skippedByBreak -> 200;
    s1 = skipped(1) else #outOfBounds -> 100 else #skippedByBreak -> 200;
    s3 = skipped(3) else #outOfBounds -> 100 else #skippedByBreak -> 200;
    z0 * 10000 + z3 * 1000 + s0 + s1 + s3
}
"#;
    // 70 * 10000 + 5 * 1000 + 100 + 1 + 200 = 705301
    let _ = assert_four_way_dot("step_dependent_bare_atoms", src, "int:705301")?;
    Ok(())
}
