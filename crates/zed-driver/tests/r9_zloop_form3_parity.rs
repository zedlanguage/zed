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
    acc
};

popcount_loop8(x: int[0..=255]) -> int = loop i {
    initial acc = 0;
    while i < 8;
    acc' = acc + bitAnd(shr(x, i), 1);
    acc
};

sum_positive(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = if v > 0 { acc + v } else { acc };
    acc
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
                        if inner.region == *body
                            && matches!(inner.kind, NodeKind::Prim(PrimOp::ArraySet))
                        {
                            theta_array_sets += 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    assert_eq!(theta_count, 1, "expected 1 Theta in popcount_loop8");
    assert_eq!(
        theta_array_sets, 1,
        "PostTheta popcount_loop8 must emit only the gen_state ArraySet (zero bare locals slot)"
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
    finalize(acc, cnt) + bias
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
        acc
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
        acc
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
    x
};

maybe_lt(i: int, n: int, fail_at: int) -> bool | #stop =
    if i == fail_at { #stop } else { i < n };

fallible_no_frames(n: int, fail_at: int) -> int | #stop = loop i {
    initial acc = 5;
    while maybe_lt(i, n, fail_at);
    acc' = acc + 3;
    acc
};

fallible_with_frames(n: int, fail_at: int) -> int | #stop {
    r = loop i {
        initial acc = 2;
        while maybe_lt(i, n, fail_at);
        if i == 3 { break; };
        acc' = acc + 4;
        acc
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
step_sum(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    bonus = if v > 10 {
        acc' = acc + v;
        v - 10
    } else {
        0
    };
    acc + bonus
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
    acc + bonus
};

idx_and_frames() -> int {
    r = loop i {
        initial acc = 0;
        while i < 3;
        acc' = acc + i + 1;
        acc * 10 + i
    };
    f0 = r::frames[0] else #outOfBounds -> 0;
    f1 = r::frames[1] else #outOfBounds -> 0;
    f2 = r::frames[2] else #outOfBounds -> 0;
    r * 1000 + f0 + f1 + f2
}

main() -> int {
    s1 = step_sum([15]);
    s2 = step_sum([15, 20]);
    s3 = step_sum([5, 12, 3]);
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
        acc + i
    };
    b_val = rb else #skippedByBreak -> 77 else #outOfBounds -> 0;
    bf1 = rb::frames[1] else #outOfBounds -> 0;
    ru = loop i {
        initial acc = 1;
        acc' = if acc < 4 { acc + 1 } else { acc };
        until acc' == acc;
        acc * 10 + i
    };
    b_val + bf1 + ru
}

heap_post_theta_and_per_step() -> int {
    xs = loop i {
        initial out = [1];
        while i < 3;
        out' = out.push(i + 2);
        out
    };
    ys_len = loop i {
        initial buf = [10];
        while i < 2;
        buf' = buf.push(i + 20);
        buf.len() + i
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
    loop j { initial s = acc; while j < 2; s' = s + 1; until s' >= 12; s }
};
nested_fn_and_lambda_ret(n: int) -> int = loop i {
    initial acc = 4;
    while i < n;
    acc' = acc + 3;
    {
        helper(x: int) -> int { return x + acc; }
        lam = (y: int) -> { return y + acc; };
        helper(1) + lam(2)
    }
};
punned_post_theta_and_per_step(n: int) -> int {
    a = loop i { initial acc = 5; while i < n; acc' = acc + 2; { acc: }.acc };
    b = loop i { initial acc = 1; while i < 3; acc' = acc + 2; add1(i:) + { i: }.i + acc };
    a * 100 + b
}
nested_loop_capturing_step_var() -> int = loop i {
    initial acc = 1;
    while i < 3;
    acc' = acc + 1;
    loop j { initial s = acc; while j < 2; s' = s + i; s }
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
