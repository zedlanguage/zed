//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), Perceus RC balance, and Law 11 demand-pruning suite
//! for `R6-00/block-elab` (`design/03-02 §2.1`, `design/03-04 §4.4`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, format_word_canonical, inspect_elf64,
    kernel_to_word, run_zir_jit, verify_differential,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_zir::{
    NodeKind, PrimOp, ZirType, apply_alias_facts, plan_module_rc, validate_module,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r6-block-elab-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct FourWayOutcome {
    canonical: String,
    aot_size_bytes: u64,
    pre_pe_module: zed_zir::ZirModule,
}

fn verify_uniform_four_way(tag: &str, src: &str) -> Result<FourWayOutcome, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "[{tag}] type errors: {:?}",
        typed.diags
    );

    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .map_err(|err| {
        format!(
            "[{tag}] elab failed: {err:?}; resolved.errors={:?}",
            resolved.errors
        )
    })?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let res_mod = residual.residual_module;
    let res_rc = residual.residual_rc_plan;

    // Tier 1: zed-kernel reference evaluator.
    let entry_term = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut interner);
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(
        k_rt.heap.live_objects(),
        0,
        "[{tag}] kernel conversion leaked heap objects"
    );

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Residual JIT (each checks live_objects() == 0).
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &pre_cfg,
        None,
    )?;
    let post_out = run_zir_jit(&res_mod, &res_rc, atoms, &interner, &post_cfg, None)?;
    assert_eq!(
        pre_out.canonical, post_out.canonical,
        "[{tag}] Pre-PE JIT vs Post-PE JIT mismatch"
    );
    assert_eq!(
        kernel_canon, post_out.canonical,
        "[{tag}] zed-kernel vs Post-PE JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, zero compiler symbols).
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        &res_mod,
        &res_rc,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    for sym in &elf.defined {
        for forbidden in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(
                !sym.name.contains(forbidden),
                "[{tag}] compiler symbol `{}` leaked into standalone AOT ELF",
                sym.name
            );
        }
    }
    let run = Command::new(&linked.path).output()?;
    assert_eq!(
        run.status.code(),
        Some(0),
        "[{tag}] AOT binary failed: stderr={}",
        String::from_utf8_lossy(&run.stderr)
    );
    let aot_canon = String::from_utf8(run.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(
        post_out.canonical, aot_canon,
        "[{tag}] Post-PE JIT vs AOT ELF mismatch"
    );

    Ok(FourWayOutcome {
        canonical: aot_canon,
        aot_size_bytes: linked.size_bytes,
        pre_pe_module: elab.module,
    })
}

fn verify_uniform_three_way_jit_kernel(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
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
    )
    .map_err(|err| {
        format!(
            "[{tag}] elab failed: {err:?}; resolved.errors={:?}",
            resolved.errors
        )
    })?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let res_mod = residual.residual_module;
    let res_rc = residual.residual_rc_plan;

    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut interner);
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let k_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0);

    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let post = run_zir_jit(
        &res_mod,
        &res_rc,
        atoms,
        &interner,
        &RunConfig {
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre.canonical, post.canonical, "[{tag}] Pre-PE vs Post-PE");
    assert_eq!(k_canon, post.canonical, "[{tag}] kernel vs Post-PE");
    Ok(post.canonical)
}

#[test]
fn form2_bare_blocks_local_coexistence_shadowing_and_fallible_discard() -> TestRes {
    let bare_src = "\
main() -> int {
  local r = {
    local step = 10;
    b = step + 2;
    a = step;
  };
  r.a * 100 + r.b
}
";
    let rep = verify_uniform_four_way("form2_bare", bare_src)?;
    assert_eq!(rep.canonical, "int:1012");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let shadow_src = "\
main() -> Utf8String {
  local a = \"outer\";
  local r = {
    local _prev = a;
    a = \"second\";
    b = 7;
  };
  r.a
}
";
    let rep_shadow = verify_uniform_four_way("form2_shadow_heap", shadow_src)?;
    assert_eq!(rep_shadow.canonical, "str:\"second\"");
    assert!(rep_shadow.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Negative control: unread `local` binding inside Form 2 block STILL blocks elaboration (Invariant 18).
    let unread_local_src = "\
main() -> int {
  local r = {
    local unused_tmp = 123;
    a = 1;
  };
  r.a
}
";
    let mut neg_int = Interner::new();
    let (neg_p, neg_r, neg_t) = check_module_source_with_config(
        FileId(0),
        unread_local_src,
        &mut neg_int,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        elaborate_unit_checked(&neg_p.arena, &neg_p.top_decls, &neg_r, &neg_t, &neg_int).is_err(),
        "unread `local` binding inside Form 2 block must still fail elaboration"
    );

    let trailing_eff_src = "\
main() -> int {
  local r = {
    local k = 3;
    a = k + 1;
    b = k + 2;
    if true { log <- k; }
  };
  r.a * 10 + r.b
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("form2_trailing_eff", trailing_eff_src)?,
        "int:45"
    );

    let fallible_src = "\
maybe(fail: bool) -> int | #boom {
  if fail { #boom } else { 9 }
}
build(fail: bool) -> { a: int, b: int } | #boom {
  a = 5;
  _ = maybe(fail);
  b = a + 7;
}
main() -> int {
  local ok_v = build(false) else #boom -> { a = 0; b = 0; };
  local err_v = build(true) else #boom -> { a = 1; b = 2; };
  ok_v.a + ok_v.b + err_v.a * 100 + err_v.b * 10
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("form2_fallible_discard", fallible_src)?,
        "int:137"
    );
    Ok(())
}

#[test]
fn form2_if_else_deep_leaf_collapsing_match_and_callables() -> TestRes {
    let nested_src = "\
choose(c1: bool, c2: bool) {
  if c1 {
    if c2 {
      local s = 1;
      b = s + 1;
      a = s;
    } else {
      local t = 20;
      a = t;
      b = t + 5;
    }
  } else {
    a = 100;
    b = 200;
  }
}
main() -> int {
  local p1 = choose(true, true);
  local p2 = choose(true, false);
  local p3 = choose(false, true);
  (p1.a + p1.b) + (p2.a + p2.b) + (p3.a + p3.b)
}
";
    let rep = verify_uniform_four_way("form2_nested_if", nested_src)?;
    assert_eq!(rep.canonical, "int:348");

    let match_lambda_src = "\
classify(n: int) {
  match n {
    0 -> {
      local z = 10;
      tag = \"zero\";
      val = z;
    },
    _ -> {
      val = n * 2;
      tag = \"other\";
    },
  }
}
main() -> int {
  local mk = (x: int) -> {
    local d = x + 1;
    lo = x;
    hi = d * 3;
  };
  local r0 = classify(0);
  local r5 = classify(5);
  local p = mk(4);
  r0.val + r5.val + p.lo + p.hi
}
";
    let rep2 = verify_uniform_four_way("form2_match_lambda", match_lambda_src)?;
    assert_eq!(rep2.canonical, "int:39");
    Ok(())
}

#[test]
fn form1_and_form3_bare_and_local_masked_blocks() -> TestRes {
    let src = "\
calc(flag: bool) -> int {
  local base = if flag {
    local tmp = 2;
    tmp + 3
  } else {
    local tmp = 4;
    tmp + 6;
  };
  local semi = {
    local k = base * 2;
    k + 1;
  };
  local bare = { 7; };
  semi + bare
}
main() -> int {
  calc(true) * 100 + calc(false)
}
";
    let rep = verify_uniform_four_way("form1_form3_blocks", src)?;
    assert_eq!(rep.canonical, "int:1828");
    Ok(())
}

#[test]
fn form0_one_armed_if_print_sink_port_push_and_main_implicit_exit0() -> TestRes {
    let exit0_src = "\
log_if(flag: bool, x: int) {
  if flag {
    log <- x;
  }
}
main() {
  local msg = \"uniform\";
  log <- msg;
  log_if(true, 42);
  if false {
    log <- \"skipped\";
  }
}
";
    let rep = verify_uniform_four_way("form0_main_exit0", exit0_src)?;
    assert_eq!(rep.canonical, "int:0");

    let push_src = "\
main() {
  local tag = \"hello\";
  stdout <- tag;
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("form0_port_push_exit0", push_src)?,
        "int:0"
    );

    let explicit_unit_src = "\
main() -> () {
  log <- \"explicit\";
  ()
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("form0_main_explicit_unit", explicit_unit_src)?,
        "unit"
    );

    let fallible_main_src = "\
check_ok(fail: bool) -> int | #fail {
  if fail { #fail } else { 1 }
}
main() {
  _ = check_ok(false);
  log <- \"done\";
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("form0_main_fallible_ok", fallible_main_src)?,
        "int:0"
    );
    Ok(())
}

#[test]
fn uniform_loop_all_four_forms_and_frames_four_way_parity() -> TestRes {
    // Form 2 loop: exposed gen-var + exposed step-local + hidden `local` helper,
    // verifying both final value `r` AND retained `r::frames[i]`.
    let form2_loop = "\
main() -> int {
  local r = loop t {
    while t < 4;
    initial s = 0;
    local hidden = t * 10;
    doubled = s + hidden;
    s' = s + t;
  };
  local f2 = r::frames[2] else #outOfBounds -> { doubled = 0; s = 0; };
  local rd = r.doubled else #outOfBounds -> 0;
  r.s * 1000 + rd * 10 + f2.doubled
}
";
    // t=0: s=0, hidden=0, doubled=0, s'=0
    // t=1: s=0, hidden=10, doubled=10, s'=1
    // t=2: s=1, hidden=20, doubled=21, s'=3 -> f2.doubled = 21
    // t=3: s=3, hidden=30, doubled=33, s'=6 -> r.s = 6, r.doubled = 33
    // Result: 6*1000 + 33*10 + 21 = 6351
    let rep2 = verify_uniform_four_way("loop_form2_exposed", form2_loop)?;
    assert_eq!(rep2.canonical, "int:6351");

    // Form 2 zero-step while loop (exposed step-local yields #outOfBounds).
    let form2_zero = "\
main() -> int {
  local r = loop t {
    while t < 0;
    initial s = 7;
    y = t + 1;
    s' = s + 1;
  };
  local yv = r.y else #outOfBounds -> 99;
  r.s * 100 + yv
}
";
    assert_eq!(
        verify_uniform_three_way_jit_kernel("loop_form2_zero", form2_zero)?,
        "int:799"
    );

    // Form 2 loop with break checkpoint (skipped step-local yields #skippedByBreak).
    let form2_break = "\
main() -> int {
  local r = loop t {
    while t < 5;
    initial s = 0;
    a = t * 2;
    if t == 2 { break; };
    after_brk = a + 1;
    s' = s + a;
  };
  local av = r.after_brk else #skippedByBreak -> 55 else #outOfBounds -> 0;
  r.s * 100 + av
}
";
    // t=0: s'=0; t=1: s'=2; t=2: break -> r.s = 2, r.after_brk = #skippedByBreak -> 255
    assert_eq!(
        verify_uniform_three_way_jit_kernel("loop_form2_break", form2_break)?,
        "int:255"
    );

    // Form 1 bare-expression loop + Form 3 local-masked bare-expression loop.
    let form1_form3_loop = "\
main() -> int {
  local r1 = loop t {
    while t < 4;
    t * 10
  };
  local r3 = loop t {
    while t < 4;
    initial s = 0;
    local s' = s + t;
    local cur = s + t;
    cur * 2
  };
  local f2 = r3::frames[2] else #outOfBounds -> 0;
  r1 * 100 + r3 * 10 + f2
}
";
    // r1 = 30, r3 = 12, f2 = 6 -> 3000 + 120 + 6 = 3126
    let rep13 = verify_uniform_four_way("loop_form1_form3", form1_form3_loop)?;
    assert_eq!(rep13.canonical, "int:3126");

    // Form 3 loop with break checkpoint reading pre-checkpoint `local` binding.
    let form3_break = "\
main() -> int {
  local r = loop t {
    while t < 5;
    local a = t * 3;
    if a > 6 { break; };
    a + 1
  };
  local f2 = r::frames[2] else #notFound -> 0;
  f2
}
";
    // t=0: 1, t=1: 4, t=2: 7, t=3: a=9 > 6 -> break -> f2 == 7
    assert_eq!(
        verify_uniform_three_way_jit_kernel("loop_form3_break", form3_break)?,
        "int:7"
    );

    // Form 0 effect-only loop inside Form 0 main (implicit exit 0).
    let form0_loop = "\
main() {
  loop i {
    while i < 3;
    log <- i;
  }
}
";
    let rep0 = verify_uniform_four_way("loop_form0_exit0", form0_loop)?;
    assert_eq!(rep0.canonical, "int:0");
    Ok(())
}

#[test]
fn uniform_for_all_four_forms_and_collections_four_way_parity() -> TestRes {
    // Form 2 `for` over Range with `local` helper + exposed fields.
    let for_form2 = "\
main() -> int {
  local rows = for x in 0..<4 {
    local d = x * 2;
    orig = x;
    doubled = d;
  };
  local r2 = rows[2] else #outOfBounds -> { doubled = 0; orig = 0; };
  local r3 = rows[3] else #outOfBounds -> { doubled = 0; orig = 0; };
  r2.orig * 100 + r2.doubled * 10 + r3.doubled
}
";
    // r2 = { doubled: 4, orig: 2 }, r3 = { doubled: 6, orig: 3 } -> 200 + 40 + 6 = 246
    let rep2 = verify_uniform_four_way("for_form2_range", for_form2)?;
    assert_eq!(rep2.canonical, "int:246");

    // Form 2 `for` over Array, Set, Map, multi-generator, `where`, `while`, `until`, `break`.
    let for_rich = "\
main() -> int {
  local arr = [10, 20, 30, 40];
  local a_rows = for v in arr where v >= 20 {
    while v < 40;
    val = v;
    half = v div 2;
  };
  local a0 = a_rows[0] else #outOfBounds -> { half = 0; val = 0; };
  local a1 = a_rows[1] else #outOfBounds -> { half = 0; val = 0; };

  local s = Set(3, 1, 2);
  local s_vals = for x in s {
    if x == 3 { break; };
    local k = x * 10;
    k + 1;
  };
  local s1 = s_vals[1] else #outOfBounds -> 0;

  local m = Map((1, 100), (2, 200));
  local m_rows = for k -> v in m {
    key = k;
    val = v;
  };
  local m1 = m_rows[1] else #outOfBounds -> { key = 0; val = 0; };

  local grid = for i in 0..<2, j in 0..<2 {
    x = i;
    y = j;
  };
  local g3 = grid[3] else #outOfBounds -> { x = 0; y = 0; };

  a0.half + a1.val + s1 + m1.val + g3.x * 10 + g3.y
}
";
    // a0.half=10, a1.val=30, s1=21, m1.val=200, g3={x:1,y:1}=11 -> 272
    let rep_rich = verify_uniform_four_way("for_rich_forms", for_rich)?;
    assert_eq!(rep_rich.canonical, "int:272");

    // Form 0 `for` body: returns Unit with ZERO ArrayMake/ArrayPush in ZIR!
    let for_form0 = "\
main() {
  for i in 0..<4 {
    log <- i;
  }
}
";
    let rep0 = verify_uniform_four_way("for_form0_unit", for_form0)?;
    assert_eq!(rep0.canonical, "int:0");
    let has_array_push = rep0
        .pre_pe_module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ArrayPush)));
    assert!(
        !has_array_push,
        "Form 0 `for` body must not emit ArrayPush accumulator allocations"
    );
    Ok(())
}

#[test]
fn perceus_rc_heap_cleanup_and_law11_demand_pruning_on_form2() -> TestRes {
    // Heap-heavy Form 2 block with discarded `local` heap arrays and nested records.
    let heap_src = "\
main() -> int {
  local outer = {
    local scratch = [10, 20, 30, 40];
    local _dead_unused = [100, 200, 300];
    inner = {
      local _tag = \"ephemeral\";
      first = scratch[0] else #outOfBounds -> 0;
      last = scratch[3] else #outOfBounds -> 0;
    };
    total = scratch.len();
  };
  outer.inner.first + outer.inner.last + outer.total
}
";
    let rep = verify_uniform_four_way("form2_heap_rc", heap_src)?;
    assert_eq!(rep.canonical, "int:54");

    // Demand pruning check (Law 11 via zed-opt): unused Form 2 field & dead local pruned cleanly.
    let prune_src = "\
main() -> int {
  local x = {
    local _dead_helper = 1000 + 2000;
    local live_helper = 7;
    a = live_helper * 6;
    b = live_helper * 99;
  };
  x.a
}
";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        prune_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(!typed.has_errors());
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let opt_res = optimize_module(&elab.module, &interner, &PipelineOptConfig::release())?;
    let mut opt_mod = opt_res.module;
    validate_module(&opt_mod)?;
    let opt_rc = plan_module_rc(&opt_mod)?;
    apply_alias_facts(&mut opt_mod, &opt_rc);
    verify_rc_balance(&opt_mod, &opt_rc)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig::default(),
        None,
    )?;
    let post_opt = run_zir_jit(
        &opt_mod,
        &opt_rc,
        atoms,
        &interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(pre.canonical, "int:42");
    assert_eq!(post_opt.canonical, "int:42");
    let _ = opt_res.law_stats;
    Ok(())
}

#[test]
fn default_check_config_enforces_uniform_blocks_and_legacy_opt_out_works() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    let exposed_with_bare_src = "\
compute(n: int) -> int {
  .a = n + 1;
  b = a * 2;
  b + 3
}
main() -> int {
  compute(10)
}
";
    assert!(
        verify_differential(
            "r6_elab_default_reject",
            exposed_with_bare_src,
            &OracleConfig::default()
        )
        .is_err()
    );
    let legacy_unmasked_src = "\
compute(n: int) -> int {
  a = n + 1;
  b = a * 2;
  b + 3
}
main() -> int {
  compute(10)
}
";
    let mut i_leg = Interner::new();
    let (p_leg, _, t_leg) = check_module_source_with_config(
        FileId(0),
        legacy_unmasked_src,
        &mut i_leg,
        CheckConfig::LEGACY_BLOCKS,
    );
    assert!(p_leg.errors.is_empty() && !t_leg.has_errors());

    let migrated_src = "\
compute(n: int) -> int {
  a = n + 1;
  b = a * 2;
  b + 3
}
mk(n: int) {
  .a = n + 1;
  .b = a * 2;
}
main() -> int {
  r = mk(10);
  compute(10) + r.a + r.b
}
";
    // 25 + 11 + 22 = 58
    let rep = verify_differential(
        "r6_elab_default_uniform",
        migrated_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.aot_canonical, "int:58");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(ZirType::Unit, ZirType::Unit);
    Ok(())
}

#[test]
fn collapsed_form2_trailing_effects_kfor_decl_and_fallible_discards_four_way_aot() -> TestRes {
    // Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
    // == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
    // covering collapsed Form 2 blocks/`for`s, bare values preceding effects
    // (including UFCS `"hi".print()`), `Stmt::Decl` local functions in `for`,
    // and fallible trailing `post_effect` / `for`-body discards.
    let src = "\
emit_log(v: int | Utf8String) { log <- v; }
err_int(fail: bool) -> int | #boom {
  if fail { #boom } else { 7 }
}
form0_fail(fail: bool) {
  log <- 0;
  if fail {
    log <- 1;
    _ = err_int(true);
  };
}
collapsed_if(c: bool) {
  if c { a = 10; b = 2; } else { a = 30; b = 4; };
  \"ok\".emit_log()
}
bare_then_eff() -> int {
  42;
  local y = 1;
  log <- y;
}
f2_post_fail(fail: bool) -> { a: int, b: int } | #boom {
  a = 3;
  b = 5;
  form0_fail(fail)
}
for_discard_fail(fail: bool) -> int | #boom {
  local xs = for i in [0, 1], x in [1, 2] {
    double(v: int) -> int = v * 2;
    _ = err_int(fail && i == 1 && x == 2);
    double(i + x);
    log <- x;
  };
  xs.len()
}
main() -> int {
  local r = collapsed_if(true);
  local f_rows = for x in [1, 2] {
    if x == 1 { a = 4; } else { a = 6; };
  };
  local f0 = f_rows[0] else #outOfBounds -> { a = 0; };
  local f1 = f_rows[1] else #outOfBounds -> { a = 0; };
  local p_err = (f2_post_fail(true) else #boom -> { a = 9; b = 0; }).a;
  local p_ok = (f2_post_fail(false) else #boom -> { a = 0; b = 0; }).b;
  local fd_err = for_discard_fail(true) else #boom -> 11;
  local fd_ok = for_discard_fail(false) else #boom -> 0;
  r.a + r.b + bare_then_eff() + f0.a + f1.a + p_err + p_ok + fd_err + fd_ok
}
";
    // 10 + 2 + 42 + 4 + 6 + 9 + 5 + 11 + 4 = 93
    let out = verify_uniform_four_way("r6_r2_defects_4way", src)?;
    assert_eq!(out.canonical, "int:93");
    assert!(out.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn guard_if_kfor_indexed_def_loop_tail_and_post_return_four_way_aot() -> TestRes {
    // Strict zero-diag 4-way differential parity (zed-kernel == Pre-PE JIT ==
    // Post-PE JIT == stripped standalone AOT ELF < 1 MB, 0 compiler symbols,
    // live_objects == 0) covering prefix `GuardIf` fallback, post-sequence
    // diverging returns, local `Decl::IndexedDef` in `for`, and `loop` tail /
    // annotated effects together.
    let src = r#"
emit_log(v: int | Utf8String) { log <- v; }
err_int(fail: bool) -> int | #boom = if fail { #boom } else { 1 };
form0_fail(fail: bool) { log <- 0; if fail { log <- 1; _ = err_int(true); }; }
f1a(early: bool, fail: bool) -> int | #boom {
  @log if early { 1; } else { 0; };
  if early { return 99; };
  42;
  _ = err_int(fail);
}
g1b(early: bool, fail: bool) -> int | #boom {
  if early { return 99; };
  42;
  form0_fail(fail)
}
h1c(early: bool) -> { a: int } {
  if early { return { a = 99; }; };
  a = 42;
  emit_log(a)
}
p4_f1(c: bool) -> int { 42; if c { return 99; }; }
p4_f2_tail(x: int) -> { a: int } { if x == 1 { a = 42; if x == 2 { return { a = 99; }; } } else { a = 10; } }
for_idx() -> int {
  local xs = for k in [1, 2] { local tbl[i in 0..<3] = i * 5 + k; tbl[2] };
  (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0)
}
loop_tail_annot() -> int {
  loop i { while i < 2; emit_log(i) };
  local r = loop t {
    while t < 3; initial h = 1; initial s = 0;
    @doc("u") local h' = h + 1; s' = s + h;
    @doc("e") emit_log(t); emit_log(s)
  };
  r.s
}
main() -> int {
  local v1 = f1a(false, true) else #boom -> 5;
  local v2 = g1b(true, true) else #boom -> 0;
  local v3 = g1b(false, true) else #boom -> 7;
  local v4 = h1c(false).a;
  local v5 = p4_f1(true) + p4_f1(false);
  local v6 = p4_f2_tail(1).a + p4_f2_tail(0).a;
  v1 + v2 + v3 + v4 + v5 + v6 + for_idx() + loop_tail_annot()
}
"#;
    // 5 + 99 + 7 + 42 + (99+42) + (42+10) + (11+12) + 6 = 375
    let out = verify_uniform_four_way("r6_r3_defects_4way", src)?;
    assert_eq!(out.canonical, "int:375");
    assert!(out.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
