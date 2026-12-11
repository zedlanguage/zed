//! End-to-end uniform four-form block conformance suite (`R6-00/block-verify`,
//! `design/03-02 §2.1`, `design/03-04 §4.4`, `design/03-06 §6.1`,
//! `design/04-03 §1.3`) covering default `CheckConfig::UNIFORM_BLOCKS` through
//! `zed-driver`, Forms 0–3, transitive `readsExternal`/`writesExternal` call &
//! callback inheritance, rich diagnostics + verified repairs, single-binding
//! shorthand parse/format round-trip, loop/for bodies, and 4-way differential
//! parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{
    CheckConfig, E_BRANCH_BINDING_MISMATCH, E_BRANCH_SHAPE_MISMATCH, E_DEAD_EFFECTLESS_BLOCK,
    E_EMPTY_BLOCK_VALUE, E_MULTIPLE_BARE_EXPRESSIONS, E_UNMASKED_BLOCK_BINDING, ExternalEffects,
    check_module_source_with_config, elaborate_unit_checked,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_with_mode, format_word_canonical, inspect_elf64,
    kernel_to_word, run_zir_jit, verify_differential_with_mode,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::Decl;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r6-block-records-{tag}-{}-{seq}",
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

fn compile_default(src: &str) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    Ok(compile_source_with_mode(
        "r6_block_records.zed",
        src,
        CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        },
        SyntaxMode::Legacy,
    )?)
}

fn diag_codes(unit: &zed_driver::CompiledUnit) -> Vec<&'static str> {
    unit.diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn apply_driver_repair_and_verify_clean(
    src: &str,
    code: &str,
    repair_idx: usize,
) -> Result<String, Box<dyn Error>> {
    let unit = compile_default(src)?;
    let diag = unit
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == code)
        .ok_or_else(|| format!("expected {code}, got {:?}", diag_codes(&unit)))?;
    let opt = diag
        .repairs
        .get(repair_idx)
        .ok_or_else(|| format!("missing repair #{repair_idx} on {code}"))?;
    let patched = opt.apply(src, unit.file_id)?;
    let rechecked = compile_default(&patched)?;
    assert!(
        !rechecked.has_errors(),
        "repair #{repair_idx} for {code} left errors:\n{patched}\ndiags:\n{}",
        rechecked.render_diagnostics(DiagFormat::Plain)
    );
    Ok(patched)
}

fn verify_four_way_uniform(tag: &str, src: &str) -> Result<(String, u64), Box<dyn Error>> {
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
    )?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;

    // Tier 1: zed-kernel reference evaluator.
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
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
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel leaked objects");

    // Tier 2 & Tier 3: Pre-PE JIT and Post-PE residual JIT (`live_objects() == 0` enforced inside runner).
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
    assert_eq!(pre.canonical, post.canonical, "[{tag}] Pre-PE != Post-PE");
    assert_eq!(kernel_canon, post.canonical, "[{tag}] kernel != Post-PE");

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, zero compiler symbols).
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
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
        "[{tag}] AOT ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf = inspect_elf64(&fs::read(&linked.path)?)?;
    for sym in &elf.defined {
        for forbidden in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(
                !sym.name.contains(forbidden),
                "[{tag}] compiler symbol `{}` leaked into AOT ELF",
                sym.name
            );
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "[{tag}] AOT failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let aot_canon = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(post.canonical, aot_canon, "[{tag}] Post-PE != AOT ELF");
    Ok((aot_canon, linked.size_bytes))
}

#[test]
fn form0_emptiness_dead_blocks_transitive_effects_and_one_armed_if() -> TestRes {
    // 1. Empty Form 0 blocks (`{ print(1); }`, `{ local _t = 1; }`, one-armed `if c { print(1); }`)
    //    are unassignable (`E_EMPTY_BLOCK_VALUE`) and statically rejected when pure/effectless (`E_DEAD_EFFECTLESS_BLOCK`).
    let empty_assign = "f(c: bool) -> int { local x = if c { print(1); }; x }\n";
    let u_empty_assign = compile_default(empty_assign)?;
    assert!(
        diag_codes(&u_empty_assign).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE on Form 0 if, got {:?}",
        diag_codes(&u_empty_assign)
    );

    let eff_block_assign = "f() -> int { local x = { print(1); }; x }\n";
    let u_eff_assign = compile_default(eff_block_assign)?;
    assert!(
        diag_codes(&u_eff_assign).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE on Form 0 block, got {:?}",
        diag_codes(&u_eff_assign)
    );

    let local_only_assign = "f() -> int { local x = { local _t = 1; }; x }\n";
    let u_local_assign = compile_default(local_only_assign)?;
    assert!(
        diag_codes(&u_local_assign).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE on local-only block, got {:?}",
        diag_codes(&u_local_assign)
    );

    let dead_empty = "noop() { }\n";
    let u_dead_empty = compile_default(dead_empty)?;
    assert!(
        diag_codes(&u_dead_empty).contains(&E_DEAD_EFFECTLESS_BLOCK),
        "expected E_DEAD_EFFECTLESS_BLOCK on empty fn, got {:?}",
        diag_codes(&u_dead_empty)
    );

    let dead_local = "noop() { local _t = 1; }\n";
    let u_dead_local = compile_default(dead_local)?;
    assert!(
        diag_codes(&u_dead_local).contains(&E_DEAD_EFFECTLESS_BLOCK),
        "expected E_DEAD_EFFECTLESS_BLOCK on local-only fn, got {:?}",
        diag_codes(&u_dead_local)
    );

    // 2. Direct external write, transitive call chain, and callback `writesExternal` accepted in Form 0
    //    through `zed-driver::compile_source`; plus pull/push port `readsExternal`/`writesExternal` facts.
    let driver_effects_src = "\
leaf_write(s: Utf8String) { log <- s; }
mid_write(s: Utf8String) { leaf_write(s); }
top_write(c: bool) {
  if c {
    local msg = \"hi\";
    mid_write(msg);
  };
}
invoke(cb: int -> int, v: int) -> int { cb(v) }
writer_cb(v: int) -> int {
  log <- v;
  v + 1
}
pure_cb(v: int) -> int { v + 1 }
call_writer_cb(v: int) { _ = invoke(writer_cb, v); }
call_lambda_cb(v: int) { _ = invoke(x -> { log <- x; x + 1 }, v); }
call_pure_cb(v: int) -> int { invoke(pure_cb, v) }
";
    let u_eff = compile_default(driver_effects_src)?;
    assert!(
        !u_eff.has_errors(),
        "valid Form 0 transitive/callback writers failed:\n{}",
        u_eff.render_diagnostics(DiagFormat::Plain)
    );
    let port_effects_src = "\
clk = 0 with pull();
leaf_write(s: Utf8String) { m.stdout <- s; }
mid_write(s: Utf8String) { leaf_write(s); }
top_write(c: bool) {
  if c {
    local msg = \"hi\";
    mid_write(msg);
  };
}
invoke(cb: int -> int, v: int) -> int { cb(v) }
writer_cb(v: int) -> int {
  m.stdout <- v;
  v + 1
}
pure_cb(v: int) -> int { v + 1 }
call_writer_cb(v: int) { _ = invoke(writer_cb, v); }
call_lambda_cb(v: int) { _ = invoke(x -> { m.stdout <- x; x + 1 }, v); }
read_pull() { clk }
trans_read() { read_pull() }
call_pure_cb(v: int) -> int { invoke(pure_cb, v) }
";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        port_effects_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(!typed.has_errors());
    for name in [
        "leaf_write",
        "mid_write",
        "top_write",
        "writer_cb",
        "call_writer_cb",
        "call_lambda_cb",
    ] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), ExternalEffects::WRITES, "for {name}");
    }
    for name in ["read_pull", "trans_read"] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), ExternalEffects::READS, "for {name}");
    }
    let d_pure = def_by_name(&parsed, &resolved, &interner, "call_pure_cb")?;
    assert_eq!(typed.def_effects(d_pure), ExternalEffects::PURE);

    // 3. Read-only port call (direct `now()` and transitive `pull` port) in Form 0 STILL fails `E_DEAD_EFFECTLESS_BLOCK`.
    let read_only_driver = "\
read_now() -> int { now() }
bad_trans_now() { _ = read_now(); }
bad_direct_now() { _ = now(); }
";
    let u_ro = compile_default(read_only_driver)?;
    let ro_dead: Vec<_> = u_ro
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_DEAD_EFFECTLESS_BLOCK)
        .collect();
    assert_eq!(
        ro_dead.len(),
        2,
        "expected 2 readsExternal dead blocks through driver, got {ro_dead:?}"
    );
    assert!(
        ro_dead.iter().all(|d| d.headline.contains("readsExternal")),
        "expected readsExternal note in headlines: {ro_dead:?}"
    );
    let read_only_pull = "\
clk = 0 with pull();
read_clk() { clk }
bad_pull_form0() { _ = read_clk(); }
";
    let mut pull_interner = Interner::new();
    let (_, _, pull_typed) = check_module_source_with_config(
        FileId(0),
        read_only_pull,
        &mut pull_interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        pull_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_DEAD_EFFECTLESS_BLOCK
                && d.headline.contains("readsExternal")),
        "expected readsExternal dead-block diagnostic on pull port"
    );

    // 4. One-armed `if c { ... }` forces `then` to be Form 0 (accepting `writesExternal` or loop/stream push;
    //    rejecting Form 1, Form 2, and Form 3 `then` with `E_BRANCH_SHAPE_MISMATCH`).
    let one_arm_ok = "\
emit_loop(c: bool) {
  if c {
    loop i {
      while i < 2;
      log <- i;
    };
  };
}
";
    assert!(!compile_default(one_arm_ok)?.has_errors());
    for bad_one_arm in [
        "f(c: bool) { if c { 42 }; }\n",
        "f(c: bool) { if c { a = 1; }; }\n",
        "f(c: bool) { if c { local t = 1; t + 1 }; }\n",
    ] {
        let u = compile_default(bad_one_arm)?;
        assert!(
            diag_codes(&u).contains(&E_BRANCH_SHAPE_MISMATCH),
            "expected E_BRANCH_SHAPE_MISMATCH for `{bad_one_arm}`, got {:?}",
            diag_codes(&u)
        );
    }
    Ok(())
}

#[test]
fn form1_multiple_bare_exprs_and_form2_records_collapsing_shorthand_and_repairs() -> TestRes {
    // 1. Form 1 single bare expression with & without semicolon across `if`, `match`, `loop`, `for`.
    let form1_src = "\
pick_match(k: int) -> int {
  match k {
    1 -> { 100; },
    _ -> { 20 },
  }
}
main() -> int {
  local a = if true { 5; } else { 10 };
  local b = pick_match(2);
  local c = loop t {
    while t < 3;
    t * 10;
  };
  local xs = for i in 0..<3 { i + 1; };
  a + b + c + xs.len()
}
";
    let (f1_out, _) = verify_four_way_uniform("form1_semi_and_nosemi", form1_src)?;
    // a=5, b=20, c=20 (t=2), xs.len()=3 -> 48
    assert_eq!(f1_out, "int:48");

    // 2. Multiple bare expressions rejected with `E_MULTIPLE_BARE_EXPRESSIONS` + verified closed repairs.
    let multi_bare = "f(x: int) -> int {\n  x + 1;\n  x + 2\n}\n";
    let u_multi = compile_default(multi_bare)?;
    assert_eq!(diag_codes(&u_multi), vec![E_MULTIPLE_BARE_EXPRESSIONS]);
    let _p_multi_0 =
        apply_driver_repair_and_verify_clean(multi_bare, E_MULTIPLE_BARE_EXPRESSIONS, 0)?;
    let _p_multi_1 =
        apply_driver_repair_and_verify_clean(multi_bare, E_MULTIPLE_BARE_EXPRESSIONS, 1)?;

    // 3. Form 2 `if..else` exposed-bindings record + `local`/non-`local` coexistence + deep nested collapsing.
    let form2_nested = "\
choose(k: int) {
  if k == 0 {
    local hidden = 10;
    a = hidden + 1;
    b = hidden * 2;
  } else {
    if k == 1 {
      local secret = 5;
      a = secret;
      b = secret + 7;
    } else {
      a = 2;
      b = 10;
    }
  }
}
main() -> int {
  local x0 = choose(0);
  local x1 = choose(1);
  local x2 = choose(2);
  (x0.a + x0.b) * 100 + (x1.a + x1.b) * 10 + (x2.a + x2.b)
}
";
    // x0: a=11, b=20 -> 31; x1: a=5, b=12 -> 17; x2: a=2, b=10 -> 12 -> 3100 + 170 + 12 = 3282
    let (f2_out, _) = verify_four_way_uniform("form2_nested_collapse", form2_nested)?;
    assert_eq!(f2_out, "int:3282");

    // Accessing `local`-masked field on Form 2 record MUST fail type checking!
    let masked_read = "\
main() -> int {
  local x = if true { local hidden = 1; a = hidden; } else { a = 2; };
  x.hidden
}
";
    assert!(compile_default(masked_read)?.has_errors());

    // 4. Single-binding no-semicolon shorthand `{ a = 1 }` & `{ local t = 1; }` parse -> format round-trip -> check -> execute.
    let shorthand_src = "\
single_rec() { a = 41 }
effectful_local() {
  local t = 1;
  log <- t;
}
main() -> int {
  effectful_local();
  local r = single_rec();
  local r2 = { b = 1 };
  r.a + r2.b
}
";
    let fmt1 = format_source_with_mode("shorthand.zed", shorthand_src, SyntaxMode::Legacy)?;
    let fmt2 = format_source_with_mode("shorthand.zed", &fmt1.formatted, SyntaxMode::Legacy)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "formatter not idempotent on shorthand"
    );
    let (sh_out, _) = verify_four_way_uniform("form2_single_shorthand", &fmt1.formatted)?;
    assert_eq!(sh_out, "int:42");

    // 5. Branch field mismatch (`E_BRANCH_BINDING_MISMATCH` + verified repair), branch form mismatch
    //    (`E_BRANCH_SHAPE_MISMATCH`), and diverging root `if` through `zed-driver::compile_source`.
    let field_mismatch = "\
f(c: bool) {
  if c {
    a = 1;
  } else {
    helper = 3;
    a = helper + 2;
  }
}
";
    let u_bm = compile_default(field_mismatch)?;
    assert!(
        diag_codes(&u_bm).contains(&E_BRANCH_BINDING_MISMATCH),
        "expected E_BRANCH_BINDING_MISMATCH, got {:?}",
        diag_codes(&u_bm)
    );
    let patched_bm =
        apply_driver_repair_and_verify_clean(field_mismatch, E_BRANCH_BINDING_MISMATCH, 0)?;
    assert!(patched_bm.contains("local helper = 3;"));

    let shape_mismatch = "f(c: bool) { if c { a = 1; } else { 2 } }\n";
    let u_sm = compile_default(shape_mismatch)?;
    assert!(
        diag_codes(&u_sm).contains(&E_BRANCH_SHAPE_MISMATCH),
        "expected E_BRANCH_SHAPE_MISMATCH, got {:?}",
        diag_codes(&u_sm)
    );

    let div_root_if = "f(c: bool) -> int { if c { return 1; } else { return 2; } }\n";
    assert!(!compile_default(div_root_if)?.has_errors());
    Ok(())
}

#[test]
fn form3_rich_unmasked_diagnostic_repairs_and_combined_four_way_parity() -> TestRes {
    // 1. Rich `E_UNMASKED_BLOCK_BINDING` diagnostic text MUST explicitly explain
    //    "bare (non-assignment) expression", show the bare expression's line, and provide
    //    verified closed repairs (`local ` prefix -> Form 3, bare removal -> Form 2).
    let unmasked_src = "\
compute(x: int) -> int {
  tmp = x + 1;
  tmp * 2
}
";
    let u_unmasked = compile_default(unmasked_src)?;
    assert_eq!(diag_codes(&u_unmasked), vec![E_UNMASKED_BLOCK_BINDING]);
    let plain = u_unmasked.render_diagnostics(DiagFormat::Plain);
    assert!(
        plain.contains("bare (non-assignment) expression"),
        "rendered diagnostic must explain bare (non-assignment) expression:\n{plain}"
    );
    assert!(
        plain.contains("tmp * 2") && plain.contains("3 |"),
        "rendered diagnostic must show the bare expression's line:\n{plain}"
    );
    let patched_f3 =
        apply_driver_repair_and_verify_clean(unmasked_src, E_UNMASKED_BLOCK_BINDING, 0)?;
    assert!(
        patched_f3.contains("local tmp = x + 1;"),
        "Form 3 repair should insert `local `: {patched_f3}"
    );
    let patched_f2 = apply_driver_repair_and_verify_clean(
        "build(x: int) {\n  tmp = x + 1;\n  tmp * 2\n}\n",
        E_UNMASKED_BLOCK_BINDING,
        1,
    )?;
    assert!(!patched_f2.contains("tmp * 2"));

    // 2. Combined end-to-end 4-way differential parity program exercising:
    //    - Form 1 bare expression,
    //    - Form 2 exposed-bindings with `local` coexistence, nested `if..else` collapse,
    //      single-binding shorthand `{ v = ... }`, `for` records, and `loop` frames (`r::frames[i]`),
    //    - Form 3 `local`-masked helper + single bare expression.
    let combined_src = "\
double_form3(x: int) -> int {
  local tmp = x + 1;
  tmp * 2
}

shorthand_wrap(v: int) { val = v }

branch_record(k: int) {
  if k > 0 {
    if k > 5 {
      local boost = 10;
      a = k + boost;
      b = boost * 2;
    } else {
      local base = 3;
      a = k + base;
      b = base;
    }
  } else {
    a = 1;
    b = 2;
  }
}

main() -> int {
  local f1 = if true { 7 } else { 0 };
  local f3 = double_form3(9);
  local sw = shorthand_wrap(5);
  local br_hi = branch_record(8);
  local br_lo = branch_record(2);
  local rows = for i in 0..<3 {
    local sq = i * i;
    idx = i;
    val = sq + 1;
  };
  local row2 = rows[2] else #outOfBounds -> { idx = 0; val = 0; };
  local lp = loop t {
    while t < 4;
    initial acc = 0;
    local delta = t * 2;
    snap = acc + delta;
    acc' = acc + t + 1;
  };
  local fr2 = lp::frames[2] else #outOfBounds -> { acc = 0; snap = 0; };
  local lp_snap = lp.snap else #outOfBounds -> 0;
  f1 + f3 + sw.val + br_hi.a + br_hi.b + br_lo.a + br_lo.b + row2.val + lp.acc + lp_snap + fr2.snap
}
";
    // f1=7, f3=20, sw.val=5, br_hi=(18,20)->38, br_lo=(5,3)->8, row2.val=5,
    // lp: t=0(acc=0,snap=0,acc'=1), t=1(acc=1,snap=3,acc'=3), t=2(acc=3,snap=7,acc'=6)->fr2.snap=7,
    //     t=3(acc=6,snap=12,acc'=10)->lp.acc=10, lp_snap=12
    // Total: 7 + 20 + 5 + 38 + 8 + 5 + 10 + 12 + 7 = 112
    let (canon, aot_bytes) = verify_four_way_uniform("combined_all_forms", combined_src)?;
    assert_eq!(canon, "int:112");
    assert!(aot_bytes < MAX_STANDALONE_AOT_BYTES);

    // Also run the driver's built-in 4-way oracle (`verify_differential`) on the combined program!
    let diff = verify_differential_with_mode(
        "r6_block_records_4way",
        combined_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(diff.max_check_executions, 1);
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(diff.kernel_canonical, "int:112");
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    Ok(())
}
