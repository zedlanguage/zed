#![forbid(unsafe_code)]
//! Wave O12 end-to-end verification:
//! - Small pure non-recursive helper inlining + `TupleGet(TupleMake)` /
//!   `RecordGet(RecordMake)` projection folding (`zed_opt::inline_small`),
//! - Multi-value unboxed Cranelift scalar returns `(i64, i64)` / `(i64, f64)` /
//!   `(i64, i8)` (`zed_codegen::scalar_ret`),
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`),
//! - Negative controls (`@cryptosafe` boundary, self/mutual recursion, heap-
//!   escaping tuples), and `zed-benchkit` `1x -> 8x` `ExpectZero` scaling.

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{BytesExpectation, WorkExpectation, check_scaling};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    compile_source, run_jit, verify_differential,
};
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, plan_module_rc, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_with_level(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    let out = compile_source("wave_o12.zed", src, cfg)?;
    assert!(
        !out.diagnostics.has_errors(),
        "compile errors: {:?}",
        out.diagnostics.as_slice()
    );
    Ok(out)
}

fn dump_clif_of(out: &mut CompiledUnit) -> Result<String, Box<dyn Error>> {
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let atoms = AtomTable::from_interner(&mut out.interner);
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        atoms,
        OptLevel::Speed,
        true,
    )?;
    Ok(clif)
}

fn compile_jit_of(out: &mut CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        atoms: AtomTable::from_interner(&mut out.interner),
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        jcfg,
    )?)
}

fn clif_section<'a>(clif: &'a str, fn_tag: &str) -> Result<&'a str, Box<dyn Error>> {
    let marker = format!("; {fn_tag} ");
    clif.split(&marker)
        .nth(1)
        .and_then(|s| s.split("\n}\n").next())
        .ok_or_else(|| format!("missing `{fn_tag}` in CLIF:\n{clif}").into())
}

#[test]
fn clif_zero_tuple_and_record_alloc_in_hot_theta_loop() -> TestRes {
    let src = r#"
struct StepRes { pos: int, acc: int }

step_tuple(pos: int, acc: int) -> (int, int) = (pos + 1, acc + pos * 3 + 1);

step_record(pos: int, acc: int) -> StepRes = StepRes(pos: pos + 1, acc: acc + pos * 2 + 5);

run_tuple_loop(n: int) -> int = loop {
    initial .pos: int = 0;
    initial .acc: int = 0;
    while pos < n;
    (np, na) = step_tuple(pos, acc);
    pos' = np;
    acc' = na;
}.acc;

run_record_loop(n: int) -> int = loop {
    initial .pos: int = 0;
    initial .acc: int = 0;
    while pos < n;
    r = step_record(pos, acc);
    pos' = r.pos;
    acc' = r.acc;
}.acc;

main() -> int = run_tuple_loop(100) + run_record_loop(100);
"#;
    let mut out = compile_with_level(src, MiddleEndLevel::Release)?;
    let me = out.middle_end.as_ref().ok_or("missing middle_end report")?;
    assert!(
        me.inlined_small_helpers >= 2,
        "expected >= 2 inlined small helpers, got {}",
        me.inlined_small_helpers
    );
    assert!(
        me.folded_small_projections >= 4,
        "expected >= 4 folded tuple/record projections, got {}",
        me.folded_small_projections
    );

    let clif = dump_clif_of(&mut out)?;
    for fn_tag in ["zed_fn_2", "zed_fn_3"] {
        let body = clif_section(&clif, fn_tag)?;
        assert!(
            !body.contains("zed_jit_tuple_new") && !body.contains("zed_rt_alloc_tuple"),
            "{fn_tag} unexpectedly allocates tuple in hot loop:\n{body}"
        );
        assert!(
            !body.contains("zed_jit_record_make") && !body.contains("zed_rt_alloc_record"),
            "{fn_tag} unexpectedly allocates record in hot loop:\n{body}"
        );
    }

    let run = run_jit(&out, &RunConfig::default(), None)?;
    // sum_{i=0}^{99} (3i+1) = 14950; sum_{i=0}^{99} (2i+5) = 10400; total = 25350
    assert_eq!(run.canonical, "int:25350");
    assert_eq!(run.live_objects, 0);
    Ok(())
}

#[test]
fn multi_value_unboxed_scalar_return_clif_and_parity() -> TestRes {
    // Compile with MiddleEndLevel::Off so helpers are NOT inlined and zed-codegen's
    // multi-value unboxed scalar return pass (`scalar_ret`) lowers them directly.
    let src = r#"
struct PairF { a: int[0..=101], b: f64 }

big_tuple_step(pos: int[0..=100], acc: int[0..=10000]) -> (int[0..=101], int[-100..=20000]) {
    a1 = pos + 1;
    a2 = acc + pos;
    a3 = a2 + a1;
    a4 = a3 - pos;
    (a1, a4)
}

big_record_step(pos: int[0..=100], acc: f64) -> PairF {
    n = pos + 1;
    v = acc + 0.5;
    PairF(a: n, b: v)
}

big_bool_step(pos: int[0..=100], flag: bool) -> (int[0..=101], bool) = (pos + 1, !flag);

main() -> int {
    r1 = loop {
        initial .p: int[0..=100] = 0;
        initial .s: int[0..=10000] = 0;
        while p < 50;
        (np, ns) = big_tuple_step(p, s);
        p' = if np <= 100 then np else 100;
        s' = if ns >= 0 && ns <= 10000 then ns else 0;
    }.s;
    r2 = loop {
        initial .p: int[0..=100] = 0;
        initial .f: f64 = 0.0;
        while p < 40;
        rf = big_record_step(p, f);
        a = rf.a;
        p' = if a <= 100 then a else 100;
        f' = rf.b;
    }.f;
    r3 = loop {
        initial .p: int[0..=100] = 0;
        initial .b: bool = false;
        while p < 11;
        (np2, nb) = big_bool_step(p, b);
        p' = if np2 <= 100 then np2 else 100;
        b' = nb;
    }.b;
    r1 + (if r2 > 19.5 && r2 < 20.5 then 100 else 0) + (if r3 then 1 else 0)
}
"#;
    let mut out = compile_with_level(src, MiddleEndLevel::Off)?;
    let clif = dump_clif_of(&mut out)?;
    assert!(
        clif_section(&clif, "zed_fn_0")?.contains("-> i64, i64"),
        "expected `(i64, i64)` multi-value return in zed_fn_0:\n{}",
        clif_section(&clif, "zed_fn_0")?
    );
    assert!(
        clif_section(&clif, "zed_fn_1")?.contains("-> i64, f64"),
        "expected `(i64, f64)` multi-value return in zed_fn_1:\n{}",
        clif_section(&clif, "zed_fn_1")?
    );
    assert!(
        clif_section(&clif, "zed_fn_2")?.contains("-> i64, i8"),
        "expected `(i64, i8)` multi-value return in zed_fn_2:\n{}",
        clif_section(&clif, "zed_fn_2")?
    );
    for fn_tag in ["zed_fn_0", "zed_fn_1", "zed_fn_2"] {
        let body = clif_section(&clif, fn_tag)?;
        assert!(
            !body.contains("explicit_slot"),
            "{fn_tag} unexpectedly used stack-arg boxing/allocation:\n{body}"
        );
    }

    let jit = compile_jit_of(&mut out)?;
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let mut ctx = RtContext::new(256);
    let main_id = res.residual_module.entry.ok_or("missing entry")?;
    let main_w = jit.call_func_owned(main_id, &mut ctx, &[])?;
    assert_eq!(main_w.as_int(), Some(1275 + 100 + 1));
    ctx.heap.release(main_w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after main");

    // Direct C-ABI wrapper call on scalarized `big_tuple_step` must re-box cleanly.
    let (a0, a1) = (OwnedWord::int(4), OwnedWord::int(10));
    let f0_w = jit.call_func_owned(FuncId(0), &mut ctx, &[&a0, &a1])?;
    assert!(f0_w.is_heap_ptr());
    ctx.heap.release(f0_w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after tuple wrapper");

    // Direct C-ABI wrapper call on scalarized `big_record_step` must re-box cleanly.
    let (b0, b1) = (OwnedWord::int(4), OwnedWord::f64(1.5));
    let f1_w = jit.call_func_owned(FuncId(1), &mut ctx, &[&b0, &b1])?;
    assert!(f1_w.is_heap_ptr());
    ctx.heap.release(f1_w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after record wrapper");
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let src = r#"
struct AccPair { next_i: int, sum: int }

step_i(i: int, acc: int) -> (int, int) = if bitAnd(i, 1) == 0 then (i + 1, acc + i) else (i + 1, acc + i * 2);

step_rec(i: int, acc: int) -> AccPair = AccPair(next_i: i + 1, sum: acc + i + 3);

step_mixed(i: int, f: f64) -> (int, f64) = (i + 1, f + 0.25);

main() -> int {
    outer = loop i {
        initial .tot: int = 0;
        while i < 12;
        inner = loop {
            initial .j: int = 0;
            initial .s: int = 0;
            while j < i + 5;
            (nj, ns) = step_i(j, s);
            r = step_rec(nj, ns);
            j' = nj;
            s' = r.sum;
        }.s;
        tot' = tot + inner;
    }.tot;
    mf = loop {
        initial .k: int = 0;
        initial .v: f64 = 0.0;
        while k < 16;
        (nk, nv) = step_mixed(k, v);
        k' = nk;
        v' = nv;
    }.v;
    outer + (if mf > 3.9 && mf < 4.1 then 42 else 0)
}
"#;
    let diff = verify_differential("wave_o12_4way", src, &OracleConfig::default())?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert!(
        diff.aot_size_bytes <= MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B exceeds 1 MB cap",
        diff.aot_size_bytes
    );
    Ok(())
}

#[test]
fn negative_controls_cryptosafe_recursive_and_escaping_tuple() -> TestRes {
    // 1. @cryptosafe boundary: mismatched caller/callee MUST NOT be inlined.
    let cs_src = r#"
plain_step(x: int) -> (int, int) = (x + 1, x + 2);

@cryptosafe
cs_step(x: int) -> (int, int) = (x + 3, x + 4);

@cryptosafe
cs_caller(n: int) -> int {
    (a, b) = plain_step(n);
    a + b
}

plain_caller(n: int) -> int {
    (a, b) = cs_step(n);
    a + b
}

main() -> int = cs_caller(10) + plain_caller(10);
"#;
    let cs_out = compile_with_level(cs_src, MiddleEndLevel::Off)?;
    let mut cs_mod = cs_out
        .staged
        .residual
        .as_ref()
        .ok_or("missing cs residual")?
        .residual_module
        .clone();
    let cs_stats = inline_small_helpers(&mut cs_mod, &InlineSmallConfig::default());
    assert!(
        cs_stats.skipped_cryptosafe >= 2,
        "expected >= 2 @cryptosafe boundary skips, got {cs_stats:?}"
    );
    validate_module(&cs_mod)?;
    let _ = plan_module_rc(&cs_mod)?;

    // 2. Self-recursive & mutually recursive SCC: MUST NOT infinitely inline.
    let rec_src = r#"
self_rec(n: int, acc: int) -> int = if n <= 0 then acc else self_rec(n - 1, acc + n);

even_s(n: int) -> int = if n <= 0 then 1 else odd_s(n - 1);
odd_s(n: int) -> int = if n <= 0 then 0 else even_s(n - 1);

main() -> int = self_rec(10, 0) + even_s(8);
"#;
    let rec_out = compile_with_level(rec_src, MiddleEndLevel::Off)?;
    let mut rec_mod = rec_out
        .staged
        .residual
        .as_ref()
        .ok_or("missing rec residual")?
        .residual_module
        .clone();
    let rec_stats = inline_small_helpers(&mut rec_mod, &InlineSmallConfig::default());
    assert_eq!(rec_stats.inlined_calls, 0);
    assert!(rec_stats.skipped_recursive >= 3, "got {rec_stats:?}");
    let rec_run = run_jit(&rec_out, &RunConfig::default(), None)?;
    assert_eq!(rec_run.canonical, "int:56");
    assert_eq!(rec_run.live_objects, 0);

    // 3. Heap-escaping tuple returned from a helper MUST still allocate cleanly & free cleanly.
    let esc_src = r#"
make_pair(x: int) -> (int, int) = (x + 1, x * 2);

keep_pair(x: int) -> (int, int) = make_pair(x);

main() -> int {
    (a, b) = keep_pair(21);
    a + b
}
"#;
    let mut esc_out = compile_with_level(esc_src, MiddleEndLevel::Off)?;
    let esc_jit = compile_jit_of(&mut esc_out)?;
    let esc_res = esc_out.staged.residual.as_ref().ok_or("missing esc")?;
    let mut ctx = RtContext::new(256);
    let main_id = esc_res.residual_module.entry.ok_or("missing entry")?;
    let w = esc_jit.call_func_owned(main_id, &mut ctx, &[])?;
    assert_eq!(w.as_int(), Some(64));
    ctx.heap.release(w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "escaping tuple leaked RC");

    // 4. Tight budget cap exercises skipped_budget cleanly.
    let tight = InlineSmallConfig {
        max_module_growth: 1,
        ..InlineSmallConfig::default()
    };
    let mut tiny_mod = esc_res.residual_module.clone();
    let bstats = inline_small_helpers(&mut tiny_mod, &tight);
    assert!(
        bstats.skipped_budget >= 1,
        "expected budget skip: {bstats:?}"
    );
    Ok(())
}

#[test]
fn benchkit_1x_to_8x_scaling_zero_alloc_hot_loop() -> TestRes {
    let src = r#"
struct Step { p: int, s: int }
step_t(p: int, s: int) -> (int, int) = (p + 1, s + bitAnd(p, 7));
step_r(p: int, s: int) -> Step = Step(p: p + 1, s: s + bitAnd(p, 3));

hot(n: int) -> int = loop {
    initial .p: int = 0;
    initial .s: int = 0;
    while p < n;
    (np, ns) = step_t(p, s);
    r = step_r(np, ns);
    p' = np;
    s' = r.s;
}.s;
"#;
    let mut out = compile_with_level(src, MiddleEndLevel::Release)?;
    let jit = compile_jit_of(&mut out)?;
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let hot_id = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| out.interner.resolve(f.name) == Some("hot"))
        .map(|(id, _)| id)
        .ok_or("missing hot func")?;
    let mut ctx = RtContext::new(256);
    let warm = OwnedWord::int(64);
    let w0 = jit.call_func_owned(hot_id, &mut ctx, &[&warm])?;
    ctx.heap.release(w0)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "wave_o12_hot_tuple_record_loop",
        4_096,
        3,
        |n| n as i64,
        |&n| {
            let mut local_ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(hot_id, &mut local_ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let out_v = w.as_int().unwrap_or(0);
            let _ = local_ctx.heap.release(w);
            assert_eq!(local_ctx.heap.live_objects(), 0);
            black_box(out_v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn selfhost_mirrors_inline_small_and_scalar_ret_execute_clean() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("missing repo root")?;
    let _opt_root = r#"
import opt.inline_small;
"#;
    for (rel, entry) in [
        (
            "zed/selfhost/opt/inline_small.zed",
            "inline_small_self_check",
        ),
        (
            "zed/selfhost/codegen/scalar_ret.zed",
            "scalar_ret_self_check",
        ),
    ] {
        let mut src = fs::read_to_string(root.join(rel))?;
        src.push_str(&format!("\nmain() -> int = {entry}();\n"));
        let unit = compile_with_level(&src, MiddleEndLevel::Release)?;
        let run = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(
            run.canonical, "int:0",
            "{rel}::{entry} returned {}",
            run.canonical
        );
        assert_eq!(run.live_objects, 0);
    }
    Ok(())
}
