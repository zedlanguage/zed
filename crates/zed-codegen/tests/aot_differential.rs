//! End-to-end AOT native executable differential oracle tests (`R1-08b`):
//! compiles real Zed programs through `zed-check` elaboration into Cranelift
//! `ObjectModule` `.o` + standalone LLD native ELF executables, runs the
//! binaries as real OS processes, and proves `AOT == JIT == zed-kernel`
//! bit-for-bit with zero RC heap leaks across R1 language features and OS ports.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable, rt_arith, rt_cmp,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{PortCaps, RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-aot-diff-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn kernel_to_word(ctx: &mut RtContext, val: &Value) -> Result<Word, Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        Ok(match val {
            Value::Unit => Word::unit(),
            Value::Bool(b) => Word::bool(*b),
            Value::Int(n) => rt_arith::int_to_word(ctx, n),
            Value::Rat(r) => rt_arith::rat_to_word(ctx, r),
            Value::F64(f) => Word::f64(f.get()),
            Value::Str(s) => ctx.heap.alloc_rope_str(s)?,
            Value::Atom { name, payload } => {
                let items: Vec<Word> = payload
                    .iter()
                    .map(|v| kernel_to_word(ctx, v))
                    .collect::<Result<_, _>>()?;
                let out = zed_codegen::rt_atoms::encode_atom_payload(ctx, name.0, &items)?;
                for w in items {
                    ctx.heap.dec_rc(w)?;
                }
                out
            }
            Value::Tuple(xs) => {
                let items: Vec<Word> = xs
                    .iter()
                    .map(|v| kernel_to_word(ctx, v))
                    .collect::<Result<_, _>>()?;
                let out = ctx.heap.alloc_tuple(&items)?;
                for w in items {
                    ctx.heap.dec_rc(w)?;
                }
                out
            }
            other => return Err(format!("unsupported kernel value: {other:?}").into()),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn assert_aot_jit_kernel_parity(
    tag: &str,
    src: &str,
    stack_limit: u32,
    opt_level: OptLevel,
    enable_proof_opts: bool,
) -> Result<String, Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut sources = SourceMap::new();
        let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
        assert!(
            p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
            "{tag}: check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
        let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
        let main_sym: SymId = interner.intern("main");

        // 1. zed-kernel oracle
        let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
        let mut k_rt = RtContext::new(stack_limit);
        let k_word = kernel_to_word(&mut k_rt, &k_val)?;
        let k_canon = rt_cmp::format_word_canonical(&k_rt, k_word);
        k_rt.heap.dec_rc(k_word)?;
        assert_eq!(k_rt.heap.live_objects(), 0, "{tag}: kernel word leak");

        // 2. Cranelift JIT oracle
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                opt_level,
                enable_proof_opts,
                atoms,
            },
        )?;
        let mut j_rt = RtContext::new(stack_limit);
        let j_word = jit.call_by_name(main_sym, &mut j_rt, &[])?;
        let j_canon = rt_cmp::format_word_canonical(&j_rt, j_word);
        j_rt.heap.dec_rc(j_word)?;
        assert_eq!(j_rt.heap.live_objects(), 0, "{tag}: JIT heap leak");
        assert_eq!(j_canon, k_canon, "{tag}: JIT != kernel");

        // 3. AOT native executable via Cranelift ObjectModule + LLD
        let tmp = TempDirGuard::new(tag)?;
        let exe_path = tmp.0.join(tag);
        let aot_cfg = AotConfig {
            opt_level,
            enable_proof_opts,
            atoms,
            emit_dwarf: true,
            emit_main: true,
            stack_limit,
            port_caps: PortCaps::default(),
            main_limits: zed_rt::MainLimits::unbounded(),
            output_mode: AotOutputMode::PrintResult,
            comp_dir: "/workspace".to_owned(),
            module_name: tag.to_owned(),
        };
        let obj = emit_module_object(
            &elab.module,
            &elab.rc_plan,
            Some(&sources),
            Some(&interner),
            &aot_cfg,
        )?;
        let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
        assert!(linked.size_bytes < 1_000_000, "{tag}: binary >= 1 MB");

        let run = Command::new(&linked.path).output()?;
        assert_eq!(
            run.status.code(),
            Some(0),
            "{tag}: AOT binary exited {:?} (2 means RC leak); stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        let aot_stdout = String::from_utf8(run.stdout)?;
        let aot_canon = aot_stdout.trim_end_matches('\n');
        assert_eq!(aot_canon, k_canon, "{tag}: AOT != kernel");
        assert_eq!(aot_canon, j_canon, "{tag}: AOT != JIT");
        Ok(k_canon)
    }
}

#[test]
fn aot_matches_jit_and_kernel_on_arith_bigint_rat_floats_and_strings() -> TestRes {
    let src = r#"
neg_zero() -> f64 = -0.0;
pos_zero() -> f64 = 0.0;
make_nan() -> f64 = 0.0 / 0.0;

main() -> (int, int, int, int, bool, f64, f64, f64, rat, Utf8String) = {
    local big = (9223372036854775807 * 9223372036854775807) + 1;
    local neg_big = -big;
    local q = (-7 div 2) else #divByZero -> -999;
    local r = (-7 mod 2) else #divByZero -> -888;
    local sc = (false && ((10 div 0) > 0)) || true;
    local nz = neg_zero() + neg_zero();
    local pz = pos_zero() + neg_zero();
    local nan_v = make_nan();
    local rt = (0.5r + 1r) * 2r;
    local st = "zed" ++ "-" ++ "aot!";
    (big, neg_big, q, r, sc, nz, pz, nan_v, rt, st)
};
"#;
    let out_speed = assert_aot_jit_kernel_parity("arith_speed", src, 1024, OptLevel::Speed, true)?;
    let out_fast = assert_aot_jit_kernel_parity("arith_fast", src, 1024, OptLevel::Fast, false)?;
    assert_eq!(out_speed, out_fast);
    // Explicitly verify bit-exact -0.0, +0.0, and canonical NaN representations in stdout
    assert!(
        out_speed.contains("f64:0x8000000000000000"),
        "missing -0.0 bits: {out_speed}"
    );
    assert!(
        out_speed.contains("f64:0x0000000000000000"),
        "missing +0.0 bits: {out_speed}"
    );
    assert!(
        out_speed.contains("f64:0x7ff8000000000000"),
        "missing canonical NaN bits: {out_speed}"
    );
    assert!(
        out_speed.contains("int:85070591730234615847396907784232501250")
            && out_speed.contains("int:-85070591730234615847396907784232501250"),
        "missing BigInt output: {out_speed}"
    );
    assert!(out_speed.contains("rat:3/1"), "missing Rat: {out_speed}");
    Ok(())
}

#[test]
fn aot_matches_jit_and_kernel_on_closures_recursion_match_and_else_atoms() -> TestRes {
    let src = r#"
fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };
is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
is_odd(n: int) -> bool = if n == 0 { false } else { is_even(n - 1) };

make_adder(base: int, tag: Utf8String) -> (int -> (int, Utf8String)) =
    (x: int) -> (base + x, tag ++ "!");

apply_twice(f: int -> int, x: int) -> int = f(f(x));

safe_div(a: int, b: int) -> int | #divByZero = a div b;

classify(x: int) -> Utf8String = match x {
    0 -> "zero",
    1 -> "one",
    _ -> "many",
};

main() -> (int, bool, bool, int, Utf8String, int, int, Utf8String, Utf8String) = {
    local f = fact(8);
    local ev = is_even(10);
    local od = is_odd(9);
    local add = make_adder(5, "hi");
    local v1, s1 = add(7);
    local nested = (k: int) -> {
        local inner = (m: int) -> m + k + 3;
        inner(2)
    };
    local v2 = apply_twice(nested, 4);
    local recovered = safe_div(9, 0) else #divByZero -> -42;
    local pay = (if true { #bad("oops") } else { "ok" }) else #bad(msg) -> msg ++ "!";
    local cls = classify(1) ++ "/" ++ classify(7);
    (f, ev, od, v1, s1, v2, recovered, pay, cls)
};
"#;
    let out = assert_aot_jit_kernel_parity("closures_rec", src, 1024, OptLevel::Speed, true)?;
    assert!(out.contains("40320"), "missing 8! in {out}");
    assert!(
        out.contains("\"oops!\""),
        "missing payload recovery in {out}"
    );
    assert!(
        out.contains("\"one/many\""),
        "missing match output in {out}"
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn aot_stack_overflow_caught_and_uncaught_match_jit_with_zero_leaks() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let caught_src = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int = burn(100) else #stackOverflow -> 777;
"#;
        let uncaught_src = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int | #stackOverflow = burn(100);
"#;
        // Compare AOT vs JIT under tiny stack_limit = 8
        for (tag, src, expected_substr) in [
            ("so_caught", caught_src, "777"),
            ("so_uncaught", uncaught_src, "atom:"),
        ] {
            let mut sources = SourceMap::new();
            let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
            let mut interner = Interner::new();
            let atoms = AtomTable::from_interner(&mut interner);
            let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
            assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
            let elab =
                zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
            let main_sym = interner.intern("main");

            let jit = JitModule::compile(
                &elab.module,
                &elab.rc_plan,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    enable_proof_opts: true,
                    atoms,
                },
            )?;
            let mut j_rt = RtContext::new(8);
            let jw = jit.call_by_name(main_sym, &mut j_rt, &[])?;
            let j_canon = rt_cmp::format_word_canonical(&j_rt, jw);
            j_rt.heap.dec_rc(jw)?;
            assert_eq!(j_rt.heap.live_objects(), 0);

            let tmp = TempDirGuard::new(tag)?;
            let exe_path = tmp.0.join(tag);
            let obj = emit_module_object(
                &elab.module,
                &elab.rc_plan,
                Some(&sources),
                Some(&interner),
                &AotConfig {
                    atoms,
                    stack_limit: 8,
                    output_mode: AotOutputMode::PrintResult,
                    ..AotConfig::default()
                },
            )?;
            let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
            let run = Command::new(&linked.path).output()?;
            assert_eq!(run.status.code(), Some(0));
            let aot_out = String::from_utf8(run.stdout)?;
            assert_eq!(aot_out.trim_end_matches('\n'), j_canon);
            assert!(j_canon.contains(expected_substr), "{tag}: got {j_canon}");
        }
        Ok(())
    }
}

#[test]
fn aot_output_modes_exit_codes_and_real_os_ports_stdout_stderr_clock() -> TestRes {
    // 1. ExitCode mode: int -> exit code, unit -> 0, failure atom -> 1
    let cases = [
        ("exit_42", "main() -> int = 42;", 42),
        ("exit_unit", "main() -> () = ();", 0),
        ("exit_fail", "main() -> int | #boom = #boom;", 1),
    ];
    let tmp = TempDirGuard::new("modes")?;
    for (tag, src, expected_code) in cases {
        let mut sources = SourceMap::new();
        let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
        assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
        let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
        let obj = emit_module_object(
            &elab.module,
            &elab.rc_plan,
            Some(&sources),
            Some(&interner),
            &AotConfig {
                atoms,
                output_mode: AotOutputMode::ExitCode,
                ..AotConfig::default()
            },
        )?;
        let linked = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
        let run = Command::new(&linked.path).output()?;
        assert_eq!(run.status.code(), Some(expected_code), "{tag}");
        assert!(run.stdout.is_empty(), "{tag}: ExitCode should not print");
    }

    // 2. Real OS capability ports (stdout + stderr + monotonic clock) in Silent mode
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdout_sym = interner.intern("stdout");
    let stderr_sym = interner.intern("stderr");
    let clock_sym = interner.intern("clock");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, st_tok) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, out_msg) = b.emit_const(
        rid,
        ConstVal::Str("hello-stdout\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, err_msg) = b.emit_const(
        rid,
        ConstVal::Str("hello-stderr\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let st_out_f = EdgeFact::typed(ZirType::State(stdout_sym));
    let st_err_f = EdgeFact::typed(ZirType::State(stderr_sym));
    let st_clk_f = EdgeFact::typed(ZirType::State(clock_sym));
    let (_, _s1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[st_tok, out_msg],
        &[st_out_f],
        sp,
    )?;
    let (_, _s2) = b.emit_port_call(
        rid,
        stderr_sym,
        PortOp::Push,
        &[st_tok, err_msg],
        &[st_err_f],
        sp,
    )?;
    let (_, s3) = b.emit_port_call(
        rid,
        clock_sym,
        PortOp::Sync,
        &[st_tok],
        &[st_clk_f, EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(rid, &[s3[1]])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;

    let caps = PortCaps {
        stdin: false,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    };
    let obj = emit_module_object(
        &module,
        &rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            port_caps: caps.clone(),
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked1 = link_executable(&obj, &LinkConfig::new(tmp.0.join("ports_bin")))?;
    let linked2 = link_executable(&obj, &LinkConfig::new(tmp.0.join("ports_bin_2")))?;
    assert!(
        linked2.archive_cache_hit,
        "second link must hit archive cache"
    );

    let run = Command::new(&linked1.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    let stdout_str = String::from_utf8(run.stdout)?;
    let stderr_str = String::from_utf8(run.stderr)?;
    assert!(
        stdout_str.starts_with("hello-stdout\n"),
        "stdout={stdout_str:?}"
    );
    assert_eq!(stderr_str, "hello-stderr\n");
    let ns_line = stdout_str.lines().nth(1).ok_or("missing clock line")?;
    let ns: i64 = ns_line.strip_prefix("int:").ok_or("not int")?.parse()?;
    assert!(ns >= 0, "clock monotonic ns should be non-negative: {ns}");

    // Silent mode emits only port writes and zero result line
    let silent_obj = emit_module_object(
        &module,
        &rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            port_caps: caps,
            output_mode: AotOutputMode::Silent,
            ..AotConfig::default()
        },
    )?;
    let silent_bin = link_executable(&silent_obj, &LinkConfig::new(tmp.0.join("ports_silent")))?;
    let silent_run = Command::new(&silent_bin.path).output()?;
    assert_eq!(silent_run.status.code(), Some(0));
    assert_eq!(String::from_utf8(silent_run.stdout)?, "hello-stdout\n");
    assert_eq!(String::from_utf8(silent_run.stderr)?, "hello-stderr\n");
    Ok(())
}
