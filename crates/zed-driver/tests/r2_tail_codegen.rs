//! End-to-end tests for Cranelift `CallConv::Tail`, `return_call`, and
//! `return_call_indirect` (`R2-04/tail-codegen`):
//! 1. `N = 200,000` mutual tail recursion (`even`/`odd`, 3-way `a->b->c->a`,
//!    and mutual recursion carrying heap `Utf8String`/struct/array accumulators
//!    across `tail_borrow_mask`) on a `512 KB` thread stack in BOTH JIT and
//!    `< 1 MB` stripped AOT ELF (`live_objects() == 0`, `0` compiler symbols).
//! 2. `N = 200,000` indirect closure tail recursion (escaping CPS/state-machine
//!    closures and heap-allocating continuation chains transferring `clo_owned = 1`
//!    via `return_call_indirect`) on a `512 KB` stack in BOTH JIT and `< 1 MB`
//!    stripped AOT ELF (`live_objects() == 0`).
//! 3. CLIF IR inspection proving real `return_call` and `return_call_indirect`
//!    emission (plus negative control proving non-tail `1 + f(n - 1)` is NOT
//!    tail-lowered and trips `#stackOverflow` under `stack_limit = 32`).
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) in
//!    BOTH `SyntaxMode::Legacy` and `SyntaxMode::DotAssign` (including C-ABI
//!    closure adapter calls from `sortBy`/`chunkBy`/`filter`/`group`).
//! 5. Fueled mutual tail recursion (`@fuel(n)`), `#stackOverflow` / trampoline
//!    re-entry cleanup with `tail_borrow_mask != 0`, and indirect tail-call
//!    error paths (`#arityMismatch`, `#typeMismatch`, user-atom callee, and
//!    lambda tag-guard failure with `clo_owned = 1`), all with `live_objects() == 0`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, EmitKind, FuelLimits, InspectConfig,
    JitConfig, JitModule, OptLevel, analyze_func_tail_calls, analyze_module_opts,
    check_standalone_elf, dump_module_clif, inspect_function_codegen, rt_owned,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const STACK_512K: usize = 512 * 1024;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-tail-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_checked(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(unit)
}

fn run_jit_on_512k_stack(
    unit: &zed_driver::CompiledUnit,
    opt_level: OptLevel,
    enable_proof_opts: bool,
    stack_limit: u32,
) -> Result<String, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let zir = res.residual_module.clone();
    let rc = res.residual_rc_plan.clone();
    let atoms = unit.atoms;
    let handle = std::thread::Builder::new()
        .name("zed-tail-512k".to_owned())
        .stack_size(STACK_512K)
        .spawn(move || -> Result<String, String> {
            let jit = JitModule::compile(
                &zir,
                &rc,
                JitConfig {
                    opt_level,
                    enable_proof_opts,
                    atoms,
                },
            )
            .map_err(|e| format!("JitModule::compile failed: {e}"))?;
            let mut rt = RtContext::new(stack_limit);
            let out = jit
                .call_entry_owned(&mut rt)
                .map_err(|e| format!("call_entry_owned failed: {e}"))?;
            let text = {
                let wref = out
                    .as_ref(&rt.heap)
                    .map_err(|e| format!("as_ref failed: {e}"))?;
                rt_owned::format_word_ref_canonical(&rt, wref)
            };
            rt.heap
                .release(out)
                .map_err(|e| format!("release failed: {e}"))?;
            if rt.heap.live_objects() != 0 {
                return Err(format!("RC leak: live_objects={}", rt.heap.live_objects()));
            }
            text.map_err(|e| format!("format: {e}"))
        })?;
    let joined = handle
        .join()
        .map_err(|_| "512 KB JIT worker thread panicked")?;
    joined.map_err(Into::into)
}

fn run_aot_on_512k_stack(
    tag: &str,
    unit: &zed_driver::CompiledUnit,
    stack_limit: u32,
) -> Result<(String, u64), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut cfg = BuildConfig::new(&exe);
    cfg.stack_limit = stack_limit;
    cfg.output_mode = AotOutputMode::PrintResult;
    let built = build_aot(unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary {} bytes >= 1 MB",
        built.binary.size_bytes
    );
    let exe_str = exe.to_string_lossy();
    let out = Command::new("sh")
        .args(["-c", "ulimit -s 512 && exec \"$1\"", "_", exe_str.as_ref()])
        .output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "AOT failed status={:?} stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    Ok((stdout, built.binary.size_bytes))
}

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn mutual_tail_200k_even_odd_3way_and_heap_accumulators_on_512kb_stack_jit_and_aot() -> TestRes {
    let src = r#"
struct Acc { count: int, label: Utf8String, nums: [int] }

even(n: int) -> bool = if n <= 0 { true } else { odd(n - 1) };
odd(n: int) -> bool = if n <= 0 { false } else { even(n - 1) };

step_a(n: int, acc: int) -> int = if n <= 0 { acc } else { step_b(n - 1, acc + 1) };
step_b(n: int, acc: int) -> int = if n <= 0 { acc } else { step_c(n - 1, acc + 2) };
step_c(n: int, acc: int) -> int = if n <= 0 { acc } else { step_a(n - 1, acc + 3) };

ping_heap(n: int, a: Utf8String, b: Utf8String, st: Acc) -> int =
    if n <= 0 {
        st.count + len(a) * 10 + len(b) + len(st.label) + len(st.nums)
    } else {
        local next_st = st with { count = st.count + 1 };
        pong_heap(n - 1, b, a, next_st)
    };

pong_heap(n: int, x: Utf8String, y: Utf8String, st: Acc) -> int =
    if n <= 0 {
        st.count + len(x) * 100 + len(y) + len(st.label) + len(st.nums)
    } else {
        local next_st = st with { count = st.count + 2 };
        ping_heap(n - 1, y, x, next_st)
    };

leaf_borrow(s: Utf8String, bonus: int) -> int = len(s) + bonus;

self_borrow_loop(n: int, s: Utf8String, acc: int) -> int =
    if n <= 0 { acc + len(s) } else { self_borrow_loop(n - 1, s, acc + 1) };

enter_with_local_str(n: int) -> int = {
    local msg = "tail-" ++ "owned";
    if n mod 2 == 0 {
        self_borrow_loop(n, msg, 0)
    } else {
        leaf_borrow(msg, n)
    }
};

main() -> (bool, bool, int, int, int, int) = {
    local e = even(200000);
    local o = odd(200000);
    local three = step_a(200000, 0);
    local heap_res = ping_heap(
        200000,
        "ab",
        "cdefg",
        Acc(count: 0, label: "zed", nums: [1, 2, 3, 4]),
    );
    local local_self = enter_with_local_str(200000);
    local local_leaf = enter_with_local_str(7);
    (e, o, three, heap_res, local_self, local_leaf)
};
"#;
    let unit = compile_checked("mutual_200k", src, SyntaxMode::Legacy)?;
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("return_call "),
        "expected genuine Cranelift `return_call` in CLIF:\n{clif}"
    );
    assert!(
        clif.contains(" tail {"),
        "expected `CallConv::Tail` functions in CLIF:\n{clif}"
    );

    // Expected values:
    // even(200000) = true, odd(200000) = false
    // step_a(200000): 66666 full 3-cycles (each +6 -> 399996) + 2 steps (+1, +2) = 399999
    // ping_heap(200000): 100000 pairs (each +3 -> 300000), lands on ping_heap with (a="ab", b="cdefg")
    //   -> 300000 + 2*10 + 5 + 3 + 4 = 300032
    // enter_with_local_str(200000): 200000 + len("tail-owned") = 200010
    // enter_with_local_str(7): 10 + 7 = 17
    let want = "tuple:(bool:true,bool:false,int:399999,int:300032,int:200010,int:17)";
    for (opt, po) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
        let got = run_jit_on_512k_stack(&unit, opt, po, 32)?;
        assert_eq!(got, want, "JIT mismatch for opt={opt:?} po={po}");
    }
    let (aot_out, aot_size) = run_aot_on_512k_stack("mutual_200k", &unit, 32)?;
    assert_eq!(aot_out, want);
    assert!(aot_size < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn indirect_closure_tail_200k_cps_and_heap_captures_on_512kb_stack_jit_and_aot() -> TestRes {
    let src = r#"
type Step = (int, int, Step, Step) -> int;
type BoxStep = (int, int, Utf8String) -> int;

make_even_step(bias: int) -> Step =
    (n: int, acc: int, even_k: Step, odd_k: Step) ->
        if n <= 0 { acc + bias } else { odd_k(n - 1, acc + 1, even_k, odd_k) };

make_odd_step(bias: int) -> Step =
    (n: int, acc: int, even_k: Step, odd_k: Step) ->
        if n <= 0 { acc + bias } else { even_k(n - 1, acc + 2, even_k, odd_k) };

dispatch_step(n: int, acc: int, a: Step, b: Step) -> int = a(n, acc, a, b);

finish_from_lambda(s: Utf8String, acc: int) -> int = if acc < -1000000 { finish_from_lambda(s, acc + 1) } else { acc + len(s) };

make_next_step(tag: Utf8String, k: int) -> BoxStep =
    (n: int, acc: int, extra: Utf8String) ->
        if n <= 0 {
            finish_from_lambda(tag, acc + len(extra))
        } else {
            local nxt = make_next_step(tag, k + 1);
            nxt(n - 1, acc + (k mod 5), extra)
        };

run_heap_cps(n: int) -> int = {
    local first = make_next_step("cap-str", 0);
    first(n, 0, "arg-str!")
};

main() -> (int, int) = {
    local ev = make_even_step(7);
    local od = make_odd_step(11);
    local ping_pong = dispatch_step(200000, 0, ev, od);
    local heap_cps = run_heap_cps(200000);
    (ping_pong, heap_cps)
};
"#;
    let unit = compile_checked("indirect_200k", src, SyntaxMode::Legacy)?;
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("return_call_indirect "),
        "expected genuine Cranelift `return_call_indirect` in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("return_call "),
        "expected lambda->top-level `return_call` in CLIF:\n{clif}"
    );

    // ping_pong: 100000 pairs of (+1, +2) = 300000, lands in ev -> +7 = 300007
    // heap_cps: sum_{k=0..200000} (k mod 5) = 40000 * (0+1+2+3+4) = 400000 + len("cap-str") + len("arg-str!") = 400015
    let want = "tuple:(int:300007,int:400015)";
    for (opt, po) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
        let got = run_jit_on_512k_stack(&unit, opt, po, 32)?;
        assert_eq!(got, want, "JIT mismatch for opt={opt:?} po={po}");
    }
    let (aot_out, aot_size) = run_aot_on_512k_stack("indirect_200k", &unit, 32)?;
    assert_eq!(aot_out, want);
    assert!(aot_size < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn clif_inspection_return_call_and_negative_control_non_tail() -> TestRes {
    let src = r#"
type Step = (int, Step) -> int;

even(n: int) -> bool = if n <= 0 { true } else { odd(n - 1) };
odd(n: int) -> bool = if n <= 0 { false } else { even(n - 1) };
sum_nontail(n: int) -> int = if n <= 0 { 0 } else { n + sum_nontail(n - 1) };
make_stepper() -> Step = (n: int, k: Step) -> if n <= 0 { 99 } else { k(n - 1, k) };
run_step(n: int, k: Step) -> int = k(n, k);

main() -> (bool, int, int) = {
    local s = make_stepper();
    (even(10), sum_nontail(5), run_step(10, s))
};
"#;
    let unit = compile_checked("clif_inspect", src, SyntaxMode::Legacy)?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let opt = analyze_module_opts(&elab.module, &elab.rc_plan, true);

    let sym = |name: &str| unit.interner.get(name).ok_or("missing symbol");
    let fid_of = |name: &str| -> Result<FuncId, Box<dyn Error>> {
        let s = sym(name)?;
        elab.module
            .funcs
            .iter_enumerated()
            .find_map(|(fid, f)| (f.name == s).then_some(fid))
            .ok_or_else(|| format!("missing func `{name}`").into())
    };

    let even_fid = fid_of("even")?;
    let odd_fid = fid_of("odd")?;
    let nontail_fid = fid_of("sum_nontail")?;
    let run_step_fid = fid_of("run_step")?;

    let even_plan = analyze_func_tail_calls(
        &elab.module,
        &elab.rc_plan,
        &opt,
        even_fid,
        elab.module.funcs.get(even_fid).expect("missing func").body,
    );
    assert_eq!(even_plan.direct_tail_count(), 1);
    assert_eq!(even_plan.tail_call_count(), 0);
    assert!(!even_plan.has_self_tail());
    assert!(!even_plan.is_empty());

    let odd_plan = analyze_func_tail_calls(
        &elab.module,
        &elab.rc_plan,
        &opt,
        odd_fid,
        elab.module.funcs.get(odd_fid).expect("missing func").body,
    );
    assert_eq!(odd_plan.direct_tail_count(), 1);
    assert!(!odd_plan.has_self_tail());
    assert!(!odd_plan.is_empty());

    let run_step_plan = analyze_func_tail_calls(
        &elab.module,
        &elab.rc_plan,
        &opt,
        run_step_fid,
        elab.module
            .funcs
            .get(run_step_fid)
            .expect("missing func")
            .body,
    );
    assert_eq!(run_step_plan.indirect_tail_count(), 1);
    assert!(!run_step_plan.is_empty());

    let nt_plan = analyze_func_tail_calls(
        &elab.module,
        &elab.rc_plan,
        &opt,
        nontail_fid,
        elab.module
            .funcs
            .get(nontail_fid)
            .expect("missing func")
            .body,
    );
    assert!(nt_plan.is_empty());
    assert_eq!(nt_plan.tail_call_count(), 0);
    assert_eq!(nt_plan.direct_tail_count(), 0);
    assert_eq!(nt_plan.indirect_tail_count(), 0);

    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let even_info = inspect_function_codegen(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym("even")?,
        cfg,
    )?;
    let odd_info = inspect_function_codegen(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym("odd")?,
        cfg,
    )?;
    let step_info = inspect_function_codegen(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym("run_step")?,
        cfg,
    )?;
    let nt_info = inspect_function_codegen(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        Some(&unit.interner),
        sym("sum_nontail")?,
        cfg,
    )?;

    assert!(
        even_info.clif.contains("return_call "),
        "even:\n{}",
        even_info.clif
    );
    assert!(!even_info.clif.contains("zed_rt_stack_enter"));
    assert!(
        odd_info.clif.contains("return_call "),
        "odd:\n{}",
        odd_info.clif
    );
    assert!(!odd_info.clif.contains("zed_rt_stack_enter"));
    assert!(
        step_info.clif.contains("return_call_indirect "),
        "run_step:\n{}",
        step_info.clif
    );
    assert!(
        !nt_info.clif.contains("return_call"),
        "NEGATIVE CONTROL FAILED: non-tail sum_nontail emitted return_call:\n{}",
        nt_info.clif
    );
    assert!(nt_info.clif.contains("call "));

    // Negative control runtime check: non-tail `sum_nontail(200)` trips `#stackOverflow` under limit=32!
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut rt = RtContext::new(32);
    let n200 = OwnedWord::int(200);
    let ovf = jit.call_func_owned(nontail_fid, &mut rt, &[&n200])?;
    assert_eq!(
        ovf.as_ref(&rt.heap)?.as_atom(),
        Some(unit.atoms.stack_overflow)
    );
    rt.heap.release(ovf)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_legacy_and_dot_assign_and_collection_c_adapters() -> TestRes {
    let legacy_src = r#"
struct PairAcc { total: int, tag: Utf8String }
type Step = (int, int, Step, Step) -> int;

even_m(n: int, acc: PairAcc) -> int =
    if n <= 0 { acc.total + len(acc.tag) }
    else {
        match n mod 3 {
            0 -> odd_m(n - 1, acc with { total = acc.total + 1 }),
            1 -> odd_m(n - 1, acc with { total = acc.total + 2 }),
            _ -> odd_m(n - 1, acc with { total = acc.total + 3 }),
        }
    };

odd_m(n: int, acc: PairAcc) -> int =
    if n <= 0 { acc.total * 2 + len(acc.tag) }
    else { even_m(n - 1, acc with { total = acc.total + 4 }) };

may_step(n: int) -> int | #retry | #done =
    if n <= 0 { #done } else { #retry };

else_a(n: int, acc: int) -> int =
    may_step(n) else #retry -> else_b(n - 1, acc + 3) else #done -> acc;

else_b(n: int, acc: int) -> int =
    may_step(n) else #retry -> else_a(n - 1, acc + 5) else #done -> acc + 1;

mk_ev(k: int) -> Step =
    (n: int, acc: int, e: Step, o: Step) ->
        if n <= 0 { acc + k } else { o(n - 1, acc + 1, e, o) };

mk_od(k: int) -> Step =
    (n: int, acc: int, e: Step, o: Step) ->
        if n <= 0 { acc + k } else { e(n - 1, acc + 2, e, o) };

run_cps(n: int, a: Step, b: Step) -> int = a(n, 0, a, b);

main() -> (int, int, int, int, int, int) = {
    local m1 = even_m(40, PairAcc(total: 0, tag: "ok!"));
    local e1 = else_a(31, 0);
    local c1 = run_cps(40, mk_ev(5), mk_od(9));
    local sorted = [(2, 20), (1, 10), (1, 30)].sortBy(p -> p[0]);
    local st0 = sorted[0];
    local chunks = Seq(10, 12, 21, 25, 11).chunkBy(x -> x / 10);
    local flt = Seq(10, 20, 30, 40).filter(x -> x >= 20);
    local grp = [1, 2, 3, 4, 5].group(x -> x mod 2);
    (m1, e1, c1, st0[1] + chunks.len, flt.len, grp.len)
};
"#;

    let dot_assign_src = legacy_src.replace("local ", "");

    let mut legacy_canon = String::new();
    for (tag, src, mode) in [
        ("r2_tail_legacy", legacy_src, SyntaxMode::Legacy),
        (
            "r2_tail_dot",
            dot_assign_src.as_str(),
            SyntaxMode::DotAssign,
        ),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        assert!(rep.max_check_executions <= 1);
        if legacy_canon.is_empty() {
            legacy_canon = rep.kernel_canonical;
        } else {
            assert_eq!(legacy_canon, rep.kernel_canonical);
        }
    }
    Ok(())
}

#[test]
fn fueled_mutual_tail_borrowed_rc_and_exhaustion_4way_parity() -> TestRes {
    let src = r#"
type ReentCb = (int) -> int | #fuelExhausted;

@fuel(20) ping_f(n: int, a: Utf8String, b: Utf8String) -> int | #fuelExhausted =
    if n <= 0 { len(a) * 10 + len(b) } else { pong_f(n - 1, b, a) };

@fuel(20) pong_f(n: int, x: Utf8String, y: Utf8String) -> int | #fuelExhausted =
    if n <= 0 { len(x) * 100 + len(y) } else { ping_f(n - 1, y, x) };

call_with_local(n: int) -> int | #fuelExhausted = {
    s1 = "hi-" ++ "1";
    s2 = "world-" ++ "2";
    ping_f(n, s1, s2)
};

@fuel(2) mk_reent_cb() -> ReentCb | #fuelExhausted = (k: int) -> {
    fresh = "reent-" ++ "owned";
    reent_borrow(k, fresh)
};

@fuel(2) reent_borrow(n: int, s: Utf8String) -> int | #fuelExhausted =
    if n <= 0 { len(s) } else {
        match mk_reent_cb() {
            #fuelExhausted -> #fuelExhausted,
            cb -> cb(n - 1)
        }
    };

main() -> (int, int, int, int) = (
    call_with_local(6) else #fuelExhausted -> -1,
    call_with_local(50) else #fuelExhausted -> -99,
    reent_borrow(1, "init") else #fuelExhausted -> -77,
    reent_borrow(10, "init") else #fuelExhausted -> -77,
);
"#;
    let rep = verify_differential_with_mode(
        "r2_tail_fueled_mutual",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(int:47,int:-99,int:11,int:-77)"
    );
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source("fueled_mut.zed", src, CompileConfig::default())?;
    let run_out = run_jit(
        &unit,
        &RunConfig {
            stack_limit: 16,
            opt_level: OptLevel::Speed,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(run_out.canonical, "tuple:(int:47,int:-99,int:11,int:-77)");
    assert_eq!(run_out.live_objects, 0);
    Ok(())
}

type TailIndirectFixture = (ZirModule, FuncId, FuncId, FuncId, FuncId);

fn build_tail_error_cleanup_module(
    interner: &mut Interner,
) -> Result<TailIndirectFixture, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let str_f = EdgeFact::typed(ZirType::Str);
    let int_f = bounded(0, 10_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_sym = interner.intern("myTailErr");

    // 1. Stack-guarded callee `guarded_borrow(n, s: Borrowed)` whose prologue hits `#stackOverflow`
    //    when entered via `return_call` with `tail_borrow_mask = 0b10`!
    let (f_gb, r_gb, p_gb) = b.begin_function(
        interner.intern("guarded_borrow"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    let (_, z_gb) = b.emit_const(r_gb, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, one_gb) = b.emit_const(r_gb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done_gb) = b.emit_prim(r_gb, PrimOp::Le, &[p_gb[0], z_gb], bool_f.clone(), sp)?;
    let (gb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n_m1) = b.emit_prim(gb_rec, PrimOp::Sub, &[p_gb[0], one_gb], unk.clone(), sp)?;
    let (_, rec_out) = b.emit_apply(
        gb_rec,
        ApplyTarget::Direct(f_gb),
        &[n_m1, p_gb[1]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let (_, plus1) = b.emit_prim(gb_rec, PrimOp::Add, &[rec_out[0], one_gb], unk.clone(), sp)?;
    b.set_region_results(gb_rec, &[plus1])?;
    let (gb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, slen) = b.emit_prim(gb_base, PrimOp::ArrayLen, &[p_gb[1]], unk.clone(), sp)?;
    b.set_region_results(gb_base, &[slen])?;
    let (_, g_gb) = b.emit_gamma(
        r_gb,
        done_gb,
        &[],
        &[gb_rec, gb_base],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r_gb, &[g_gb[0]])?;

    // Caller `tail_to_guarded(n)` allocates a local Utf8String and tail-calls `guarded_borrow(n, s)`.
    let (f_tg, r_tg, p_tg) = b.begin_function(
        interner.intern("tail_to_guarded"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, s_loc) = b.emit_const(r_tg, ConstVal::Str("owned-local".into()), str_f.clone(), sp)?;
    let (_, tg_out) = b.emit_apply(
        r_tg,
        ApplyTarget::Direct(f_gb),
        &[p_tg[0], s_loc],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r_tg, &[tg_out[0]])?;

    let (f_mk_lam2, r_mk2, _) = b.begin_function(interner.intern("mk_lam2"), &[], false, sp)?;
    let (lam2, lp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    let (_, sum2) = b.emit_prim(lam2, PrimOp::Add, &[lp2[0], lp2[1]], unk.clone(), sp)?;
    b.set_region_results(lam2, &[sum2])?;
    let (_, c2_def) = b.emit_lambda(r_mk2, lam2, 2, 1, &[], unk.clone(), sp)?;
    b.set_region_results(r_mk2, &[c2_def])?;

    let (f_mk_lami, r_mki, _) = b.begin_function(interner.intern("mk_lami"), &[], false, sp)?;
    let (lam_i, lpi) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(bounded(0, 100))])?;
    let (_, inc1) = b.emit_const(lam_i, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, out_i) = b.emit_prim(lam_i, PrimOp::Add, &[lpi[0], inc1], unk.clone(), sp)?;
    b.set_region_results(lam_i, &[out_i])?;
    let (_, ci_def) = b.emit_lambda(r_mki, lam_i, 1, 1, &[], unk.clone(), sp)?;
    b.set_region_results(r_mki, &[ci_def])?;

    // 2. Indirect tail-call error paths:
    //    mode 0 -> wrong-arity closure (#arityMismatch) with owned Utf8String arg + clo_owned=1
    //    mode 1 -> non-closure int callee (#typeMismatch) with owned Utf8String arg
    //    mode 2 -> user-atom payload callee (#myTailErr("pay")) with clo_owned=1
    //    mode 3 -> lambda expecting unboxed int called with Utf8String (#typeMismatch, clo_owned=1)
    //    mode 4 -> lambda expecting unboxed int called with #myTailErr("drop-me") (atom prop, clo_owned=1)
    let (f_ind_err, r_ie, p_ie) = b.begin_function(
        interner.intern("indirect_tail_errors"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let mut branches = Vec::new();
    for mode in 0..5_i64 {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, arg_s) = b.emit_const(br, ConstVal::Str("drop-me".into()), str_f.clone(), sp)?;
        let (callee, call_arg) = match mode {
            0 => {
                let (_, c2) = b.emit_apply(
                    br,
                    ApplyTarget::Direct(f_mk_lam2),
                    &[],
                    std::slice::from_ref(&unk),
                    sp,
                )?;
                (c2[0], arg_s)
            }
            1 => {
                let (_, num) = b.emit_const(br, ConstVal::Int(Int::from(42)), unk.clone(), sp)?;
                (num, arg_s)
            }
            2 => {
                let (_, pay) = b.emit_const(br, ConstVal::Str("pay".into()), str_f.clone(), sp)?;
                let (_, at) =
                    b.emit_prim(br, PrimOp::AtomWrap(err_sym), &[pay], unk.clone(), sp)?;
                (at, arg_s)
            }
            3 => {
                let (_, ci) = b.emit_apply(
                    br,
                    ApplyTarget::Direct(f_mk_lami),
                    &[],
                    std::slice::from_ref(&unk),
                    sp,
                )?;
                (ci[0], arg_s)
            }
            _ => {
                let (_, ci) = b.emit_apply(
                    br,
                    ApplyTarget::Direct(f_mk_lami),
                    &[],
                    std::slice::from_ref(&unk),
                    sp,
                )?;
                let (_, at) =
                    b.emit_prim(br, PrimOp::AtomWrap(err_sym), &[arg_s], unk.clone(), sp)?;
                (ci[0], at)
            }
        };
        let (_, call_res) = b.emit_apply(
            br,
            ApplyTarget::Indirect,
            &[callee, call_arg],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(br, &[call_res[0]])?;
        branches.push(br);
    }
    let (_, g_ie) = b.emit_gamma(
        r_ie,
        p_ie[0],
        &[],
        &branches,
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r_ie, &[g_ie[0]])?;

    // 3. Non-tail indirect error paths (wrong arity + non-closure + user atom) + owned arg drops!
    let (f_nt_err, r_nt, p_nt) = b.begin_function(
        interner.intern("indirect_nontail_errors"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    let mut nt_branches = Vec::new();
    for mode in 0..3_i64 {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, arg_s) = b.emit_const(br, ConstVal::Str("nt-drop".into()), str_f.clone(), sp)?;
        let callee = match mode {
            0 => {
                b.emit_apply(
                    br,
                    ApplyTarget::Direct(f_mk_lam2),
                    &[],
                    std::slice::from_ref(&unk),
                    sp,
                )?
                .1[0]
            }
            1 => {
                b.emit_const(br, ConstVal::Int(Int::from(7)), unk.clone(), sp)?
                    .1
            }
            _ => {
                let (_, p) = b.emit_const(br, ConstVal::Str("nt-pay".into()), str_f.clone(), sp)?;
                b.emit_prim(br, PrimOp::AtomWrap(err_sym), &[p], unk.clone(), sp)?
                    .1
            }
        };
        let (_, c_out) = b.emit_apply(
            br,
            ApplyTarget::Indirect,
            &[callee, arg_s],
            std::slice::from_ref(&unk),
            sp,
        )?;
        // Wrap in a tuple so the indirect apply is strictly NON-tail!
        let (_, tup) = b.emit_prim(br, PrimOp::TupleMake, &[c_out[0]], unk.clone(), sp)?;
        b.set_region_results(br, &[tup])?;
        nt_branches.push(br);
    }
    let (_, g_nt) = b.emit_gamma(
        r_nt,
        p_nt[0],
        &[],
        &nt_branches,
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r_nt, &[g_nt[0]])?;

    b.set_entry(f_tg);
    Ok((b.finish(), f_gb, f_tg, f_ind_err, f_nt_err))
}

#[test]
fn tail_borrow_overflow_trampoline_and_indirect_error_paths_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (zir, f_gb, f_tg, f_ind_err, f_nt_err) = build_tail_error_cleanup_module(&mut interner)?;
    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    let err_sym = interner.get("myTailErr").ok_or("missing myTailErr")?;

    // 1. Stack-overflow prologue drop of `tail_borrow_mask != 0` + all indirect error paths!
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    // stack_limit = 0 forces `guarded_borrow`'s prologue to immediately trip `#stackOverflow`
    // while holding `tail_borrow_mask = 0b10` (owned local string transferred from `tail_to_guarded`)!
    let mut rt_ovf = RtContext::new(0);
    let n5 = OwnedWord::int(5);
    let ovf_w = jit.call_func_owned(f_tg, &mut rt_ovf, &[&n5])?;
    assert_eq!(
        ovf_w.as_ref(&rt_ovf.heap)?.as_atom(),
        Some(atoms.stack_overflow)
    );
    rt_ovf.heap.release(ovf_w)?;
    assert_eq!(rt_ovf.heap.live_objects(), 0);

    // Normal call succeeds and frees transferred borrowed string cleanly.
    let mut rt = RtContext::new(64);
    let ok_w = jit.call_func_owned(f_tg, &mut rt, &[&n5])?;
    assert_eq!(ok_w.as_ref(&rt.heap)?.as_int(), Some(16));
    rt.heap.release(ok_w)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Indirect tail-call error paths (modes 0..5): every single one leaves `live_objects() == 0`!
    let expected_tail_modes = [
        (0, format!("atom:{}", atoms.arity_mismatch)),
        (1, format!("atom:{}", atoms.type_mismatch)),
        (2, format!("atom:{}(str:\"pay\")", err_sym.0)),
        (3, format!("atom:{}", atoms.type_mismatch)),
        (4, format!("atom:{}(str:\"drop-me\")", err_sym.0)),
    ];
    for (mode, want) in expected_tail_modes {
        let m_arg = OwnedWord::int(mode);
        let out = jit.call_func_owned(f_ind_err, &mut rt, &[&m_arg])?;
        let got = rt_owned::format_word_ref_canonical(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out)?;
        assert_eq!(got, want, "indirect_tail_errors mode={mode}");
        assert_eq!(rt.heap.live_objects(), 0, "leak in mode={mode}");
    }

    // Non-tail indirect error paths (modes 0..3): every single one leaves `live_objects() == 0`!
    let expected_nt_modes = [
        (0, format!("tuple:(atom:{})", atoms.arity_mismatch)),
        (1, format!("tuple:(atom:{})", atoms.type_mismatch)),
        (2, format!("tuple:(atom:{}(str:\"nt-pay\"))", err_sym.0)),
    ];
    for (mode, want) in expected_nt_modes {
        let m_arg = OwnedWord::int(mode);
        let out = jit.call_func_owned(f_nt_err, &mut rt, &[&m_arg])?;
        let got = rt_owned::format_word_ref_canonical(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out)?;
        assert_eq!(got, want, "indirect_nontail_errors mode={mode}");
        assert_eq!(rt.heap.live_objects(), 0, "leak in non-tail mode={mode}");
    }

    // 2. Fueled `guarded_borrow` (`@fuel(2)`) called via `tail_to_guarded` with `tail_borrow_mask != 0`!
    let fuel = FuelLimits::new().with_limit(f_gb, 2);
    let jit_fuel = JitModule::compile_with_fuel(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
        &fuel,
    )?;
    let n10 = OwnedWord::int(10);
    let exh = jit_fuel.call_func_owned(f_tg, &mut rt, &[&n10])?;
    assert_eq!(exh.as_ref(&rt.heap)?.as_atom(), Some(atoms.fuel_exhausted));
    rt.heap.release(exh)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
