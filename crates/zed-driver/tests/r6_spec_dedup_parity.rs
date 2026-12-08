//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R6-00b/spec-dedup` (`design/05-02 §2.10(4), §3.3(3)`),
//! proving that deduplicated call sites share ONE emitted specialized function in
//! `ResidualZir` and agree bit-for-bit across all four execution tiers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    format_word_canonical, inspect_elf64, kernel_to_word, run_zir_jit, verify_compiled_trace_order,
    verify_differential,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::{
    CanonicalSpecId, SpecArg, StageLimits, StagedUnit, compile_unit_interleaved, compute_spec_key,
};
use zed_syntax::ast::Decl;
use zed_zir::{ApplyTarget, ConstVal, FuncId, NodeKind, ZirModule};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r6-spec-dedup-{tag}-{}-{seq}",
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

fn def_by_name(
    staged: &StagedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_id in &staged.parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = staged.parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, .. }) = staged.parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return staged
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("function `{target}` not found").into())
}

fn direct_callees_of(module: &ZirModule, fid: FuncId) -> Vec<FuncId> {
    let mut out = Vec::new();
    let Some(func) = module.funcs.get(fid) else {
        return out;
    };
    let mut rstack = vec![func.body];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => out.push(callee),
                NodeKind::Gamma { branches } => {
                    rstack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => rstack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    rstack.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        rstack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        rstack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn verify_four_way_spec_dedup(
    tag: &str,
    src: &str,
    expected_shared_pairs: &[(&str, &str)],
    min_dups_eliminated: usize,
    expected_canon: &str,
) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(
        staged.resolved.errors.is_empty(),
        "[{tag}] resolve errors: {:?}",
        staged.resolved.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "[{tag}] type errors: {:?}",
        staged.typed.diags
    );
    assert!(staged.metrics.refused_cycles.is_empty());
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert!(
        staged.spec_dedup.duplicates_eliminated >= min_dups_eliminated,
        "[{tag}] expected >= {min_dups_eliminated} duplicates eliminated, got {} (clones_before={}, shared_after={}, spawned={}, elab={})",
        staged.spec_dedup.duplicates_eliminated,
        staged.spec_dedup.clones_before,
        staged.spec_dedup.shared_after,
        staged.spec.spec_nodes_spawned,
        staged.elaborated.is_some(),
    );

    let elab = staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated unit")?;
    let residual = staged.residual.as_ref().ok_or("missing residual unit")?;
    let res_mod = &residual.residual_module;
    let res_rc = &residual.residual_rc_plan;

    for &(fn_a, fn_b) in expected_shared_pairs {
        let da = def_by_name(&staged, &interner, fn_a)?;
        let db = def_by_name(&staged, &interner, fn_b)?;
        let fa = staged
            .spec_dedup
            .zir_func(CanonicalSpecId::Base(da))
            .ok_or("missing fid a")?;
        let fb = staged
            .spec_dedup
            .zir_func(CanonicalSpecId::Base(db))
            .ok_or("missing fid b")?;
        let ca = direct_callees_of(res_mod, fa);
        let cb = direct_callees_of(res_mod, fb);
        assert!(
            !ca.is_empty() && ca == cb,
            "[{tag}] `{fn_a}` ({ca:?}) and `{fn_b}` ({cb:?}) must invoke the exact same shared specialized FuncId"
        );
        for &target in &ca {
            assert!(
                target.0 as usize >= elab.module.funcs.len(),
                "[{tag}] `{fn_a}`/`{fn_b}` must target a shared specialized FuncId, got base {target:?}"
            );
        }
    }

    // Tier 1: zed-kernel reference evaluator.
    let entry_term = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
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
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel heap leak");
    assert_eq!(kernel_canon, expected_canon, "[{tag}] kernel mismatch");

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Deduplicated Residual JIT (`live_objects() == 0`).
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
    let post_out = run_zir_jit(res_mod, res_rc, atoms, &interner, &post_cfg, None)?;
    assert_eq!(
        pre_out.canonical, expected_canon,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        post_out.canonical, expected_canon,
        "[{tag}] Post-PE JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, zero compiler symbols).
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        res_mod,
        res_rc,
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
    assert_eq!(aot_canon, expected_canon, "[{tag}] AOT ELF mismatch");
    Ok(())
}

#[test]
fn deduplicated_multi_callsite_shares_one_func_across_four_way_parity() -> TestRes {
    let src = r#"
pick(mode: int, x: int) -> int =
    if mode > 0 { x + 1 } else { log <- Utf8String(x); x * 10 };

call_a(x: int) -> int = pick(1, x);
call_b(x: int) -> int = pick(2, x);
call_neg(x: int) -> int = pick(-1, x);

main() -> int = call_a(19) + call_b(21);
"#;
    // call_a(19) = 20, call_b(21) = 22 -> 42
    verify_four_way_spec_dedup(
        "multi-callsite-dedup",
        src,
        &[("call_a", "call_b")],
        1,
        "int:42",
    )
}

#[test]
fn deduplicated_recursive_and_mutual_scc_match_four_way_parity() -> TestRes {
    let src = r#"
countdown(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 0 } else { log <- Utf8String(n); 0 }
    } else {
        n + countdown(mode, n - 1)
    };

even_m(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 1 } else { log <- Utf8String(n); 1 }
    } else {
        odd_m(mode, n - 1)
    };

odd_m(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 0 } else { log <- Utf8String(n); 0 }
    } else {
        even_m(mode, n - 1)
    };

cd_a(n: int) -> int = countdown(1, n);
cd_b(n: int) -> int = countdown(2, n);
ev_a(n: int) -> int = even_m(1, n);
ev_b(n: int) -> int = even_m(2, n);

main() -> int = countdown(1, 5) + countdown(2, 6) + even_m(1, 4) + even_m(2, 6);
"#;
    // cd_a(5)=15, cd_b(6)=21, ev_a(4)=1, ev_b(6)=1 -> 38
    verify_four_way_spec_dedup(
        "rec-mutual-scc-dedup",
        src,
        &[("cd_a", "cd_b"), ("ev_a", "ev_b")],
        3,
        "int:38",
    )
}

#[test]
fn dead_param_elimination_else_and_heap_strings_match_four_way_parity() -> TestRes {
    let src = r#"
else_pick(v: int | #a | #b | #err, x: int) -> int =
    v else #a -> x + 3 else #b -> x + 3 else #err -> { log <- Utf8String(x); x + 99 };

tag_pick(tag: Utf8String, x: int) -> int =
    if tag == "io" { log <- Utf8String(x); x } else { x * 2 + 1 };

str_pick(mode: int, s: Utf8String) -> Utf8String =
    if mode > 0 { s } else { log <- Utf8String(s); s };

ea(x: int) -> int = else_pick(#a, x);
eb(x: int) -> int = else_pick(#b, x);
sa(x: int) -> int = tag_pick("alpha", x);
sb(x: int) -> int = tag_pick("beta", x);
ga(s: Utf8String) -> Utf8String = str_pick(1, s);
gb(s: Utf8String) -> Utf8String = str_pick(2, s);

main() -> (int, Utf8String, Utf8String) = (ea(4) + eb(5) + sa(6) + sb(7), ga("ok"), gb("zed"));
"#;
    // ea(4)=7, eb(5)=8, sa(6)=13, sb(7)=15 -> 43; heap strings returned & released with live_objects()==0
    verify_four_way_spec_dedup(
        "else-str-dedup",
        src,
        &[("ea", "eb"), ("sa", "sb"), ("ga", "gb")],
        3,
        "tuple:(int:43,str:\"ok\",str:\"zed\")",
    )
}

#[test]
fn certified_recursive_dedup_and_fuel_soundness_four_way_parity() -> TestRes {
    // 1. Deduplicated self-recursive and mutually recursive clones carry independently
    //    `zed-verify`-replayed `TerminationCert`s passing `verify_compiled_trace_order`.
    let rec_src = r#"
countdown(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 0 } else { log <- Utf8String(n); 0 }
    } else {
        n + countdown(mode, n - 1)
    };

even_m(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 1 } else { log <- Utf8String(n); 1 }
    } else {
        odd_m(mode, n - 1)
    };

odd_m(mode: int, n: int) -> int =
    if n <= 0 {
        if mode > 0 { 0 } else { log <- Utf8String(n); 0 }
    } else {
        even_m(mode, n - 1)
    };

main() -> int = countdown(1, 5) + countdown(2, 6) + even_m(1, 4) + even_m(2, 6);
"#;
    let compiled = compile_source("rec_dedup_cert.zed", rec_src, CompileConfig::default())?;
    assert!(!compiled.has_errors());
    assert!(compiled.staged.spec_dedup.duplicates_eliminated >= 3);
    let pre_rep = verify_compiled_trace_order(&compiled, false)?;
    let post_rep = verify_compiled_trace_order(&compiled, true)?;
    assert_eq!(pre_rep.grade, zed_verify::Grade::Proved);
    assert_eq!(post_rep.grade, zed_verify::Grade::Proved);

    // 2. `@fuel(n)` recursive & finite-unrolled chains NEVER bypass runtime fuel,
    //    while leaf `@fuel(n)` clones still specialize cleanly, matching 4-way parity.
    let fuel_src = r#"
@fuel(5)
loop_or_leaf(flag: bool, n: int) -> int | #fuelExhausted =
    if flag { n + 1 } else { loop_or_leaf(flag, n) };

@fuel(1)
step_chain(k: int, n: int) -> int | #fuelExhausted =
    if k <= 0 { n } else { step_chain(k - 1, n + 1) };

main() -> int = {
    local a = loop_or_leaf(true, 10) else #fuelExhausted -> -1;
    local b = loop_or_leaf(false, 10) else #fuelExhausted -> 100;
    local c = step_chain(2, 10) else #fuelExhausted -> 200;
    a + b + c
};
"#;
    let rep = verify_differential("fuel_dedup_sound.zed", fuel_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:311");
    assert_eq!(rep.jit_pre_pe_canonical, "int:311");
    assert_eq!(rep.jit_post_pe_canonical, "int:311");
    assert_eq!(rep.aot_canonical, "int:311");
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn p0_1_identical_zir_different_fuel_callees_swapped_dataflow_four_way_parity() -> TestRes {
    let src = r#"
@fuel(1)
f_a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { f_a(n - 1) };

@fuel(100)
f_b(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { f_b(n - 1) };

pick_a(flag: bool, n: int) -> int =
    if flag {
        local r1 = f_a(n) else #fuelExhausted -> 1;
        local r2 = f_b(n) else #fuelExhausted -> 1;
        r1 * 100 + r2
    } else {
        log <- Utf8String(n);
        0
    };

pick_b(flag: bool, n: int) -> int =
    if flag {
        local r1 = f_a(n) else #fuelExhausted -> 1;
        local r2 = f_b(n) else #fuelExhausted -> 1;
        r2 * 100 + r1
    } else {
        log <- Utf8String(n);
        0
    };

pick_a_dup(flag: bool, m: int) -> int =
    if flag {
        local x = f_a(m) else #fuelExhausted -> 1;
        local y = f_b(m) else #fuelExhausted -> 1;
        x * 100 + y
    } else {
        log <- Utf8String(m);
        0
    };

ca(n: int) -> int = pick_a(true, n);
cb(n: int) -> int = pick_b(true, n);
cc(n: int) -> int = pick_a_dup(true, n);

main() -> (int, int, int) = (ca(2), cb(2), cc(2));
"#;
    let compiled = compile_source("p0_1_swapped_fuel.zed", src, CompileConfig::default())?;
    assert!(!compiled.has_errors());
    let main_def = def_by_name(&compiled.staged, &compiled.interner, "main")?;
    let elab = compiled.staged.elaborated.as_ref().ok_or("missing elab")?;
    let res = compiled
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?;
    let main_fid = *elab.func_ids.get(main_def).ok_or("missing main fid")?;
    let main_callees = direct_callees_of(&res.residual_module, main_fid);
    assert_eq!(main_callees.len(), 3, "expected (ca, cb, cc) calls");
    assert_ne!(
        main_callees[0], main_callees[1],
        "swapped dataflow pick_a vs pick_b must never merge"
    );
    assert_eq!(
        main_callees[0], main_callees[2],
        "alpha-equivalent pick_a and pick_a_dup must share one emitted function"
    );

    let rep = verify_differential("p0_1_swapped_fuel.zed", src, &OracleConfig::default())?;
    let expected = "tuple:(int:100,int:1,int:100)";
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn p0_2a_fuel_reentry_via_helper_and_indirect_callback_four_way_parity() -> TestRes {
    let helper_src = r#"
@fuel(1)
f(flag: bool, n: int) -> int | #fuelExhausted = if flag { n + 1 } else { g(n) };

@fuel(1)
g(n: int) -> int | #fuelExhausted = {
    local a = f(true, n);
    local b = f(true, n);
    a + b
};

main() -> (int, int) = {
    local reenter = f(false, 10) else #fuelExhausted -> 999;
    local fresh = f(true, 10) else #fuelExhausted -> -1;
    (reenter, fresh)
};
"#;
    let rep1 = verify_differential("p0_2a_helper.zed", helper_src, &OracleConfig::default())?;
    assert_eq!(rep1.kernel_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep1.jit_pre_pe_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep1.jit_post_pe_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep1.aot_canonical, "tuple:(int:999,int:11)");

    let indirect_src = r#"
@fuel(1)
f(flag: bool, n: int) -> int | #fuelExhausted =
    if flag { n + 1 } else { apply_cb((k: int) -> f(true, k) + f(true, k), n) };

apply_cb(h: (int) -> int | #fuelExhausted, n: int) -> int | #fuelExhausted = h(n);

main() -> (int, int) = {
    local reenter = f(false, 10) else #fuelExhausted -> 999;
    local fresh = f(true, 10) else #fuelExhausted -> -1;
    (reenter, fresh)
};
"#;
    let rep2 = verify_differential("p0_2a_indirect.zed", indirect_src, &OracleConfig::default())?;
    assert_eq!(rep2.kernel_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep2.jit_pre_pe_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep2.jit_post_pe_canonical, "tuple:(int:999,int:11)");
    assert_eq!(rep2.aot_canonical, "tuple:(int:999,int:11)");
    Ok(())
}

#[test]
fn p0_3_cryptosafe_taint_string_nested_and_secret_param_four_way_parity() -> TestRes {
    let src = r#"
@cryptosafe
cs_str(s: bool with taint("secret"), x: int) -> int =
    if s { x + 1 } else { x + 2 };

cs_plain(s: bool with secret(), x: int) -> int =
    if s { x + 10 } else { x + 20 };

cs_nested(s: (bool with secret()) | #err, x: int) -> int =
    match s {
        true -> x + 3,
        false -> x + 4,
        #err -> x,
    };

main() -> (int, int, int) = (cs_str(false, 5), cs_plain(true, 5), cs_nested(false, 5));
"#;
    let compiled = compile_source("p0_3_crypto_secret.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "diags: {:?}",
        compiled.staged.typed.diags
    );
    let dedup = &compiled.staged.spec_dedup;
    for e in dedup.table.shared_entries() {
        assert!(
            e.surviving_params.contains(&0),
            "secret param 0 must never be substituted/pruned in {:?}",
            e.id
        );
    }
    let rep = verify_differential("p0_3_crypto_secret.zed", src, &OracleConfig::default())?;
    let expected = "tuple:(int:7,int:15,int:9)";
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    Ok(())
}

#[test]
fn p0_1b_cross_scc_colliding_callees_four_way_parity() -> TestRes {
    let src = r#"
@fuel(1)
fa(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fa(n - 1) };

@fuel(100)
fb(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fb(n - 1) };

u1(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            local r1 = fa(2) else #fuelExhausted -> 1;
            local r2 = fb(2) else #fuelExhausted -> 1;
            r1 * 100 + r2
        } else {
            v1(flag, n - 1)
        }
    } else {
        log <- Utf8String(n);
        0
    };

v1(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 { 7 } else { u1(flag, n - 1) }
    } else {
        log <- Utf8String(n);
        0
    };

u2(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            local r1 = fa(2) else #fuelExhausted -> 1;
            local r2 = fb(2) else #fuelExhausted -> 1;
            r2 * 100 + r1
        } else {
            v2(flag, n - 1)
        }
    } else {
        log <- Utf8String(n);
        0
    };

v2(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 { 7 } else { u2(flag, n - 1) }
    } else {
        log <- Utf8String(n);
        0
    };

u1_dup(flag: bool, m: int) -> int =
    if flag {
        if m <= 0 {
            local x1 = fa(2) else #fuelExhausted -> 1;
            local x2 = fb(2) else #fuelExhausted -> 1;
            x1 * 100 + x2
        } else {
            v1_dup(flag, m - 1)
        }
    } else {
        log <- Utf8String(m);
        0
    };

v1_dup(flag: bool, m: int) -> int =
    if flag {
        if m <= 0 { 7 } else { u1_dup(flag, m - 1) }
    } else {
        log <- Utf8String(m);
        0
    };

dyn_one() -> int = { local s = loop { initial i = 0; while i < 1; i' = i + 1; }; s.i };

run_pair(n: int) -> (int, int) = (v1(true, n) * 1000 + v2(true, n), v1_dup(true, n));

main() -> (int, int) = run_pair(dyn_one());
"#;
    let compiled = compile_source("p0_1b_cross_scc.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "diags: {:?}",
        compiled.staged.typed.diags
    );
    let args = [SpecArg::Const(ConstVal::Bool(true)), SpecArg::Dynamic];
    let v1_d = def_by_name(&compiled.staged, &compiled.interner, "v1")?;
    let v2_d = def_by_name(&compiled.staged, &compiled.interner, "v2")?;
    let vd_d = def_by_name(&compiled.staged, &compiled.interner, "v1_dup")?;
    let kv1 = compute_spec_key(v1_d, &args, &compiled.interner);
    let kv2 = compute_spec_key(v2_d, &args, &compiled.interner);
    let kvd = compute_spec_key(vd_d, &args, &compiled.interner);
    let cv1 = compiled.staged.spec_dedup.table.lookup_key(kv1);
    let cv2 = compiled.staged.spec_dedup.table.lookup_key(kv2);
    let cvd = compiled.staged.spec_dedup.table.lookup_key(kvd);
    assert!(matches!(cv1, Some(CanonicalSpecId::Shared(_))));
    assert!(matches!(cv2, Some(CanonicalSpecId::Shared(_))));
    assert_ne!(
        cv1, cv2,
        "v1 and v2 belong to distinct SCCs and must not merge"
    );
    assert_eq!(
        cv1, cvd,
        "alpha-equivalent SCC peer v1_dup must share with v1"
    );

    let rep = verify_differential("p0_1b_cross_scc.zed", src, &OracleConfig::default())?;
    let expected = "tuple:(int:100001,int:100)";
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn p0_1b_intra_scc_colliding_callees_and_peers_four_way_parity() -> TestRes {
    let src = r#"
@fuel(1)
fa(n: int) -> int | #fuelExhausted = if n <= 0 { 2 } else { fa(n - 1) };

@fuel(100)
fb(n: int) -> int | #fuelExhausted = if n <= 0 { 2 } else { fb(n - 1) };

w1(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            local r1 = fa(2) else #fuelExhausted -> 1;
            local r2 = fb(2) else #fuelExhausted -> 1;
            r1 * 10 + r2
        } else if n == 1 {
            x1(flag, n - 1)
        } else if n == 2 {
            x2(flag, n - 1)
        } else if n == 3 {
            y1(flag, n - 1)
        } else {
            y2(flag, n - 1)
        }
    } else {
        log <- Utf8String(n);
        0
    };

w2(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            local r1 = fa(2) else #fuelExhausted -> 1;
            local r2 = fb(2) else #fuelExhausted -> 1;
            r2 * 10 + r1
        } else if n == 1 {
            x1(flag, n - 1)
        } else if n == 2 {
            x2(flag, n - 1)
        } else if n == 3 {
            y1(flag, n - 1)
        } else {
            y2(flag, n - 1)
        }
    } else {
        log <- Utf8String(n);
        0
    };

x1(flag: bool, n: int) -> int =
    if flag { if n <= 0 { 7 } else { w1(flag, n - 1) } } else { log <- Utf8String(n); 0 };

x2(flag: bool, n: int) -> int =
    if flag { if n <= 0 { 7 } else { w2(flag, n - 1) } } else { log <- Utf8String(n); 0 };

y1(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            9
        } else {
            local a = w1(flag, n - 1);
            local b = w2(flag, n - 1);
            a * 100 + b
        }
    } else {
        log <- Utf8String(n);
        0
    };

y2(flag: bool, n: int) -> int =
    if flag {
        if n <= 0 {
            9
        } else {
            local a = w1(flag, n - 1);
            local b = w2(flag, n - 1);
            b * 100 + a
        }
    } else {
        log <- Utf8String(n);
        0
    };

dyn_one() -> int = { local s = loop { initial i = 0; while i < 1; i' = i + 1; }; s.i };

run_intra(n: int) -> (int, int, int, int) = (x1(true, n), x2(true, n), y1(true, n), y2(true, n));

main() -> (int, int, int, int) = run_intra(dyn_one());
"#;
    let compiled = compile_source("p0_1b_intra_scc.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "diags: {:?}",
        compiled.staged.typed.diags
    );
    let args = [SpecArg::Const(ConstVal::Bool(true)), SpecArg::Dynamic];
    let mut cids = Vec::new();
    for name in ["w1", "w2", "x1", "x2", "y1", "y2"] {
        let d = def_by_name(&compiled.staged, &compiled.interner, name)?;
        let k = compute_spec_key(d, &args, &compiled.interner);
        let c = compiled.staged.spec_dedup.table.lookup_key(k);
        assert!(
            matches!(c, Some(CanonicalSpecId::Shared(_))),
            "{name} expected Shared clone, got {c:?}"
        );
        cids.push((name, c));
    }
    for i in 0..cids.len() {
        for j in (i + 1)..cids.len() {
            assert_ne!(
                cids[i].1, cids[j].1,
                "intra-SCC colliding peers {} and {} must never merge",
                cids[i].0, cids[j].0
            );
        }
    }

    let rep = verify_differential("p0_1b_intra_scc.zed", src, &OracleConfig::default())?;
    let expected = "tuple:(int:12,int:21,int:1221,int:2112)";
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
