//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R6-00b/callsite-spec` (`design/05-02 §2.10`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::effects::ExternalEffects;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved};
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
            "zed-r6-callsite-spec-{tag}-{}-{seq}",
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
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_id in &parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, .. }) = parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("function `{target}` not found").into())
}

fn verify_four_way_callsite_spec(
    tag: &str,
    src: &str,
    pure_fns: &[&str],
    write_fns: &[&str],
    min_clones: usize,
    expected_canon: &str,
) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(
        !staged.typed.has_errors(),
        "[{tag}] type errors: {:?}",
        staged.typed.diags
    );
    assert!(staged.metrics.refused_cycles.is_empty());
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert!(
        staged.spec.spec_nodes_spawned >= min_clones,
        "[{tag}] expected >= {min_clones} PeSpecialize clones, got {}",
        staged.spec.spec_nodes_spawned
    );
    for &name in pure_fns {
        let d = def_by_name(&staged.parsed, &staged.resolved, &interner, name)?;
        assert_eq!(
            staged.spec.fn_effects(d),
            ExternalEffects::PURE,
            "[{tag}] `{name}` must specialize to PURE"
        );
    }
    for &name in write_fns {
        let d = def_by_name(&staged.parsed, &staged.resolved, &interner, name)?;
        assert_eq!(
            staged.spec.fn_effects(d),
            ExternalEffects::WRITES,
            "[{tag}] `{name}` must preserve WRITES"
        );
    }

    let elab = staged.elaborated.ok_or("missing elaborated unit")?;
    let residual = staged.residual.ok_or("missing residual unit")?;
    let res_mod = residual.residual_module;
    let res_rc = residual.residual_rc_plan;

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

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Residual JIT (`live_objects() == 0` verified inside).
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
fn multi_callsite_specialized_helpers_match_four_way_parity() -> TestRes {
    let src = r#"
maybe_log(debug: bool, x: int) -> int {
    if debug {
        log <- Utf8String(x);
        x * 2
    } else {
        x + 10
    }
}

match_pick(mode: int, x: int) -> int = match mode {
    0 -> x + 5,
    m where m > 10 -> { log <- Utf8String(x); x },
    _ -> x + 1,
};

sc_pick(flag: bool, x: int) -> int {
    local p = flag && { log <- Utf8String(x); true };
    if p { x * 3 } else { x + 2 }
}

pure_a(x: int) -> int = maybe_log(false, x);
pure_b(x: int) -> int = match_pick(0, x);
pure_c(x: int) -> int = sc_pick(false, x);
io_d(x: int) -> int = maybe_log(true, x);

main() -> int = pure_a(7) + pure_b(3) + pure_c(4);
"#;
    // pure_a(7)=17, pure_b(3)=8, pure_c(4)=6 -> 31
    verify_four_way_callsite_spec(
        "multi-callsite",
        src,
        &["pure_a", "pure_b", "pure_c", "main"],
        &["io_d"],
        4,
        "int:31",
    )
}

#[test]
fn transitive_and_recursive_loop_invariant_specialization_match_four_way_parity() -> TestRes {
    let src = r#"
dead_io(k: bool, x: int) -> int = if k { log <- Utf8String(x); x } else { x };
hop3(flag: bool, z: int) -> int = if flag { dead_io(true, z) } else { z + 3 };
hop2(flag: bool, y: int) -> int = hop3(flag, y * 2);
hop1(flag: bool, x: int) -> int = hop2(flag, x + 1);

countdown(flag: bool, n: int) -> int =
    if n <= 0 {
        if flag { log <- Utf8String(n); 0 } else { 0 }
    } else {
        n + countdown(flag, n - 1)
    };

pure_hops(x: int) -> int = hop1(false, x);
pure_rec() -> int = countdown(false, 6);

main() -> int = pure_hops(4) + pure_rec();
"#;
    // pure_hops(4) = ((4+1)*2)+3 = 13, pure_rec() = 6+5+4+3+2+1 = 21 -> 34
    verify_four_way_callsite_spec(
        "transitive-rec",
        src,
        &["pure_hops", "pure_rec", "main"],
        &[],
        5,
        "int:34",
    )
}

#[test]
fn callbacks_else_cryptosafe_and_guard_match_four_way_parity() -> TestRes {
    let src = r#"
apply(cb: int -> int, x: int) -> int = cb(x);
pure_cb(x: int) -> int = x + 1;
io_cb(x: int) -> int = { log <- Utf8String(x); x + 2 };

// Opaque lambda & dynamic callback preserve WRITES when live, PURE when pruned.
lam_helper(flag: bool, x: int) -> int =
    if flag { x + 3 } else { apply((y: int) -> { log <- Utf8String(y); y }, x) };
dyn_cb_helper(flag: bool, x: int) -> int =
    if flag { x + 4 } else {
        local f = if x > 0 { io_cb } else { io_cb };
        apply(f, x)
    };
comp_callee(flag: bool, c: bool, x: int) -> int =
    if flag { x + 5 } else { (if c { pure_cb } else { io_cb })(x) };

// Non-disjoint `else` arms (`#a | #b` & `#ok(n)`) do NOT prune live `#err` handler.
else_or(v: int | #a | #b | #err, x: int) -> int =
    v else (#a | #b) -> x + 1 else #err -> { log <- Utf8String(x); x + 2 };
else_payload(v: int | #ok(int) | #err, x: int) -> int =
    v else #ok(n) -> n + x else #err -> { log <- Utf8String(x); x + 2 };

// @cryptosafe secret parameter MUST NOT leak its constant to a helper.
cs_helper(flag: bool, x: int) -> int = if flag { log <- Utf8String(x); x } else { x + 6 };
@cryptosafe
cs_fwd(s: bool with taint(#secret), x: int) -> int = cs_helper(s, x);

// `match` `where` guard binds pattern const into guard call specialization.
guard_chk(n: int) -> bool = if n == 0 { true } else { log <- Utf8String(n); false };
guard_match(v: int, x: int) -> int = match v {
    m where guard_chk(m) -> x + 7,
    _ -> x,
};

pure_lam(x: int) -> int = lam_helper(true, x);
io_lam(x: int) -> int = lam_helper(false, x);
io_dyn_cb(x: int) -> int = dyn_cb_helper(false, x);
io_comp(c: bool, x: int) -> int = comp_callee(false, c, x);
pure_else_or(x: int) -> int = else_or(#a, x);
io_else_or(x: int) -> int = else_or(#err, x);
io_else_pay(x: int) -> int = else_payload(#err, x);
io_cs(x: int) -> int = cs_fwd(false, x);
pure_guard(x: int) -> int = guard_match(0, x);

main() -> int = pure_lam(10) + pure_else_or(5) + pure_guard(2) + cs_fwd(false, 4);
"#;
    // pure_lam(10)=13, pure_else_or(5)=6, pure_guard(2)=9, cs_fwd(false,4)=10 -> 38
    verify_four_way_callsite_spec(
        "soundness-parity",
        src,
        &["pure_lam", "pure_else_or", "pure_guard"],
        &[
            "io_lam",
            "io_dyn_cb",
            "io_comp",
            "io_else_or",
            "io_else_pay",
            "io_cs",
            "main",
        ],
        6,
        "int:38",
    )
}
