//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R6-00b/dead-branch-facts` (`design/05-02 §2.5`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{
    CheckConfig, ExternalEffects, check_module_source_with_config, elaborate_unit_checked,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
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
            "zed-r6-dead-branch-{tag}-{}-{seq}",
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
) -> Result<zed_resolve::DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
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

fn verify_four_way_with_pure_defs(
    tag: &str,
    src: &str,
    pure_empty_fns: &[&str],
    pure_effect_only_fns: &[&str],
    expected_canon: &str,
) -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "[{tag}] type: {:?}", typed.diags);
    assert!(
        !typed.dead_branches().is_empty(),
        "[{tag}] expected dead branches recorded"
    );
    for &fname in pure_empty_fns {
        let d = def_by_name(&parsed, &resolved, &interner, fname)?;
        assert_eq!(
            typed.def_effects(d),
            ExternalEffects::PURE,
            "[{tag}] `{fname}` must be PURE after dead-branch exclusion"
        );
        assert!(
            typed.def_fact_summary(d).is_empty(),
            "[{tag}] `{fname}` fact summary must be empty"
        );
    }
    for &fname in pure_effect_only_fns {
        let d = def_by_name(&parsed, &resolved, &interner, fname)?;
        assert_eq!(
            typed.def_effects(d),
            ExternalEffects::PURE,
            "[{tag}] `{fname}` must be PURE after dead-branch exclusion"
        );
    }

    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .map_err(|err| format!("[{tag}] elab failed: {err:?}"))?;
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
fn dead_branch_if_match_else_short_circuit_and_pruned_form0_four_way_parity() -> TestRes {
    let src = r#"
DEBUG = false;
log_dead(x: int) -> int { log <- Utf8String(x); x }
maybe_log(x: int) {
    if DEBUG {
        log <- Utf8String(x);
    };
}

if_pruned(x: int[0..=10]) -> int {
    local a = if DEBUG { log_dead(x) } else { x + 1 };
    local b = if x > 20 { log_dead(x) } else { a + 2 };
    b
}

match_pruned(x: int) -> int = match x {
    1 where false -> log_dead(x),
    _ -> x * 3,
};

else_pruned(x: int, y: int) -> int =
    (x / y) else #other -> log_dead(0) else #divByZero -> 99;

sc_pruned(b: bool) -> int {
    local p = false && (log_dead(1) > 0);
    local q = true || (log_dead(2) > 0);
    local r = b && false;
    if p || r { 0 } else if q { 7 } else { 0 }
}

main() -> int {
    maybe_log(5);
    if_pruned(4) + match_pruned(5) + else_pruned(10, 0) + else_pruned(10, 2) + sc_pruned(true)
}
"#;
    // if_pruned(4)=7, match_pruned(5)=15, else_pruned(10,0)=99, else_pruned(10,2)=5, sc_pruned(true)=7 -> 133
    verify_four_way_with_pure_defs(
        "r6_dead_branch_all_constructs",
        src,
        &[
            "maybe_log",
            "if_pruned",
            "match_pruned",
            "else_pruned",
            "sc_pruned",
            "main",
        ],
        &[],
        "int:133",
    )
}

#[test]
fn dead_branch_hof_callback_transitive_pruned_and_cryptosafe_four_way_parity() -> TestRes {
    let src = r#"
DEBUG = false;
log_side(x: int) -> int { log <- Utf8String(x); x }
maybe_log(x: int) {
    if DEBUG {
        log <- Utf8String(x);
    };
}
caller_pruned(x: int) {
    maybe_log(x);
}
apply_dead(cb: int -> int, x: int) -> int = if false { cb(x) } else { x + 10 };
infallible_else(x: int) -> int = (x + 5) else #divByZero -> log_side(0);

@cryptosafe
cs_select(s: bool with taint(#secret), x: int) -> int {
    if false {
        log_side(x)
    } else {
        if s { x + 1 } else { x + 2 }
    }
}

main() -> int {
    caller_pruned(9);
    local a = apply_dead(v -> log_side(v), 3);
    local b = infallible_else(7);
    local c = cs_select(true, 10) + cs_select(false, 10);
    a + b + c
}
"#;
    // a=13, b=12, c=11+12=23 -> 48
    verify_four_way_with_pure_defs(
        "r6_dead_branch_hof_and_cryptosafe",
        src,
        &[
            "maybe_log",
            "caller_pruned",
            "apply_dead",
            "infallible_else",
        ],
        &["cs_select", "main"],
        "int:48",
    )
}
