//! Shared workspace staging, compile-once JIT oracle, hygiene, `CanonFmt`, and binary ZIR fixture
//! builders for `r8_selfhost_port_stage_p1` and `r8_selfhost_port_stage_p1_scaling`.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, TypedUnit, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::ResolvedUnit;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

/// Shared error-propagating test result type.
pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Every live self-hosted package transitively imported by `zed/selfhost/stage/` Part-1 modules.
const STAGE_PKGS: [&str; 14] = [
    "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "span", "stage",
    "syntax", "types", "verify", "zir",
];

/// Returns the `zed/selfhost/` workspace root directory.
pub fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

/// Returns the `zed/selfhost/stage/` package directory.
pub fn stage_dir() -> PathBuf {
    selfhost_dir().join("stage")
}

/// Collects every `.zed` file recursively under `dir` in sorted order.
pub fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

/// Returns a `PackageConfig` configured for `SyntaxMode::DotAssign`.
pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

/// Self-cleaning temporary Zed package holding copies of the live self-hosted packages.
pub struct StageWorkspace {
    /// Root path of the temporary workspace.
    pub root: PathBuf,
}

impl StageWorkspace {
    /// Creates a new isolated temporary workspace copying all 14 live self-hosted packages.
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-stage-p1-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in STAGE_PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    /// Writes an entry `.zed` source file inside the temporary workspace root.
    pub fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    /// Replaces the single occurrence of `from` with `to` in `stage/<rel>`.
    pub fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("stage").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique site expected");
        fs::write(&path, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StageWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Converts a byte slice into a Zed `[int]` kernel value.
pub fn bytes_val(bytes: &[u8]) -> Value {
    Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    )
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct CheckedGlue {
    interner: Interner,
    atoms: AtomTable,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
}

fn load_and_check_glue(
    tag: &str,
    ws: &StageWorkspace,
    glue: &str,
) -> Result<CheckedGlue, Box<dyn Error>> {
    let entry = ws.write_entry("stage_p1_glue.zed", glue)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw(tag, &linked);
        return Err(format!(
            "{tag}: {}",
            render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
        )
        .into());
    }
    Ok(CheckedGlue {
        interner,
        atoms,
        parsed,
        resolved,
        typed,
    })
}

fn compile_jit_subset(
    tag: &str,
    checked: &CheckedGlue,
    entries: &[&str],
    stage_residual: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let CheckedGlue {
        interner,
        atoms,
        parsed,
        resolved,
        typed,
    } = checked;
    let roots: Vec<_> = resolved
        .defs
        .iter_enumerated()
        .filter_map(|(id, d)| {
            (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
        })
        .collect();
    assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
    let reach = compute_live_top_decls(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        typed,
        interner,
        &ElabReachRoots::Explicit(roots),
    );
    let live_decls: Vec<DeclId> = parsed
        .top_decls
        .iter()
        .copied()
        .filter(|&raw_id| {
            if reach.kept_all_fallback {
                return true;
            }
            let inner = unwrap_decl(&parsed.arena, raw_id);
            match parsed.arena.decl(inner) {
                Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                    .decl_def(inner)
                    .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                _ => true,
            }
        })
        .collect();
    let (mut module, _) = lower_unit_to_zir(&parsed.arena, &live_decls, resolved, typed, interner)?;
    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan)?;
    let opt_level = if !stage_residual && cfg!(debug_assertions) {
        OptLevel::Fast
    } else {
        OptLevel::Speed
    };
    let config = JitConfig {
        opt_level,
        atoms: *atoms,
        ..JitConfig::default()
    };
    if stage_residual {
        let res = zed_stage::build_residual_zir(&module, &Default::default(), interner)?;
        Ok(JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            config,
        )?)
    } else {
        Ok(JitModule::compile(&module, &rc_plan, config)?)
    }
}

/// Compile-once Cranelift JIT harness over the live `zed/selfhost/stage/` package.
pub struct StageOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StageWorkspace,
}

impl StageOracle {
    /// Compiles `glue` with explicit reachability roots `entries`.
    pub fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StageWorkspace::new(tag)?, glue, entries, false)
    }

    /// Compiles `glue` through `build_residual_zir` at `OptLevel::Speed` for PMU scaling.
    pub fn compile_staged(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StageWorkspace::new(tag)?, glue, entries, true)
    }

    /// Compiles `glue` inside a pre-staged (possibly mutated) workspace `ws`.
    pub fn compile_with_ws(
        tag: &str,
        ws: StageWorkspace,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, ws, glue, entries, false)
    }

    fn compile_inner(
        tag: &str,
        ws: StageWorkspace,
        glue: &str,
        entries: &[&str],
        stage_residual: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let checked = load_and_check_glue(tag, &ws, glue)?;
        let jit = compile_jit_subset(tag, &checked, entries, stage_residual)?;
        Ok(Self {
            interner: checked.interner,
            jit,
            _ws: ws,
        })
    }

    /// Compiles `setup_entries` and `query_entries` from one shared type-checked workspace and
    /// `AtomTable` into two isolated `JitModule`s so zero-closure `O(1)` query modules never
    /// inherit `has_indirect_apply` from setup builders.
    pub fn compile_split_staged(
        tag: &str,
        glue: &str,
        setup_entries: &[&str],
        query_entries: &[&str],
    ) -> Result<SplitStageOracle, Box<dyn Error>> {
        let ws = StageWorkspace::new(tag)?;
        let checked = load_and_check_glue(tag, &ws, glue)?;
        let setup_jit = compile_jit_subset(tag, &checked, setup_entries, true)?;
        let query_jit = compile_jit_subset(tag, &checked, query_entries, true)?;
        Ok(SplitStageOracle {
            interner: checked.interner,
            setup_jit,
            query_jit,
            _ws: ws,
        })
    }

    /// Resolves a compiled function symbol id by name.
    pub fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    /// Calls a pre-resolved symbol with borrowed `OwnedWord` arguments.
    pub fn call_sym_owned(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }

    /// Calls `name` with borrowed `OwnedWord` arguments.
    pub fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        self.call_sym_owned(self.sym(name)?, rt, args)
    }

    /// Invokes `fn_name` via JIT, converts the return word to `Value`, and asserts `live_objects() == 0`.
    pub fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let mut rt = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut rt, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut rt, &refs)?;
        let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{fn_name}`");
        Ok(val)
    }

    /// Invokes `fn_name` expecting a UTF-8 string result.
    pub fn call_str(&self, fn_name: &str, args: &[Value]) -> Result<String, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Str(ref s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` expected Str, got {other:?}").into()),
        }
    }

    /// Invokes `fn_name` expecting an exact `i64` integer result.
    pub fn call_int(&self, fn_name: &str, args: &[Value]) -> Result<i64, Box<dyn Error>> {
        match self.call(fn_name, args)? {
            Value::Int(ref v) => v
                .as_small()
                .ok_or_else(|| format!("`{fn_name}` int overflow: {v}").into()),
            other => Err(format!("`{fn_name}` expected Int, got {other:?}").into()),
        }
    }
}

/// Split Cranelift JIT harness pairing a setup builder module with an isolated zero-closure query
/// module compiled from the exact same `Interner` and `AtomTable`.
pub struct SplitStageOracle {
    interner: Interner,
    setup_jit: JitModule,
    query_jit: JitModule,
    _ws: StageWorkspace,
}

impl SplitStageOracle {
    /// Resolves a compiled function symbol id by name.
    pub fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    /// Invokes a setup builder function outside the measured scaling closure.
    pub fn call_setup(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self
            .setup_jit
            .call_by_name_owned(self.sym(name)?, rt, args)?)
    }

    /// Invokes a pre-resolved query function inside the measured `O(1)` `ExpectZero` closure.
    pub fn call_query_sym(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.query_jit.call_by_name_owned(sym, rt, args)?)
    }
}
