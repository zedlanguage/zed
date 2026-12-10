//! Shared compile-once JIT oracle and binary wire helpers for the `zed/selfhost/opt/`
//! differential test suites.

use std::error::Error;

use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{
    ZirModule, apply_alias_facts, encode_binary, plan_module_rc, validate_module, verify_rc_balance,
};

use crate::helpers::{StagedWorkspace, dot_pkg_config};

/// Typechecks and lowers a standalone DotAssign Zed source snippet into a validated `ZirModule`,
/// its `Interner`, and its canonical binary wire bytes for cross-runtime differential testing.
pub fn lower_zed_to_zir_wire(src: &str) -> Result<(ZirModule, Interner, Vec<u8>), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "lower parse: {:?}", parsed.errors);
    assert!(
        resolved.errors.is_empty(),
        "lower resolve: {:?}",
        resolved.errors
    );
    assert_eq!(typed.diags.error_count(), 0, "lower typecheck errors");
    let (module, _) = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    validate_module(&module)?;
    let wire = encode_binary(&module, &interner)?;
    Ok((module, interner, wire))
}

/// Converts raw bytes into a Zed `[int]` kernel value.
pub fn bytes_val(bytes: &[u8]) -> Value {
    Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    )
}

/// Lowercase hex of `bytes`.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

/// A staged Zed harness compiled once with explicit reachability roots and JIT-called many times.
pub struct Oracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl Oracle {
    /// Stages the live self-hosted sources, writes `glue` as the entry, typechecks with zero
    /// diagnostics, lowers only reachable `entries` to verified ZIR, and JIT-compiles them.
    pub fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StagedWorkspace::new(tag)?, glue, entries, false)
    }

    /// Compiles `glue` with full residual partial evaluation and `OptLevel::Speed` (for PMU scaling).
    pub fn compile_staged(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, StagedWorkspace::new(tag)?, glue, entries, true)
    }

    /// Compiles `glue` inside a pre-staged (possibly mutated) workspace `ws`.
    pub fn compile_with_ws(
        tag: &str,
        ws: StagedWorkspace,
        glue: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        Self::compile_inner(tag, ws, glue, entries, false)
    }

    fn compile_inner(
        tag: &str,
        ws: StagedWorkspace,
        glue: &str,
        entries: &[&str],
        stage_residual: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let entry = ws.write_entry("oracle_glue.zed", glue)?;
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
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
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
            &resolved,
            &typed,
            &interner,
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
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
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
            atoms,
            ..JitConfig::default()
        };
        let jit = if stage_residual {
            let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
            JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?
        } else {
            JitModule::compile(&module, &rc_plan, config)?
        };
        Ok(Self {
            interner,
            jit,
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

    /// Invokes a pre-resolved symbol with borrowed `OwnedWord` arguments, returning an `OwnedWord`.
    pub fn call_sym_owned(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }

    /// Invokes `name` with borrowed `OwnedWord` arguments, returning an `OwnedWord`.
    pub fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        self.call_sym_owned(self.sym(name)?, rt, args)
    }

    /// Invokes `fn_name` via Cranelift JIT, converts result to a kernel `Value`, releases all
    /// owned words, and asserts `live_objects() == 0`.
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

/// Wraps imports and probe definitions into a complete DotAssign glue module.
pub fn wrap_glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Differential optimization probe glue.\n{imports}\n{defs}\n\
         /// Entry point required by the workspace loader.\nmain() -> int {{\n  1\n}}\n"
    )
}
