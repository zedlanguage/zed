//! Standalone WebAssembly entrypoint for the live Zed browser playground.
//!
//! Exports raw C-ABI memory allocation (`alloc`, `dealloc`) and three UTF-8
//! buffer entrypoints (`eval_zed`, `check_zed`, `format_zed`) with zero JS glue
//! dependencies, returning `(ptr << 32) | len` pointing to a UTF-8 JSON buffer.

mod ad;
mod json;
mod prelude;

#[cfg(test)]
mod lib_tests;

use std::alloc::{Layout, alloc as std_alloc, dealloc as std_dealloc};
use std::collections::BTreeMap;

use zed_check::elab::KernelOracle;
use zed_check::erased::check_unit_erased;
use zed_check::intrinsics::IntrinsicCheckConfig;
use zed_diag::{DiagBag, DiagDoc, Label, Severity, render_plain_batch};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, EvalSession, FixSchedule, MemoryPorts, Term, Value};
use zed_resolve::ResolveError;
use zed_span::{FileId, SourceMap, Span};
use zed_stage::{StageLimits, StagedUnit, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;
use zed_syntax::diag::{SyntaxSeverity, syntax_errors_to_diags};
use zed_syntax::format::format_source_canonical_with_mode;
use zed_types::format_type;

const PLAYGROUND_FUEL_BUDGET: u64 = 300_000;

/// Evaluates arbitrary Zed source code (`SyntaxMode::DotAssign`) using the real
/// Zed parser, resolver, type/unit/refinement checker, AD lowerer, and kernel.
pub fn evaluate_source(source: &str, execute: bool) -> String {
    let prepared = prelude::prepare_with_prelude(source);
    let user_len = source.len();
    let mut sources = SourceMap::new();
    let Ok(file_id) = sources.add_file_raw("playground.zed", &prepared.effective) else {
        return json::encode_error("Source file exceeds playground size limit", &[], None);
    };
    let mut interner = Interner::new();
    let _atoms = BuiltinAtoms::from_interner(&mut interner);
    let icfg = IntrinsicCheckConfig {
        allow_intrinsic_decls: false,
        trusted_prelude_start: prepared.trusted_prelude_start,
    };
    let mut staged = match compile_unit_interleaved_with_mode(
        file_id,
        &prepared.effective,
        icfg,
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    ) {
        Ok(s) => s,
        Err(e) => return json::encode_error(&format!("Stage error: {e}"), &[], Some(&sources)),
    };
    let mut diags = collect_diagnostics(&staged, &interner, user_len);
    append_erased_diags(source, &staged, &interner, &mut diags);
    if diags.has_errors() {
        let rendered = render_plain_batch(diags.as_slice(), &sources);
        return json::encode_error(&rendered, diags.as_slice(), Some(&sources));
    }
    if let Err(e) = ad::lower_staged_ad(&mut staged, &interner) {
        return json::encode_error(
            &format!("AD lowering error: {e}"),
            diags.as_slice(),
            Some(&sources),
        );
    }
    let inlays = collect_top_inlays(&staged, &interner, user_len);
    if !execute {
        return json::encode_success(
            &Value::Unit,
            "",
            &inlays,
            diags.as_slice(),
            &sources,
            &interner,
        );
    }
    execute_staged_main(&staged, &mut interner, &inlays, &diags, &sources)
}

fn append_erased_diags(
    source: &str,
    staged: &zed_stage::StagedUnit,
    interner: &Interner,
    diags: &mut DiagBag,
) {
    if !diags.has_errors() && source.contains("@erased") {
        let er = check_unit_erased(&staged.parsed.arena, &staged.parsed.top_decls, interner);
        if !er.is_ok() {
            for r in er.refusals {
                diags.push(DiagDoc::error(
                    "E_ERASED_FLOW",
                    Span::synthetic(),
                    format!("{r:?}"),
                ));
            }
        }
    }
}

fn build_main_args_record(interner: &mut Interner) -> Value {
    let mut fields = BTreeMap::new();
    fields.insert(
        interner.intern("args"),
        Value::Tuple(vec![Value::Str("playground".to_owned())]),
    );
    fields.insert(interner.intern("env"), Value::Family(BTreeMap::new()));
    fields.insert(interner.intern("stderr"), Value::Tuple(Vec::new()));
    fields.insert(interner.intern("stdin"), Value::Tuple(Vec::new()));
    fields.insert(interner.intern("stdout"), Value::Tuple(Vec::new()));
    Value::Record(fields)
}

fn execute_staged_main(
    staged: &zed_stage::StagedUnit,
    interner: &mut Interner,
    inlays: &[String],
    diags: &DiagBag,
    sources: &SourceMap,
) -> String {
    let Some(main_sym) = interner.get("main") else {
        return json::encode_error(
            "Define a `main() { ... }` function to run this program.",
            diags.as_slice(),
            Some(sources),
        );
    };
    let Some(elab) = staged.elaborated.as_ref() else {
        return json::encode_error(
            "Program checked cleanly but produced no executable body.",
            diags.as_slice(),
            Some(sources),
        );
    };
    let Some((fn_sym, main_arity)) = resolve_main_entry(elab, main_sym) else {
        return json::encode_error(
            "Define a `main()` or `main(m: MainArgs)` function to run this program.",
            diags.as_slice(),
            Some(sources),
        );
    };
    let mut ports = MemoryPorts::new();
    KernelOracle::register_stdio_outputs(&mut ports, interner);
    let stdout_sym = interner.intern("stdout");
    let atoms = BuiltinAtoms::from_interner(interner);
    let (arena, body) = build_main_call_term(elab, fn_sym, main_arity, interner);
    let cfg = EvalConfig {
        fuel: Some(PLAYGROUND_FUEL_BUDGET),
        fix_schedule: FixSchedule::Pull,
    };
    let val = match EvalSession::new(&arena, BTreeMap::new(), &mut ports, atoms, cfg)
        .with_interner(interner)
        .eval(body)
    {
        Ok(v) => v,
        Err(e) => {
            return json::encode_error(
                &format!("Runtime evaluation stopped: {e}"),
                diags.as_slice(),
                Some(sources),
            );
        }
    };
    let mut stdout = String::new();
    for entry in ports.output_entries(stdout_sym) {
        match &entry.value {
            Value::Str(s) => stdout.push_str(s),
            other => stdout.push_str(&json::format_surface(other, interner)),
        }
    }
    json::encode_success(&val, &stdout, inlays, diags.as_slice(), sources, interner)
}

fn resolve_main_entry(
    elab: &zed_check::elab::ElaboratedUnit,
    main_sym: zed_intern::SymId,
) -> Option<(zed_intern::SymId, usize)> {
    let (main_def, fn_sym) = elab
        .kernel
        .functions
        .iter()
        .find_map(|&(n, d, s)| (n == main_sym).then_some((d, s)))?;
    let main_arity = elab
        .func_ids
        .get(main_def)
        .and_then(|&fid| elab.module.funcs.get(fid))
        .and_then(|f| elab.module.regions.get(f.body))
        .map_or(0, |r| r.params.len());
    Some((fn_sym, main_arity))
}

fn build_main_call_term(
    elab: &zed_check::elab::ElaboratedUnit,
    fn_sym: zed_intern::SymId,
    main_arity: usize,
    interner: &mut Interner,
) -> (zed_kernel::TermArena, zed_kernel::TermId) {
    let mut arena = elab.kernel.arena.clone();
    let callee = arena.alloc(Term::Var(fn_sym));
    let args = if main_arity == 1 {
        vec![arena.alloc(Term::Lit(build_main_args_record(interner)))]
    } else {
        Vec::new()
    };
    let mut body = arena.alloc(Term::App { callee, args });
    for &(sym, val_term) in elab.kernel.preamble.iter().rev() {
        body = arena.alloc(Term::Let {
            name: sym,
            value: val_term,
            body,
        });
    }
    (arena, body)
}

/// Formats arbitrary Zed source code canonically (`SyntaxMode::DotAssign`).
pub fn format_source_json(source: &str) -> String {
    match format_source_canonical_with_mode(FileId(0), source, SyntaxMode::DotAssign) {
        Ok(out) => {
            let mut s = String::with_capacity(out.formatted.len() + 32);
            s.push_str("{\"ok\":true,\"formatted\":");
            json::push_json_str(&mut s, &out.formatted);
            s.push('}');
            s
        }
        Err(e) => json::encode_error(&format!("Format failed: {e}"), &[], None),
    }
}

fn collect_diagnostics(staged: &StagedUnit, interner: &Interner, user_len: usize) -> DiagBag {
    let mut bag = DiagBag::new();
    for sd in syntax_errors_to_diags(&staged.parsed.errors) {
        let sev = match sd.severity {
            SyntaxSeverity::Error => Severity::Error,
            SyntaxSeverity::Warning => Severity::Warning,
            SyntaxSeverity::Note => Severity::Note,
        };
        let labels = sd
            .labels
            .into_iter()
            .filter(|l| l.span.start.as_usize() <= user_len)
            .map(|l| Label {
                span: l.span,
                message: l.message,
                primary: l.primary,
            })
            .collect();
        bag.push(DiagDoc {
            code: sd.code.into(),
            severity: sev,
            headline: sd.headline,
            labels,
            derivation: Vec::new(),
            notes: sd.notes,
            repairs: Vec::new(),
            active_constraints: Vec::new(),
            target_blocker: None,
        });
    }
    for err in &staged.resolved.errors {
        let (code, msg, span) = resolve_error_summary(err, interner);
        if span.start.as_usize() <= user_len {
            bag.push(DiagDoc::error(code, span, msg));
        }
    }
    for doc in staged.typed.diags.as_slice() {
        let in_user = doc.labels.is_empty()
            || doc
                .labels
                .iter()
                .any(|l| l.span.start.as_usize() <= user_len);
        if in_user {
            bag.push(doc.clone());
        }
    }
    bag.sort_and_dedup();
    bag
}

fn resolve_error_summary(err: &ResolveError, interner: &Interner) -> (&'static str, String, Span) {
    match err {
        ResolveError::UnresolvedName { name, span, .. } => (
            "E_RES_UNRESOLVED",
            format!("Unresolved name `{}`", interner.resolve_or_empty(*name)),
            *span,
        ),
        ResolveError::DuplicateDef { name, second, .. } => (
            "E_RES_DUPLICATE",
            format!(
                "Duplicate definition `{}`",
                interner.resolve_or_empty(*name)
            ),
            *second,
        ),
        ResolveError::UnusedBinding { name, span } => (
            "E_RES_UNUSED_BINDING",
            format!("Unused binding `{}`", interner.resolve_or_empty(*name)),
            *span,
        ),
        other => ("E_RESOLVE", format!("{other:?}"), Span::synthetic()),
    }
}

fn collect_top_inlays(staged: &StagedUnit, interner: &Interner, user_len: usize) -> Vec<String> {
    let mut out = Vec::new();
    for (def_id, info) in staged.resolved.defs.iter_enumerated() {
        if !info.is_top || info.span.is_synthetic() || info.span.start.as_usize() >= user_len {
            continue;
        }
        let name = interner.resolve_or_empty(info.name);
        if name.starts_with("__zed_") {
            continue;
        }
        if let Some(ty) = staged.typed.def_type(def_id) {
            let rendered = format_type(&staged.typed.arena, interner, ty);
            out.push(format!("{name}: {rendered}"));
        }
    }
    out
}

// --- Raw WASM C-ABI (zero JS framework deps) ---

#[unsafe(no_mangle)]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    let size = len.max(1);
    let Ok(layout) = Layout::from_size_align(size, 1) else {
        return std::ptr::null_mut();
    };
    unsafe { std_alloc(layout) }
}

#[unsafe(no_mangle)]
#[expect(
    clippy::not_unsafe_ptr_arg_deref,
    reason = "exported raw WASM C-ABI deallocator called by host JS harness"
)]
pub extern "C" fn dealloc(ptr: *mut u8, len: usize) {
    if ptr.is_null() {
        return;
    }
    let size = len.max(1);
    if let Ok(layout) = Layout::from_size_align(size, 1) {
        unsafe { std_dealloc(ptr, layout) };
    }
}

fn pack_utf8(s: String) -> u64 {
    let mut bytes = s.into_bytes();
    let len = bytes.len();
    let ptr = alloc(len);
    if ptr.is_null() {
        return 0;
    }
    unsafe {
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), ptr, len);
    }
    bytes.clear();
    ((ptr as usize as u64) << 32) | (len as u64)
}

fn read_input(ptr: *const u8, len: usize) -> String {
    if ptr.is_null() || len == 0 {
        return String::new();
    }
    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
    String::from_utf8_lossy(slice).into_owned()
}

#[unsafe(no_mangle)]
pub extern "C" fn eval_zed(ptr: *const u8, len: usize) -> u64 {
    let src = read_input(ptr, len);
    pack_utf8(evaluate_source(&src, true))
}

#[unsafe(no_mangle)]
pub extern "C" fn check_zed(ptr: *const u8, len: usize) -> u64 {
    let src = read_input(ptr, len);
    pack_utf8(evaluate_source(&src, false))
}

#[unsafe(no_mangle)]
pub extern "C" fn format_zed(ptr: *const u8, len: usize) -> u64 {
    let src = read_input(ptr, len);
    pack_utf8(format_source_json(&src))
}
