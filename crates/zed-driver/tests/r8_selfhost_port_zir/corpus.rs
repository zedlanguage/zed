//! Shared ZIR fixture corpus and a compile-once JIT harness for the `zed/selfhost/zir/` differential
//! tests. Fixtures are real modules elaborated by the Rust pipeline from small Zed programs, plus
//! builder-made modules, all exchanged with the Zed port as canonical ZIR text.

use std::error::Error;
use std::sync::OnceLock;

use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType, decode_text,
    encode_binary, encode_text, plan_module_rc,
};

use crate::helpers::{StagedWorkspace, dot_pkg_config};

/// Small DotAssign programs whose elaborated ZIR modules form the main fixture corpus: calls,
/// branches, loops, recursion, arrays, atoms, and floats.
pub const PROGRAMS: [(&str, &str); 6] = [
    (
        "calls",
        "//! Calls.\n\n/// Square.\nsq(x: f64) -> f64 = x * x;\n\n/// Polynomial.\n\
         poly(x: f64, y: f64) -> f64 = sq(x) * y - y;\n",
    ),
    (
        "branch",
        "//! Branch.\n\n/// Branching function.\n\
         pw(x: f64) -> f64 = if x > 0.0 then x * x else 0.0 - x;\n",
    ),
    (
        "loop",
        "//! Loop.\n\n/// Sums `0..n`.\nsum_to(n: int) -> int = loop i {\n  initial .acc = 0;\n  \
         while i < n;\n  acc' = acc + i;\n}.acc;\n",
    ),
    (
        "recursion",
        "//! Recursion.\n\n/// Factorial.\n\
         fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\n",
    ),
    (
        "arrays",
        "//! Arrays.\n\n/// Builds `[0, 2, 4, ...]`.\nevens(n: int) -> [int] = loop i {\n  \
         initial .out: [int] = [];\n  while i < n;\n  out' = out.push(i * 2);\n}.out;\n\n\
         /// Sums the array.\ntotal(n: int) -> int = {\n  xs = evens(n);\n  loop i {\n    \
         initial .acc = 0;\n    while i < xs.len;\n    acc' = acc + (xs[i] else #outOfBounds -> 0);\n  \
         }.acc\n};\n",
    ),
    (
        "atoms",
        "//! Atoms.\n\n/// Sign class.\nsign(x: int) -> #neg | #zero | #pos = if x < 0 then #neg \
         else if x == 0 then #zero else #pos;\n\n/// Scaled float.\nscale(x: f64) -> f64 = x * 0.01;\n",
    ),
];

/// Compiles `src` with the Rust pipeline and returns the canonical text of its elaborated module.
pub fn elaborated_text(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let diags = unit.render_diagnostics(DiagFormat::Plain);
    assert!(
        !unit.has_errors(),
        "[{tag}] fixture compile errors:\n{diags}"
    );
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("no elaborated module")?;
    Ok(encode_text(&elab.module, &unit.interner)?)
}

/// Builds `chain(x) = x + x + ... + x` with `n` `Add` nodes and an unused `f64` constant `0.01`.
pub fn chain_module(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let (sp, fact) = (Span::synthetic(), || EdgeFact::typed(ZirType::Int));
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let ps = [ParamSpec::new(fact())];
    let (_, body, p) = mb.begin_function(int.intern("chain"), &ps, true, sp)?;
    let x = *p.first().ok_or("no parameter")?;
    let f64_fact = EdgeFact::typed(ZirType::F64);
    let _ = mb.emit_const(body, ConstVal::F64(CanonF64::new(0.01)), f64_fact, sp)?;
    let mut acc = x;
    for _ in 0..n {
        acc = mb.emit_prim(body, PrimOp::Add, &[acc, x], fact(), sp)?.1;
    }
    mb.set_region_results(body, &[acc])?;
    Ok((mb.finish(), int))
}

/// Returns `(name, canonical text)` for every program fixture and two builder chains (cached once).
pub fn fixture_texts() -> Result<Vec<(String, String)>, Box<dyn Error>> {
    static CACHE: OnceLock<Vec<(String, String)>> = OnceLock::new();
    if let Some(cached) = CACHE.get() {
        return Ok(cached.clone());
    }
    let mut out = Vec::new();
    for (name, src) in PROGRAMS {
        out.push((name.to_owned(), elaborated_text(name, src)?));
    }
    for n in [1, 4] {
        let (m, int) = chain_module(n)?;
        out.push((format!("chain{n}"), encode_text(&m, &int)?));
    }
    let _ = CACHE.set(out.clone());
    Ok(out)
}

/// Cached list of `(fixture_name, canonical_binary_bytes)` pairs.
pub type BinaryFixtures = Vec<(String, Vec<u8>)>;

/// Returns `(name, canonical binary bytes)` for every fixture in `fixture_texts()` (cached once).
pub fn fixture_binaries() -> Result<BinaryFixtures, Box<dyn Error>> {
    static BIN_CACHE: OnceLock<BinaryFixtures> = OnceLock::new();
    if let Some(cached) = BIN_CACHE.get() {
        return Ok(cached.clone());
    }
    let mut out = Vec::new();
    for (name, text) in fixture_texts()? {
        let (m, int) = decode(&text)?;
        out.push((name, encode_binary(&m, &int)?));
    }
    let _ = BIN_CACHE.set(out.clone());
    Ok(out)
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

/// Decodes canonical text into a fresh interner.
pub fn decode(text: &str) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut int = Interner::new();
    let m = decode_text(text, &mut int)?;
    Ok((m, int))
}

/// Lowercase hex of `bytes`.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A staged Zed harness compiled once and JIT-called many times.
pub struct Oracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl Oracle {
    /// Stages the live sources, writes `glue` as the entry, checks every imported module with zero
    /// diagnostics, and elaborates/JIT-compiles only the `probe_*` entrypoints.
    pub fn compile(tag: &str, glue: &str) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        Self::compile_in(ws, tag, glue, true)
    }

    /// Stages and JIT-compiles `probe_*` roots directly from elaborated ZIR (skipping staging PE /
    /// pre-spec hashing / RC-balance re-verification) while keeping proof-guided lowering enabled.
    pub fn compile_fast(tag: &str, glue: &str) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        Self::compile_in(ws, tag, glue, false)
    }

    /// Stages the live sources, mutates `zir/<rel>` (`from` -> `to`), and compiles the glue.
    pub fn compile_mutated(
        tag: &str,
        glue: &str,
        rel: &str,
        from: &str,
        to: &str,
    ) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        ws.mutate(rel, from, to)?;
        Self::compile_in(ws, tag, glue, true)
    }

    fn compile_in(
        ws: StagedWorkspace,
        tag: &str,
        glue: &str,
        stage_residual: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let entry = ws.write_entry("oracle_glue.zed", glue)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "[{tag}] {}",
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
        assert!(parsed.errors.is_empty(), "[{tag}] {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "[{tag}] {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "[{tag}] {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let mut roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                let name = interner.resolve_or_empty(d.name);
                (d.is_top && name.starts_with("probe_")).then_some(id)
            })
            .collect();
        if roots.is_empty() {
            roots = resolved
                .defs
                .iter_enumerated()
                .filter_map(|(id, d)| {
                    (d.is_top && interner.resolve_or_empty(d.name) == "main").then_some(id)
                })
                .collect();
        }
        assert!(!roots.is_empty(), "[{tag}] no probe_* or main roots found");
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let opt_level = if cfg!(debug_assertions) {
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
            let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
            JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?
        } else {
            let rc_plan = plan_module_rc(&elab.module)?;
            JitModule::compile(&elab.module, &rc_plan, config)?
        };
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    /// Calls `name` on `args`, asserts the heap is empty afterward, and returns the result.
    pub fn call(&self, name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "[{name}] Perceus RC leak");
        Ok(val)
    }

    /// Calls `name` on string arguments and returns its string result.
    pub fn call_str(&self, name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let vals: Vec<Value> = args.iter().map(|s| Value::Str((*s).to_owned())).collect();
        match &self.call(name, &vals)? {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("[{name}] expected a string, got {other:?}").into()),
        }
    }
}
