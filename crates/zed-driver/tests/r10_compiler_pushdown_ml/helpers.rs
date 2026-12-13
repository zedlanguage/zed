//! Shared compile/JIT helpers and canonical real-program sources for the
//! compiler-pushdown ML parity and scaling suites.

use std::error::Error;
use std::path::PathBuf;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    kernel_to_word, link_workspace_to_source, load_workspace_from_file, word_to_kernel,
};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::{FuncId, NodeId, NodeKind, RegionId, RegionKind, ZirModule};

pub type TestRes = Result<(), Box<dyn Error>>;
pub type Res<T> = Result<T, Box<dyn Error>>;

/// Natural quantized GEMV loops (`q4` packed nibbles and `q8_0` signed bytes).
pub const QUANT_SRC: &str = r"
/// q4 GEMV.
q4_gemv(w: [int], s: [f64], x: [f64], rows: int, cols: int) -> [f64] = for r in 0..<rows {
  wb = r * shr(cols, 1);
  sb = r * shr(cols, 5);
  loop i {
    initial acc = 0.0;
    while i < cols;
    b = w[wb + shr(i, 1)] else #outOfBounds -> 0;
    q = bitAnd(shr(b, 4 * bitAnd(i, 1)), 15) - 8;
    sc = s[sb + shr(i, 5)] else #outOfBounds -> 0.0;
    xv = x[i] else #outOfBounds -> 0.0;
    acc' = acc + sc * f64(q) * xv;
    acc'
  }
};

/// q8_0 GEMV.
q8_gemv(w: [int], s: [f64], x: [f64], rows: int, cols: int) -> [f64] = for r in 0..<rows {
  wb = r * cols;
  sb = r * shr(cols, 5);
  loop i {
    initial acc = 0.0;
    while i < cols;
    q = w[wb + i] else #outOfBounds -> 0;
    sc = s[sb + shr(i, 5)] else #outOfBounds -> 0.0;
    xv = x[i] else #outOfBounds -> 0.0;
    acc' = acc + sc * f64(q) * xv;
    acc'
  }
};
";

/// A compiled `DotAssign` program with a JIT over its elaborated ZIR.
pub struct Program {
    pub unit: CompiledUnit,
    jit: JitModule,
}

impl Program {
    /// Compiles `src` (appending a trivial `main`) with zero diagnostics.
    pub fn compile(name: &str, src: &str) -> Res<Self> {
        let full = format!("{src}\n/// Entry.\nmain() -> int = 0;\n");
        let unit =
            compile_source_with_mode(name, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
            "[{name}] diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    /// Elaborated ZIR module seen by the middle end.
    pub fn module(&self) -> Res<&ZirModule> {
        Ok(&self
            .unit
            .elaborated()
            .ok_or("missing elaborated unit")?
            .module)
    }

    /// Name of the function owning `node`.
    pub fn func_of(&self, node: NodeId) -> Res<String> {
        let m = self.module()?;
        let mut region = m.nodes.get(node).ok_or("bad node")?.region;
        loop {
            let r = m.regions.get(region).ok_or("bad region")?;
            if r.kind == RegionKind::Function {
                let fid = m
                    .funcs
                    .iter_enumerated()
                    .find(|(_, f)| f.body == region)
                    .map(|(id, _)| id)
                    .ok_or("no func")?;
                return self.func_name(fid);
            }
            let owner = m
                .nodes
                .iter_enumerated()
                .find(|(_, n)| children(m, n.kind).contains(&region))
                .map(|(_, n)| n.region)
                .ok_or("orphan region")?;
            region = owner;
        }
    }

    /// Interned name of `fid`.
    pub fn func_name(&self, fid: FuncId) -> Res<String> {
        let f = self.module()?.funcs.get(fid).ok_or("bad func")?;
        Ok(self.unit.interner.resolve_or_empty(f.name).to_owned())
    }

    /// Calls `name` via the JIT; asserts `live_objects() == 0`.
    pub fn call(&self, name: &str, args: &[Value]) -> Res<Value> {
        let sym = self.unit.interner.get(name).ok_or("missing symbol")?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for a in args {
            owned.push(kernel_to_word(&mut rt, a)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut rt, &refs)?;
        let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{name}`");
        Ok(val)
    }

    /// Calls a unary `f64 -> f64` function.
    pub fn call_f(&self, name: &str, x: f64) -> Res<f64> {
        f64_of(&self.call(name, &[fv(x)])?)
    }
}

fn children(m: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => vec![body],
        NodeKind::Gamma { branches } => m.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let mut out = vec![body];
            out.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
            out.extend(default_arm);
            out
        }
        _ => Vec::new(),
    }
}

/// `f64` kernel value.
pub fn fv(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

/// `int` kernel value.
pub fn iv(x: i64) -> Value {
    Value::Int(Int::from(x))
}

/// `[f64]` kernel value.
pub fn arr_f(xs: &[f64]) -> Value {
    Value::Tuple(xs.iter().map(|&x| fv(x)).collect())
}

/// `[int]` kernel value.
pub fn arr_i(xs: &[i64]) -> Value {
    Value::Tuple(xs.iter().map(|&x| iv(x)).collect())
}

/// Extracts an `f64`.
pub fn f64_of(v: &Value) -> Res<f64> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected f64, got {other:?}").into()),
    }
}

/// Extracts an `[f64]`.
pub fn f64s(v: &Value) -> Res<Vec<f64>> {
    match v {
        Value::Tuple(xs) => xs.iter().map(f64_of).collect(),
        other => Err(format!("expected [f64], got {other:?}").into()),
    }
}

/// Bit patterns for exact comparisons.
pub fn bits(xs: &[f64]) -> Vec<u64> {
    xs.iter().map(|x| x.to_bits()).collect()
}

/// Deterministic xorshift stream in `[-1, 1)`.
pub fn rand_f(seed: u64, n: usize) -> Vec<f64> {
    let mut s = seed | 1;
    (0..n)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s >> 11) as f64 / (1u64 << 53) as f64) * 2.0 - 1.0
        })
        .collect()
}

/// Repository root.
pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Links a `zed/lib/` facade workspace into one source string.
pub fn link_lib(rel: &str) -> Res<String> {
    let path = repo_root().join(rel);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&path, &pkg)?;
    assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

/// Flattens an `[[f64]]` row array.
pub fn flat_rows(v: &Value) -> Res<Vec<f64>> {
    match v {
        Value::Tuple(rows) => Ok(rows.iter().map(f64s).collect::<Res<Vec<_>>>()?.concat()),
        other => Err(format!("expected [[f64]], got {other:?}").into()),
    }
}

/// Compiles `src` (plus a trivial `main`) and returns its elaborated ZIR.
pub fn elaborate(src: &str) -> Res<ZirModule> {
    let full = format!("{src}\n/// Entry.\nmain() -> int = 0;\n");
    let unit = compile_source_with_mode(
        "r10_gen.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(unit
        .elaborated()
        .ok_or("missing elaborated unit")?
        .module
        .clone())
}
