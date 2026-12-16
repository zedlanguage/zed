//! End-to-end Wasm32/WASI tests and `1x -> 8x` linear scaling checks for `PrimOp::StrLower`,
//! `PrimOp::StrUpper`, and `PrimOp::StrCodepoints`.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
use zed_benchkit::{BytesExpectation, CountingAllocator, PREFERRED_RATIO, check_scaling_fresh};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, compile_wasm, lower_wat},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp as P, RegionId, ValueId, ZirType as T};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

const NODE_WASI_RUNNER: &str = r#"
const fs = require("fs");
const { WASI } = require("wasi");
const wasi = new WASI({ version: "preview1" });
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const inst = new WebAssembly.Instance(mod, { wasi_snapshot_preview1: wasi.wasiImport });
wasi.start(inst);
"#;

fn run_wasi_stdout(wasm: &[u8]) -> Res<String> {
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "zed_wasm_str_case_{}_{id}.wasm",
        std::process::id()
    ));
    std::fs::write(&path, wasm)?;
    let out = match Command::new("wasmtime").arg("run").arg(&path).output() {
        Ok(o) => o,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Command::new("node")
            .args(["--no-warnings", "-e", NODE_WASI_RUNNER])
            .arg(&path)
            .output()?,
        Err(e) => {
            let _ = std::fs::remove_file(&path);
            return Err(e.into());
        }
    };
    let _ = std::fs::remove_file(&path);
    if !out.status.success() {
        return Err(format!(
            "wasi runner failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?)
}

struct Graph {
    b: ModuleBuilder,
    r: RegionId,
    names: Interner,
    atoms: AtomTable,
}

impl Graph {
    fn new() -> Res<Self> {
        let mut b = ModuleBuilder::new();
        let mut names = Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let (id, r, _) = b.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
        b.set_entry(id);
        Ok(Self { b, r, names, atoms })
    }

    fn int(&mut self, n: i64) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(
                self.r,
                ConstVal::Int(Int::from(n)),
                EdgeFact::typed(T::Int),
                Span::synthetic(),
            )?
            .1)
    }

    fn text(&mut self, s: &str) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(
                self.r,
                ConstVal::Str(s.into()),
                EdgeFact::typed(T::Str),
                Span::synthetic(),
            )?
            .1)
    }

    fn op(&mut self, p: P, a: &[ValueId], t: T) -> Res<ValueId> {
        Ok(self
            .b
            .emit_prim(self.r, p, a, EdgeFact::typed(t), Span::synthetic())?
            .1)
    }

    fn run_wasi(mut self, out: ValueId) -> Res<String> {
        self.b.set_region_results(self.r, &[out])?;
        let wasm = compile_wasm(&self.b.finish(), &self.names, self.atoms, WasmHost::Wasi)?;
        assert!(wasm.starts_with(b"\0asm"));
        Ok(run_wasi_stdout(&wasm)?.trim().to_string())
    }
}

#[test]
fn t01_str_lower_upper_and_codepoints_wasi_parity() -> Res {
    let mut g = Graph::new()?;
    let empty = g.text("")?;
    let low_empty = g.op(P::StrLower, &[empty], T::Str)?;
    let up_empty = g.op(P::StrUpper, &[empty], T::Str)?;
    let cps_empty = g.op(P::StrCodepoints, &[empty], T::Array(Box::new(T::Int)))?;
    let c0 = g.int(0)?;
    let eq_low_e = g.op(P::Eq, &[low_empty, empty], T::Bool)?;
    let eq_up_e = g.op(P::Eq, &[up_empty, empty], T::Bool)?;
    let cps_e_len = g.op(P::ArrayLen, &[cps_empty], T::Int)?;
    let eq_cps_e = g.op(P::Eq, &[cps_e_len, c0], T::Bool)?;

    let src = g.text("Hello, ZedPL 2026! [A-Z_a-z]")?;
    let low = g.op(P::StrLower, &[src], T::Str)?;
    let up = g.op(P::StrUpper, &[src], T::Str)?;
    let exp_low = g.text("hello, zedpl 2026! [a-z_a-z]")?;
    let exp_up = g.text("HELLO, ZEDPL 2026! [A-Z_A-Z]")?;
    let exp_orig = g.text("Hello, ZedPL 2026! [A-Z_a-z]")?;
    let eq_low = g.op(P::Eq, &[low, exp_low], T::Bool)?;
    let eq_up = g.op(P::Eq, &[up, exp_up], T::Bool)?;
    let eq_orig = g.op(P::Eq, &[src, exp_orig], T::Bool)?;

    // Multi-byte UTF-8 (1, 2, 3, and 4 byte codepoints): "Aé€😀z"
    let utf8 = g.text("A\u{00E9}\u{20AC}\u{1F600}z")?;
    let u_low = g.op(P::StrLower, &[utf8], T::Str)?;
    let u_up = g.op(P::StrUpper, &[utf8], T::Str)?;
    let exp_u_low = g.text("a\u{00E9}\u{20AC}\u{1F600}z")?;
    let exp_u_up = g.text("A\u{00E9}\u{20AC}\u{1F600}Z")?;
    let eq_ul = g.op(P::Eq, &[u_low, exp_u_low], T::Bool)?;
    let eq_uu = g.op(P::Eq, &[u_up, exp_u_up], T::Bool)?;

    let cps = g.op(P::StrCodepoints, &[utf8], T::Array(Box::new(T::Int)))?;
    let expected_cps = [65i64, 0x00E9, 0x20AC, 0x1F600, 122];
    let mut all_ok = g.op(P::And, &[eq_low_e, eq_up_e], T::Bool)?;
    for check in [eq_cps_e, eq_low, eq_up, eq_orig, eq_ul, eq_uu] {
        all_ok = g.op(P::And, &[all_ok, check], T::Bool)?;
    }
    let exp_len = g.int(expected_cps.len() as i64)?;
    let actual_len = g.op(P::ArrayLen, &[cps], T::Int)?;
    let len_ok = g.op(P::Eq, &[actual_len, exp_len], T::Bool)?;
    all_ok = g.op(P::And, &[all_ok, len_ok], T::Bool)?;
    for (idx, &cp) in expected_cps.iter().enumerate() {
        let i = g.int(idx as i64)?;
        let got = g.op(P::ArrayGet, &[cps, i], T::Int)?;
        let want = g.int(cp)?;
        let eq = g.op(P::Eq, &[got, want], T::Bool)?;
        all_ok = g.op(P::And, &[all_ok, eq], T::Bool)?;
    }
    assert_eq!(g.run_wasi(all_ok)?, "true");
    Ok(())
}

#[test]
fn t02_str_ops_wat_emission_and_standalone_compile() -> Res {
    for (prim, expected_call, ret_ty) in [
        (P::StrLower, "call $str_lower", T::Str),
        (P::StrUpper, "call $str_upper", T::Str),
        (
            P::StrCodepoints,
            "call $str_codepoints",
            T::Array(Box::new(T::Int)),
        ),
    ] {
        let mut g = Graph::new()?;
        let s = g.text("AbC")?;
        let out = g.op(prim, &[s], ret_ty)?;
        g.b.set_region_results(g.r, &[out])?;
        let zir = g.b.finish();
        let wat = lower_wat(&zir, &g.names, g.atoms, WasmHost::Standalone)?;
        assert!(wat.contains(expected_call), "missing {expected_call}");
        assert!(
            wat.contains("(func $str_case"),
            "collections.wat not linked"
        );
        let wasm = compile_wasm(&zir, &g.names, g.atoms, WasmHost::Standalone)?;
        assert!(wasm.starts_with(b"\0asm"));
    }
    Ok(())
}

fn build_str_case_chain_zir(n: usize) -> Res<(zed_zir::ZirModule, Interner, AtomTable)> {
    let mut g = Graph::new()?;
    let mut s = g.text("ZedPL-Wasm32")?;
    for i in 0..n {
        let op = if i % 2 == 0 { P::StrLower } else { P::StrUpper };
        s = g.op(op, &[s], T::Str)?;
    }
    let cps = g.op(P::StrCodepoints, &[s], T::Array(Box::new(T::Int)))?;
    let len = g.op(P::ArrayLen, &[cps], T::Int)?;
    g.b.set_region_results(g.r, &[len])?;
    Ok((g.b.finish(), g.names, g.atoms))
}

#[test]
fn t03_str_lowering_linear_scaling_and_negative_control() -> Res {
    let rep = check_scaling_fresh(
        "wasm_lower_str_case_linear",
        64,
        512,
        |n| build_str_case_chain_zir(n).expect("build zir"),
        |m| {
            lower_wat(&m.0, &m.1, m.2, WasmHost::Wasi)
                .expect("lower")
                .len()
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "wasm str lowering exceeded linear ratio: {:.2}x (metric={:?})",
        rep.work_ratio,
        rep.metric
    );

    let neg = check_scaling_fresh(
        "wasm_str_quadratic_negative_control",
        64,
        512,
        |n| n as u64,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            acc
        },
    );
    assert!(
        neg.is_err(),
        "quadratic negative control must be rejected by benchkit, got {neg:?}"
    );

    let large = build_str_case_chain_zir(512)?;
    let wasm = compile_wasm(&large.0, &large.1, large.2, WasmHost::Wasi)?;
    assert_eq!(run_wasi_stdout(&wasm)?.trim(), "12");
    Ok(())
}
