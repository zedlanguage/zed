//! Regressions, persistence soundness, edge coverage, and linear scaling checks for Wasm32
//! dynamic `P::Add` (`$add_dyn`) and O(1)-amortized tail-claimed `$array_push` / `$concat`.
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
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp as P, RegionId, ValueId, ZirType as T};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

fn run_wasi_stdout(wasm: &[u8]) -> Res<String> {
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "zed_wasm_dyn_test_{}_{id}.wasm",
        std::process::id()
    ));
    std::fs::write(&path, wasm)?;
    let out = Command::new("wasmtime").arg("run").arg(&path).output()?;
    let _ = std::fs::remove_file(&path);
    if !out.status.success() {
        return Err(format!(
            "wasmtime failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?)
}

struct G {
    b: ModuleBuilder,
    r: RegionId,
    names: Interner,
    atoms: AtomTable,
}

impl G {
    fn new() -> Res<Self> {
        let mut b = ModuleBuilder::new();
        let mut names = Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let (id, r, _) = b.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
        b.set_entry(id);
        Ok(Self { b, r, names, atoms })
    }

    fn c(&mut self, v: ConstVal, t: T) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(self.r, v, EdgeFact::typed(t), Span::synthetic())?
            .1)
    }

    fn op(&mut self, p: P, a: &[ValueId], t: T) -> Res<ValueId> {
        Ok(self
            .b
            .emit_prim(self.r, p, a, EdgeFact::typed(t), Span::synthetic())?
            .1)
    }

    fn run_out(mut self, out: ValueId) -> Res<String> {
        self.b.set_region_results(self.r, &[out])?;
        let zir = self.b.finish();
        let wasm = compile_wasm(&zir, &self.names, self.atoms, WasmHost::Wasi)?;
        Ok(run_wasi_stdout(&wasm)?.trim().to_string())
    }
}

#[test]
fn t01_wasm_dynamic_str_add_and_atom_payload_concat() -> Res {
    // Case A: Unknown LHS (from AtomPayload) ++ Str RHS lowers directly to $concat.
    let mut g = G::new()?;
    let tag = g.names.intern("testErr");
    let msg = g.c(ConstVal::Str("expected test".into()), T::Str)?;
    let wrapped = g.op(P::AtomWrap(tag), &[msg], T::Unknown)?;
    let payload = g.op(P::AtomPayload, &[wrapped], T::Unknown)?;
    let nl = g.c(ConstVal::Str("\n".into()), T::Str)?;
    let joined = g.op(P::Add, &[payload, nl], T::Unknown)?;
    let len = g.op(P::StrByteLen, &[joined], T::Int)?;
    g.b.set_region_results(g.r, &[len])?;
    let zir = g.b.finish();
    let wat = lower_wat(&zir, &g.names, g.atoms, WasmHost::Wasi)?;
    assert!(
        wat.contains("i32.const 1 call $concat"),
        "Str RHS on P::Add must lower to $concat"
    );
    let wasm = compile_wasm(&zir, &g.names, g.atoms, WasmHost::Wasi)?;
    assert_eq!(run_wasi_stdout(&wasm)?.trim(), "14");

    // Case B: Unknown LHS + Unknown RHS -> $add_dyn dispatches Str, Int, F64, and F32 cleanly.
    let mut g = G::new()?;
    let t1 = g.names.intern("w");
    let s1 = g.c(ConstVal::Str("hello".into()), T::Str)?;
    let s2 = g.c(ConstVal::Str(" world".into()), T::Str)?;
    let ws1 = g.op(P::AtomWrap(t1), &[s1], T::Unknown)?;
    let ws2 = g.op(P::AtomWrap(t1), &[s2], T::Unknown)?;
    let us1 = g.op(P::AtomPayload, &[ws1], T::Unknown)?;
    let us2 = g.op(P::AtomPayload, &[ws2], T::Unknown)?;
    let sjoin = g.op(P::Add, &[us1, us2], T::Unknown)?;
    let sexp = g.c(ConstVal::Str("hello world".into()), T::Str)?;
    let seq = g.op(P::Eq, &[sjoin, sexp], T::Bool)?;

    let i1 = g.c(ConstVal::Int(Int::from(19)), T::Int)?;
    let i2 = g.c(ConstVal::Int(Int::from(23)), T::Int)?;
    let wi1 = g.op(P::AtomWrap(t1), &[i1], T::Unknown)?;
    let wi2 = g.op(P::AtomWrap(t1), &[i2], T::Unknown)?;
    let ui1 = g.op(P::AtomPayload, &[wi1], T::Unknown)?;
    let ui2 = g.op(P::AtomPayload, &[wi2], T::Unknown)?;
    let isum = g.op(P::Add, &[ui1, ui2], T::Unknown)?;
    let iexp = g.c(ConstVal::Int(Int::from(42)), T::Int)?;
    let ieq = g.op(P::Eq, &[isum, iexp], T::Bool)?;

    let f1 = g.c(ConstVal::F64(CanonF64::new(1.5)), T::F64)?;
    let f2 = g.c(ConstVal::F64(CanonF64::new(2.5)), T::F64)?;
    let wf1 = g.op(P::AtomWrap(t1), &[f1], T::Unknown)?;
    let wf2 = g.op(P::AtomWrap(t1), &[f2], T::Unknown)?;
    let uf1 = g.op(P::AtomPayload, &[wf1], T::Unknown)?;
    let uf2 = g.op(P::AtomPayload, &[wf2], T::Unknown)?;
    let fsum = g.op(P::Add, &[uf1, uf2], T::Unknown)?;
    let f4 = g.c(ConstVal::F64(CanonF64::new(4.0)), T::F64)?;
    let feq = g.op(P::Eq, &[fsum, f4], T::Bool)?;

    let g1 = g.c(ConstVal::F32(CanonF32::new(1.5)), T::F32)?;
    let g2 = g.c(ConstVal::F32(CanonF32::new(2.5)), T::F32)?;
    let wg1 = g.op(P::AtomWrap(t1), &[g1], T::Unknown)?;
    let wg2 = g.op(P::AtomWrap(t1), &[g2], T::Unknown)?;
    let ug1 = g.op(P::AtomPayload, &[wg1], T::Unknown)?;
    let ug2 = g.op(P::AtomPayload, &[wg2], T::Unknown)?;
    let gsum = g.op(P::Add, &[ug1, ug2], T::Unknown)?;
    let g4 = g.c(ConstVal::F32(CanonF32::new(4.0)), T::F32)?;
    let geq = g.op(P::Eq, &[gsum, g4], T::Bool)?;

    let ok1 = g.op(P::And, &[seq, ieq], T::Bool)?;
    let ok2 = g.op(P::And, &[feq, geq], T::Bool)?;
    let all_ok = g.op(P::And, &[ok1, ok2], T::Bool)?;
    g.b.set_region_results(g.r, &[all_ok])?;
    let zir = g.b.finish();
    let wat = lower_wat(&zir, &g.names, g.atoms, WasmHost::Wasi)?;
    assert!(
        wat.contains("call $add_dyn"),
        "Unknown+Unknown P::Add must lower to $add_dyn"
    );
    let wasm = compile_wasm(&zir, &g.names, g.atoms, WasmHost::Wasi)?;
    assert_eq!(run_wasi_stdout(&wasm)?.trim(), "true");
    Ok(())
}

#[test]
fn t02_wasm_array_push_and_concat_persistence_soundness() -> Res {
    let mut g = G::new()?;
    let c1 = g.c(ConstVal::Int(Int::from(1)), T::Int)?;
    let c2 = g.c(ConstVal::Int(Int::from(2)), T::Int)?;
    let c3 = g.c(ConstVal::Int(Int::from(3)), T::Int)?;
    let c4 = g.c(ConstVal::Int(Int::from(4)), T::Int)?;
    let a0 = g.op(P::ArrayMake, &[], T::Array(Box::new(T::Int)))?;
    let a1 = g.op(P::ArrayPush, &[a0, c1], T::Array(Box::new(T::Int)))?;
    let a2 = g.op(P::ArrayPush, &[a1, c2], T::Array(Box::new(T::Int)))?;
    // Branch twice from the SAME growable buffer `a2`.
    let b = g.op(P::ArrayPush, &[a2, c3], T::Array(Box::new(T::Int)))?;
    let c = g.op(P::ArrayPush, &[a2, c4], T::Array(Box::new(T::Int)))?;
    // Push 24 more items to force multiple geometric buffer doublings.
    let mut grown = b;
    for k in 0..24i64 {
        let vk = g.c(ConstVal::Int(Int::from(k + 10)), T::Int)?;
        grown = g.op(P::ArrayPush, &[grown, vk], T::Array(Box::new(T::Int)))?;
    }
    let idx2 = g.c(ConstVal::Int(Int::from(2)), T::Int)?;
    let b2 = g.op(P::ArrayGet, &[b, idx2], T::Int)?; // 3
    let c2v = g.op(P::ArrayGet, &[c, idx2], T::Int)?; // 4
    let a2_len = g.op(P::ArrayLen, &[a2], T::Int)?; // 2
    let g_len = g.op(P::ArrayLen, &[grown], T::Int)?; // 27
    let exp36 = g.c(ConstVal::Int(Int::from(36)), T::Int)?;
    let s_a = g.op(P::Add, &[b2, c2v], T::Int)?;
    let s_b = g.op(P::Add, &[a2_len, g_len], T::Int)?;
    let arr_sum = g.op(P::Add, &[s_a, s_b], T::Int)?;
    let arr_ok = g.op(P::Eq, &[arr_sum, exp36], T::Bool)?;

    // Persistent string concat branching + empty RHS short-circuit.
    let s = g.c(ConstVal::Str("ab".into()), T::Str)?;
    let s_empty = g.c(ConstVal::Str("".into()), T::Str)?;
    let s_c = g.c(ConstVal::Str("cd".into()), T::Str)?;
    let s_e = g.c(ConstVal::Str("ef".into()), T::Str)?;
    let s_base = g.op(P::Add, &[s, s_c], T::Str)?;
    let s0 = g.op(P::Add, &[s_base, s_empty], T::Str)?;
    let s1 = g.op(P::Add, &[s_base, s_c], T::Str)?; // "abcdcd"
    let s2 = g.op(P::Add, &[s_base, s_e], T::Str)?; // "abcdef"
    let exp0 = g.c(ConstVal::Str("abcd".into()), T::Str)?;
    let exp1 = g.c(ConstVal::Str("abcdcd".into()), T::Str)?;
    let exp2 = g.c(ConstVal::Str("abcdef".into()), T::Str)?;
    let eq0 = g.op(P::Eq, &[s0, exp0], T::Bool)?;
    let eq1 = g.op(P::Eq, &[s1, exp1], T::Bool)?;
    let eq2 = g.op(P::Eq, &[s2, exp2], T::Bool)?;
    let s_ok1 = g.op(P::And, &[eq0, eq1], T::Bool)?;
    let s_ok = g.op(P::And, &[s_ok1, eq2], T::Bool)?;
    let all_ok = g.op(P::And, &[arr_ok, s_ok], T::Bool)?;
    assert_eq!(g.run_out(all_ok)?, "true");
    Ok(())
}

fn build_push_and_concat_zir(n: usize) -> Res<(zed_zir::ZirModule, Interner, AtomTable)> {
    let mut g = G::new()?;
    let mut arr = g.op(P::ArrayMake, &[], T::Array(Box::new(T::Int)))?;
    let mut s = g.c(ConstVal::Str("x".into()), T::Str)?;
    let piece = g.c(ConstVal::Str("y".into()), T::Str)?;
    for i in 0..n {
        let v = g.c(ConstVal::Int(Int::from(i as i64)), T::Int)?;
        arr = g.op(P::ArrayPush, &[arr, v], T::Array(Box::new(T::Int)))?;
        s = g.op(P::Add, &[s, piece], T::Str)?;
    }
    let al = g.op(P::ArrayLen, &[arr], T::Int)?;
    let sl = g.op(P::StrByteLen, &[s], T::Int)?;
    let sum = g.op(P::Add, &[al, sl], T::Int)?;
    g.b.set_region_results(g.r, &[sum])?;
    Ok((g.b.finish(), g.names, g.atoms))
}

#[test]
fn t03_wasm_lowering_linear_scaling_and_negative_control() -> Res {
    let rep = check_scaling_fresh(
        "wasm_lower_push_concat_linear",
        64,
        512,
        |n| build_push_and_concat_zir(n).expect("build zir"),
        |m| {
            lower_wat(&m.0, &m.1, m.2, WasmHost::Wasi)
                .expect("lower")
                .len()
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "wasm lowering exceeded linear ratio: {:.2}x (metric={:?})",
        rep.work_ratio,
        rep.metric
    );

    let neg = check_scaling_fresh(
        "wasm_quadratic_negative_control",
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

    let large = build_push_and_concat_zir(512)?;
    let wasm = compile_wasm(&large.0, &large.1, large.2, WasmHost::Wasi)?;
    assert_eq!(run_wasi_stdout(&wasm)?.trim(), "1025");
    Ok(())
}

#[test]
fn t04_wasm_prim_edge_and_error_coverage() -> Res {
    let mut g = G::new()?;
    let c0 = g.c(ConstVal::Int(Int::from(0)), T::Int)?;
    let c1 = g.c(ConstVal::Int(Int::from(1)), T::Int)?;
    let c2 = g.c(ConstVal::Int(Int::from(2)), T::Int)?;
    let c200 = g.c(ConstVal::Int(Int::from(200)), T::Int)?;
    let tup = g.op(P::TupleMake, &[c1, c2], T::Tuple(vec![T::Int, T::Int]))?;
    let t0 = g.op(P::TupleGet(0), &[tup], T::Int)?;
    let a1 = g.op(P::ArrayMake, &[c1, c200], T::Array(Box::new(T::Int)))?;
    let a2 = g.op(P::ArraySet, &[a1, c1, c2], T::Array(Box::new(T::Int)))?;
    let ac = g.op(P::ArrayConcat, &[a1, a2], T::Array(Box::new(T::Int)))?;
    let asl = g.op(P::ArraySlice, &[ac, c0, c2], T::Array(Box::new(T::Int)))?;
    let _g_wide = g.op(P::ArrayGet, &[a1, c0], T::Int)?;
    let empty_a = g.op(P::ArrayMake, &[], T::Array(Box::new(T::Int)))?;
    let _g_empty = g.op(P::ArrayGet, &[empty_a, c0], T::Int)?;
    let s1 = g.c(ConstVal::Str("k".into()), T::Str)?;
    let str_a = g.op(P::ArrayMake, &[s1], T::Array(Box::new(T::Str)))?;
    let _g_str = g.op(P::ArrayGet, &[str_a, c0], T::Str)?;
    let k = g.names.intern("x");
    let ka = g.c(ConstVal::Atom(k), T::Atom(Some(k)))?;
    let rec = g.op(P::RecordMake, &[ka, c1], T::Unknown)?;
    let rec2 = g.op(P::RecordWith(k), &[rec, c2], T::Unknown)?;
    let rx = g.op(P::RecordGet(k), &[rec2], T::Int)?;
    let slen = g.op(P::ArrayLen, &[asl], T::Int)?;
    let sum1 = g.op(P::Add, &[t0, rx], T::Int)?;
    let total = g.op(P::Add, &[sum1, slen], T::Int)?;
    assert_eq!(g.run_out(total)?, "5");

    for case in 0..3 {
        let mut g = G::new()?;
        let out = match case {
            0 => {
                let s = g.c(ConstVal::Str("1".into()), T::Str)?;
                g.op(P::CastToInt, &[s], T::Int)?
            }
            1 => {
                let a = g.c(ConstVal::Int(Int::from(1)), T::Int)?;
                g.op(P::Add, &[a, a], T::Rat)?
            }
            _ => {
                let f = g.c(ConstVal::F64(CanonF64::new(1.0)), T::F64)?;
                g.op(P::BitAnd, &[f, f], T::F64)?
            }
        };
        g.b.set_region_results(g.r, &[out])?;
        assert!(lower_wat(&g.b.finish(), &g.names, g.atoms, WasmHost::Standalone).is_err());
    }
    Ok(())
}
