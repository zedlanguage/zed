//! Wasm32 ABI, numerics, memory, control-flow and fail-closed target checks.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    io::Write as _,
    process::{Command, Stdio},
};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, WasmLowerError, compile_wasm},
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, IntrinsicId, ModuleBuilder, NodeKind, ParamSpec, PrimOp as P,
    RegionId, RegionKind, ValueId, ZirModule, ZirType as T,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;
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
    fn constant(&mut self, c: ConstVal, t: T) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(self.r, c, EdgeFact::typed(t), Span::synthetic())?
            .1)
    }
    fn int(&mut self, n: i64) -> Res<ValueId> {
        self.constant(ConstVal::Int(Int::from(n)), T::Int)
    }
    fn op(&mut self, p: P, a: &[ValueId], t: T) -> Res<ValueId> {
        Ok(self
            .b
            .emit_prim(self.r, p, a, EdgeFact::typed(t), Span::synthetic())?
            .1)
    }
    fn compile(mut self, v: ValueId, host: WasmHost) -> Res<Vec<u8>> {
        self.b.set_region_results(self.r, &[v])?;
        let bytes = compile_wasm(&self.b.finish(), &self.names, self.atoms, host)?;
        let mut validator = Command::new("wasm-opt")
            .args([
                "--enable-simd",
                "--enable-bulk-memory",
                "-",
                "-o",
                "/dev/null",
            ])
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        validator
            .stdin
            .take()
            .ok_or("missing validator stdin")?
            .write_all(&bytes)?;
        let result = validator.wait_with_output()?;
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        Ok(bytes)
    }
}
fn output(bytes: &[u8], js: &str) -> Res<String> {
    let script = format!(
        "const fs=require('fs'); WebAssembly.instantiate(fs.readFileSync(0)).then(({{instance}})=>{{const e=instance.exports;{js}}})"
    );
    let mut c = Command::new("node")
        .args(["-e", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    c.stdin.take().ok_or("pipe")?.write_all(bytes)?;
    let o = c.wait_with_output()?;
    if !o.status.success() {
        return Err(String::from_utf8_lossy(&o.stderr).into_owned().into());
    }
    Ok(String::from_utf8(o.stdout)?.trim_end().into())
}
fn eval(g: Graph, v: ValueId) -> Res<String> {
    output(
        &g.compile(v, WasmHost::Standalone)?,
        "console.log(String(e.main()))",
    )
}
#[test]
fn integer_and_boolean_instructions() -> Res {
    for (op, expected) in [
        (P::Add, 10),
        (P::Sub, 4),
        (P::Mul, 21),
        (P::Div, 2),
        (P::Mod, 1),
        (P::Pow, 343),
        (P::BitAnd, 3),
        (P::BitOr, 7),
        (P::BitXor, 4),
        (P::Shl, 56),
        (P::Shr, 0),
        (P::Lt, 0),
        (P::Le, 0),
        (P::Gt, 1),
        (P::Ge, 1),
        (P::Eq, 0),
        (P::Ne, 1),
    ] {
        let mut g = Graph::new()?;
        let x = g.int(7)?;
        let y = g.int(3)?;
        let t = if matches!(op, P::Lt | P::Le | P::Gt | P::Ge | P::Eq | P::Ne) {
            T::Bool
        } else {
            T::Int
        };
        let v = g.op(op, &[x, y], t)?;
        assert_eq!(eval(g, v)?, expected.to_string(), "{op:?}");
    }
    for (op, expected) in [(P::Neg, 9), (P::Abs, 9), (P::BitNot, 8)] {
        let mut g = Graph::new()?;
        let x = g.int(-9)?;
        let v = g.op(op, &[x], T::Int)?;
        assert_eq!(eval(g, v)?, expected.to_string());
    }
    for (op, expected) in [(P::And, 0), (P::Or, 1), (P::Xor, 1), (P::Not, 0)] {
        let mut g = Graph::new()?;
        let a = g.constant(ConstVal::Bool(true), T::Bool)?;
        let b = g.constant(ConstVal::Bool(false), T::Bool)?;
        let xs = [a, b];
        let v = g.op(op, &xs[..op.arity().expected_count()], T::Bool)?;
        assert_eq!(eval(g, v)?, expected.to_string());
    }
    Ok(())
}
#[test]
fn floats_and_casts() -> Res {
    for single in [false, true] {
        for (op, want) in [
            (P::Add, 6.0),
            (P::Sub, 2.0),
            (P::Mul, 8.0),
            (P::Div, 2.0),
            (P::Neg, -4.0),
            (P::Abs, 4.0),
            (P::Lt, 0.0),
            (P::Le, 0.0),
            (P::Gt, 1.0),
            (P::Ge, 1.0),
        ] {
            let mut g = Graph::new()?;
            let t = if single { T::F32 } else { T::F64 };
            let val = |n: f64| {
                if single {
                    ConstVal::F32(CanonF32::new(n as f32))
                } else {
                    ConstVal::F64(CanonF64::new(n))
                }
            };
            let a = g.constant(val(4.0), t.clone())?;
            let b = g.constant(val(2.0), t.clone())?;
            let xs = [a, b];
            let ret = if matches!(op, P::Lt | P::Le | P::Gt | P::Ge) {
                T::Bool
            } else {
                t
            };
            let v = g.op(op, &xs[..op.arity().expected_count()], ret)?;
            assert_eq!(eval(g, v)?, want.to_string());
        }
    }
    for (op, t) in [
        (P::CastToF32, T::F32),
        (P::CastToF64, T::F64),
        (P::CastToInt, T::Int),
    ] {
        let mut g = Graph::new()?;
        let n = g.int(-782)?;
        let f = g.op(op, &[n], t)?;
        let i = g.op(P::CastToInt, &[f], T::Int)?;
        assert_eq!(eval(g, i)?, "-782");
    }
    Ok(())
}
#[test]
fn aggregate_slices_atoms_and_linear_memory() -> Res {
    let mut g = Graph::new()?;
    let a = g.int(403)?;
    let b = g.int(-81)?;
    let lo = g.int(1)?;
    let hi = g.int(2)?;
    let arr = T::Array(Box::new(T::Int));
    let xs = g.op(P::ArrayMake, &[a, b], arr.clone())?;
    let seq = g.op(P::ArraySlice, &[xs, lo, hi], arr.clone())?;
    let joined = g.op(P::ArrayConcat, &[seq, xs], arr.clone())?;
    let appended = g.op(P::ArrayPush, &[joined, a], arr.clone())?;
    let updated = g.op(P::ArraySet, &[appended, lo, b], arr)?;
    let val = g.op(P::ArrayGet, &[updated, lo], T::Int)?;
    let len = g.op(P::ArrayLen, &[updated], T::Int)?;
    let t = g.op(P::TupleMake, &[val, len], T::Tuple(vec![T::Int, T::Int]))?;
    let n = g.op(P::TupleGet(0), &[t], T::Int)?;
    assert_eq!(eval(g, n)?, "-81");

    let mut g = Graph::new()?;
    let i = g.int(65)?;
    let one = g.int(1)?;
    let bs = g.op(P::BytesMake, &[i, one], T::Bytes)?;
    let more = g.constant(ConstVal::Bytes(vec![255, 0]), T::Bytes)?;
    let bs = g.op(P::BytesConcat, &[bs, more], T::Bytes)?;
    let len = g.op(P::BytesLen, &[bs], T::Int)?;
    let sub = g.op(P::BytesSlice, &[bs, one, len], T::Bytes)?;
    let byte = g.op(P::BytesGet, &[sub, one], T::Int)?;
    let sym = g.names.intern("caught");
    let wrap = g.op(P::AtomWrap(sym), &[byte], T::Atom(None))?;
    let payload = g.op(P::AtomPayload, &[wrap], T::Int)?;
    let tag = g.op(P::AtomTag, &[wrap], T::Atom(None))?;
    let hit = g.op(P::AtomIs(sym), &[tag], T::Bool)?;
    let any = g.op(P::IsAnyAtom, &[wrap], T::Bool)?;
    let v = g.op(
        P::TupleMake,
        &[hit, any, payload],
        T::Tuple(vec![T::Bool, T::Bool, T::Int]),
    )?;
    let num = g.op(P::TupleGet(2), &[v], T::Int)?;
    assert_eq!(eval(g, num)?, "255");

    let mut g = Graph::new()?;
    let a = g.constant(ConstVal::Str("λ".into()), T::Str)?;
    let b = g.constant(ConstVal::Str("∑".into()), T::Str)?;
    let s = g.op(P::Add, &[a, b], T::Str)?;
    let bytes = g.compile(s, WasmHost::Standalone)?;
    assert_eq!(
        output(
            &bytes,
            "const s=e.main();console.log(new TextDecoder().decode(new Uint8Array(e.memory.buffer,Number(s&0xffffffffn),Number(s>>32n))))"
        )?,
        "λ∑"
    );
    Ok(())
}
#[test]
fn dispatch_table_and_closed_errors() -> Res {
    for (k, want) in [(0, 5), (1, 6), (2, 7), (-1, 7), (1i64 << 34, 7)] {
        let mut g = Graph::new()?;
        let v = g.int(k)?;
        let mut arms = Vec::new();
        for n in 5..8 {
            let (r, _) = g.b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, c) = g.b.emit_const(
                r,
                ConstVal::Int(Int::from(n as i64)),
                EdgeFact::typed(T::Int),
                Span::synthetic(),
            )?;
            g.b.set_region_results(r, &[c])?;
            arms.push(r);
        }
        let (_, out) = g.b.emit_gamma(
            g.r,
            v,
            &[],
            &arms,
            &[EdgeFact::typed(T::Int)],
            Span::synthetic(),
        )?;
        assert_eq!(eval(g, out[0])?, want.to_string());
    }
    let g = Graph::new()?;
    assert!(compile_wasm(&ZirModule::new(), &g.names, g.atoms, WasmHost::Wasi).is_err());
    let mut g = Graph::new()?;
    let v = g.int(3)?;
    let bad = g.op(
        P::MapMake,
        &[v, v],
        T::Map(Box::new(T::Int), Box::new(T::Int)),
    )?;
    assert!(g.compile(bad, WasmHost::Standalone).is_err());
    let mut g = Graph::new()?;
    let v = g.int(9)?;
    g.b.set_region_results(g.r, &[v])?;
    let mut z = g.b.finish();
    z.nodes.get_mut(zed_zir::NodeId(0)).ok_or("node")?.kind = NodeKind::PortCall {
        port: SymId(99),
        op: zed_zir::PortOp::Read,
    };
    assert!(matches!(
        compile_wasm(&z, &g.names, g.atoms, WasmHost::Wasi),
        Err(WasmLowerError::Port { .. })
    ));
    Ok(())
}
fn eval_simd(g: Graph, v: ValueId) -> Res<String> {
    let bytes = g.compile(v, WasmHost::Standalone)?;
    let node = output(&bytes, "console.log(String(e.main()))")?;
    let mut engine = Command::new("wasmtime")
        .args(["run", "--invoke", "main", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    engine
        .stdin
        .take()
        .ok_or("missing Wasmtime stdin")?
        .write_all(&bytes)?;
    let wt = engine.wait_with_output()?;
    assert!(
        wt.status.success(),
        "{}",
        String::from_utf8_lossy(&wt.stderr)
    );
    assert_eq!(String::from_utf8(wt.stdout)?.trim_end(), node);
    Ok(node)
}

#[test]
fn canonical_byte_kernels_and_float_vector_equality() -> Res {
    for kernel in [IntrinsicId::SimdDotI8, IntrinsicId::SimdSwizzleU8x16] {
        let mut g = Graph::new()?;
        let ps = [
            ParamSpec::typed(None, T::Bytes),
            ParamSpec::typed(None, T::Bytes),
        ];
        let (f, r, args) =
            g.b.begin_function(g.names.intern("byte_kernel"), &ps, false, Span::synthetic())?;
        let dot = kernel == IntrinsicId::SimdDotI8;
        let fallback = if dot {
            g.b.emit_const(
                r,
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(T::Int),
                Span::synthetic(),
            )?
            .1
        } else {
            args[0]
        };
        g.b.set_region_results(r, &[fallback])?;
        g.b.record_intrinsic(f, kernel);
        let x = g.constant(ConstVal::Bytes((0..16).collect()), T::Bytes)?;
        let y = g.constant(ConstVal::Bytes(vec![255; 16]), T::Bytes)?;
        let (_, res) = g.b.emit_apply(
            g.r,
            ApplyTarget::Direct(f),
            &[x, y],
            &[EdgeFact::typed(if dot { T::Int } else { T::Bytes })],
            Span::synthetic(),
        )?;
        let mut val = res[0];
        if !dot {
            let i = g.int(4)?;
            val = g.op(P::BytesGet, &[val, i], T::Int)?;
        }
        assert_eq!(eval_simd(g, val)?, if dot { "-120" } else { "0" });
    }
    let mut g = Graph::new()?;
    let mut vals = Vec::new();
    for i in 0..5 {
        vals.push(g.constant(ConstVal::F32(CanonF32::new(i as f32)), T::F32)?);
    }
    let t = T::Array(Box::new(T::F32));
    let a = g.op(P::ArrayMake, &vals, t.clone())?;
    vals[3] = vals[2];
    let b = g.op(P::ArrayMake, &vals, t)?;
    let eq = g.op(P::Eq, &[a, b], T::Bool)?;
    assert_eq!(eval_simd(g, eq)?, "0");
    Ok(())
}

#[test]
fn full_width_arithmetic_and_overflow() -> Res {
    for (op, a, b, want) in [
        (P::Div, -5, -3, 2),
        (P::Div, -5, 3, -2),
        (P::Mod, -5, 3, 1),
        (P::Shr, -11, 128, -1),
        (P::Shr, 412, 64, 0),
        (P::Shl, 0, 2000, 0),
        (P::Shl, -1, 63, i64::MIN),
        (P::Pow, i64::MAX, 1, i64::MAX),
    ] {
        let mut g = Graph::new()?;
        let a = g.int(a)?;
        let b = g.int(b)?;
        let v = g.op(op, &[a, b], T::Int)?;
        assert_eq!(eval(g, v)?, want.to_string());
    }
    for (op, a, b) in [
        (P::Add, i64::MAX, 1),
        (P::Sub, i64::MIN, 1),
        (P::Mul, i64::MIN, -1),
        (P::Shl, 1, 63),
    ] {
        let mut g = Graph::new()?;
        let a = g.int(a)?;
        let b = g.int(b)?;
        let v = g.op(op, &[a, b], T::Int)?;
        let bin = g.compile(v, WasmHost::Standalone)?;
        assert_eq!(
            output(
                &bin,
                "try { e.main() } catch(error) { console.log(error instanceof WebAssembly.RuntimeError) }"
            )?,
            "true"
        );
    }
    Ok(())
}

#[test]
fn sequential_parallel_regions() -> Res {
    use zed_zir::{ForkMode, JoinMode, ParBoolOp, ParForkEmitSpec, WorkQuantum};
    let span = Span::synthetic();
    for join in [
        JoinMode::All,
        JoinMode::SpeculativeSelect,
        JoinMode::CancelOnTrue,
        JoinMode::CancelOnFalse,
    ] {
        let mut g = Graph::new()?;
        let guard = g.constant(ConstVal::Bool(false), T::Bool)?;
        let mut arms = Vec::new();
        for v in [false, true, false] {
            let (r, _) = g.b.create_region(RegionKind::ParForkBranch, &[])?;
            let (_, v) =
                g.b.emit_const(r, ConstVal::Bool(v), EdgeFact::typed(T::Bool), span)?;
            g.b.set_region_results(r, &[v])?;
            arms.push(r);
        }
        let facts = vec![EdgeFact::typed(T::Bool); if join == JoinMode::All { 3 } else { 1 }];
        let spec = ParForkEmitSpec {
            join_mode: join,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(guard),
            forwarded_inputs: &[],
            branches: &arms,
            branch_quanta: vec![WorkQuantum::ZERO; 3],
            out_facts: &facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        };
        let (_, vs) = g.b.emit_par_fork(g.r, spec, span)?;
        assert_eq!(
            eval(g, vs[0])?,
            if join == JoinMode::CancelOnTrue {
                "1"
            } else {
                "0"
            }
        );
    }
    for full in [false, true] {
        for op in [ParBoolOp::And, ParBoolOp::Or] {
            let mut g = Graph::new()?;
            let mut arms = Vec::new();
            for b in [false, true] {
                let (r, _) = g.b.create_region(RegionKind::ParBoolBranch, &[])?;
                let (_, v) =
                    g.b.emit_const(r, ConstVal::Bool(b), EdgeFact::typed(T::Bool), span)?;
                g.b.set_region_results(r, &[v])?;
                arms.push(r);
            }
            let (_, v) =
                g.b.emit_par_bool(g.r, op, full, &[], &arms, EdgeFact::typed(T::Bool), span)?;
            assert_eq!(eval(g, v)?, if op == ParBoolOp::Or { "1" } else { "0" });
        }
    }
    Ok(())
}

#[test]
fn records_replace_insert_deduplicate_and_compare_by_field() -> Res {
    let mut g = Graph::new()?;
    let x = g.names.intern("x");
    let y = g.names.intern("y");
    let k = g.constant(ConstVal::Atom(x), T::Atom(None))?;
    let l = g.constant(ConstVal::Atom(y), T::Atom(None))?;
    let n = g.int(19)?;
    let m = g.int(-93)?;
    let rec = T::Record(vec![(x, T::Int), (y, T::Int)]);
    let a = g.op(P::RecordMake, &[k, n, k, m], rec.clone())?;
    let with = g.op(P::RecordWith(y), &[a, n], rec.clone())?;
    let changed = g.op(P::RecordWith(x), &[with, n], rec.clone())?;
    let b = g.op(P::RecordMake, &[l, n, k, n], rec)?;
    let v = g.op(P::Eq, &[changed, b], T::Bool)?;
    assert_eq!(eval(g, v)?, "1");
    Ok(())
}

#[test]
fn entry_signatures_and_invalid_graphs() -> Res {
    let span = Span::synthetic();
    let mut g = Graph::new()?;
    let (f, body, _) = g.b.begin_function(
        g.names.intern("identity"),
        &[ParamSpec::typed(None, T::Int)],
        false,
        span,
    )?;
    let (_, p) =
        g.b.emit_load_param(body, 0, EdgeFact::typed(T::Int), span)?;
    g.b.emit_return(body, &[p], span)?;
    g.b.set_region_results(body, &[p])?;
    let n = g.int(59)?;
    let (_, v) = g.b.emit_apply(
        g.r,
        ApplyTarget::Direct(f),
        &[n],
        &[EdgeFact::typed(T::Int)],
        span,
    )?;
    assert_eq!(eval(g, v[0])?, "59");
    for (ty, c) in [
        (T::Unit, ConstVal::Unit),
        (T::Bool, ConstVal::Bool(true)),
        (T::Str, ConstVal::Str("test".into())),
    ] {
        let mut g = Graph::new()?;
        let v = g.constant(c, ty)?;
        assert!(!g.compile(v, WasmHost::Wasi)?.is_empty());
    }
    let mut g = Graph::new()?;
    let a = g.constant(ConstVal::Atom(SymId(4)), T::Atom(None))?;
    assert_eq!(eval(g, a)?, "4");
    let mut g = Graph::new()?;
    let v = g.constant(
        ConstVal::Rat(zed_num::Rat::new(Int::from(1), Int::from(2))?),
        T::Rat,
    )?;
    assert!(g.compile(v, WasmHost::Standalone).is_err());
    let mut g = Graph::new()?;
    let p = g.constant(ConstVal::F64(CanonF64::new(1.0)), T::F64)?;
    assert!(g.compile(p, WasmHost::Wasi).is_err());
    let mut g = Graph::new()?;
    let v = g.int(1)?;
    g.b.set_region_results(g.r, &[v])?;
    let mut z = g.b.finish();
    z.cryptosafe_funcs.push(z.entry.ok_or("no entry")?);
    assert!(compile_wasm(&z, &g.names, g.atoms, WasmHost::Wasi).is_err());
    z.cryptosafe_funcs.clear();
    let node = z.nodes.get_mut(zed_zir::NodeId(0)).ok_or("no node")?;
    node.kind = NodeKind::DagSchedule {
        fork_mode: zed_zir::ForkMode::Always,
        chunks: zed_zir::IdSpan::EMPTY,
        schedule_idx: 0,
    };
    assert!(matches!(
        compile_wasm(&z, &g.names, g.atoms, WasmHost::Wasi),
        Err(WasmLowerError::Unsupported(..))
    ));
    Ok(())
}

#[test]
fn intrinsic_metadata_and_bad_inputs() -> Res {
    for (id, valid) in [
        (IntrinsicId::BytesMemchr, true),
        (IntrinsicId::SimdDotI8, false),
    ] {
        let mut g = Graph::new()?;
        let f = zed_zir::FuncId(0);
        g.b.record_intrinsic(f, id);
        let n = g.int(1)?;
        assert_eq!(g.compile(n, WasmHost::Standalone).is_ok(), valid);
    }
    let mut g = Graph::new()?;
    let (bad, body, params) = g.b.begin_function(
        g.names.intern("incorrect_signature"),
        &[
            ParamSpec::typed(None, T::Int),
            ParamSpec::typed(None, T::Int),
        ],
        false,
        Span::synthetic(),
    )?;
    g.b.set_region_results(body, &[params[0]])?;
    g.b.record_intrinsic(bad, IntrinsicId::SimdDotI8);
    let one = g.int(1)?;
    assert!(
        g.compile(one, WasmHost::Standalone)
            .is_err_and(|e| e.to_string().contains("type mismatch"))
    );
    let mut g = Graph::new()?;
    let v = g.int(7)?;
    g.b.set_region_results(g.r, &[v])?;
    let mut z = g.b.finish();
    z.nodes.get_mut(zed_zir::NodeId(0)).ok_or("no node")?.kind = NodeKind::LoadParam { index: 7 };
    assert!(matches!(
        compile_wasm(&z, &g.names, g.atoms, WasmHost::Wasi),
        Err(WasmLowerError::Graph(_))
    ));
    Ok(())
}

#[test]
fn export_abis_and_rejected_literals() -> Res {
    let mut g = Graph::new()?;
    let x = g.int(5)?;
    let v = g.op(P::ArrayMake, &[x], T::Array(Box::new(T::Int)))?;
    assert_eq!(
        output(
            &g.compile(v, WasmHost::Standalone)?,
            "const v=e.main();console.log(new DataView(e.memory.buffer).getUint32(Number(v&~15n),true))"
        )?,
        "1"
    );
    let mut g = Graph::new()?;
    let x = g.constant(ConstVal::Int(Int::from(64)), T::Unknown)?;
    assert_eq!(eval(g, x)?, "64");
    let mut g = Graph::new()?;
    let x = g.constant(
        ConstVal::Int(Int::from(i64::MAX).add(&Int::from(1))),
        T::Int,
    )?;
    assert!(g.compile(x, WasmHost::Standalone).is_err());
    let g = Graph::new()?;
    assert!(compile_wasm(&g.b.finish(), &g.names, g.atoms, WasmHost::Wasi).is_err());
    let mut g = Graph::new()?;
    let (f, r, p) = g.b.begin_function(
        g.names.intern("invalid_command"),
        &[ParamSpec::typed(None, T::Int)],
        false,
        Span::synthetic(),
    )?;
    g.b.set_entry(f);
    g.b.set_region_results(r, &[p[0]])?;
    assert!(compile_wasm(&g.b.finish(), &g.names, g.atoms, WasmHost::Wasi).is_err());
    let mut g = Graph::new()?;
    let (f, r, p) = g.b.begin_function(
        g.names.intern("invalid_command"),
        &[ParamSpec::typed(None, T::Record(vec![]))],
        false,
        Span::synthetic(),
    )?;
    g.b.set_entry(f);
    g.b.set_region_results(r, &[p[0]])?;
    let z = g.b.finish();
    assert!(compile_wasm(&z, &g.names, g.atoms, WasmHost::Standalone).is_ok());
    Ok(())
}

fn constant_arm(
    g: &mut Graph,
    kind: RegionKind,
    constant: ConstVal,
    ty: T,
    handler: bool,
) -> Res<RegionId> {
    let ps = [ParamSpec::typed(None, T::Unknown)];
    let (r, _) = g.b.create_region(kind, if handler { &ps } else { &[] })?;
    let (_, v) =
        g.b.emit_const(r, constant, EdgeFact::typed(ty), Span::synthetic())?;
    g.b.set_region_results(r, &[v])?;
    Ok(r)
}

#[test]
fn failure_recovery_and_nested_diagnostics() -> Res {
    let span = Span::synthetic();
    let mut g = Graph::new()?;
    let tag = g.names.intern("recover");
    let body = constant_arm(
        &mut g,
        RegionKind::ElseBody,
        ConstVal::Atom(tag),
        T::Atom(None),
        false,
    )?;
    let handler = constant_arm(
        &mut g,
        RegionKind::ElseHandler,
        ConstVal::Int(Int::from(39)),
        T::Int,
        true,
    )?;
    let (_, vs) = g.b.emit_else_handle(
        g.r,
        body,
        &[],
        Some(handler),
        &[],
        &[EdgeFact::typed(T::Int)],
        span,
    )?;
    assert_eq!(eval(g, vs[0])?, "39");
    for (count, bad) in [(2, 0), (2, 1), (3, 2)] {
        let mut g = Graph::new()?;
        let s = g.int(1)?;
        let mut arms = Vec::new();
        for i in 0..count {
            let (c, t) = if i == bad {
                (
                    ConstVal::Rat(zed_num::Rat::new(Int::from(2), Int::from(3))?),
                    T::Rat,
                )
            } else {
                (ConstVal::Int(Int::from(1)), T::Int)
            };
            arms.push(constant_arm(&mut g, RegionKind::GammaBranch, c, t, false)?);
        }
        let (_, vs) =
            g.b.emit_gamma(g.r, s, &[], &arms, &[EdgeFact::typed(T::Unknown)], span)?;
        assert!(g.compile(vs[0], WasmHost::Standalone).is_err());
    }
    let mut g = Graph::new()?;
    let a = g.int(7)?;
    let tag = g.names.intern("both");
    let wrapped = g.op(P::AtomWrap(tag), &[a, a], T::Atom(None))?;
    let payload = g.op(P::AtomPayload, &[wrapped], T::Tuple(vec![T::Int, T::Int]))?;
    let v = g.op(P::TupleGet(1), &[payload], T::Int)?;
    assert_eq!(eval(g, v)?, "7");
    Ok(())
}

#[test]
fn excessively_nested_regions_return_a_lowering_error() -> Res {
    let mut g = Graph::new()?;
    let span = Span::synthetic();
    let mut arm = constant_arm(
        &mut g,
        RegionKind::GammaBranch,
        ConstVal::Int(Int::from(0)),
        T::Int,
        false,
    )?;
    for _ in 0..195 {
        let (outer, _) = g.b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, sel) = g.b.emit_const(
            outer,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(T::Int),
            span,
        )?;
        let (_, out) =
            g.b.emit_gamma(outer, sel, &[], &[arm], &[EdgeFact::typed(T::Int)], span)?;
        g.b.set_region_results(outer, &out)?;
        arm = outer;
    }
    let sel = g.int(0)?;
    let (_, v) =
        g.b.emit_gamma(g.r, sel, &[], &[arm], &[EdgeFact::typed(T::Int)], span)?;
    assert!(
        g.compile(v[0], WasmHost::Standalone)
            .is_err_and(|e| e.to_string().contains("nesting"))
    );
    Ok(())
}

#[test]
fn closures_and_indirect_calls() -> Res {
    let mut g = Graph::new()?;
    let cap = g.int(10)?;
    let arg = g.int(32)?;
    let int_f = EdgeFact::typed(T::Int);
    let (lr, lps) = g.b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, sum) = g.b.emit_prim(
        lr,
        P::Add,
        &[lps[0], lps[1]],
        int_f.clone(),
        Span::synthetic(),
    )?;
    g.b.set_region_results(lr, &[sum])?;
    let (_, lam) =
        g.b.emit_lambda(g.r, lr, 1, 1, &[cap], int_f.clone(), Span::synthetic())?;
    let (_, out) = g.b.emit_apply(
        g.r,
        ApplyTarget::Indirect,
        &[lam, arg],
        std::slice::from_ref(&int_f),
        Span::synthetic(),
    )?;
    assert_eq!(
        output(
            &g.compile(out[0], WasmHost::Standalone)?,
            "console.log(String(e.main()))"
        )?,
        "42"
    );
    Ok(())
}
