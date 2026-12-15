//! Unit tests for WASI fs.read and string/map/set/array_pop Wasm32 lowering.
#![forbid(unsafe_code)]

use std::error::Error;
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, WasmLowerError, compile_wasm, lower_wat},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, PortOp, PrimOp as P, RegionId, ValueId,
    ZirType as T, port_ops,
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

    fn unit(&mut self) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(
                self.r,
                ConstVal::Unit,
                EdgeFact::typed(T::Unit),
                Span::synthetic(),
            )?
            .1)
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

    fn emit_wat(mut self, v: ValueId, host: WasmHost) -> Result<String, WasmLowerError> {
        self.b
            .set_region_results(self.r, &[v])
            .map_err(|_| WasmLowerError::Invalid("region result"))?;
        lower_wat(&self.b.finish(), &self.names, self.atoms, host)
    }

    fn compile(mut self, v: ValueId, host: WasmHost) -> Res<Vec<u8>> {
        self.b.set_region_results(self.r, &[v])?;
        Ok(compile_wasm(
            &self.b.finish(),
            &self.names,
            self.atoms,
            host,
        )?)
    }
}

#[test]
fn t01_string_prims_lower_and_compile_wasm() -> Res {
    let mut g = Graph::new()?;
    let cp = g.int(65)?;
    let s0 = g.op(P::StrFromCodepoint, &[cp], T::Str)?;
    let s1 = g.text("  hi,there  ")?;
    let trimmed = g.op(P::StrTrim, &[s1], T::Str)?;
    let sep = g.text(",")?;
    let _parts = g.op(P::StrSplit, &[trimmed, sep], T::Unknown)?;
    let zero = g.int(0)?;
    let two = g.int(2)?;
    let sl = g.op(P::StrSlice, &[trimmed, zero, two], T::Str)?;
    let _ch = g.op(P::StrCharAt, &[sl, zero], T::Int)?;
    let bs = g.op(P::StrBytes, &[s0], T::Bytes)?;
    let back = g.op(P::StrFromBytes, &[bs], T::Str)?;
    let cast = g.op(P::CastToStr, &[two], T::Str)?;
    let len0 = g.op(P::StrLen, &[back], T::Int)?;
    let len1 = g.op(P::StrLen, &[cast], T::Int)?;
    let sum = g.op(P::Add, &[len0, len1], T::Int)?;
    let bytes = g.compile(sum, WasmHost::Standalone)?;
    assert!(bytes.starts_with(b"\0asm"));
    Ok(())
}

#[test]
fn t02_map_set_array_pop_prims_lower_and_compile_wasm() -> Res {
    let mut g = Graph::new()?;
    let k1 = g.text("a")?;
    let v1 = g.int(10)?;
    let k2 = g.text("b")?;
    let v2 = g.int(20)?;
    let m0 = g.op(P::MapMake, &[k1, v1], T::Unknown)?;
    let m1 = g.op(P::MapSet, &[m0, k2, v2], T::Unknown)?;
    let _got = g.op(P::MapGet, &[m1, k1], T::Unknown)?;
    let _has = g.op(P::MapContains, &[m1, k2], T::Bool)?;
    let _keys = g.op(P::MapKeys, &[m1], T::Unknown)?;
    let _vals = g.op(P::MapValues, &[m1], T::Unknown)?;
    let m2 = g.op(P::MapRemove, &[m1, k1], T::Unknown)?;
    let mlen = g.op(P::MapLen, &[m2], T::Int)?;

    let set0 = g.op(P::SetMake, &[v1, v2], T::Unknown)?;
    let set1 = g.op(P::SetInsert, &[set0, mlen], T::Unknown)?;
    let _shas = g.op(P::SetContains, &[set1, v1], T::Bool)?;
    let set2 = g.op(P::SetRemove, &[set1, v2], T::Unknown)?;
    let slen = g.op(P::SetLen, &[set2], T::Int)?;

    let arr = g.op(P::ArrayMake, &[mlen, slen], T::Unknown)?;
    let _popped = g.op(P::ArrayPop, &[arr], T::Unknown)?;
    let total = g.op(P::Add, &[mlen, slen], T::Int)?;
    let bytes = g.compile(total, WasmHost::Standalone)?;
    assert!(bytes.starts_with(b"\0asm"));
    Ok(())
}

fn emit_fs_sync_wat(op_code: i64, host: WasmHost) -> Result<String, WasmLowerError> {
    let mut g = Graph::new().map_err(|_| WasmLowerError::Invalid("graph"))?;
    let fs_port = g.names.intern("fs");
    let tok = g.unit().map_err(|_| WasmLowerError::Invalid("unit"))?;
    let op = g.int(op_code).map_err(|_| WasmLowerError::Invalid("int"))?;
    let path = g
        .text("a.zed")
        .map_err(|_| WasmLowerError::Invalid("str"))?;
    let (_, outs) =
        g.b.emit_node(
            g.r,
            NodeKind::PortCall {
                port: fs_port,
                op: PortOp::Sync,
            },
            &[tok, op, path],
            &[
                EdgeFact::typed(T::State(fs_port)),
                EdgeFact::typed(T::Unknown),
            ],
            Span::synthetic(),
        )
        .map_err(|_| WasmLowerError::Invalid("node"))?;
    g.emit_wat(outs[1], host)
}

#[test]
fn t03_wasi_fs_read_positive_and_negative_controls() -> Res {
    let wat = emit_fs_sync_wat(i64::from(port_ops::OP_FS_READ), WasmHost::Wasi)?;
    assert!(wat.contains("\"path_open\"") && wat.contains("call $wasi_read_file"));
    assert!(matches!(
        emit_fs_sync_wat(i64::from(port_ops::OP_FS_READ), WasmHost::Standalone),
        Err(WasmLowerError::Port { .. })
    ));
    assert!(matches!(
        emit_fs_sync_wat(i64::from(port_ops::OP_FS_WRITE), WasmHost::Wasi),
        Err(WasmLowerError::Port { .. })
    ));

    // Non-const op input rejected under Wasi
    let mut g3 = Graph::new()?;
    let fs3 = g3.names.intern("fs");
    let t3 = g3.unit()?;
    let i3 = g3.int(1)?;
    let o3 = g3.op(P::Add, &[i3, i3], T::Int)?;
    let p3 = g3.text("a.zed")?;
    let (_, outs3) = g3.b.emit_node(
        g3.r,
        NodeKind::PortCall {
            port: fs3,
            op: PortOp::Sync,
        },
        &[t3, o3, p3],
        &[EdgeFact::typed(T::State(fs3)), EdgeFact::typed(T::Unknown)],
        Span::synthetic(),
    )?;
    assert!(matches!(
        g3.emit_wat(outs3[1], WasmHost::Wasi),
        Err(WasmLowerError::Port { .. })
    ));
    Ok(())
}

#[test]
fn t04_wasi_cli_stdio_run_wasi_and_swizzle_lut_coverage() -> Res {
    // 1. WASI CLI entry with MainArgs (args + env) + stdout/stderr Push + run_wasi execution
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let p_args = names.intern("args");
    let p_env = names.intern("env");
    let rec_ty = T::Record(vec![(p_args, T::Unknown), (p_env, T::Unknown)]);
    let (id, r, params) = b.begin_function(
        names.intern("main"),
        &[zed_zir::ParamSpec::typed(Some(names.intern("cli")), rec_ty)],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(id);
    let _args_f = b
        .emit_prim(
            r,
            P::RecordGet(p_args),
            &[params[0]],
            EdgeFact::typed(T::Unknown),
            Span::synthetic(),
        )?
        .1;
    let tok = b
        .emit_const(
            r,
            ConstVal::Unit,
            EdgeFact::typed(T::Unit),
            Span::synthetic(),
        )?
        .1;
    let msg = b
        .emit_const(
            r,
            ConstVal::Str("ok".into()),
            EdgeFact::typed(T::Str),
            Span::synthetic(),
        )?
        .1;
    let stdout_p = names.intern("stdout");
    let stderr_p = names.intern("stderr");
    let _ = b.emit_node(
        r,
        NodeKind::PortCall {
            port: stdout_p,
            op: PortOp::Push,
        },
        &[tok, msg],
        &[EdgeFact::typed(T::State(stdout_p))],
        Span::synthetic(),
    )?;
    let _ = b.emit_node(
        r,
        NodeKind::PortCall {
            port: stderr_p,
            op: PortOp::Push,
        },
        &[tok, msg],
        &[EdgeFact::typed(T::State(stderr_p))],
        Span::synthetic(),
    )?;
    let zero = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(r, &[zero])?;
    let wasm = compile_wasm(&b.finish(), &names, atoms, WasmHost::Wasi)?;
    let status = zed_codegen::wasm::run_wasi(&wasm, std::path::Path::new("zed-test"), &[])?;
    assert!(status.success());

    Ok(())
}

#[test]
fn t04b_swizzle_lut_coverage() -> Res {
    // 2. Small constant i8 array indexing (covers i8x16.swizzle LUT path in wasm/prim.rs)
    let mut g = Graph::new()?;
    let c0 = g.int(10)?;
    let c1 = g.int(20)?;
    let c2 = g.int(30)?;
    let arr = g.op(P::ArrayMake, &[c0, c1, c2], T::Unknown)?;
    let idx = g.int(1)?;
    let got = g.op(P::ArrayGet, &[arr, idx], T::Int)?;
    let lut_wasm = g.compile(got, WasmHost::Standalone)?;
    assert!(lut_wasm.starts_with(b"\0asm"));
    Ok(())
}

#[test]
fn t05_tail_recursion_and_short_fs_port_guards() -> Res {
    // 1. Self-tail-recursive function covers loop $tail + br $tail in wasm/lower.rs
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let (spin_id, sr, sparams) = b.begin_function(
        names.intern("spin"),
        &[zed_zir::ParamSpec::typed(Some(names.intern("n")), T::Int)],
        true,
        Span::synthetic(),
    )?;
    let (_, rec_out) = b.emit_node(
        sr,
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(spin_id),
        },
        &[sparams[0]],
        &[EdgeFact::typed(T::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(sr, &[rec_out[0]])?;
    let (main_id, mr, _) = b.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
    b.set_entry(main_id);
    let z0 = b
        .emit_const(
            mr,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    let (_, mout) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(spin_id),
        },
        &[z0],
        &[EdgeFact::typed(T::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(mr, &[mout[0]])?;
    let wat = lower_wat(&b.finish(), &names, atoms, WasmHost::Standalone)?;
    assert!(wat.contains("loop $tail") && wat.contains("br $tail"));

    // 2. Short-arity fs Sync port calls cover is_wasi_fs_read length guards
    let mut g = Graph::new()?;
    let fs_p = g.names.intern("fs");
    let tok = g.unit()?;
    let (_, outs) = g.b.emit_node(
        g.r,
        NodeKind::PortCall {
            port: fs_p,
            op: PortOp::Sync,
        },
        &[tok],
        &[EdgeFact::typed(T::State(fs_p))],
        Span::synthetic(),
    )?;
    assert!(matches!(
        g.emit_wat(outs[0], WasmHost::Wasi),
        Err(WasmLowerError::Port { .. })
    ));
    Ok(())
}

#[test]
fn t06_seq_concat_and_range_ops_lower_and_compile_wasm() -> Res {
    let mut g = Graph::new()?;
    let s1 = g.text("ab")?;
    let s2 = g.text("cde")?;
    let sc = g.op(P::SeqConcat, &[s1, s2], T::Unknown)?;
    let sl = g.op(P::StrLen, &[sc], T::Int)?;
    let x0 = g.int(2)?;
    let x1 = g.int(9)?;
    let a1 = g.op(P::ArrayMake, &[x0], T::Unknown)?;
    let a2 = g.op(P::ArrayMake, &[x1], T::Unknown)?;
    let ac = g.op(P::SeqConcat, &[a1, a2], T::Unknown)?;
    let al = g.op(P::ArrayLen, &[ac], T::Int)?;
    let re = g.op(P::RangeMake { inclusive: false }, &[x0, x1], T::Unknown)?;
    let ri = g.op(P::RangeMake { inclusive: true }, &[x0, x1], T::Unknown)?;
    let ro = g.op(P::RangeMakeOpen, &[x0], T::Unknown)?;
    let rl = g.op(P::RangeLen, &[re], T::Int)?;
    let rg = g.op(P::RangeGet, &[ri, x0], T::Int)?;
    let _rc = g.op(P::RangeContains, &[ro, x1], T::Bool)?;
    let rs = g.op(P::RangeSlice, &[re, x0, x1], T::Unknown)?;
    let rsl = g.op(P::RangeLen, &[rs], T::Int)?;
    let t0 = g.op(P::Add, &[sl, al], T::Int)?;
    let t1 = g.op(P::Add, &[rl, rg], T::Int)?;
    let t2 = g.op(P::Add, &[t0, t1], T::Int)?;
    let out = g.op(P::Add, &[t2, rsl], T::Int)?;
    let wasm = g.compile(out, WasmHost::Wasi)?;
    assert!(wasm.starts_with(b"\0asm"));
    Ok(())
}
