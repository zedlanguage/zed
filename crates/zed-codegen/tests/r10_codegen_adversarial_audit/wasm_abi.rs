use std::error::Error;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp, ZirType};

type Res<T = ()> = Result<T, Box<dyn Error>>;

#[test]
fn t05_wasm_prim_and_module_abi_coverage() -> Res {
    use zed_codegen::AtomTable;
    use zed_codegen::wasm::{WasmHost, lower_wat};

    // Exercise Wasm prims: AtomWrap (1 & 2 args), AtomPayload, AtomIs, AtomTag,
    // Ne, CastToF64, CastToF32, CastToInt, Or, Xor, Not, BytesMake/Get/Slice/Concat.
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let (fid, r, _) = b.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
    let c1 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let c2 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let c0 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let bt = b
        .emit_const(
            r,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let bf = b
        .emit_const(
            r,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let tag_sym = names.intern("ok");

    let w1 = b
        .emit_prim(
            r,
            PrimOp::AtomWrap(tag_sym),
            &[c1],
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    let _w2 = b
        .emit_prim(
            r,
            PrimOp::AtomWrap(tag_sym),
            &[c1, c2],
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    let _pay = b
        .emit_prim(
            r,
            PrimOp::AtomPayload,
            &[w1],
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    let _is_t = b
        .emit_prim(
            r,
            PrimOp::AtomIs(tag_sym),
            &[w1],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let _is_any = b
        .emit_prim(
            r,
            PrimOp::IsAnyAtom,
            &[w1],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let _atag = b
        .emit_prim(
            r,
            PrimOp::AtomTag,
            &[w1],
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    let _ne = b
        .emit_prim(
            r,
            PrimOp::Ne,
            &[c1, c2],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let f64v = b
        .emit_prim(
            r,
            PrimOp::CastToF64,
            &[c1],
            EdgeFact::typed(ZirType::F64),
            Span::synthetic(),
        )?
        .1;
    let _f32v = b
        .emit_prim(
            r,
            PrimOp::CastToF32,
            &[c1],
            EdgeFact::typed(ZirType::F32),
            Span::synthetic(),
        )?
        .1;
    let _i_from_f = b
        .emit_prim(
            r,
            PrimOp::CastToInt,
            &[f64v],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let _i_from_i = b
        .emit_prim(
            r,
            PrimOp::CastToInt,
            &[c1],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let _orv = b
        .emit_prim(
            r,
            PrimOp::Or,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let _xorv = b
        .emit_prim(
            r,
            PrimOp::Xor,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let _notv = b
        .emit_prim(
            r,
            PrimOp::Not,
            &[bt],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    let bm = b
        .emit_prim(
            r,
            PrimOp::BytesMake,
            &[c1, c2],
            EdgeFact::typed(ZirType::Bytes),
            Span::synthetic(),
        )?
        .1;
    let _bg = b
        .emit_prim(
            r,
            PrimOp::BytesGet,
            &[bm, c0],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let _bs = b
        .emit_prim(
            r,
            PrimOp::BytesSlice,
            &[bm, c0, c1],
            EdgeFact::typed(ZirType::Bytes),
            Span::synthetic(),
        )?
        .1;
    let _bc = b
        .emit_prim(
            r,
            PrimOp::BytesConcat,
            &[bm, bm],
            EdgeFact::typed(ZirType::Bytes),
            Span::synthetic(),
        )?
        .1;
    // Int arith/cmp/bitwise ops
    for op in [
        PrimOp::Div,
        PrimOp::Pow,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        let out_ty = if matches!(op, PrimOp::Lt | PrimOp::Le | PrimOp::Gt) {
            ZirType::Bool
        } else {
            ZirType::Int
        };
        let _ = b.emit_prim(r, op, &[c1, c2], EdgeFact::typed(out_ty), Span::synthetic())?;
    }
    for op in [PrimOp::Neg, PrimOp::BitNot, PrimOp::Abs] {
        let _ = b.emit_prim(
            r,
            op,
            &[c1],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
    }
    // F64 & F32 arith/cmp/unary ops
    let f1 = b
        .emit_const(
            r,
            ConstVal::F64(zed_num::CanonF64::new(1.5)),
            EdgeFact::typed(ZirType::F64),
            Span::synthetic(),
        )?
        .1;
    let f2 = b
        .emit_const(
            r,
            ConstVal::F64(zed_num::CanonF64::new(2.5)),
            EdgeFact::typed(ZirType::F64),
            Span::synthetic(),
        )?
        .1;
    for op in [
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
    ] {
        let out_ty = if matches!(op, PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge) {
            ZirType::Bool
        } else {
            ZirType::F64
        };
        let _ = b.emit_prim(r, op, &[f1, f2], EdgeFact::typed(out_ty), Span::synthetic())?;
    }
    for op in [PrimOp::Neg, PrimOp::Abs] {
        let _ = b.emit_prim(
            r,
            op,
            &[f1],
            EdgeFact::typed(ZirType::F64),
            Span::synthetic(),
        )?;
    }
    let f32a = b
        .emit_prim(
            r,
            PrimOp::CastToF32,
            &[c1],
            EdgeFact::typed(ZirType::F32),
            Span::synthetic(),
        )?
        .1;
    let f32b = b
        .emit_prim(
            r,
            PrimOp::CastToF32,
            &[c2],
            EdgeFact::typed(ZirType::F32),
            Span::synthetic(),
        )?
        .1;
    let _ = b.emit_prim(
        r,
        PrimOp::Add,
        &[f32a, f32b],
        EdgeFact::typed(ZirType::F32),
        Span::synthetic(),
    )?;
    // F32 array eq ($eq_f32vec), Str concat via Add, TupleMake
    let fa1 = b
        .emit_prim(
            r,
            PrimOp::ArrayMake,
            &[f32a],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32))),
            Span::synthetic(),
        )?
        .1;
    let _ = b.emit_prim(
        r,
        PrimOp::Eq,
        &[fa1, fa1],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let s1 = b
        .emit_const(
            r,
            ConstVal::Str("a".into()),
            EdgeFact::typed(ZirType::Str),
            Span::synthetic(),
        )?
        .1;
    let _ = b.emit_prim(
        r,
        PrimOp::Add,
        &[s1, s1],
        EdgeFact::typed(ZirType::Str),
        Span::synthetic(),
    )?;
    let _ = b.emit_prim(
        r,
        PrimOp::TupleMake,
        &[c1, c2],
        EdgeFact::typed(ZirType::Unknown),
        Span::synthetic(),
    )?;
    // SIMD i8x16 swizzle lookup_table (ArrayMake of <= 16 i8 consts + ArrayGet) + Sub/Mul/Mod/Ge
    let lut_arr = b
        .emit_prim(
            r,
            PrimOp::ArrayMake,
            &[c0, c1, c2],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            Span::synthetic(),
        )?
        .1;
    let _ = b.emit_prim(
        r,
        PrimOp::ArrayGet,
        &[lut_arr, c1],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    for op in [PrimOp::Sub, PrimOp::Mul, PrimOp::Mod, PrimOp::Ge] {
        let out_ty = if op == PrimOp::Ge {
            ZirType::Bool
        } else {
            ZirType::Int
        };
        let _ = b.emit_prim(r, op, &[c1, c2], EdgeFact::typed(out_ty), Span::synthetic())?;
    }
    let _ = b.emit_prim(
        r,
        PrimOp::Sub,
        &[f1, f2],
        EdgeFact::typed(ZirType::F64),
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[c0])?;
    b.set_entry(fid);
    let m = b.finish();
    let atoms = AtomTable::from_interner(&mut names);
    let wat = lower_wat(&m, &names, atoms, WasmHost::Wasi)?;
    assert!(wat.contains("$f32") && wat.contains("$wrap") && wat.contains("$concat"));

    // Exercise Wasm/WASI entry return ABIs: F32, Unit, Bool, Str, Atom
    for (target, val, ty) in [
        (
            WasmHost::Standalone,
            ConstVal::F64(zed_num::CanonF64::new(1.5)),
            ZirType::F32,
        ),
        (WasmHost::Standalone, ConstVal::Unit, ZirType::Unit),
        (
            WasmHost::Standalone,
            ConstVal::Str("hi".into()),
            ZirType::Str,
        ),
        (
            WasmHost::Standalone,
            ConstVal::Atom(tag_sym),
            ZirType::Atom(Some(tag_sym)),
        ),
        (WasmHost::Wasi, ConstVal::Unit, ZirType::Unit),
        (WasmHost::Wasi, ConstVal::Bool(true), ZirType::Bool),
        (WasmHost::Wasi, ConstVal::Str("hi".into()), ZirType::Str),
    ] {
        let mut mb = ModuleBuilder::new();
        let (f, reg, _) = mb.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
        let v = mb
            .emit_const(reg, val, EdgeFact::typed(ty), Span::synthetic())?
            .1;
        mb.set_region_results(reg, &[v])?;
        mb.set_entry(f);
        let wm = mb.finish();
        let _ = lower_wat(&wm, &names, atoms, target)?;
    }
    // Exercise wasm/prim.rs RecordGet (call $field), RecordMake unpaired/non-atom key errors, and Unsupported prim.
    let mut mb_r = ModuleBuilder::new();
    let (fr, rr, _) = mb_r.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
    let k0 = mb_r
        .emit_const(
            rr,
            ConstVal::Atom(tag_sym),
            EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
            Span::synthetic(),
        )?
        .1;
    let v0 = mb_r
        .emit_const(
            rr,
            ConstVal::Int(Int::from(7)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    let rec = mb_r
        .emit_prim(
            rr,
            PrimOp::RecordMake,
            &[k0, v0],
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    let got = mb_r
        .emit_prim(
            rr,
            PrimOp::RecordGet(tag_sym),
            &[rec],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    mb_r.set_region_results(rr, &[got])?;
    mb_r.set_entry(fr);
    let wat_rec = lower_wat(&mb_r.finish(), &names, atoms, WasmHost::Wasi)?;
    assert!(wat_rec.contains("call $field"));
    for (op, args) in [
        (PrimOp::RecordMake, vec![ConstVal::Atom(tag_sym)]),
        (
            PrimOp::RecordMake,
            vec![ConstVal::Int(Int::from(1)), ConstVal::Int(Int::from(2))],
        ),
        (PrimOp::StoreOp, vec![]),
    ] {
        let mut me = ModuleBuilder::new();
        let (fe, re, _) = me.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
        let mut ins = Vec::new();
        for a in args {
            let t = if matches!(a, ConstVal::Atom(_)) {
                ZirType::Atom(Some(tag_sym))
            } else {
                ZirType::Int
            };
            ins.push(
                me.emit_const(re, a, EdgeFact::typed(t), Span::synthetic())?
                    .1,
            );
        }
        let out = me
            .emit_prim(
                re,
                op,
                &ins,
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        me.set_region_results(re, &[out])?;
        me.set_entry(fe);
        assert!(lower_wat(&me.finish(), &names, atoms, WasmHost::Wasi).is_err());
    }
    Ok(())
}
