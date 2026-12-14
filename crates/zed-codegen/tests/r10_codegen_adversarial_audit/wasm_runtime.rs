use std::error::Error;
use std::process::Command;
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, compile_wasm},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ValueId, ZirType};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn emit_bool_to_exit(b: &mut ModuleBuilder, r: zed_zir::RegionId, cond: ValueId) -> Res<ValueId> {
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let cf = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[cf])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let ct = b
        .emit_const(
            br_t,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_t, &[ct])?;
    Ok(b.emit_gamma(
        r,
        cond,
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?
    .1[0])
}

fn run_wasi_check(
    tag: &str,
    build: impl FnOnce(&mut ModuleBuilder, zed_zir::RegionId, &mut Interner) -> Res<ValueId>,
) -> Res<bool> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let (fid, r, _) = b.begin_function(names.intern("main"), &[], true, Span::synthetic())?;
    b.set_entry(fid);
    let cond = build(&mut b, r, &mut names)?;
    let exit_code = emit_bool_to_exit(&mut b, r, cond)?;
    b.set_region_results(r, &[exit_code])?;
    let wasm = compile_wasm(&b.finish(), &names, atoms, WasmHost::Wasi)?;
    let tmp = std::env::temp_dir().join(format!("zed_audit_{tag}_{}.wasm", std::process::id()));
    std::fs::write(&tmp, &wasm)?;
    let out = Command::new("wasmtime").arg(&tmp).output()?;
    let _ = std::fs::remove_file(&tmp);
    Ok(out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "0")
}

#[test]
fn t04_wasm_str_index_64bit_utf8_validation_and_unordered_map_set_eq() -> Res {
    // 1. 64-bit string char_at & slice truncation bug: 2^32 must NOT wrap to 0!
    let ok_str = run_wasi_check("str", |b, r, names| {
        let s = b
            .emit_const(
                r,
                ConstVal::Str("abc".into()),
                EdgeFact::typed(ZirType::Str),
                Span::synthetic(),
            )?
            .1;
        let big = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(4_294_967_296_i64)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let big1 = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(4_294_967_297_i64)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let zero = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let oob_atom = b
            .emit_const(
                r,
                ConstVal::Atom(names.intern("outOfBounds")),
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let empty = b
            .emit_const(
                r,
                ConstVal::Str("".into()),
                EdgeFact::typed(ZirType::Str),
                Span::synthetic(),
            )?
            .1;

        let ch = b
            .emit_prim(
                r,
                PrimOp::StrCharAt,
                &[s, big],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let eq1 = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[ch, oob_atom],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        let sl1 = b
            .emit_prim(
                r,
                PrimOp::StrSlice,
                &[s, big, big1],
                EdgeFact::typed(ZirType::Str),
                Span::synthetic(),
            )?
            .1;
        let eq2 = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[sl1, empty],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        let sl2 = b
            .emit_prim(
                r,
                PrimOp::StrSlice,
                &[s, zero, big],
                EdgeFact::typed(ZirType::Str),
                Span::synthetic(),
            )?
            .1;
        let eq3 = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[sl2, s],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;

        let a12 = b
            .emit_prim(
                r,
                PrimOp::And,
                &[eq1, eq2],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        Ok(b.emit_prim(
            r,
            PrimOp::And,
            &[a12, eq3],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1)
    })?;
    assert!(
        ok_str,
        "Wasm $str_char_at / $str_slice truncated 64-bit indices!"
    );

    // 2. StrFromBytes invalid UTF-8 must return #badEncoding.
    let ok_utf8 = run_wasi_check("utf8", |b, r, names| {
        let bad_b = b
            .emit_const(
                r,
                ConstVal::Bytes(vec![0xFF, 0xFE]),
                EdgeFact::typed(ZirType::Bytes),
                Span::synthetic(),
            )?
            .1;
        let bad_enc = b
            .emit_const(
                r,
                ConstVal::Atom(names.intern("badEncoding")),
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let decoded = b
            .emit_prim(
                r,
                PrimOp::StrFromBytes,
                &[bad_b],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        Ok(b.emit_prim(
            r,
            PrimOp::Eq,
            &[decoded, bad_enc],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1)
    })?;
    assert!(ok_utf8, "Wasm StrFromBytes skipped UTF-8 validation!");

    // 3. Unordered Set/Map equality AND MapMake duplicate-key deduplication!
    let ok_coll = run_wasi_check("coll", |b, r, _| {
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
        let c10 = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(10)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let c20 = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(20)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;

        let s12 = b
            .emit_prim(
                r,
                PrimOp::SetMake,
                &[c1, c2],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let s21 = b
            .emit_prim(
                r,
                PrimOp::SetMake,
                &[c2, c1],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let eq_set = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[s12, s21],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;

        let m12 = b
            .emit_prim(
                r,
                PrimOp::MapMake,
                &[c1, c10, c2, c20],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let m21 = b
            .emit_prim(
                r,
                PrimOp::MapMake,
                &[c2, c20, c1, c10],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let eq_map = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[m12, m21],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;

        let mdup = b
            .emit_prim(
                r,
                PrimOp::MapMake,
                &[c1, c10, c1, c20],
                EdgeFact::typed(ZirType::Unknown),
                Span::synthetic(),
            )?
            .1;
        let mlen = b
            .emit_prim(
                r,
                PrimOp::MapLen,
                &[mdup],
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let mval = b
            .emit_prim(
                r,
                PrimOp::MapGet,
                &[mdup, c1],
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )?
            .1;
        let eq_len = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[mlen, c1],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        let eq_val = b
            .emit_prim(
                r,
                PrimOp::Eq,
                &[mval, c20],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;

        let a1 = b
            .emit_prim(
                r,
                PrimOp::And,
                &[eq_set, eq_map],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        let a2 = b
            .emit_prim(
                r,
                PrimOp::And,
                &[eq_len, eq_val],
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )?
            .1;
        Ok(b.emit_prim(
            r,
            PrimOp::And,
            &[a1, a2],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1)
    })?;
    assert!(
        ok_coll,
        "Wasm Map/Set unordered eq or MapMake dedup failed!"
    );
    Ok(())
}
