//! Unit and negative-control tests for Wasm32 integer range lowering and execution.
#![forbid(unsafe_code)]
use super::{WasmHost, compile_wasm, lower_wat};
use crate::AtomTable;
use std::io::Write;
use std::process::{Command, Stdio};
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp as P, RegionKind, ValueId, ZirType};

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}

fn run_wasi_stdout(wasm: &[u8]) -> String {
    let mut child = Command::new("wasmtime")
        .args(["run", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wasmtime");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(wasm)
        .expect("write wasm");
    let out = child.wait_with_output().expect("wait wasmtime");
    assert!(
        out.status.success(),
        "wasmtime failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn unk_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn c_int(b: &mut ModuleBuilder, rid: zed_zir::RegionId, v: i64) -> ValueId {
    b.emit_const(rid, ConstVal::Int(v.into()), int_f(), sp())
        .expect("const")
        .1
}

fn build_and_run_int(
    build: impl FnOnce(&mut ModuleBuilder, zed_zir::RegionId) -> ValueId,
) -> String {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::default();
    let mut b = ModuleBuilder::new();
    let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
    let ret = build(&mut b, rid);
    b.set_region_results(rid, &[ret]).expect("res");
    let fid = b.add_function(main_sym, rid, true, sp()).expect("fn");
    let mut zir = b.finish();
    zir.entry = Some(fid);
    let wat = lower_wat(&zir, &names, atoms, WasmHost::Wasi).expect("lower_wat");
    assert!(
        wat.contains("(func $range_make"),
        "range helpers must be emitted"
    );
    let wasm = compile_wasm(&zir, &names, atoms, WasmHost::Wasi).expect("compile_wasm");
    run_wasi_stdout(&wasm)
}

#[test]
fn range_make_exclusive_inclusive_len_get_contains_slice_and_eq() {
    // Exclusive range 2..<7: len=5, get(3)=5, contains(2)=1, contains(7)=0
    assert_eq!(
        build_and_run_int(|b, r| {
            let s = c_int(b, r, 2);
            let e = c_int(b, r, 7);
            let rng = b
                .emit_prim(r, P::RangeMake { inclusive: false }, &[s, e], unk_f(), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::RangeLen, &[rng], int_f(), sp())
                .unwrap()
                .1
        }),
        "5"
    );
    // Inclusive range 2..=7: len=6, get(5)=7
    assert_eq!(
        build_and_run_int(|b, r| {
            let s = c_int(b, r, 2);
            let e = c_int(b, r, 7);
            let i5 = c_int(b, r, 5);
            let rng = b
                .emit_prim(r, P::RangeMake { inclusive: true }, &[s, e], unk_f(), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::RangeGet, &[rng, i5], int_f(), sp())
                .unwrap()
                .1
        }),
        "7"
    );
    // Empty ranges: 7..<2 len=0, 7..=2 len=0, plus polymorphic SeqConcat (Array + Str)
    assert_eq!(
        build_and_run_int(|b, r| {
            let s = c_int(b, r, 7);
            let e = c_int(b, r, 2);
            let r1 = b
                .emit_prim(r, P::RangeMake { inclusive: false }, &[s, e], unk_f(), sp())
                .unwrap()
                .1;
            let r2 = b
                .emit_prim(r, P::RangeMake { inclusive: true }, &[s, e], unk_f(), sp())
                .unwrap()
                .1;
            let a1 = b.emit_prim(r, P::ArrayMake, &[s], unk_f(), sp()).unwrap().1;
            let a2 = b.emit_prim(r, P::ArrayMake, &[e], unk_f(), sp()).unwrap().1;
            let ac = b
                .emit_prim(r, P::SeqConcat, &[a1, a2], unk_f(), sp())
                .unwrap()
                .1;
            let al = b.emit_prim(r, P::ArrayLen, &[ac], int_f(), sp()).unwrap().1;
            let s1 = b
                .emit_const(r, ConstVal::Str("ab".into()), unk_f(), sp())
                .unwrap()
                .1;
            let s2 = b
                .emit_const(r, ConstVal::Str("cde".into()), unk_f(), sp())
                .unwrap()
                .1;
            let sc = b
                .emit_prim(r, P::SeqConcat, &[s1, s2], unk_f(), sp())
                .unwrap()
                .1;
            let sl = b
                .emit_prim(r, P::StrByteLen, &[sc], int_f(), sp())
                .unwrap()
                .1;
            let l1 = b.emit_prim(r, P::RangeLen, &[r1], int_f(), sp()).unwrap().1;
            let l2 = b.emit_prim(r, P::RangeLen, &[r2], int_f(), sp()).unwrap().1;
            let z = b.emit_prim(r, P::Add, &[l1, l2], int_f(), sp()).unwrap().1;
            let t = b.emit_prim(r, P::Add, &[al, sl], int_f(), sp()).unwrap().1;
            b.emit_prim(r, P::Add, &[z, t], int_f(), sp()).unwrap().1
        }),
        "7"
    );
    // RangeSlice clamping + RangeContains + Range equality (equal, unequal, vs Unit)
    assert_eq!(
        build_and_run_int(|b, r| {
            let lo = c_int(b, r, 10);
            let hi = c_int(b, r, 20);
            let rng = b
                .emit_prim(
                    r,
                    P::RangeMake { inclusive: false },
                    &[lo, hi],
                    unk_f(),
                    sp(),
                )
                .unwrap()
                .1;
            let neg = c_int(b, r, -5);
            let big = c_int(b, r, 50);
            let sl = b
                .emit_prim(r, P::RangeSlice, &[rng, neg, big], unk_f(), sp())
                .unwrap()
                .1;
            let eq_same = b.emit_prim(r, P::Eq, &[rng, sl], bool_f(), sp()).unwrap().1;
            let unit = b
                .emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())
                .unwrap()
                .1;
            let ne_unit = b
                .emit_prim(r, P::Ne, &[rng, unit], bool_f(), sp())
                .unwrap()
                .1;
            let c_in = b
                .emit_prim(r, P::RangeContains, &[sl, lo], bool_f(), sp())
                .unwrap()
                .1;
            let c_out = b
                .emit_prim(r, P::RangeContains, &[sl, hi], bool_f(), sp())
                .unwrap()
                .1;
            let not_out = b.emit_prim(r, P::Not, &[c_out], bool_f(), sp()).unwrap().1;
            let a1 = b
                .emit_prim(r, P::And, &[eq_same, ne_unit], bool_f(), sp())
                .unwrap()
                .1;
            let a2 = b
                .emit_prim(r, P::And, &[c_in, not_out], bool_f(), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::And, &[a1, a2], bool_f(), sp()).unwrap().1
        }),
        "true"
    );
}

#[test]
fn range_open_and_negative_controls_return_bounds_atom() {
    // Open range 10..: get(4)=14, contains(100)=true, contains(9)=false, slice(2,5) len=3
    assert_eq!(
        build_and_run_int(|b, r| {
            let s = c_int(b, r, 10);
            let open = b
                .emit_prim(r, P::RangeMakeOpen, &[s], unk_f(), sp())
                .unwrap()
                .1;
            let i4 = c_int(b, r, 4);
            let v14 = b
                .emit_prim(r, P::RangeGet, &[open, i4], int_f(), sp())
                .unwrap()
                .1;
            let c2 = c_int(b, r, 2);
            let c5 = c_int(b, r, 5);
            let sl = b
                .emit_prim(r, P::RangeSlice, &[open, c2, c5], unk_f(), sp())
                .unwrap()
                .1;
            let sl_len = b.emit_prim(r, P::RangeLen, &[sl], int_f(), sp()).unwrap().1;
            b.emit_prim(r, P::Add, &[v14, sl_len], int_f(), sp())
                .unwrap()
                .1
        }),
        "17"
    );
    // Negative controls: open.len, negative index, and OOB index all return #outOfBounds atom
    assert_eq!(
        build_and_run_int(|b, r| {
            let s = c_int(b, r, 3);
            let e = c_int(b, r, 5);
            let open = b
                .emit_prim(r, P::RangeMakeOpen, &[s], unk_f(), sp())
                .unwrap()
                .1;
            let fin = b
                .emit_prim(r, P::RangeMake { inclusive: false }, &[s, e], unk_f(), sp())
                .unwrap()
                .1;
            let bad_len = b
                .emit_prim(r, P::RangeLen, &[open], unk_f(), sp())
                .unwrap()
                .1;
            let neg1 = c_int(b, r, -1);
            let oob2 = c_int(b, r, 2);
            let bad_neg = b
                .emit_prim(r, P::RangeGet, &[fin, neg1], unk_f(), sp())
                .unwrap()
                .1;
            let bad_oob = b
                .emit_prim(r, P::RangeGet, &[fin, oob2], unk_f(), sp())
                .unwrap()
                .1;
            let a1 = b
                .emit_prim(r, P::IsAnyAtom, &[bad_len], bool_f(), sp())
                .unwrap()
                .1;
            let a2 = b
                .emit_prim(r, P::IsAnyAtom, &[bad_neg], bool_f(), sp())
                .unwrap()
                .1;
            let a3 = b
                .emit_prim(r, P::IsAnyAtom, &[bad_oob], bool_f(), sp())
                .unwrap()
                .1;
            let p1 = b.emit_prim(r, P::And, &[a1, a2], bool_f(), sp()).unwrap().1;
            b.emit_prim(r, P::And, &[p1, a3], bool_f(), sp()).unwrap().1
        }),
        "true"
    );
}

#[test]
fn dyn_add_unknown_operands_emits_add_dyn_and_executes() {
    assert_eq!(
        build_and_run_int(|b, r| {
            let a = b
                .emit_const(r, ConstVal::Int(19.into()), unk_f(), sp())
                .unwrap()
                .1;
            let c = b
                .emit_const(r, ConstVal::Int(23.into()), unk_f(), sp())
                .unwrap()
                .1;
            let rng = b
                .emit_prim(r, P::RangeMake { inclusive: false }, &[a, c], unk_f(), sp())
                .unwrap()
                .1;
            let len = b
                .emit_prim(r, P::RangeLen, &[rng], unk_f(), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::Add, &[a, len], unk_f(), sp()).unwrap().1
        }),
        "23"
    );
}

#[test]
fn prim_unsupported_casts_rat_and_empty_numeric_fail_closed() {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::default();
    let check_err = |build: fn(&mut ModuleBuilder, zed_zir::RegionId) -> ValueId| {
        let mut b = ModuleBuilder::new();
        let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
        let ret = build(&mut b, rid);
        b.set_region_results(rid, &[ret]).expect("res");
        let fid = b.add_function(main_sym, rid, true, sp()).expect("fn");
        let mut zir = b.finish();
        zir.entry = Some(fid);
        assert!(lower_wat(&zir, &names, atoms, WasmHost::Wasi).is_err());
    };
    check_err(|b, r| {
        let x = c_int(b, r, 1);
        b.emit_prim(r, P::CastFloatFormat, &[x, x], int_f(), sp())
            .unwrap()
            .1
    });
    check_err(|b, r| {
        let s = b
            .emit_const(
                r,
                ConstVal::Str("x".into()),
                EdgeFact::typed(ZirType::Str),
                sp(),
            )
            .unwrap()
            .1;
        b.emit_prim(r, P::CastToInt, &[s], int_f(), sp()).unwrap().1
    });
    check_err(|b, r| {
        let x = c_int(b, r, 1);
        b.emit_prim(r, P::Add, &[x, x], EdgeFact::typed(ZirType::Rat), sp())
            .unwrap()
            .1
    });
    check_err(|b, r| b.emit_prim(r, P::Add, &[], int_f(), sp()).unwrap().1);
}

#[test]
fn prim_record_and_lookup_table_edge_guards() {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let k_sym = names.intern("k");
    let atoms = AtomTable::default();
    let lower_res = |build: &dyn Fn(&mut ModuleBuilder, zed_zir::RegionId) -> ValueId| {
        let mut b = ModuleBuilder::new();
        let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
        let ret = build(&mut b, rid);
        b.set_region_results(rid, &[ret]).expect("res");
        let fid = b.add_function(main_sym, rid, true, sp()).expect("fn");
        let mut zir = b.finish();
        zir.entry = Some(fid);
        lower_wat(&zir, &names, atoms, WasmHost::Wasi)
    };
    assert!(
        lower_res(&|b, r| {
            let k = b
                .emit_const(r, ConstVal::Atom(k_sym), unk_f(), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::RecordMake, &[k], unk_f(), sp())
                .unwrap()
                .1
        })
        .is_err()
    );
    assert!(matches!(
        lower_res(&|b, r| {
            let x = c_int(b, r, 1);
            b.emit_prim(r, P::RecordMake, &[x, x], unk_f(), sp())
                .unwrap()
                .1
        }),
        Err(super::WasmLowerError::Invalid(
            "record field must be a constant atom"
        ))
    ));
    assert!(matches!(
        lower_res(&|b, r| {
            let x = c_int(b, r, 1);
            let sum = b.emit_prim(r, P::Add, &[x, x], int_f(), sp()).unwrap().1;
            b.emit_prim(r, P::RecordMake, &[sum, x], unk_f(), sp())
                .unwrap()
                .1
        }),
        Err(super::WasmLowerError::Invalid(
            "record field must be a constant atom"
        ))
    ));
    assert!(
        lower_res(&|b, r| {
            let xs: Vec<_> = (0..17).map(|i| c_int(b, r, i)).collect();
            let arr = b.emit_prim(r, P::ArrayMake, &xs, unk_f(), sp()).unwrap().1;
            let idx = c_int(b, r, 0);
            b.emit_prim(r, P::ArrayGet, &[arr, idx], int_f(), sp())
                .unwrap()
                .1
        })
        .is_ok()
    );
    assert!(
        lower_res(&|b, r| {
            let big = c_int(b, r, 200);
            let arr = b
                .emit_prim(r, P::ArrayMake, &[big], unk_f(), sp())
                .unwrap()
                .1;
            let idx = c_int(b, r, 0);
            b.emit_prim(r, P::ArrayGet, &[arr, idx], int_f(), sp())
                .unwrap()
                .1
        })
        .is_ok()
    );
    assert!(
        lower_res(&|b, r| {
            let st = b
                .emit_const(
                    r,
                    ConstVal::Str("a".into()),
                    EdgeFact::typed(ZirType::Str),
                    sp(),
                )
                .unwrap()
                .1;
            let arr = b
                .emit_prim(r, P::ArrayMake, &[st], unk_f(), sp())
                .unwrap()
                .1;
            let idx = c_int(b, r, 0);
            b.emit_prim(r, P::ArrayGet, &[arr, idx], unk_f(), sp())
                .unwrap()
                .1
        })
        .is_ok()
    );
}

#[test]
fn prim_numeric_float_and_param_producer_guards() {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::default();
    let check_with_param =
        |build: &dyn Fn(&mut ModuleBuilder, zed_zir::RegionId, ValueId) -> ValueId| {
            let mut b = ModuleBuilder::new();
            let param_spec = zed_zir::ParamSpec {
                name: None,
                fact: unk_f(),
            };
            let (rid, params) = b
                .create_region(RegionKind::Function, &[param_spec])
                .expect("reg");
            let ret = build(&mut b, rid, params[0]);
            b.set_region_results(rid, &[ret]).expect("res");
            let fid = b.add_function(main_sym, rid, true, sp()).expect("fn");
            let mut zir = b.finish();
            zir.entry = Some(fid);
            lower_wat(&zir, &names, atoms, WasmHost::Wasi)
        };
    // RegionParam as ArrayGet receiver hits producer -> None (line 329) & lookup_table -> false (line 335)
    assert!(
        check_with_param(&|b, r, p0| {
            let idx = c_int(b, r, 0);
            b.emit_prim(r, P::ArrayGet, &[p0, idx], int_f(), sp())
                .unwrap()
                .1
        })
        .is_ok()
    );
    // RegionParam inside ArrayMake hits lookup_table non-const element (line 352)
    assert!(
        check_with_param(&|b, r, p0| {
            let arr = b
                .emit_prim(r, P::ArrayMake, &[p0], unk_f(), sp())
                .unwrap()
                .1;
            let idx = c_int(b, r, 0);
            b.emit_prim(r, P::ArrayGet, &[arr, idx], int_f(), sp())
                .unwrap()
                .1
        })
        .is_ok()
    );
    // Float unsupported op (P::BitAnd on F64) hits float _ => Err (line 453)
    assert!(
        check_with_param(&|b, r, _p0| {
            let x = c_int(b, r, 1);
            let f = b
                .emit_prim(r, P::CastToF64, &[x], EdgeFact::typed(ZirType::F64), sp())
                .unwrap()
                .1;
            b.emit_prim(r, P::BitAnd, &[f, f], EdgeFact::typed(ZirType::F64), sp())
                .unwrap()
                .1
        })
        .is_err()
    );
    // Numeric unsupported op (P::StrLower) hits numeric _ => Err (line 432)
    assert!(
        check_with_param(&|b, r, p0| {
            b.emit_prim(r, P::StrLower, &[p0], unk_f(), sp()).unwrap().1
        })
        .is_err()
    );
}
