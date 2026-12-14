//! Adversarial regression tests for `zed-codegen` bounds elision, DCE, RC, and WASI Wasm.
#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;
use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, analyze_module_opts,
    wasm::{WasmHost, compile_wasm},
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirType, plan_module_rc,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn param_of(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn build_post_test_theta_bounds_module(
    check_next_iv: bool,
) -> Res<(zed_zir::ZirModule, zed_zir::NodeId)> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fid, r, params) = b.begin_function(
        names.intern("scan"),
        &[ParamSpec::typed(Some(names.intern("arr")), arr_ty.clone())],
        true,
        Span::synthetic(),
    )?;
    let arr_p = params[0];
    let c0 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    let len_v = b
        .emit_prim(
            r,
            PrimOp::ArrayLen,
            &[arr_p],
            bounded_int(0, 1000),
            Span::synthetic(),
        )?
        .1;
    let guard = b
        .emit_prim(
            r,
            PrimOp::Lt,
            &[c0, len_v],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;

    // False branch: returns 0
    let (br_f, _) = b.create_region(
        RegionKind::GammaBranch,
        &[
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
            param_of(bounded_int(0, 0)),
        ],
    )?;
    let zf = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[zf])?;

    // True branch: Theta(i = 0, arr, len)
    let (br_t, bt_params) = b.create_region(
        RegionKind::GammaBranch,
        &[
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
            param_of(bounded_int(0, 0)),
        ],
    )?;
    let (_bt_arr, bt_len, bt_z) = (bt_params[0], bt_params[1], bt_params[2]);

    let (body, b_params) = b.create_region(
        RegionKind::ThetaBody,
        &[
            param_of(bounded_int(0, 1000)),
            param_of(EdgeFact::typed(arr_ty.clone())),
            param_of(bounded_int(0, 1000)),
        ],
    )?;
    let (p_i, p_arr, p_len) = (b_params[0], b_params[1], b_params[2]);
    let (get_nid, _got_v) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[p_arr, p_i],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let one = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(1)),
            bounded_int(1, 1),
            Span::synthetic(),
        )?
        .1;
    let next_i = b
        .emit_prim(
            body,
            PrimOp::Add,
            &[p_i, one],
            bounded_int(1, 1001),
            Span::synthetic(),
        )?
        .1;
    let cmp_lhs = if check_next_iv { next_i } else { p_i };
    let cond = b
        .emit_prim(
            body,
            PrimOp::Lt,
            &[cmp_lhs, p_len],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(body, &[cond, next_i, p_arr, p_len])?;

    let (_, theta_outs) = b.emit_theta(
        br_t,
        body,
        &[bt_z, arr_p, bt_len],
        &[
            bounded_int(0, 1001),
            EdgeFact::typed(arr_ty),
            bounded_int(0, 1000),
        ],
        Span::synthetic(),
    )?;
    b.set_region_results(br_t, &[theta_outs[0]])?;

    let (_, g_outs) = b.emit_gamma(
        r,
        guard,
        &[arr_p, len_v, c0],
        &[br_f, br_t],
        &[bounded_int(0, 1001)],
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[g_outs[0]])?;
    b.set_entry(fid);
    Ok((b.finish(), get_nid))
}

#[test]
fn t01_theta_post_test_pre_increment_cond_must_not_elide_bounds() -> Res {
    // Adversarial case: cond tests pre-increment `p_i < len` in a post-test Theta.
    let (bad_mod, bad_get) = build_post_test_theta_bounds_module(false)?;
    let bad_rc = plan_module_rc(&bad_mod)?;
    let bad_opt = analyze_module_opts(&bad_mod, &bad_rc, true);
    assert!(
        !bad_opt.node(bad_get).elide_bounds,
        "post-test Theta with pre-increment condition `i < len` MUST NOT elide bounds checks!"
    );

    // Positive control: cond tests post-increment `next_i < len`, which IS sound to elide!
    let (ok_mod, ok_get) = build_post_test_theta_bounds_module(true)?;
    let ok_rc = plan_module_rc(&ok_mod)?;
    let ok_opt = analyze_module_opts(&ok_mod, &ok_rc, true);
    assert!(
        ok_opt.node(ok_get).elide_bounds,
        "post-test Theta with post-increment condition `next_i < len` SHOULD elide bounds checks"
    );
    Ok(())
}

#[test]
fn t02_cascade_pure_dce_must_not_kill_write_hole_slot_or_its_const_index() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let (fid, r, _) = b.begin_function(names.intern("patch"), &[], true, Span::synthetic())?;
    let cell = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(10)),
            bounded_int(10, 10),
            Span::synthetic(),
        )?
        .1;
    let (idx_nid, idx_v) = b.emit_const(
        r,
        ConstVal::Int(Int::from(1)),
        bounded_int(1, 1),
        Span::synthetic(),
    )?;
    let child = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(42)),
            bounded_int(42, 42),
            Span::synthetic(),
        )?
        .1;
    let (wh_nid, _unit_out) = b.emit_prim(
        r,
        PrimOp::WriteHoleSlot,
        &[cell, idx_v, child],
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[cell])?;
    b.set_entry(fid);
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let opt = analyze_module_opts(&module, &rc, true);
    assert!(
        !opt.node(wh_nid).is_dead,
        "WriteHoleSlot has a side effect and must NEVER be marked is_dead"
    );
    assert!(
        !opt.node(idx_nid).is_dead,
        "Const(slot_idx) consumed by WriteHoleSlot must NEVER be killed by cascade_pure_dce"
    );
    Ok(())
}

#[test]
fn t03_gamma_short_circuit_with_state_output_has_zero_rc_leaks() -> Res {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let err_sym = names.intern("err");
    let io_sym = names.intern("io");
    let sel_ty = ZirType::Unknown;
    let (fid, r, fparams) = b.begin_function(
        names.intern("main"),
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
        true,
        Span::synthetic(),
    )?;

    // Build payloaded heap atom `#err(42)` as Gamma selector!
    let c42 = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(42)),
            bounded_int(42, 42),
            Span::synthetic(),
        )?
        .1;
    let sel = b
        .emit_prim(
            r,
            PrimOp::AtomWrap(err_sym),
            &[c42],
            EdgeFact::typed(sel_ty),
            Span::synthetic(),
        )?
        .1;
    let tok = fparams[0];

    let (br_f, bf_params) = b.create_region(
        RegionKind::GammaBranch,
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
    )?;
    let z0 = b
        .emit_const(
            br_f,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_f, &[z0, bf_params[0]])?;

    let (br_t, bt_params) = b.create_region(
        RegionKind::GammaBranch,
        &[param_of(EdgeFact::typed(ZirType::State(io_sym)))],
    )?;
    let z1 = b
        .emit_const(
            br_t,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Unknown),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(br_t, &[z1, bt_params[0]])?;

    let (_, g_outs) = b.emit_gamma(
        r,
        sel,
        &[tok],
        &[br_f, br_t],
        &[
            EdgeFact::typed(ZirType::Unknown),
            EdgeFact::typed(ZirType::State(io_sym)),
        ],
        Span::synthetic(),
    )?;
    let _ = g_outs[0];
    let done = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            bounded_int(0, 0),
            Span::synthetic(),
        )?
        .1;
    b.set_region_results(r, &[done])?;
    b.set_entry(fid);

    let module = b.finish();
    let atoms = AtomTable::from_interner(&mut names);
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut ctx = RtContext::new(256);
    let arg = zed_rt::OwnedWord::unit();
    let owned = jit.call_by_name_owned(names.intern("main"), &mut ctx, &[&arg])?;
    let word = owned.into_raw_word();
    assert_eq!(word.as_int(), Some(0));
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "Gamma short-circuit with State(UnboxedUnit) output leaked heap atom references!"
    );
    Ok(())
}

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
    Ok(())
}
