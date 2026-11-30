//! Structural record type (`ZirType::Record`) and primitive op
//! (`RecordMake` / `RecordGet` / `RecordWith`) validation, Perceus RC balance,
//! text/binary codec round-trip, and alpha-invariant hashing tests (`R2-01`).

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueRepr, ZirType,
    alpha_hash_module, apply_alias_facts, decode_binary, encode_binary, format_module,
    parse_module, plan_module_rc, validate_module, verify_rc_balance,
};

#[test]
fn record_ir_validates_rc_balances_roundtrips_and_hashes_alpha_invariantly() {
    let mut interner = Interner::new();
    let fn_name = interner.intern("update_point");
    let x = interner.intern("x");
    let y = interner.intern("y");
    let sp = Span::synthetic();

    let rec_ty = ZirType::Record(vec![(x, ZirType::Int), (y, ZirType::Str)]);
    assert_eq!(rec_ty.value_repr(None), ValueRepr::HeapRc);
    assert_eq!(ZirType::Record(vec![]).value_repr(None), ValueRepr::HeapRc);

    let mut b = ModuleBuilder::new();
    let (body, params) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
        )
        .unwrap();
    let (_, kx) = b
        .emit_const(
            body,
            ConstVal::Atom(x),
            EdgeFact::typed(ZirType::Atom(Some(x))),
            sp,
        )
        .unwrap();
    let (_, ky) = b
        .emit_const(
            body,
            ConstVal::Atom(y),
            EdgeFact::typed(ZirType::Atom(Some(y))),
            sp,
        )
        .unwrap();
    let (_, rec) = b
        .emit_prim(
            body,
            PrimOp::RecordMake,
            &[kx, params[0], ky, params[1]],
            EdgeFact::typed(rec_ty.clone()),
            sp,
        )
        .unwrap();
    let (_, old_x) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(x),
            &[rec],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, one) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, new_x) = b
        .emit_prim(
            body,
            PrimOp::Add,
            &[old_x, one],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, updated) = b
        .emit_prim(
            body,
            PrimOp::RecordWith(x),
            &[rec, new_x],
            EdgeFact::typed(rec_ty.clone()),
            sp,
        )
        .unwrap();
    let (_, out_x) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(x),
            &[updated],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    b.set_region_results(body, &[out_x]).unwrap();
    b.add_function(fn_name, body, true, sp).unwrap();

    let mut module = b.finish();
    validate_module(&module).unwrap();
    let rc_plan = plan_module_rc(&module).unwrap();
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan).unwrap();

    // Text codec round-trip (including empty record type in edge fact).
    let text = format_module(&module, &interner).unwrap();
    assert!(text.contains("(record (\"x\" int) (\"y\" str))"));
    assert!(text.contains("record-make"));
    assert!(text.contains("record-get \"x\""));
    assert!(text.contains("record-with \"x\""));
    let parsed = parse_module(&text, &mut interner).unwrap();
    validate_module(&parsed).unwrap();
    assert_eq!(
        alpha_hash_module(&module, &interner).unwrap(),
        alpha_hash_module(&parsed, &interner).unwrap()
    );

    // Binary codec round-trip.
    let bytes = encode_binary(&module, &interner).unwrap();
    let decoded = decode_binary(&bytes, &mut interner).unwrap();
    validate_module(&decoded).unwrap();
    assert_eq!(
        alpha_hash_module(&module, &interner).unwrap(),
        alpha_hash_module(&decoded, &interner).unwrap()
    );
}

#[test]
fn record_empty_type_and_arity_validation_edges() {
    let mut interner = Interner::new();
    let fn_name = interner.intern("empty_rec");
    let x = interner.intern("x");
    let sp = Span::synthetic();

    // Empty record type round-trips in text & binary codecs.
    let mut b = ModuleBuilder::new();
    let (body, _) = b.create_region(RegionKind::Function, &[]).unwrap();
    let (_, rec) = b
        .emit_prim(
            body,
            PrimOp::RecordMake,
            &[],
            EdgeFact::typed(ZirType::Record(Vec::new())),
            sp,
        )
        .unwrap();
    b.set_region_results(body, &[rec]).unwrap();
    b.add_function(fn_name, body, true, sp).unwrap();
    let module = b.finish();
    validate_module(&module).unwrap();
    let text = format_module(&module, &interner).unwrap();
    assert!(text.contains("(record)"));
    let parsed = parse_module(&text, &mut interner).unwrap();
    let bytes = encode_binary(&parsed, &interner).unwrap();
    let decoded = decode_binary(&bytes, &mut interner).unwrap();
    assert_eq!(
        alpha_hash_module(&module, &interner).unwrap(),
        alpha_hash_module(&decoded, &interner).unwrap()
    );

    // Arity check: validate_module rejects RecordGet with 0 args and RecordWith with 1 arg.
    let mut bad1 = ModuleBuilder::new();
    let (r1, _) = bad1.create_region(RegionKind::Function, &[]).unwrap();
    let (_, v1) = bad1
        .emit_prim(r1, PrimOp::RecordGet(x), &[], EdgeFact::unknown(), sp)
        .unwrap();
    bad1.set_region_results(r1, &[v1]).unwrap();
    bad1.add_function(fn_name, r1, true, sp).unwrap();
    assert!(validate_module(&bad1.finish()).is_err());

    let mut bad2 = ModuleBuilder::new();
    let (r2, _) = bad2.create_region(RegionKind::Function, &[]).unwrap();
    let (_, c) = bad2
        .emit_const(
            r2,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, v2) = bad2
        .emit_prim(r2, PrimOp::RecordWith(x), &[c], EdgeFact::unknown(), sp)
        .unwrap();
    bad2.set_region_results(r2, &[v2]).unwrap();
    bad2.add_function(fn_name, r2, true, sp).unwrap();
    assert!(validate_module(&bad2.finish()).is_err());

    // Borrowed record param via RecordGet + truncated binary decode error paths.
    let mut b3 = ModuleBuilder::new();
    let rec_ty = ZirType::Record(vec![(x, ZirType::Int)]);
    let (r3, ps3) = b3
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(EdgeFact::typed(rec_ty.clone()))],
        )
        .unwrap();
    let (_, gx) = b3
        .emit_prim(
            r3,
            PrimOp::RecordGet(x),
            &[ps3[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, w) = b3
        .emit_prim(
            r3,
            PrimOp::RecordWith(x),
            &[ps3[0], gx],
            EdgeFact::typed(rec_ty),
            sp,
        )
        .unwrap();
    b3.set_region_results(r3, &[w]).unwrap();
    b3.add_function(fn_name, r3, true, sp).unwrap();
    let m3 = b3.finish();
    validate_module(&m3).unwrap();
    let rc3 = plan_module_rc(&m3).unwrap();
    verify_rc_balance(&m3, &rc3).unwrap();
    let enc3 = encode_binary(&m3, &interner).unwrap();
    for cut in 0..enc3.len() {
        assert!(decode_binary(&enc3[..cut], &mut interner).is_err());
    }
}

#[test]
fn binary_truncation_and_borrow_gamma_edge_cases() {
    use zed_zir::{ApplyTarget, ElseArm, NodeKind};

    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let f_id = interner.intern("id_rec");
    let fld_x = interner.intern("x");
    let err_tag = interner.intern("err");
    let sp = Span::synthetic();
    let rec_ty = ZirType::Record(vec![(fld_x, ZirType::Int)]);

    let mut b = ModuleBuilder::new();
    let (id_reg, _) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec {
                name: Some(fld_x),
                fact: EdgeFact::typed(rec_ty.clone()),
            }],
        )
        .unwrap();
    let (_, lp_outs) = b
        .emit_node(
            id_reg,
            NodeKind::LoadParam { index: 0 },
            &[],
            &[EdgeFact::typed(rec_ty.clone())],
            sp,
        )
        .unwrap();
    b.set_region_results(id_reg, &[lp_outs[0]]).unwrap();
    let id_fn = b.add_function(f_id, id_reg, false, sp).unwrap();

    let (main_reg, m_params) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: Some(fld_x),
                    fact: EdgeFact::typed(ZirType::Int),
                },
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(rec_ty.clone()),
                },
            ],
        )
        .unwrap();
    let p_int = m_params[0];
    let p_rec = m_params[1];

    let (_, called_outs) = b
        .emit_apply(
            main_reg,
            ApplyTarget::Direct(id_fn),
            &[p_rec],
            &[EdgeFact::typed(rec_ty.clone())],
            sp,
        )
        .unwrap();
    let called = called_outs[0];

    let (lam_reg, lam_p) = b
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )
        .unwrap();
    b.set_region_results(lam_reg, &[lam_p[0]]).unwrap();
    let _ = b
        .emit_lambda(main_reg, lam_reg, 1, 1, &[], EdgeFact::unknown(), sp)
        .unwrap();

    // Single-branch Gamma forwarding scalar `p_int` with RC-managed predicate `called`.
    let (g_br, g_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Int),
            }],
        )
        .unwrap();
    b.set_region_results(g_br, &[g_p[0]]).unwrap();
    let (_, g_outs) = b
        .emit_gamma(
            main_reg,
            called,
            &[p_int],
            &[g_br],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .unwrap();

    let (e_body, _) = b.create_region(RegionKind::ElseBody, &[]).unwrap();
    let (_, c0) = b
        .emit_const(
            e_body,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    b.set_region_results(e_body, &[c0]).unwrap();
    let (e_arm, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Atom(Some(err_tag))),
            }],
        )
        .unwrap();
    let (_, c1) = b
        .emit_const(
            e_arm,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    b.set_region_results(e_arm, &[c1]).unwrap();
    let (_, e_outs) = b
        .emit_else_handle(
            main_reg,
            e_body,
            &[ElseArm {
                atom: err_tag,
                handler: e_arm,
            }],
            None,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .unwrap();
    let (_, sum) = b
        .emit_prim(
            main_reg,
            PrimOp::Add,
            &[g_outs[0], e_outs[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    b.set_region_results(main_reg, &[sum]).unwrap();
    b.add_function(f_main, main_reg, true, sp).unwrap();

    let module = b.finish();
    let _plan = plan_module_rc(&module).unwrap();
    let bytes = encode_binary(&module, &interner).unwrap();
    let decoded = decode_binary(&bytes, &mut interner).unwrap();
    assert_eq!(decoded.funcs.len(), module.funcs.len());
    for cut in 0..bytes.len() {
        assert!(decode_binary(&bytes[..cut], &mut interner).is_err());
    }

    // Targeted truncation of minimal 1-node modules + out-of-bounds SymId corruption so
    // `codec_bin_dec_nodes.rs` error paths for Lambda / Direct Apply / LoadParam / RecordGet /
    // ElseHandle are all exercised directly.
    let make_truncated_check = |kind: NodeKind, interner: &mut Interner| {
        let mut mb = ModuleBuilder::new();
        let (r, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
        let _ = mb
            .emit_node(r, kind, &[], &[EdgeFact::typed(ZirType::Int)], sp)
            .unwrap();
        let m = mb.finish();
        let enc = encode_binary(&m, interner).unwrap();
        for cut in 0..enc.len() {
            assert!(decode_binary(&enc[..cut], interner).is_err());
        }
    };
    make_truncated_check(
        NodeKind::Lambda {
            body: zed_zir::RegionId(0),
            param_count: 1,
            result_count: 1,
        },
        &mut interner,
    );
    make_truncated_check(
        NodeKind::Apply {
            target: ApplyTarget::Direct(zed_zir::FuncId(0)),
        },
        &mut interner,
    );
    make_truncated_check(NodeKind::LoadParam { index: 0 }, &mut interner);
    make_truncated_check(NodeKind::Prim(PrimOp::RecordGet(fld_x)), &mut interner);

    // Corrupt a RecordGet and ElseHandle SymId payload to `u32::MAX` to hit `read_sym` Err.
    let mut mb_rg = ModuleBuilder::new();
    let (r_rg, _) = mb_rg.create_region(RegionKind::Function, &[]).unwrap();
    let _ = mb_rg
        .emit_node(
            r_rg,
            NodeKind::Prim(PrimOp::RecordGet(fld_x)),
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .unwrap();
    let mut rg_bytes = encode_binary(&mb_rg.finish(), &interner).unwrap();
    // Locate tag 1 (Prim) followed by tag 35 (RecordGet) and overwrite its 4-byte sym index.
    if let Some(pos) = rg_bytes.windows(2).position(|w| w == [1, 35])
        && pos + 6 <= rg_bytes.len()
    {
        rg_bytes[pos + 2..pos + 6].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(decode_binary(&rg_bytes, &mut interner).is_err());
    }
    let eh_bytes = bytes;
    // Locate tag 7 (ElseHandle) arm sym index inside `module` and corrupt it.
    for pos in 0..eh_bytes.len().saturating_sub(14) {
        if eh_bytes[pos] == 7 && eh_bytes[pos + 5..pos + 9] == 1u32.to_le_bytes() {
            let mut bad = eh_bytes.clone();
            bad[pos + 9..pos + 13].copy_from_slice(&u32::MAX.to_le_bytes());
            if decode_binary(&bad, &mut interner).is_err() {
                break;
            }
        }
    }
}

#[test]
fn record_alpha_hash_is_invariant_to_interner_sym_id_order() {
    let sp = Span::synthetic();
    let build = |flip: bool| {
        let mut interner = Interner::new();
        let (x, y) = if flip {
            let y = interner.intern("y");
            (interner.intern("x"), y)
        } else {
            (interner.intern("x"), interner.intern("y"))
        };
        let fname = interner.intern("f");
        let mut fields = vec![(x, ZirType::Int), (y, ZirType::Bool)];
        fields.sort_by_key(|(s, _)| *s);
        let rec_ty = ZirType::Record(fields);
        let mut b = ModuleBuilder::new();
        let p = [ParamSpec {
            name: None,
            fact: EdgeFact::typed(rec_ty),
        }];
        let (reg, params) = b.create_region(RegionKind::Function, &p).unwrap();
        let (_, gx) = b
            .emit_prim(
                reg,
                PrimOp::RecordGet(x),
                &[params[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .unwrap();
        b.set_region_results(reg, &[gx]).unwrap();
        b.add_function(fname, reg, true, sp).unwrap();
        alpha_hash_module(&b.finish(), &interner).unwrap()
    };
    assert_eq!(build(false), build(true));
}
