//! Targeted replay & codec branch tests covering Gamma/Theta/ElseHandle
//! structural inlining, failure-atom drops, and SROA Gamma/Theta/Direct/Escape
//! edge branches.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    InlineSiteCert, SroaCheckError, SroaFoldedGet, SroaSiteCert, SroaSiteKind, SroaSlotMap,
    build_inline_cert, build_sroa_cert, decode_inline_cert, decode_sroa_cert, encode_inline_cert,
    encode_sroa_cert, verify_sroa_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn sroa_gamma_direct_folded_get_and_region_result_escape_errors() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let px = interner.intern("x");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);

    // Build a Gamma whose branch 0 returns a param (NOT RecordMake) + RecordMake returning as region result.
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (_, kx) = b.emit_const(
        reg,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, ky) = b.emit_const(
        reg,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (mk_nid, rec) = b.emit_prim(
        reg,
        PrimOp::RecordMake,
        &[kx, params[1], ky, params[2]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    let (get_other, _) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fx),
        &[params[1]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;

    let (br0, bp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    b.set_region_results(br0, &[bp0[0]])?;
    let (br1, bp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    b.set_region_results(br1, &[bp1[0]])?;
    let (g_nid, g_out) = b.emit_gamma(
        reg,
        params[0],
        &[params[1]],
        &[br0, br1],
        &[EdgeFact::typed(rec_ty)],
        sp(),
    )?;
    b.set_region_results(reg, &[rec])?;
    let mut before = b.finish();
    before.entry = Some(fid);

    // 1. DirectRecordMake escaping via region results -> EscapingRecordValue.
    let s_esc = SroaSiteCert {
        kind: SroaSiteKind::DirectRecordMake,
        region: reg,
        source_node: mk_nid,
        record_value: rec,
        slots: vec![
            SroaSlotMap {
                field_sym: fx,
                field_index: 0,
                orig_value: params[1],
                scalar_value: params[1],
            },
            SroaSlotMap {
                field_sym: fy,
                field_index: 1,
                orig_value: params[2],
                scalar_value: params[2],
            },
        ],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_esc = build_sroa_cert(&before, &before, vec![s_esc.clone()], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &before, &c_esc, &interner),
        Err(SroaCheckError::EscapingRecordValue { .. })
    ));

    // 2. DirectRecordMake slot count mismatch -> FieldIndexOrSymbolMismatch.
    let mut s_cnt = s_esc.clone();
    s_cnt.slots.pop();
    let c_cnt = build_sroa_cert(&before, &before, vec![s_cnt], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &before, &c_cnt, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    // 3. FoldedGet on RecordGet with different input -> FoldedGetMismatch.
    let mut before_no_esc = before.clone();
    if let Some(r) = before_no_esc.regions.get_mut(reg) {
        r.results = vec![params[1]];
    }
    let mut s_fg = s_esc;
    s_fg.folded_gets.push(SroaFoldedGet {
        get_node: get_other,
        folded_value: params[1],
        slot_index: 0,
    });
    let c_fg = build_sroa_cert(&before_no_esc, &before_no_esc, vec![s_fg], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before_no_esc, &before_no_esc, &c_fg, &interner),
        Err(SroaCheckError::FoldedGetMismatch { .. })
    ));

    // 4. GammaRecordSplit whose branch result is RegionParam (not RecordMake) -> SourceKindMismatch.
    let s_g = SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region: reg,
        source_node: g_nid,
        record_value: g_out[0],
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: params[1],
            scalar_value: params[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_g = build_sroa_cert(&before, &before, vec![s_g], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&before, &before, &c_g, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    // 5. Two-site codec truncation sweep covering both Some/None and multi-element lists.
    let empty = ZirModule::new();
    let i_sites = vec![
        InlineSiteCert {
            caller_func: FuncId(0),
            callee_func: FuncId(1),
            call_node: NodeId(0),
            caller_region: RegionId(0),
            caller_cryptosafe: true,
            callee_cryptosafe: false,
            caller_fuel: Some(10),
            callee_fuel: None,
            callee_noinline: true,
            arg_values: vec![ValueId(0), ValueId(1)],
            return_values: vec![ValueId(2), ValueId(3)],
            spliced_nodes: vec![NodeId(1), NodeId(2)],
            value_map: vec![(ValueId(0), ValueId(1)), (ValueId(2), ValueId(3))],
            region_map: vec![(RegionId(0), RegionId(1)), (RegionId(2), RegionId(3))],
            preserved_failure_atoms: vec![fx, fy],
        },
        InlineSiteCert {
            caller_func: FuncId(2),
            callee_func: FuncId(3),
            call_node: NodeId(3),
            caller_region: RegionId(1),
            caller_cryptosafe: false,
            callee_cryptosafe: true,
            caller_fuel: None,
            callee_fuel: Some(99),
            callee_noinline: false,
            arg_values: vec![],
            return_values: vec![],
            spliced_nodes: vec![],
            value_map: vec![],
            region_map: vec![],
            preserved_failure_atoms: vec![],
        },
    ];
    let ic = build_inline_cert(&empty, &empty, i_sites, &interner)?;
    let ib = encode_inline_cert(&ic);
    assert_eq!(decode_inline_cert(&ib)?, ic);
    for l in 0..ib.len() {
        assert!(decode_inline_cert(&ib[..l]).is_err());
    }

    let sc = build_sroa_cert(
        &empty,
        &empty,
        vec![SroaSiteCert {
            kind: SroaSiteKind::DirectRecordMake,
            region: RegionId(0),
            source_node: NodeId(0),
            record_value: ValueId(0),
            slots: vec![
                SroaSlotMap {
                    field_sym: fx,
                    field_index: 0,
                    orig_value: ValueId(0),
                    scalar_value: ValueId(1),
                },
                SroaSlotMap {
                    field_sym: fy,
                    field_index: 1,
                    orig_value: ValueId(2),
                    scalar_value: ValueId(3),
                },
            ],
            folded_gets: vec![
                SroaFoldedGet {
                    get_node: NodeId(1),
                    folded_value: ValueId(1),
                    slot_index: 0,
                },
                SroaFoldedGet {
                    get_node: NodeId(2),
                    folded_value: ValueId(3),
                    slot_index: 1,
                },
            ],
            preserved_failure_atoms: vec![fx, fy],
        }],
        &interner,
    )?;
    let sb = encode_sroa_cert(&sc);
    assert_eq!(decode_sroa_cert(&sb)?, sc);
    for l in 0..sb.len() {
        assert!(decode_sroa_cert(&sb[..l]).is_err());
    }
    Ok(())
}
