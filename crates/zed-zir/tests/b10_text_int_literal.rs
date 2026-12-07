//! `#1077` regressions for `PB10 NEW-P1-1`: text codec rejects >4096-digit decimal
//! integer literals and round-trips arbitrarily large integers via linear `#x`/`-#x` hex.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    CodecError, ConstVal, CostHint, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ZirType,
    decode_text, encode_text,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_int_const_module(val: Int) -> Result<(zed_zir::ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let dom = DomainSummary::from_interval(IntInterval::closed(val.neg(), val.clone()));
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(dom);
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(interner.intern("big_int_fn"), &[], true, syn)?;
    let (_, v0) = b.emit_const(r0, ConstVal::Int(val.clone()), int_f, syn)?;
    let rat_val = Rat::new(val, Int::from(3))?;
    let (_, v1) = b.emit_const(
        r0,
        ConstVal::Rat(rat_val),
        EdgeFact::typed(ZirType::Rat),
        syn,
    )?;
    b.set_region_results(r0, &[v0, v1])?;
    Ok((b.finish(), interner))
}

#[test]
fn b10_new_p1_1_huge_int_roundtrips_via_hex_and_overlong_decimal_is_rejected() -> TestRes {
    // 1. Positive & negative huge Int (> 13,600 bits) round-trips via `#x` / `-#x`.
    let big = Int::pow2(20_000).add(&Int::from(0x5a5a));
    let (m_big, interner) = build_int_const_module(big.clone())?;
    let txt = encode_text(&m_big, &interner)?;
    assert!(
        txt.contains("#x"),
        "expected hex encoding for 20000-bit int"
    );
    assert!(
        txt.contains("-#x"),
        "expected negative hex encoding for lower domain bound"
    );

    let mut parse_int = Interner::new();
    let parsed = decode_text(&txt, &mut parse_int)?;
    let reparsed_txt = encode_text(&parsed, &parse_int)?;
    assert_eq!(txt, reparsed_txt, "hex text round-trip must be canonical");

    // 2. Overlong decimal literal (4,097 digits) is rejected cleanly.
    let (m_small, small_int) = build_int_const_module(Int::from(7))?;
    let base_txt = encode_text(&m_small, &small_int)?;
    let digits_4097 = "9".repeat(4097);
    let bad_txt = base_txt.replacen("(int 7)", &format!("(int {digits_4097})"), 1);
    let mut err_int = Interner::new();
    let err = decode_text(&bad_txt, &mut err_int)
        .err()
        .ok_or("expected rejection of 4097-digit decimal integer")?;
    assert!(
        matches!(err, CodecError::Text { .. }),
        "unexpected error for overlong decimal: {err:?}"
    );

    // 3. Invalid hex tokens (`#x`, `-#x`, `#xZZ`) are rejected cleanly.
    for bad_hex in ["#x", "-#x", "#xZZ", "+#x"] {
        let bad = base_txt.replacen("(int 7)", &format!("(int {bad_hex})"), 1);
        let mut bi = Interner::new();
        assert!(
            decode_text(&bad, &mut bi).is_err(),
            "expected invalid hex `{bad_hex}` to be rejected"
        );
    }

    // 4. Explicit `+#x10` hex literal decodes to 16.
    let plus_hex = base_txt.replacen("(int 7)", "(int +#x10)", 1);
    let mut pi = Interner::new();
    let ok_plus = decode_text(&plus_hex, &mut pi)?;
    assert!(encode_text(&ok_plus, &pi)?.contains("(int 16)"));

    // 5. `CostHint::WorkSpan` valid round-trip and invalid bounds rejection.
    let mut ws_int = Interner::new();
    let mut bw = ModuleBuilder::new();
    let (_, rw, _) = bw.begin_function(ws_int.intern("ws_fn"), &[], true, Span::synthetic())?;
    let ws_fact = EdgeFact::typed(ZirType::Int).with_cost(CostHint::WorkSpan {
        work_lb: 10,
        work_ub: 20,
        depth_ub: 15,
        alloc_bytes_ub: 64,
        super_constant: true,
    });
    let (_, vw) = bw.emit_const(rw, ConstVal::Int(Int::from(1)), ws_fact, Span::synthetic())?;
    bw.set_region_results(rw, &[vw])?;
    let ws_txt = encode_text(&bw.finish(), &ws_int)?;
    let mut wdec = Interner::new();
    let ws_round = decode_text(&ws_txt, &mut wdec)?;
    assert_eq!(encode_text(&ws_round, &wdec)?, ws_txt);
    let bad_ws = ws_txt.replacen("(work-span 10 20 15 64 1)", "(work-span 30 20 15 64 1)", 1);
    assert!(decode_text(&bad_ws, &mut Interner::new()).is_err());
    Ok(())
}
