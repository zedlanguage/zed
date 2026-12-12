//! Rust-to-Zed differential parity for `opt.symbolic` (expand, deriv, simplify, Boolean normal
//! forms, ZIR lift/lower round-trip) plus live `.zed` mutation negative control #2.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, lower_zed_to_zir_wire, wrap_glue};
use helpers::{StagedWorkspace, TestRes};
use zed_num::Int;
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, SymArena, SymCarrier, WorkBudget, anf, cnf,
    collect, derivative, dnf, expand, from_zir_region, nnf, simplify, to_zir_region,
};
use zed_span::Span;
use zed_zir::{DomainSummary, IntInterval, alpha_hash_module};

#[test]
fn symbolic_algebra_bool_zir_parity_and_mutation_negative_control() -> TestRes {
    let mut a = SymArena::new();
    let x = a.var(0, SymCarrier::Int);
    let y = a.var(1, SymCarrier::Int);
    let c0 = a.int(Int::from(0));
    let c1 = a.int(Int::from(1));
    let c2 = a.int(Int::from(2));
    let c3 = a.int(Int::from(3));

    // 1. Expand: (x + 1)^2 - (x^2 + 2*x + 1) -> 0.
    let xp1 = a.add(x, c1);
    let xp1_sq = a.pow(xp1, c2);
    let x_sq = a.pow(x, c2);
    let two_x = a.mul(c2, x);
    let rhs0 = a.add(x_sq, two_x);
    let rhs = a.add(rhs0, c1);
    let diff_zero = a.sub(xp1_sq, rhs);
    let budget = WorkBudget::default();
    let (_, exp_res) = expand(&mut a, diff_zero, AlgebraLaws::StrictIeee, budget)?;
    let exp_fmt = a.format_expr(exp_res.expr);
    let exp_dig = exp_res.trace.final_digest.to_hex();

    // 2. Derivatives: d/dx (x^3 + 2*x*y) and d/dx (x^y) (hits symbolic exponent `v - 1` branch).
    let x3 = a.pow(x, c3);
    let two_xy = a.mul(two_x, y);
    let poly_f = a.add(x3, two_xy);
    let d_poly = derivative(&mut a, poly_f, 0, AlgebraLaws::StrictIeee, budget)?;
    let d_poly_fmt = a.format_expr(d_poly.expr);

    let x_pow_y = a.pow(x, y);
    let d_pow = derivative(&mut a, x_pow_y, 0, AlgebraLaws::StrictIeee, budget)?;
    let d_pow_fmt = a.format_expr(d_pow.expr);
    let d_pow_dig = d_pow.trace.final_digest.to_hex();

    // 3. Simplify: ((x + 0) * 1) + (x - x) -> x, and x / x under x >= 1 -> 1.
    let x_p0 = a.add(x, c0);
    let x_p0_m1 = a.mul(x_p0, c1);
    let x_mx = a.sub(x, x);
    let simp_in = a.add(x_p0_m1, x_mx);
    let mut assum = BinderAssumptions::new();
    let dom_pos = DomainSummary::from_interval(IntInterval::at_least(Int::from(1)));
    assum.push(BinderSpec::new(SymCarrier::Int).with_domain(dom_pos));
    assum.push(BinderSpec::new(SymCarrier::Int));
    let simp1 = simplify(&mut a, simp_in, &assum, AlgebraLaws::StrictIeee, budget)?;
    let simp1_fmt = a.format_expr(simp1.expr);
    let x_div_x = a.div(x, x);
    let simp2 = simplify(&mut a, x_div_x, &assum, AlgebraLaws::StrictIeee, budget)?;
    let simp2_fmt = a.format_expr(simp2.expr);

    // 4. Boolean normal forms on !(b0 && (b1 || !b2)).
    let b0 = a.var(0, SymCarrier::Bool);
    let b1 = a.var(1, SymCarrier::Bool);
    let b2 = a.var(2, SymCarrier::Bool);
    let nb2 = a.not(b2);
    let b1_or_nb2 = a.or(b1, nb2);
    let inner = a.and(b0, b1_or_nb2);
    let bexpr = a.not(inner);
    let mut bassum = BinderAssumptions::new();
    for _ in 0..3 {
        bassum.push(BinderSpec::new(SymCarrier::Bool));
    }
    let r_nnf = nnf(&mut a, bexpr, budget)?;
    let r_dnf = dnf(&mut a, bexpr, &bassum, budget)?;
    let r_cnf = cnf(&mut a, bexpr, &bassum, budget)?;
    let r_anf = anf(&mut a, bexpr, &bassum, budget)?;
    let r_col = collect(&mut a, r_dnf.expr, &bassum, budget)?;
    let b_summary = format!(
        "{}|{}|{}|{}|{}",
        a.format_expr(r_nnf.expr),
        a.format_expr(r_dnf.expr),
        a.format_expr(r_cnf.expr),
        a.format_expr(r_anf.expr),
        a.format_expr(r_col.expr),
    );

    // 5. ZIR lift -> simplify -> lower round-trip.
    let (zir_mod, mut interner, zir_wire) =
        lower_zed_to_zir_wire("/// Pure scalar test.\nf(x: int) -> int = (x + 0) * 1;\n")?;
    let body_reg = zir_mod.funcs.as_slice()[0].body;
    let mut za = SymArena::new();
    let lifted = from_zir_region(&zir_mod, body_reg, &mut za)?;
    let z_simp = simplify(
        &mut za,
        lifted.expr,
        &lifted.assumptions,
        AlgebraLaws::StrictIeee,
        budget,
    )?;
    let fname = interner.intern("f");
    let lowered = to_zir_region(
        &za,
        z_simp.expr,
        &lifted.assumptions,
        fname,
        Span::synthetic(),
    )?;
    let lowered_dig = alpha_hash_module(&lowered, &interner)?.to_hex();

    let expected = format!(
        "{exp_fmt}|{exp_dig}|{d_poly_fmt}|{d_pow_fmt}|{d_pow_dig}|{simp1_fmt}|{simp2_fmt}|{b_summary}|{lowered_dig}"
    );

    let glue = wrap_glue(
        "import intern.interner.{SymId, interner_intern, interner_new};\n\
         import opt.symbolic.{sym_anf, sym_cnf, sym_collect, sym_default_budget, sym_derivative, \
           sym_dnf, sym_expand, sym_format, sym_from_zir_region, sym_new_arena, sym_nnf, \
           sym_simplify, sym_to_zir_region};\n\
         import opt.symbolic.arena.{sym_add, sym_and, sym_div, sym_int, sym_mul, sym_not, sym_or, \
           sym_pow, sym_sub, sym_var};\n\
         import opt.symbolic.assumptions.{binder_assumptions_new, binder_assumptions_push, \
           binder_spec_new, binder_spec_with_domain, iv_at_least, sym_domain_from_interval};\n\
         import opt.symbolic.integral.{integrate_poly_term};\n\
         import opt.symbolic.integral_elem.{classify_elem_integral};\n\
         import opt.symbolic.types.{carrier_bool, carrier_int, laws_strict_ieee};\n\
         import span.types.{span_synthetic};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.hash.{alpha_hash_module};\n\
         import zir.ir.{FuncDef};\n",
        r#"
/// Runs symbolic expand, deriv (including `x^y`), simplify, bool NFs, and ZIR lift/lower round-trip.
probe_symbolic(zir_bytes: [int]) -> Utf8String = {
  a0 = sym_new_arena();
  (a1, x) = sym_var(a0, 0, carrier_int());
  (a2, y) = sym_var(a1, 1, carrier_int());
  (a3, c0) = sym_int(a2, 0);
  (a4, c1) = sym_int(a3, 1);
  (a5, c2) = sym_int(a4, 2);
  (a6, c3) = sym_int(a5, 3);
  (a7, xp1) = sym_add(a6, x, c1);
  (a8, xp1_sq) = sym_pow(a7, xp1, c2);
  (a9, x_sq) = sym_pow(a8, x, c2);
  (a10, two_x) = sym_mul(a9, c2, x);
  (a11, rhs0) = sym_add(a10, x_sq, two_x);
  (a12, rhs) = sym_add(a11, rhs0, c1);
  (a13, diff_zero) = sym_sub(a12, xp1_sq, rhs);
  bgt = sym_default_budget();
  exp_o = sym_expand(a13, diff_zero, laws_strict_ieee(), bgt);
  exp_fmt = sym_format(exp_o.arena, exp_o.result.expr);
  exp_dig = exp_o.result.trace.final_digest.to_hex;

  (a14, x3) = sym_pow(exp_o.arena, x, c3);
  (a15, two_xy) = sym_mul(a14, two_x, y);
  (a16, poly_f) = sym_add(a15, x3, two_xy);
  dp_o = sym_derivative(a16, poly_f, 0, laws_strict_ieee(), bgt);
  d_poly_fmt = sym_format(dp_o.arena, dp_o.result.expr);

  (a17, x_pow_y) = sym_pow(dp_o.arena, x, y);
  dw_o = sym_derivative(a17, x_pow_y, 0, laws_strict_ieee(), bgt);
  d_pow_fmt = sym_format(dw_o.arena, dw_o.result.expr);
  d_pow_dig = dw_o.result.trace.final_digest.to_hex;

  (a18, x_p0) = sym_add(dw_o.arena, x, c0);
  (a19, x_p0_m1) = sym_mul(a18, x_p0, c1);
  (a20, x_mx) = sym_sub(a19, x, x);
  (a21, simp_in) = sym_add(a20, x_p0_m1, x_mx);
  dom_pos = sym_domain_from_interval(iv_at_least(1));
  (as1, _) = binder_assumptions_push(
    binder_assumptions_new(),
    binder_spec_with_domain(binder_spec_new(carrier_int()), dom_pos),
  );
  (as2, _) = binder_assumptions_push(as1, binder_spec_new(carrier_int()));
  s1_o = sym_simplify(a21, simp_in, as2, laws_strict_ieee(), bgt);
  simp1_fmt = sym_format(s1_o.arena, s1_o.result.expr);
  (a22, x_div_x) = sym_div(s1_o.arena, x, x);
  s2_o = sym_simplify(a22, x_div_x, as2, laws_strict_ieee(), bgt);
  simp2_fmt = sym_format(s2_o.arena, s2_o.result.expr);

  (a23, b0) = sym_var(s2_o.arena, 0, carrier_bool());
  (a24, b1) = sym_var(a23, 1, carrier_bool());
  (a25, b2) = sym_var(a24, 2, carrier_bool());
  (a26, nb2) = sym_not(a25, b2);
  (a27, b1_or_nb2) = sym_or(a26, b1, nb2);
  (a28, inner) = sym_and(a27, b0, b1_or_nb2);
  (a29, bexpr) = sym_not(a28, inner);
  (bs1, _) = binder_assumptions_push(binder_assumptions_new(), binder_spec_new(carrier_bool()));
  (bs2, _) = binder_assumptions_push(bs1, binder_spec_new(carrier_bool()));
  (bs3, _) = binder_assumptions_push(bs2, binder_spec_new(carrier_bool()));
  o_nnf = sym_nnf(a29, bexpr, bgt);
  o_dnf = sym_dnf(o_nnf.arena, bexpr, bs3, bgt);
  o_cnf = sym_cnf(o_dnf.arena, bexpr, bs3, bgt);
  o_anf = sym_anf(o_cnf.arena, bexpr, bs3, bgt);
  o_col = sym_collect(o_anf.arena, o_dnf.result.expr, bs3, bgt);
  b_sum = sym_format(o_col.arena, o_nnf.result.expr) ++ "|" ++ sym_format(o_col.arena, o_dnf.result.expr)
    ++ "|" ++ sym_format(o_col.arena, o_cnf.result.expr) ++ "|"
    ++ sym_format(o_col.arena, o_anf.result.expr) ++ "|" ++ sym_format(o_col.arena, o_col.result.expr);

  z_dig = match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "dec_err",
    (it0, zm) -> {
      def_fn = FuncDef(name: SymId(raw: 0), body: 0, exported: false, span: span_synthetic());
      f0 = zm.funcs[0] else #outOfBounds -> def_fn;
      lifted = sym_from_zir_region(zm, f0.body, sym_new_arena());
      if lifted.refusal.tag != 0 { "lift_err" } else {
        zs = sym_simplify(lifted.arena, lifted.bundle.expr, lifted.bundle.assumptions, laws_strict_ieee(), bgt);
        (it1, fname) = interner_intern(it0, "f");
        lo = sym_to_zir_region(zs.arena, zs.result.expr, lifted.bundle.assumptions, fname, span_synthetic());
        if lo.refusal.tag != 0 { "low_err" } else {
          match alpha_hash_module(lo.module, it1) {
            #err(_) -> "hash_err",
            d -> d.to_hex,
          }
        }
      }
    },
  };
  _ = match integrate_poly_term(1, 1, 2, false) {
    #notInCarrier -> 0,
    #notElementary -> 0,
    #outsideFragment(_) -> 0,
    pt -> pt.new_exp,
  };
  _ = match classify_elem_integral(#expLinear(1), true, false) {
    #expScaled(_) -> 1,
    #notInCarrier -> 0,
    #notElementary -> 0,
    #outsideFragment(_) -> 0,
    _ -> 0,
  };
  exp_fmt ++ "|" ++ exp_dig ++ "|" ++ d_poly_fmt ++ "|" ++ d_pow_fmt ++ "|" ++ d_pow_dig ++ "|"
    ++ simp1_fmt ++ "|" ++ simp2_fmt ++ "|" ++ b_sum ++ "|" ++ z_dig
};
"#,
    );

    let oracle = Oracle::compile("sym_eg_symbolic", &glue, &["probe_symbolic"])?;
    assert_eq!(
        oracle.call_str("probe_symbolic", &[bytes_val(&zir_wire)])?,
        expected
    );

    // Live `.zed`-source mutation negative control #2: swap operands of `v - 1` in `symbolic/deriv.zed`.
    let ws_mut = StagedWorkspace::new("sym_deriv_mut")?;
    ws_mut.mutate(
        "symbolic/deriv.zed",
        "(a3, vm1) = sym_sub(a2, v, one_v);",
        "(a3, vm1) = sym_sub(a2, one_v, v);",
    )?;
    let mut_oracle = Oracle::compile_with_ws("sym_deriv_mut", ws_mut, &glue, &["probe_symbolic"])?;
    let mut_out = mut_oracle.call_str("probe_symbolic", &[bytes_val(&zir_wire)])?;
    assert_ne!(
        mut_out, expected,
        "mutation negative control #2 failed: mutated symbolic derivative still matched Rust!"
    );
    Ok(())
}
