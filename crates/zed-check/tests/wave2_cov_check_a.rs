//! Wave 2 upper-crate coverage suite A for `zed-check`:
//! AD wiring (`ad/wire_post.rs`, `ad/wire_rules.rs`, `ad/wire.rs`, `ad/check.rs`,
//! `ad/tangent.rs`, `elab/lower_ad_fin.rs`, `elab/lower_ad.rs`), tensor & linalg
//! (`tensor/ast_bridge.rs`, `elab/lower_linalg.rs`, `linalg/ast_enter.rs`), and
//! ZIR-to-kernel oracle (`elab/zir_to_kernel.rs`, `elab/zir_to_kernel_ops.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::ad::wire::AdSurfaceKind;
use zed_check::elab::{elaborate_unit_checked, zir_module_to_kernel_oracle};
use zed_check::facet_wire::check_typed_unit_facets;
use zed_check::{
    ExternalEffects, JvpCheckRequest, check_jvp_call, check_unit, classify_differentiability,
    standard_prelude_with_collections, tangent_space_type,
};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::TypeArena;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, WorkQuantum, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> Result<(zed_check::TypedUnit, usize), Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    check_typed_unit_facets(
        &mut typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
    );
    let errs = typed.diags.error_count();
    Ok((typed, errs))
}

fn check_and_elab(src: &str) -> Result<zed_check::elab::ElaboratedUnit, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    check_typed_unit_facets(
        &mut typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
    );
    assert_eq!(
        typed.diags.error_count(),
        0,
        "unexpected type errors in:\n{src}\ndiags: {:?}",
        typed.diags.as_slice()
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok(elab)
}

#[test]
fn ad_wire_rules_wire_and_post_cover_all_diagnostics_units_shapes_and_layouts() -> TestRes {
    // 1. All error branches in `ad/wire.rs` & `ad/wire_rules.rs`:
    let err_cases = [
        // Missing target function for all 5 AD families (`kind.name()` + arity error)
        "main() -> f64 = jvp();",
        "main() -> f64 = vjp();",
        "main() -> f64 = grad();",
        "main() -> f64 = hvp();",
        "main() -> f64 = diff();",
        "main() -> f64 = simplify();",
        "main() -> f64 = expand();",
        // Non-callable target & non-function expression target
        "main() -> f64 = jvp(42, 1.0, 1.0);",
        "main() -> f64 = vjp(42, 1.0, 1.0);",
        "main() -> f64 = grad(42, 1.0);",
        "main() -> f64 = hvp(42, 1.0, 1.0);",
        "main() -> f64 = diff(42, 1.0);",
        "main() -> f64 { n = 42; jvp(n, 1.0, 1.0) }",
        "main() -> f64 = jvp(1 + 2, 1.0, 1.0);",
        // `jvp`: arity mismatch, tangent mismatch, non-diff param/ret, checkpoints: 0
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = jvp(f, 1.0);",
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = jvp(f, 1.0, \"bad\");",
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = jvp(f, \"bad\", 1.0);",
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = jvp(f, 1.0, 1.0, checkpoints: 0);",
        // `vjp`: arity mismatch, cotangent mismatch, curried, partial, 0-param, non-diff param/ret
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = vjp(f, 1.0, 2.0, 3.0);",
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = vjp(f, 1.0, \"bad\");",
        "f(x: f64) -> f64 = x * x; main() -> (f64, f64) = vjp(f, \"bad\", 1.0);",
        "f(x: any) -> f64 = 1.0; main() -> f64 { g = vjp(f); 0.0 }",
        "f(x: f64) -> any = x; main() -> f64 { g = vjp(f); 0.0 }",
        // `grad`: non-scalar return, arity mismatch, non-diff param
        "f(x: f64) -> [f64] = [x]; main() -> f64 = grad(f, 1.0);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = grad(f, 1.0, 2.0);",
        "f(x: any) -> f64 = 1.0; main() -> f64 = grad(f);",
        // `hvp`: non-scalar return, non-diff param, arity mismatch, tangent mismatch
        "f(x: f64) -> [f64] = [x]; main() -> f64 = hvp(f, 1.0, 1.0);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = hvp(f, 1.0);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = hvp(f, 1.0, \"bad\");",
        "f(x: any) -> f64 = 1.0; main() -> f64 { g = hvp(f); 0.0 }",
        // `diff` / `simplify` / `expand`: axis out of bounds, arity mismatch
        "f(x: f64) -> f64 = x * x; main() -> f64 = diff(f, 1.0, axis: 3);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = diff(f, 1.0, 2.0);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = simplify(f, 1.0, 2.0);",
        "f(x: f64) -> f64 = x * x; main() -> f64 = expand(f, 1.0, 2.0);",
    ];
    for src in err_cases {
        let (_, errs) = check_src(src)?;
        assert!(errs > 0, "expected error for:\n{src}");
    }

    // 2. Valid surface forms covering `vjp(f)` curried, `hvp(f)` curried, `f::zir`,
    //    `diff(f)` curried, `diff(f::zir, x)`, labeled non-option args, bad option values,
    //    `kinks: #fail`, 0-param `vjp`/`grad`, kinked `vjp`, units & shape checking!
    assert!(AdSurfaceKind::SymDiff.is_symbolic());
    assert!(AdSurfaceKind::SymSimplify.is_symbolic());
    assert!(AdSurfaceKind::SymExpand.is_symbolic());
    assert!(!AdSurfaceKind::Jvp.is_symbolic());
    let ok_forms = r#"
poly(x: f64) -> f64 = x * x + 1.0;
const_f() -> f64 = 3.0;
kink_f(x: f64) -> f64 = abs(x);
main() -> f64 {
    vj_cur = vjp(poly);
    hv_cur = hvp(poly);
    df_cur = diff(poly);
    dz = diff(poly::zir, 2.0);
    jz = jvp(poly::zir, 2.0, 1.0);
    j_lbl = jvp(poly, 2.0, v: 1.0);
    j_pun = jvp(poly, 2.0, x:);
    j_badopt = jvp(poly, 2.0, 1.0, laws: 1, kinks: 1, axis: "x", steps: "x");
    j_kfail = jvp(kink_f, 0.0, 1.0, kinks: #fail);
    v0 = vjp(const_f, 1.0);
    vk = vjp(kink_f, 0.0, 1.0);
    r1 = vj_cur(2.0, 1.0);
    r2 = hv_cur(2.0, 1.0);
    r3 = df_cur(2.0);
    dz + jz[1] + j_lbl[1] + j_badopt[1] + v0[0] + r1[1] + r2 + r3 + (match vk { (v, _) -> v, _ -> 0.0 }) + (match j_kfail { (v, _) -> v, _ -> 0.0 })
}
"#;
    let _ = check_src(ok_forms)?;

    // Also cover `ad/wire.rs:329` (`resolve_ad_target` fallback when `expr_types` has no entry) & unresolved target:
    let ad_unres_src = r#"
ov_ad(x: f64) -> f64 = x * x;
ov_ad(x: int) -> int = x;
main() -> f64 {
    _a = grad(no_such_fn, 1.0);
    _b = grad(ov_ad, 1.0);
    0.0
}
"#;
    let _ = check_src(ad_unres_src)?;

    // Also cover `ad/wire_rules.rs` `kinks: #fail` union return in elaboration & `non-diff` in `check_jvp`:
    let kfail_elab = r#"
kink_g(x: f64) -> f64 = abs(x);
main() -> f64 | #notDifferentiable {
    j1 = jvp(kink_g, 2.0, 1.0, kinks: #fail);
    j1[1]
}
"#;
    let _ = check_and_elab(kfail_elab)?;

    // 3. `ad/wire_post.rs`: `harvest_linalg_shapes`, `harvest_linalg_layouts`,
    //    and `check_plan_units_and_shapes` (units match + mismatch + lambda + shapes match + mismatch)!
    let units_and_shapes_err = r#"
move_m(x: f64 with units("m")) -> f64 with units("m") = x * 2.0;
other_f(x: f64 with taint(#public)) -> f64 = x;
arr_dyn(v: [f64]) -> f64 = v[0];
arr_f(v: f64[2]) -> f64 = v[0] + v[1];
arr_sh(v: [f64; 2]) -> f64 = v[0] + v[1];
main(a: f64 with units("m"), bad_dt: f64 with units("s"), v: f64[2], vs: [f64; 2]) -> f64 {
    u_bad = jvp(move_m, a, bad_dt);
    u_lit = jvp(move_m, 2.0, 1.0 with units("s"));
    u_cur = jvp(move_m);
    u_oth = jvp(other_f, 1.0, 1.0);
    u_grd = grad(other_f, 1.0);
    u_lam = jvp((x: f64) -> x * 2.0, 2.0 with units("m"), 1.0 with units("s"));
    s_dyn = jvp(arr_dyn, [1.0, 2.0], [1.0, 2.0, 3.0]);
    s_bad = jvp(arr_f, v, [1.0, 2.0, 3.0]);
    s_lit = jvp(arr_sh, [1.0, 2.0], [1.0, 2.0, 3.0]);
    s_ok = jvp(arr_sh, vs, [1.0, 2.0]);
    u_wf = jvp(move_m, (a with units("m")), a);
    u_bad[1] + u_lit[1] + u_cur(a, a)[1] + u_oth[1] + u_grd + u_lam[1] + s_dyn[1] + s_bad[1] + s_lit[1] + s_ok[1] + u_wf[1]
}
"#;
    let (_, u_errs) = check_src(units_and_shapes_err)?;
    assert!(u_errs > 0, "expected unit/shape mismatch diagnostics");

    // Static 2D matmul shapes + 1D rank!=2 + mismatched k + layout facets (2D & 3D, direct & WithFacet)!
    let linalg_post_src = r#"
type MatA = [f64; r: 2, c: 3] with layout(r, c);
type MatB = [f64; r: 3, c: 4] with layout(r, c);
type Ten3 = [f64; d0: 2, d1: 2, d2: 2] with layout(d0, d1, d2);
@pure
use_shapes(
    a: [f64; 2, 3],
    b: [f64; 3, 4],
    c: [f64; 5, 4],
    v: [f64; 2],
    a_lay: [f64; r: 2, c: 3] with layout(r, c),
    b_lay: [f64; r: 3, c: 4] with layout(r, c),
    t3: [f64; d0: 2, d1: 2, d2: 2] with layout(d0, d1, d2)
) -> f64 {
    m1 = matmul(a, b);
    m2 = matmul(a, c);
    m3 = matmul(v, v);
    m4 = matmul(a_lay, b_lay);
    m5 = matmul(a_lay, b);
    m5b = matmul((a_lay with units("m")), b);
    m6 = matmul((a with layout(((2, 3), (3, 1)))), b);
    m7 = matmul(t3, t3);
    mp = { 1 -> 2, 3 -> 4 };
    _rm = mp as k -> val into (k + 1) -> (val + 1);
    _vl = v.len();
    d1 = dot(v, v);
    d1
}
"#;
    let _ = check_src(linalg_post_src)?;
    // 5. `ad/wire_post.rs`: layout type alias (`find_type_layout`), impure inline lambda,
    //    nested AD (`jvp(grad(f_sq), ...)`), mismatched primal/tangent shape (`E_AD_SHAPE_MISMATCH`),
    //    symbolic matmul & array dims, and non-Name `matmul` arg (`find_expr_layout` None).
    let ad_post_extra = r#"
type MatLay = [f64; r: 2, c: 3] with layout(r, c);
f_sq(x: f64) -> f64 = x * x;
f_sh(x: f64[2]) -> f64 = 0.0;
main(a: MatLay, b: [f64; 3, 4], s1: [f64; n, 3], s2: [f64; 3, m]) -> f64 {
    _m = matmul(a, b);
    _m_sym = matmul(s1, s2);
    _m_lit = matmul([1.0], [2.0]);
    _imp = jvp((x: f64) -> { print("io"); x * x }, 2.0, 1.0);
    _nest = jvp(grad(f_sq), 2.0, 1.0);
    _sh = jvp(f_sh, [1.0, 2.0], [1.0, 2.0, 3.0]);
    0.0
}
"#;
    let (_, extra_errs) = check_src(ad_post_extra)?;
    assert!(extra_errs >= 2);
    // Clean zero-layout unit with shape mismatch (`E_AD_SHAPE_MISMATCH`), symbolic array dim, and `grad`.
    let ad_post_shape =
        "f(x: f64[2]) -> f64 = 0.0;\nmain() -> (f64, f64) = jvp(f, [1.0, 2.0], [1.0, 2.0, 3.0]);\n";
    let (_, sh_errs) = check_src(ad_post_shape)?;
    assert!(sh_errs >= 1);
    let ad_post_clean = r#"
f_sq(x: f64) -> f64 = x * x;
f_sym(x: f64[n]) -> f64 = 0.0;
main(a: f64[n], b: f64[n]) -> f64 {
    _sy = jvp(f_sym, a, b);
    _gr = grad(f_sq, 2.0);
    0.0
}
"#;
    let _ = check_src(ad_post_clean)?;
    Ok(())
}

#[test]
fn ad_check_and_tangent_cover_fixed_array_maps_and_elaboration_variants() -> TestRes {
    // 1. Direct `ad/check.rs` + `ad/tangent.rs` coverage for `TypeNode::Map` with fixed-size domain (`guarantee == permission`)!
    let mut arena = TypeArena::new();
    let arr3_f64 = arena.array_exact_len(arena.f64_ty, 3);
    let arr4_f64 = arena.array_exact_len(arena.f64_ty, 4);
    let map_dyn = arena.map(arena.int_ty, arena.f64_ty);
    let map_str = arena.bounded_morphism(arena.str_ty, arena.str_ty, arena.f64_ty, true);
    let idx3 = arena.int_interval(zed_domains::Interval::closed(
        zed_domains::Bound::Finite(Int::from(0)),
        zed_domains::Bound::Finite(Int::from(2)),
    ));
    let map_fixed3 = arena.bounded_morphism(idx3, idx3, arena.f64_ty, true);
    let idx4 = arena.int_interval(zed_domains::Interval::closed(
        zed_domains::Bound::Finite(Int::from(0)),
        zed_domains::Bound::Finite(Int::from(3)),
    ));
    let map_fixed4 = arena.bounded_morphism(idx4, idx4, arena.f64_ty, true);

    let _ = classify_differentiability(&mut arena, arr3_f64);
    let _ = classify_differentiability(&mut arena, map_dyn);
    let _ = classify_differentiability(&mut arena, map_fixed3);
    let t_arr3 = tangent_space_type(&mut arena, arr3_f64)?;
    let _ = tangent_space_type(&mut arena, map_fixed3);
    assert!(tangent_space_type(&mut arena, map_str).is_err());

    let interner = Interner::new();
    let fn_arr3 = arena.func([arr3_f64], arena.f64_ty);
    let p_arr3 = [arr3_f64];
    let t_arr3_s = [t_arr3];
    let p_arr4 = [arr4_f64];
    let p_mstr = [map_str];
    let p_mf3 = [map_fixed3];
    let p_mf4 = [map_fixed4];
    let mut ok_req =
        JvpCheckRequest::curried(fn_arr3, ExternalEffects::default(), Span::synthetic());
    ok_req.primal_arg_tys = Some(&p_arr3);
    ok_req.tangent_arg_tys = Some(&t_arr3_s);
    assert!(check_jvp_call(&mut arena, &ok_req, &interner).is_ok());

    let mut bad_shape_req =
        JvpCheckRequest::curried(fn_arr3, ExternalEffects::default(), Span::synthetic());
    bad_shape_req.primal_arg_tys = Some(&p_arr3);
    bad_shape_req.tangent_arg_tys = Some(&p_arr4);
    assert!(check_jvp_call(&mut arena, &bad_shape_req, &interner).is_err());

    // Fixed-domain Map (`guarantee == permission`, Int interval) hits `ad/check.rs:251-261` & `223`!
    let fn_mf3 = arena.func([map_fixed3], arena.f64_ty);
    let mut mf_ok = JvpCheckRequest::curried(fn_mf3, ExternalEffects::default(), Span::synthetic());
    mf_ok.primal_arg_tys = Some(&p_mf3);
    mf_ok.tangent_arg_tys = Some(&p_mf3);
    let _ = check_jvp_call(&mut arena, &mf_ok, &interner);
    let mut mf_bad =
        JvpCheckRequest::curried(fn_mf3, ExternalEffects::default(), Span::synthetic());
    mf_bad.primal_arg_tys = Some(&p_mf3);
    mf_bad.tangent_arg_tys = Some(&p_mf4);
    let _ = check_jvp_call(&mut arena, &mf_bad, &interner);

    // Also test non-fixed Map key (non-Int guarantee) in `extract_fixed_array_shape`:
    let fn_map_str = arena.func([map_str], arena.f64_ty);
    let mut map_str_req =
        JvpCheckRequest::curried(fn_map_str, ExternalEffects::default(), Span::synthetic());
    map_str_req.primal_arg_tys = Some(&p_mstr);
    map_str_req.tangent_arg_tys = Some(&p_mstr);
    let _ = check_jvp_call(&mut arena, &map_str_req, &interner);

    // 2. `elab/lower_ad.rs` & `elab/lower_ad_fin.rs`:
    //    - `JvpMode::Reals` on eager `jvp`, repeated cached AD helper reuse,
    //    - inline lambda AD callee, 0-param `vjp`, kinked `vjp` with union atom,
    //    - `f32`, `rat`, `int`, `bool`, `#tag`, `()` zero-tangent carriers!
    let elab_ad_src = r#"
sq_f64(x: f64) -> f64 = x * x;
sq_f32(x: f32) -> f32 = x * x;
sq_rat(x: rat) -> rat = x * x;
const_f() -> f64 = 7.0;
kink_f(x: f64) -> f64 = abs(x);
kink_2(x: f64, y: f64) -> f64 = abs(x) + y * y;
disc_i(x: f64) -> int = 1;
disc_b(x: f64) -> bool = true;
disc_a(x: f64) -> #ok = #ok;
mix_disc(x: f64, n: int, b: bool, a: #ok, u: ()) -> f64 = if b { x * x } else { x + 1.0 };

main(r0: rat, dr0: rat) -> f64 | #notDifferentiable {
    j1 = jvp(sq_f64, 2.0, 1.0, laws: #reals);
    j2 = jvp(sq_f64, 3.0, 1.0, laws: #reals);
    j_lam = jvp((x: f64) -> x * x + x, 2.0, 1.0);
    j_f32 = jvp(sq_f32, f32(2.0), f32(1.0));
    j_rat = jvp(sq_rat, r0, dr0);
    j_di = jvp(disc_i, 1.0, 1.0);
    j_db = jvp(disc_b, 1.0, 1.0);
    j_da = jvp(disc_a, 1.0, 1.0);
    v_f32_1 = vjp(sq_f32, f32(2.0), f32(1.0));
    v_f32_2 = vjp(sq_f32, f32(3.0), f32(1.0));
    v_rat = vjp(sq_rat, r0, dr0);
    v0 = vjp(const_f, 1.0);
    vk = vjp(kink_f, 2.0, 1.0);
    gk2 = grad(kink_2, 2.0, 3.0);
    vm = vjp(mix_disc, 2.0, 1, true, #ok, (), 1.0);
    gm = grad(mix_disc, 2.0, 1, true, #ok, ());
    mm_f32_a = min(f32(1.0), f32(2.0));
    mm_f32_b = min(f32(3.0), f32(2.0));
    mm_rat = min(r0, dr0);
    _keep = (j_di, j_db, j_da, gk2, mm_f32_a, mm_f32_b, mm_rat);
    j1[1] + j2[1] + j_lam[1] + f64(j_f32[1]) + f64(j_rat[1]) + f64(v_f32_1[1]) + f64(v_f32_2[1]) + f64(v_rat[1]) + v0[0] + vm[0] + gm[0] + (match vk { (v, _) -> v, _ -> 0.0 })
}
"#;
    let elab = check_and_elab(elab_ad_src)?;
    assert!(!elab.module.ad_sites.is_empty());
    Ok(())
}

#[test]
fn linalg_and_tensor_ast_bridge_cover_all_ops_caching_and_expr_forms() -> TestRes {
    // 1. Check & elaborate stubbed linalg ops with `trusted_prelude_start = Some(0)` and `linalg_atoms = None`
    //    so `elab/lower_linalg.rs`, `tensor/ast_bridge.rs`, `linalg/ast_enter.rs`, and `ad/wire_post.rs` all fire!
    let elab_src = r#"
matmul(a: [[f64]], b: [[f64]]) -> [[f64]] = a;
matmul(a: { alg_tag: #diagonal, diag: [f64] }, b: [[f64]]) -> [[f64]] = b;
matmul(a: { alg_tag: #bogus }, b: [[f64]]) -> [[f64]] = b;
matmul(a: int, b: [[f64]]) -> [[f64]] = b;
batched_matmul(a: [[[f64]]], b: [[[f64]]]) -> [[[f64]]] = a;
matvec(a: [[f64]], v: [f64]) -> [f64] = v;
dot(a: [f64], b: [f64]) -> f64 = 0.0;
outer(a: [f64], b: [f64]) -> [[f64]] = [a];
cross3(a: [f64], b: [f64]) -> [f64] = a;
cross7(a: [f64], b: [f64]) -> [f64] = a;
solve(a: [[f64]], b: [f64]) -> [f64] = b;
inv(a: [[f64]]) -> [[f64]] = a;

main() -> int {
    a = [[2.0, 0.0], [0.0, 2.0]];
    v = [1.0, 2.0];
    v3 = [1.0, 0.0, 0.0];
    v7 = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    bat = [a];
    dg = ({ alg_tag: #diagonal, diag: v });
    nt = ({ alg_tag: #bogus });
    m1 = matmul(a, a);
    m1b = matmul(a, a);
    m2 = matmul(dg, a);
    m3 = matmul(nt, a);
    m4 = matmul(1, a);
    bm = batched_matmul(bat, bat);
    bm2 = batched_matmul(bat, bat);
    mv = matvec(a, v);
    mv2 = matvec(a, v);
    _d = dot(v, v);
    _d2 = dot(v, v);
    o1 = outer(v, v);
    o2 = outer(v, v);
    c3 = cross3(v3, v3);
    c3b = cross3(v3, v3);
    c7 = cross7(v7, v7);
    c7b = cross7(v7, v7);
    s1 = solve(a, v);
    s2 = solve(a, v);
    i1 = inv(a);
    i2 = inv(a);
    mp = { 1 -> 2, 3 -> 4 };
    rm = mp as k -> val into (k + 1) -> (val + 1);
    rm.len() + m1.len() + m1b.len() + m2.len() + m3.len() + m4.len() + bm.len() + bm2.len() + mv.len() + mv2.len() + o1.len() + o2.len() + c3.len() + c3b.len() + c7.len() + c7b.len() + s1.len() + s2.len() + i1.len() + i2.len()
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), elab_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(elab_src),
    );
    assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(!elab.module.funcs.is_empty());

    // Mark stubbed prelude linalg decls as trusted with `linalg_atoms = None` via `TypeEnv::intrinsic_config`
    // -> hits `lower_linalg.rs:32,58-63,84,95,99,117-154`!
    let trusted_linalg_src = r#"
early_fn(x: int) -> int = x;
struct Diag { alg_tag: #diagonal, v: [f64] }
struct Up { alg_tag: #upperTriangular, v: [f64] }
struct Lo { alg_tag: #lowerTriangular, v: [f64] }
struct Sym { alg_tag: #symmetric, v: [f64] }
struct BadTag { alg_tag: #other, v: [f64] }
matmul(a: [[f64]], b: [[f64]]) -> [[f64]] = a;
batched_matmul(a: [[[f64]]], b: [[[f64]]]) -> [[[f64]]] = a;
matmul(a: Diag, b: [[f64]]) -> [[f64]] = b;
matmul(a: Up, b: [[f64]]) -> [[f64]] = b;
matmul(a: Lo, b: [[f64]]) -> [[f64]] = b;
matmul(a: Sym, b: [[f64]]) -> [[f64]] = b;
matmul(a: BadTag, b: [[f64]]) -> [[f64]] = b;
matmul(a: int, b: [[f64]]) -> [[f64]] = b;
matvec(a: [[f64]], b: [f64]) -> [f64] = b;
matvec(a: Diag, b: [f64]) -> [f64] = b;
dot(a: [f64], b: [f64]) -> f64 = 0.0;
outer(a: [f64], b: [f64]) -> [[f64]] = [[0.0]];
cross3(a: [f64], b: [f64]) -> [f64] = a;
cross7(a: [f64], b: [f64]) -> [f64] = a;
solve(a: [[f64]], b: [f64]) -> [f64] = b;
inv(a: [[f64]]) -> [[f64]] = a;
"#;
    {
        let mut i2 = Interner::new();
        let p2 = parse_module(FileId(0), trusted_linalg_src, &mut i2);
        assert!(p2.errors.is_empty(), "{:?}", p2.errors);
        let pre2 = standard_prelude_with_collections(&mut i2);
        let r2 = resolve_unit(&p2.arena, &p2.top_decls, &i2, &pre2);
        let t2 = check_unit(
            &p2.arena,
            &p2.top_decls,
            &r2,
            &mut i2,
            Some(trusted_linalg_src),
        );
        assert_eq!(t2.diags.error_count(), 0, "{:?}", t2.diags.as_slice());
        let mut env = zed_check::env::TypeEnv::new(&r2, &mut i2);
        env.arena = t2.arena.clone();
        env.def_types = t2.def_types.clone();
        env.expr_types = t2.expr_types.clone();
        env.selected_calls = t2.selected_calls.clone();
        env.struct_defs = t2.structs.clone();
        env.intrinsic_config.trusted_prelude_start = Some(30);
        let trusted_t2 = env.into_typed_unit();
        let elab2 = elaborate_unit_checked(&p2.arena, &p2.top_decls, &r2, &trusted_t2, &i2)?;
        assert!(!elab2.module.funcs.is_empty());
    }
    // Separate trusted unit with record missing `alg_tag` -> hits `lower_linalg.rs:99` cleanly!
    {
        let notag_src = "struct NoTag { v: [f64] }\nmatmul(a: NoTag, b: [[f64]]) -> [[f64]] = b;\n";
        let mut i3 = Interner::new();
        let p3 = parse_module(FileId(0), notag_src, &mut i3);
        let pre3 = standard_prelude_with_collections(&mut i3);
        let r3 = resolve_unit(&p3.arena, &p3.top_decls, &i3, &pre3);
        let t3 = check_unit(&p3.arena, &p3.top_decls, &r3, &mut i3, Some(notag_src));
        assert_eq!(t3.diags.error_count(), 0, "{:?}", t3.diags.as_slice());
        let mut env = zed_check::env::TypeEnv::new(&r3, &mut i3);
        env.arena = t3.arena.clone();
        env.def_types = t3.def_types.clone();
        env.expr_types = t3.expr_types.clone();
        env.selected_calls = t3.selected_calls.clone();
        env.struct_defs = t3.structs.clone();
        env.intrinsic_config.trusted_prelude_start = Some(0);
        let trusted_t3 = env.into_typed_unit();
        let _ = elaborate_unit_checked(&p3.arena, &p3.top_decls, &r3, &trusted_t3, &i3)?;
    }

    // User-defined `matmul` with static 2D `[f64; 2, 3]` -> hits `lower_linalg.rs:176` (`base_tag == None`)!
    let static_user_mm = r#"
matmul(a: [f64; 2, 3], b: [f64; 3, 4]) -> [[f64]] = [[0.0]];
main(a: [f64; 2, 3], b: [f64; 3, 4]) -> int {
    r = matmul(a, b);
    r.len()
}
"#;
    let _ = check_and_elab(static_user_mm)?;
    Ok(())
}

#[test]
fn zir_to_kernel_and_ops_cover_mutual_scc_all_consts_gamma_else_and_prims() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let any_f = EdgeFact::unknown();

    // 1. Empty module (`entry = None`, 0 funcs) -> `[] => {}`
    let empty_mod = ModuleBuilder::new().finish();
    let empty_k = zir_module_to_kernel_oracle(&empty_mod, &interner)?;
    assert!(empty_k.entry.is_none());

    // 2. Mutual recursion SCC (`even` <-> `odd`) + ALL uncovered consts, 3-way Gamma,
    //    ElseHandle with default_arm, LoadParam, empty-result region, and ALL uncovered PrimOps!
    let mut b = ModuleBuilder::new();
    let f_even_sym = interner.intern("is_even");
    let f_odd_sym = interner.intern("is_odd");
    let tag_sym = interner.intern("myTag");
    let key_sym = interner.intern("k");

    // Pre-declare even (FuncId(0)) and odd (FuncId(1)) by emitting cross-calls:
    // FuncId(0): is_even(n) -> calls FuncId(1) if n > 0 else true
    let (f_even, r_even, p_even) = b.begin_function(
        f_even_sym,
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(r_even, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, one0) = b.emit_const(r_even, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, is_z0) = b.emit_prim(r_even, PrimOp::Eq, &[p_even[0], z0], bool_f.clone(), sp)?;
    let (r_e_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dec0) = b.emit_prim(r_e_f, PrimOp::Sub, &[p_even[0], one0], int_f.clone(), sp)?;
    let (_, call_odd) = b.emit_apply(
        r_e_f,
        ApplyTarget::Direct(zed_zir::FuncId(1)),
        &[dec0],
        std::slice::from_ref(&bool_f),
        sp,
    )?;
    b.set_region_results(r_e_f, &[call_odd[0]])?;
    let (r_e_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bt0) = b.emit_const(r_e_t, ConstVal::Bool(true), bool_f.clone(), sp)?;
    b.set_region_results(r_e_t, &[bt0])?;
    let (_, g_e) = b.emit_gamma(
        r_even,
        is_z0,
        &[],
        &[r_e_f, r_e_t],
        std::slice::from_ref(&bool_f),
        sp,
    )?;
    b.set_region_results(r_even, &[g_e[0]])?;

    // FuncId(1): is_odd(n) -> calls FuncId(0) if n > 0 else false
    let (f_odd, r_odd, p_odd) =
        b.begin_function(f_odd_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    let (_, z1) = b.emit_const(r_odd, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, one1) = b.emit_const(r_odd, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, is_z1) = b.emit_prim(r_odd, PrimOp::Eq, &[p_odd[0], z1], bool_f.clone(), sp)?;
    let (r_o_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dec1) = b.emit_prim(r_o_f, PrimOp::Sub, &[p_odd[0], one1], int_f.clone(), sp)?;
    let (_, call_even) = b.emit_apply(
        r_o_f,
        ApplyTarget::Direct(f_even),
        &[dec1],
        std::slice::from_ref(&bool_f),
        sp,
    )?;
    b.set_region_results(r_o_f, &[call_even[0]])?;
    let (r_o_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bf1) = b.emit_const(r_o_t, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(r_o_t, &[bf1])?;
    let (_, g_o) = b.emit_gamma(
        r_odd,
        is_z1,
        &[],
        &[r_o_f, r_o_t],
        std::slice::from_ref(&bool_f),
        sp,
    )?;
    b.set_region_results(r_odd, &[g_o[0]])?;
    let _ = f_odd;

    // FuncId(2): exercises all consts, 3-way Gamma, ElseHandle default arm, AtomWrap, IsAnyAtom,
    //            Shl, Shr, Mod, Pow, Or, Not, BitAnd/Or/Xor/Not, CastToInt/F64/F32/Str, CastF32ToStr,
    //            LoadParam, and empty-result region!
    let (f_ops, r_ops, p_ops) = b.begin_function(
        interner.intern("all_ops_fn"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let (_, cf32) = b.emit_const(r_ops, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, crat) = b.emit_const(
        r_ops,
        ConstVal::Rat(zed_num::Rat::from_int(Int::from(3))),
        any_f.clone(),
        sp,
    )?;
    let (_, _lp0) = b.emit_load_param(r_ops, 0, int_f.clone(), sp)?;
    // 0-arg, 1-arg, and 2-arg Thetas -> covers ALL branches of `zir_to_kernel_ops::lower_theta`!
    let (r_th0, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    let (_, th0_f) = b.emit_const(r_th0, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(r_th0, &[th0_f])?;
    let _ = b.emit_theta(r_ops, r_th0, &[], &[], sp)?;

    let (r_th1, p_th1) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, th1_f) = b.emit_const(r_th1, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(r_th1, &[th1_f, p_th1[0]])?;
    let _ = b.emit_theta(r_ops, r_th1, &[p_ops[0]], std::slice::from_ref(&int_f), sp)?;

    let (r_th2, p_th2) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, th2_f) = b.emit_const(r_th2, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(r_th2, &[th2_f, p_th2[0], p_th2[1]])?;
    let _ = b.emit_theta(
        r_ops,
        r_th2,
        &[p_ops[0], p_ops[0]],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    let _ = crat;
    let (_, cstr) = b.emit_const(r_ops, ConstVal::Str("hi".to_owned()), any_f.clone(), sp)?;
    let (_, cbytes) = b.emit_const(r_ops, ConstVal::Bytes(vec![1, 2]), any_f.clone(), sp)?;
    let (_, c2) = b.emit_const(r_ops, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, ctrue) = b.emit_const(r_ops, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, cfalse) = b.emit_const(r_ops, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, ckey) = b.emit_const(r_ops, ConstVal::Atom(key_sym), any_f.clone(), sp)?;
    let (_, _rec_ok) = b.emit_prim(
        r_ops,
        PrimOp::RecordMake,
        &[ckey, p_ops[0]],
        any_f.clone(),
        sp,
    )?;
    let (_, _aw) = b.emit_prim(
        r_ops,
        PrimOp::AtomWrap(tag_sym),
        &[p_ops[0]],
        any_f.clone(),
        sp,
    )?;
    let (_, _ia) = b.emit_prim(r_ops, PrimOp::IsAnyAtom, &[p_ops[0]], bool_f.clone(), sp)?;
    let (_, _shl) = b.emit_prim(r_ops, PrimOp::Shl, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _shr) = b.emit_prim(r_ops, PrimOp::Shr, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _md) = b.emit_prim(r_ops, PrimOp::Mod, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _pw) = b.emit_prim(r_ops, PrimOp::Pow, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _orv) = b.emit_prim(r_ops, PrimOp::Or, &[ctrue, cfalse], bool_f.clone(), sp)?;
    let (_, _notv) = b.emit_prim(r_ops, PrimOp::Not, &[ctrue], bool_f.clone(), sp)?;
    let (_, _ba) = b.emit_prim(r_ops, PrimOp::BitAnd, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _bo) = b.emit_prim(r_ops, PrimOp::BitOr, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _bx) = b.emit_prim(r_ops, PrimOp::BitXor, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _bn) = b.emit_prim(r_ops, PrimOp::BitNot, &[p_ops[0]], int_f.clone(), sp)?;
    let (_, _ci) = b.emit_prim(r_ops, PrimOp::CastToInt, &[p_ops[0]], int_f.clone(), sp)?;
    let (_, cf64_v) = b.emit_prim(r_ops, PrimOp::CastToF64, &[p_ops[0]], f64_f.clone(), sp)?;
    let (_, cf32_v) = b.emit_prim(r_ops, PrimOp::CastToF32, &[cf64_v], f32_f.clone(), sp)?;
    let (_, _cs) = b.emit_prim(r_ops, PrimOp::CastToStr, &[p_ops[0]], any_f.clone(), sp)?;
    let (_, _cf32s) = b.emit_prim(r_ops, PrimOp::CastF32ToStr, &[cf32_v], any_f.clone(), sp)?;
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Xor,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::And,
    ] {
        let (_, _) = b.emit_prim(r_ops, op, &[p_ops[0], c2], any_f.clone(), sp)?;
    }
    for op in [PrimOp::Neg, PrimOp::Abs] {
        let (_, _) = b.emit_prim(r_ops, op, &[p_ops[0]], int_f.clone(), sp)?;
    }
    let (_, _idiv) = b.emit_prim(r_ops, PrimOp::Div, &[p_ops[0], c2], int_f.clone(), sp)?;
    let (_, _fdiv) = b.emit_prim(r_ops, PrimOp::Div, &[cf64_v, cf64_v], f64_f.clone(), sp)?;
    let (_, arr_v) = b.emit_prim(r_ops, PrimOp::ArrayMake, &[p_ops[0], c2], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::ArrayGet, &[arr_v, c2], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::ArrayLen, &[arr_v], int_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::ArrayPush, &[arr_v, c2], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::ArrayPop, &[arr_v], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::ArraySet, &[arr_v, c2, c2], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(
        r_ops,
        PrimOp::ArraySlice,
        &[arr_v, c2, c2],
        any_f.clone(),
        sp,
    )?;
    let (_, _) = b.emit_prim(
        r_ops,
        PrimOp::ArrayConcat,
        &[arr_v, arr_v],
        any_f.clone(),
        sp,
    )?;
    let (_, tup_v) = b.emit_prim(r_ops, PrimOp::TupleMake, &[p_ops[0], c2], any_f.clone(), sp)?;
    let (_, _) = b.emit_prim(r_ops, PrimOp::TupleGet(0), &[tup_v], int_f.clone(), sp)?;
    let (_, _ais) = b.emit_prim(
        r_ops,
        PrimOp::AtomIs(tag_sym),
        &[p_ops[0]],
        bool_f.clone(),
        sp,
    )?;
    let (_, _rget) = b.emit_prim(
        r_ops,
        PrimOp::RecordGet(tag_sym),
        &[p_ops[0]],
        any_f.clone(),
        sp,
    )?;
    let (_, _rwith) = b.emit_prim(
        r_ops,
        PrimOp::RecordWith(tag_sym),
        &[p_ops[0], c2],
        any_f.clone(),
        sp,
    )?;
    let str_f = EdgeFact::typed(ZirType::Str);
    let (_, _sc) = b.emit_prim(r_ops, PrimOp::Add, &[cstr, cstr], str_f, sp)?;
    let port_sym = interner.intern("stdout");
    let (_, _pc) = b.emit_port_call(
        r_ops,
        port_sym,
        zed_zir::PortOp::Push,
        &[p_ops[0], cstr],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, _pc1) = b.emit_port_call(
        r_ops,
        port_sym,
        zed_zir::PortOp::Push,
        &[p_ops[0]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    // Valid RecordMake + ConstVal::Unit/Rat/F64/Atom + Indirect Apply + Lambda capture + Gamma fwd
    let (_, c_unit) = b.emit_const(r_ops, ConstVal::Unit, any_f.clone(), sp)?;
    let (_, c_rat) = b.emit_const(
        r_ops,
        ConstVal::Rat(zed_num::Rat::from_int(Int::from(3))),
        any_f.clone(),
        sp,
    )?;
    let (_, c_f64) = b.emit_const(r_ops, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), sp)?;
    let (_, c_atom) = b.emit_const(r_ops, ConstVal::Atom(tag_sym), any_f.clone(), sp)?;
    let (_, _rmk_ok) = b.emit_prim(
        r_ops,
        PrimOp::RecordMake,
        &[c_atom, p_ops[0]],
        any_f.clone(),
        sp,
    )?;
    let (r_cap, p_cap) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, cap_sum) = b.emit_prim(r_cap, PrimOp::Add, &[p_cap[0], p_cap[1]], int_f.clone(), sp)?;
    b.set_region_results(r_cap, &[cap_sum])?;
    let (_, cap_lam) = b.emit_lambda(r_ops, r_cap, 1, 1, &[p_ops[0]], any_f.clone(), sp)?;
    let (_, _ind) = b.emit_apply(
        r_ops,
        ApplyTarget::Indirect,
        &[cap_lam, c2],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, _lp) = b.emit_load_param(r_ops, 0, int_f.clone(), sp)?;
    let _ = (cf32, cstr, cbytes, c_unit, c_rat, c_f64);

    // 3-way Gamma (hits split_last multi-branch arm!)
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v0) = b.emit_const(r_g0, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    b.set_region_results(r_g0, &[v0])?;
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v1) = b.emit_const(r_g1, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?;
    b.set_region_results(r_g1, &[v1])?;
    let (r_g2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v2) = b.emit_const(r_g2, ConstVal::Int(Int::from(30)), int_f.clone(), sp)?;
    b.set_region_results(r_g2, &[v2])?;
    let (_, g3) = b.emit_gamma(
        r_ops,
        p_ops[0],
        &[],
        &[r_g0, r_g1, r_g2],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // ElseHandle with forwarded input + 2-param handler + explicit default_arm!
    let (r_eh_body, p_eh_b) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(r_eh_body, &[p_eh_b[0]])?;
    let (r_eh_arm, p_eh_a) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Unknown),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, vh1) = b.emit_const(r_eh_arm, ConstVal::Int(Int::from(99)), int_f.clone(), sp)?;
    let (_, _vh_add) = b.emit_prim(r_eh_arm, PrimOp::Add, &[vh1, p_eh_a[1]], int_f.clone(), sp)?;
    b.set_region_results(r_eh_arm, &[vh1])?;
    let (r_eh_def, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let (_, vhd) = b.emit_const(r_eh_def, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(r_eh_def, &[vhd])?;
    let (_, eh_out) = b.emit_else_handle(
        r_ops,
        r_eh_body,
        &[ElseArm {
            atom: tag_sym,
            handler: r_eh_arm,
        }],
        Some(r_eh_def),
        &[g3[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // Self-recursive 1-node SCC (hits `is_self_rec == true` in `zir_to_kernel.rs:139`)
    let (f_self, r_self, p_self) = b.begin_function(
        interner.intern("self_rec"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let (_, sr_res) = b.emit_apply(
        r_self,
        ApplyTarget::Direct(f_self),
        &[p_self[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_self, &[sr_res[0]])?;

    // Empty-result function (`[] => Unit`) + 0-output call (`[] => bindings.push`)
    let (f_void, r_void, _) = b.begin_function(interner.intern("void_fn"), &[], true, sp)?;
    b.set_region_results(r_void, &[])?;

    // Main calls `is_even`, `void_fn`, `self_rec`, & `all_ops_fn`
    let (f_main, r_main, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, four) = b.emit_const(r_main, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
    let (_, _ev) = b.emit_apply(r_main, ApplyTarget::Direct(f_even), &[four], &[bool_f], sp)?;
    let (_, _vv) = b.emit_apply(r_main, ApplyTarget::Direct(f_void), &[], &[], sp)?;
    let (_, res) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_ops),
        &[four],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_main, &[res[0]])?;
    b.set_region_results(r_ops, &[eh_out[0]])?;
    b.set_entry(f_main);
    let mut mod_ok = b.finish();
    let k_ok = zir_module_to_kernel_oracle(&mod_ok, &interner)?;
    assert!(k_ok.entry.is_some());
    mod_ok.entry = Some(f_ops);
    assert!(
        zir_module_to_kernel_oracle(&mod_ok, &interner)?
            .entry
            .is_none()
    );

    // 3. Error paths in `zir_to_kernel.rs` & `zir_to_kernel_ops.rs`:
    //    (a) Unsupported node (`ParFork`) -> Err(UnsupportedExpr)
    {
        let mut be = ModuleBuilder::new();
        let (fe, re, _) = be.begin_function(interner.intern("pf_err"), &[], true, sp)?;
        let (r0, _) = be.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, z) = be.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        be.set_region_results(r0, &[z])?;
        let (r1, _) = be.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, z2) = be.emit_const(r1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
        be.set_region_results(r1, &[z2])?;
        let (_, pf) = be.emit_par_fork(
            re,
            zed_zir::ParForkEmitSpec {
                join_mode: zed_zir::JoinMode::All,
                fork_mode: ForkMode::Inline,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[r0, r1],
                branch_quanta: vec![
                    WorkQuantum::constant(1, 1, 0),
                    WorkQuantum::constant(1, 1, 0),
                ],
                out_facts: &[int_f.clone(), int_f.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )?;
        be.set_region_results(re, &[pf[0]])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    //    (b) Non-constant RecordMake key -> Err
    {
        let mut be = ModuleBuilder::new();
        let (fe, re, pe) = be.begin_function(
            interner.intern("rec_err"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        let (_, rmk) = be.emit_prim(re, PrimOp::RecordMake, &[pe[0], pe[0]], any_f.clone(), sp)?;
        be.set_region_results(re, &[rmk])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    //    (c) RecordMake with non-Atom const key -> Err
    {
        let mut be = ModuleBuilder::new();
        let (fe, re, pe) = be.begin_function(
            interner.intern("rec_err2"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        let (_, c_int) = be.emit_const(re, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, rmk) = be.emit_prim(re, PrimOp::RecordMake, &[c_int, pe[0]], any_f.clone(), sp)?;
        be.set_region_results(re, &[rmk])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    //    (d) Unsupported PrimOp (`ParFold`) -> Err
    {
        let mut be = ModuleBuilder::new();
        let (fe, re, pe) = be.begin_function(
            interner.intern("prim_err"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        let (_, po) = be.emit_prim(re, PrimOp::ParFold, &[pe[0], pe[0]], any_f, sp)?;
        be.set_region_results(re, &[po])?;
        be.set_entry(fe);
        assert!(zir_module_to_kernel_oracle(&be.finish(), &interner).is_err());
    }
    let _ = CanonF64::new(1.0);
    Ok(())
}
