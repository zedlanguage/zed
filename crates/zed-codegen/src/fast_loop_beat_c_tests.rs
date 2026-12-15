//! Targeted unit tests for 2D fast-loop, stack-1D escape analysis, match,
//! and row-alias helpers.

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use super::ssa_fast_loop_2d::collect_row_aliases;
use super::ssa_fast_loop_2d::plan::matcher::{
    const_i64_pub, match_row_next_slot, match_small_array_make,
};
use super::ssa_fast_loop_stack::escape::{
    is_empty_array_origin, is_non_escaping_array, is_stack_uniq_source,
};

fn fact_any() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn stack_escape_covers_record_else_gamma_lambda_and_origin_edges() {
    let mut it = Interner::new();
    let f_sym = it.intern("f");
    let field_a = it.intern("a");
    let field_b = it.intern("b");
    let sp = Span::synthetic();

    // 1. Array returned directly from function -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    b.set_region_results(body, &[arr]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));
    assert!(is_empty_array_origin(&m, arr));
    assert!(!is_empty_array_origin(&m, ValueId(999)));

    // 2. Array used as index in ArrayGet -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, get) = b
        .emit_prim(body, PrimOp::ArrayGet, &[c0, arr], fact_any(), sp)
        .expect("get");
    b.set_region_results(body, &[get]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 3. Array pushed as element in ArrayPush -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, p) = b
        .emit_prim(body, PrimOp::ArrayPush, &[arr, arr], fact_any(), sp)
        .expect("push");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let _ = p;
    b.set_region_results(body, &[c0]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 4. Array in RecordMake: locally projected (non-escaping) vs returned record (escaping).
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, rec) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a, arr], fact_any(), sp)
        .expect("rec");
    let (_, proj) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[rec], fact_any(), sp)
        .expect("rg");
    let (_, alen) = b
        .emit_prim(body, PrimOp::ArrayLen, &[proj], fact_any(), sp)
        .expect("len");
    b.set_region_results(body, &[alen]).expect("res");
    let mut m = b.finish();
    assert!(is_non_escaping_array(&m, body, arr));
    // Mutate region result to return the record -> escapes!
    m.regions.get_mut(body).expect("body").results = vec![rec];
    assert!(!is_non_escaping_array(&m, body, arr));

    // RecordMake used by non-RecordGet (Add) -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, rec) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a, arr], fact_any(), sp)
        .expect("rec");
    let (_, bad) = b
        .emit_prim(body, PrimOp::Add, &[rec, k_a], fact_any(), sp)
        .expect("add");
    b.set_region_results(body, &[bad]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // RecordMake with 0 outputs -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let _ = b
        .emit_node(
            body,
            NodeKind::Prim(PrimOp::RecordMake),
            &[k_a, arr],
            &[],
            sp,
        )
        .expect("rec0");
    b.set_region_results(body, &[k_a]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 5. ElseHandle with handler arm + default arm inside a Lambda body (no FuncDef owning lam_body).
    let mut b = ModuleBuilder::new();
    let (outer, _) = b.create_region(RegionKind::Function, &[]).expect("outer");
    let (lam_body, _) = b.create_region(RegionKind::Function, &[]).expect("lam");
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("ebres");
    let (h1, hp) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(fact_any())])
        .expect("h1");
    b.set_region_results(h1, &[hp[0]]).expect("h1res");
    let (def_arm, dp) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(fact_any())])
        .expect("def");
    b.set_region_results(def_arm, &[dp[0]]).expect("defres");
    let (_, arr) = b
        .emit_prim(lam_body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, eh_outs) = b
        .emit_else_handle(
            lam_body,
            eb,
            &[ElseArm {
                atom: field_a,
                handler: h1,
            }],
            Some(def_arm),
            &[arr],
            &[fact_any()],
            sp,
        )
        .expect("eh");
    let (_, alen) = b
        .emit_prim(lam_body, PrimOp::ArrayLen, &[eh_outs[0]], fact_any(), sp)
        .expect("len");
    b.set_region_results(lam_body, &[alen]).expect("lres");
    let (_, lam_v) = b
        .emit_lambda(outer, lam_body, 0, 1, &[], fact_any(), sp)
        .expect("lam");
    b.set_region_results(outer, &[lam_v]).expect("ores");
    let (orphan, _) = b.create_region(RegionKind::Function, &[]).expect("orphan");
    let (_, o_arr) = b
        .emit_prim(orphan, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("oarr");
    let (_, oc) = b
        .emit_const(orphan, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("oc");
    b.set_region_results(orphan, &[oc]).expect("ores2");
    let m = b.finish();
    assert!(is_non_escaping_array(&m, lam_body, arr));
    assert!(is_non_escaping_array(&m, orphan, o_arr));

    // 6. Gamma selector using tracked array -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br0");
    let (_, c0) = b
        .emit_const(br0, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    b.set_region_results(br0, &[c0]).expect("br0res");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, g_outs) = b
        .emit_gamma(body, arr, &[], &[br0], &[fact_any()], sp)
        .expect("gamma");
    b.set_region_results(body, &[g_outs[0]]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 7. `is_stack_uniq_source` tracing through Gamma, ElseHandle, RegionParam, RecordGet(Gamma(RecordMake)).
    let mut b = ModuleBuilder::new();
    let (_, body, fps) = b
        .begin_function(f_sym, &[ParamSpec::new(fact_any())], false, sp)
        .expect("fn");
    let (_, cond) = b
        .emit_const(body, ConstVal::Bool(true), fact_any(), sp)
        .expect("cond");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (br0, br0_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br0");
    let (_, br0_ka) = b
        .emit_const(br0, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("bka");
    let (_, br0_rec) = b
        .emit_prim(
            br0,
            PrimOp::RecordMake,
            &[br0_ka, br0_ps[0]],
            fact_any(),
            sp,
        )
        .expect("brec");
    b.set_region_results(br0, &[br0_rec]).expect("br0res");
    let (_, g_rec) = b
        .emit_gamma(body, cond, &[arr], &[br0], &[fact_any()], sp)
        .expect("grec");
    let (_, rg_a) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(field_a),
            &[g_rec[0]],
            fact_any(),
            sp,
        )
        .expect("rga");
    let (_, rg_b) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(field_b),
            &[g_rec[0]],
            fact_any(),
            sp,
        )
        .expect("rgb");
    let (_, rg_empty) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[], fact_any(), sp)
        .expect("rge");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    b.set_region_results(eb, &[rg_a]).expect("ebres");
    let (_, eh_out) = b
        .emit_else_handle(body, eb, &[], None, &[], &[fact_any()], sp)
        .expect("eh");
    b.set_region_results(body, &[eh_out[0]]).expect("res");
    let m = b.finish();

    let mut uniq = FastHashSet::default();
    uniq.insert(arr);
    assert!(is_stack_uniq_source(&m, &uniq, eh_out[0]));
    assert!(is_stack_uniq_source(&m, &uniq, br0_ps[0]));
    assert!(is_empty_array_origin(&m, br0_ps[0]));
    assert!(!is_stack_uniq_source(&m, &uniq, rg_b));
    assert!(!is_stack_uniq_source(&m, &uniq, rg_empty));
    assert!(!is_stack_uniq_source(&m, &uniq, k_a));
    assert!(!is_stack_uniq_source(&m, &uniq, ValueId(999)));
    assert!(!is_stack_uniq_source(&m, &uniq, fps[0]));
    assert!(!is_empty_array_origin(&m, fps[0]));
}

#[test]
fn match_and_row_alias_helpers_cover_direct_and_negative_branches() {
    let mut it = Interner::new();
    let field_a = it.intern("a");
    let sp = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (body, ps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fact_any())])
        .expect("body");
    let p0 = ps[0];
    let (_, c_int) = b
        .emit_const(body, ConstVal::Int(Int::from(7)), fact_any(), sp)
        .expect("ci");
    let (_, c_bool) = b
        .emit_const(body, ConstVal::Bool(true), fact_any(), sp)
        .expect("cb");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, rg_p) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[p0], fact_any(), sp)
        .expect("rgp");
    let (_, rg_c) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[c_int], fact_any(), sp)
        .expect("rgc");
    let (_, rec_odd) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a], fact_any(), sp)
        .expect("rodd");
    let (_, rg_odd) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[rec_odd], fact_any(), sp)
        .expect("rgodd");
    let (_, empty_arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("earr");
    let (other_reg, _) = b.create_region(RegionKind::Function, &[]).expect("other");
    let (_, other_arr) = b
        .emit_prim(other_reg, PrimOp::ArrayMake, &[c_int], fact_any(), sp)
        .expect("oarr");

    // Gamma + ElseHandle forwarding for collect_row_aliases.
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("ebres");
    let (br, bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br");
    b.set_region_results(br, &[bp[0]]).expect("brres");
    let _ = b
        .emit_else_handle(body, eb, &[], None, &[p0], &[fact_any()], sp)
        .expect("eh");
    let _ = b
        .emit_gamma(body, c_bool, &[p0], &[br], &[fact_any()], sp)
        .expect("gm");
    let m = b.finish();

    assert_eq!(const_i64_pub(&m, c_int), Some(7));
    assert_eq!(const_i64_pub(&m, c_bool), None);
    assert_eq!(const_i64_pub(&m, p0), None);

    assert_eq!(match_row_next_slot(&m, p0, &[c_int, p0]), Some(1));
    assert_eq!(match_row_next_slot(&m, p0, &[c_int]), None);
    assert_eq!(match_row_next_slot(&m, c_int, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_p, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_c, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_odd, &[p0]), None);

    assert!(match_small_array_make(&m, p0, body).is_none());
    assert!(match_small_array_make(&m, c_int, body).is_none());
    assert!(match_small_array_make(&m, empty_arr, body).is_none());
    assert!(match_small_array_make(&m, other_arr, body).is_none());

    let aliases = collect_row_aliases(&m, body, p0);
    assert!(aliases.contains(&p0));
    assert!(aliases.contains(&ep[0]));
    assert!(aliases.contains(&bp[0]));
    assert_eq!(collect_row_aliases(&m, RegionId(999), p0), vec![p0]);
}

#[test]
fn parse_array_get_covers_arity_and_index_paths() {
    use super::ssa_fast_loop_2d::inner::parse_array_get;
    use zed_hash::FastHashMap;

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (body, ps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fact_any()), ParamSpec::new(fact_any())],
        )
        .expect("body");
    let (_, c1) = b
        .emit_const(body, ConstVal::Int(Int::from(1)), fact_any(), sp)
        .expect("c1");
    let (n_bad, _) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0]], fact_any(), sp)
        .expect("nbad");
    let (n_non_iv, _) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0], c1], fact_any(), sp)
        .expect("nnon");
    let (n_ok, out_ok) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0], ps[1]], fact_any(), sp)
        .expect("nok");
    let m = b.finish();
    let aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    assert_eq!(parse_array_get(&m, n_bad, ps[1], &aliases), None);
    assert_eq!(parse_array_get(&m, n_non_iv, ps[1], &aliases), None);
    assert_eq!(
        parse_array_get(&m, n_ok, ps[1], &aliases),
        Some((ps[0], ps[0], out_ok, 0))
    );
}

#[test]
fn stack_escape_track_opt_gamma_else_and_param_record_get() {
    use super::ssa_fast_loop_stack::escape::{is_non_escaping_array, track_opt};

    let mut tracked = FastHashSet::default();
    let mut queue = Vec::new();
    track_opt(None, &mut tracked, &mut queue);
    assert!(tracked.is_empty());
    track_opt(Some(&ValueId(7)), &mut tracked, &mut queue);
    assert!(tracked.contains(&ValueId(7)));

    let mut it = Interner::new();
    let fa = it.intern("a");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (_, fbody, fps) = b
        .begin_function(fa, &[ParamSpec::new(fact_any())], false, sp)
        .expect("fn");
    let (_, c_bool) = b
        .emit_const(fbody, ConstVal::Bool(true), fact_any(), sp)
        .expect("cb");
    let (_, c0) = b
        .emit_const(fbody, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let (_, arr) = b
        .emit_prim(fbody, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    // Gamma forwarding `arr` and reading it inside branch (non-escaping).
    let (br, bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br");
    let (_, g_elem) = b
        .emit_prim(br, PrimOp::ArrayGet, &[bp[0], c0], fact_any(), sp)
        .expect("ge");
    b.set_region_results(br, &[g_elem]).expect("brr");
    let (_, g_outs) = b
        .emit_gamma(fbody, c_bool, &[arr], &[br], &[fact_any()], sp)
        .expect("gm");
    // ElseHandle forwarding `arr` and returning scalar.
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    let (_, e_len) = b
        .emit_prim(eb, PrimOp::ArrayLen, &[ep[0]], fact_any(), sp)
        .expect("el");
    b.set_region_results(eb, &[e_len]).expect("ebr");
    let (_, eh_outs) = b
        .emit_else_handle(fbody, eb, &[], None, &[arr], &[fact_any()], sp)
        .expect("eh");
    // RecordGet on a function parameter (non-NodeOutput -> hits record_field_is_stack_uniq else).
    let (_, rg_param) = b
        .emit_prim(fbody, PrimOp::RecordGet(fa), &[fps[0]], fact_any(), sp)
        .expect("rgp");
    b.set_region_results(fbody, &[c0]).expect("fres");
    let m = b.finish();

    assert!(is_non_escaping_array(&m, fbody, arr));
    let _ = (g_outs, eh_outs);
    let uniq = FastHashSet::default();
    assert!(!is_stack_uniq_source(&m, &uniq, rg_param));
    // Also cover `collect_row_aliases` across Gamma & ElseHandle and `parse_array_get` arity bailout.
    let aliases = collect_row_aliases(&m, fbody, arr);
    assert!(aliases.len() >= 3 && aliases.contains(&arr));
    let empty_al = zed_hash::FastHashMap::default();
    assert!(
        super::ssa_fast_loop_2d::inner::parse_array_get(&m, zed_zir::NodeId(0), arr, &empty_al)
            .is_none()
    );
}
