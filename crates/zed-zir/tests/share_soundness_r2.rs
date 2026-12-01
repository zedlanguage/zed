//! Round 2 soundness & precision regression tests for `zed-zir` static share analysis:
//! 1. Type-aware `PrimOp` aliasing (`Str` `Add` rope concat, `Set` `MapGet`, fallible atom
//!    forwarding vs non-forwarding predicates).
//! 2. `Gamma` selector & `Theta` condition boxed failure-atom short-circuiting.
//! 3. `ElseHandle` reverse `h0 -> bres` interprocedural propagation.
//! 4. Multi-level nested `Lambda` uncaptured & explicit outer refs (`O(L log L)` binary lifting).

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RcKind, RegionKind, ShareError, ShareMode, SharePlan, ShareRoots, ZirType,
    analyze_share, verify_share_plan,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn f_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0i64),
        Int::from(1000i64),
    )))
}

fn resign(plan: &mut SharePlan) {
    plan.digest = plan.compute_digest();
}

#[test]
fn prim_rope_concat_set_get_and_fallible_atom_forwarding() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tag_sym = interner.intern("myErr");
    let arr_str = ZirType::Array(Box::new(ZirType::Str));
    let set_str = ZirType::Set(Box::new(ZirType::Str));
    let map_ss = ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Str));
    let int_or_atom = ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]);
    let arr_or_atom = ZirType::Union(vec![arr_str.clone(), ZirType::Atom(None)]);

    let (fid, r, p) = b
        .begin_function(
            interner.intern("prim_r2"),
            &[
                ParamSpec::new(f(ZirType::Str)),        // 0: s1
                ParamSpec::new(f(ZirType::Str)),        // 1: s2
                ParamSpec::new(f_i64()),                // 2: i1
                ParamSpec::new(f_i64()),                // 3: i2
                ParamSpec::new(f(set_str)),             // 4: set
                ParamSpec::new(f(ZirType::Str)),        // 5: set_key
                ParamSpec::new(f(map_ss)),              // 6: map
                ParamSpec::new(f(ZirType::Str)),        // 7: map_key (stays Local!)
                ParamSpec::new(f(int_or_atom.clone())), // 8: fallible int | #_
                ParamSpec::new(f(arr_str)),             // 9: arr
                ParamSpec::new(f(int_or_atom)),         // 10: fallible idx
                ParamSpec::new(f(arr_or_atom)),         // 11: fallible arr | #_
                ParamSpec::new(f(ZirType::Atom(None))), // 12: pred_atom (stays Local!)
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);

    let (_, rope) = b
        .emit_prim(r, PrimOp::Add, &[p[0], p[1]], f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, int_sum) = b
        .emit_prim(r, PrimOp::Add, &[p[2], p[3]], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, set_res) = b
        .emit_prim(r, PrimOp::MapGet, &[p[4], p[5]], f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, map_res) = b
        .emit_prim(r, PrimOp::MapGet, &[p[6], p[7]], f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, one) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, add_err) = b
        .emit_prim(r, PrimOp::Add, &[p[8], one], f(ZirType::Unknown), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, get_err) = b
        .emit_prim(r, PrimOp::ArrayGet, &[p[9], p[10]], f(ZirType::Unknown), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, len_err) = b
        .emit_prim(r, PrimOp::ArrayLen, &[p[11]], f(ZirType::Unknown), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, eq_out) = b
        .emit_prim(r, PrimOp::Eq, &[p[12], p[12]], f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, ne_out) = b
        .emit_prim(r, PrimOp::Ne, &[p[12], p[12]], f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, tag_out) = b
        .emit_prim(
            r,
            PrimOp::AtomTag,
            &[p[12]],
            f(ZirType::Atom(Some(tag_sym))),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, is_out) = b
        .emit_prim(r, PrimOp::AtomIs(tag_sym), &[p[12]], f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, any_out) = b
        .emit_prim(r, PrimOp::IsAnyAtom, &[p[12]], f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;

    b.set_region_results(
        r,
        &[
            rope, int_sum, set_res, map_res, add_err, get_err, len_err, eq_out, ne_out, tag_out,
            is_out, any_out,
        ],
    )
    .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let mut roots = ShareRoots::new();
    for v in [
        rope, int_sum, set_res, map_res, add_err, get_err, len_err, eq_out, ne_out, tag_out,
        is_out, any_out,
    ] {
        roots = roots.with_shared_value(v);
    }
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Soundness: Str Add, Set MapGet key, and fallible atom-carrying inputs all promoted.
    assert_eq!(plan.value_mode(p[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[1]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[5]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[8]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[10]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[11]), ShareMode::MaybeShared);

    // Precision: plain Int Add, Map key lookup, and non-forwarding predicates stay Local!
    assert_eq!(plan.value_mode(p[2]), ShareMode::Local);
    assert_eq!(plan.value_mode(p[3]), ShareMode::Local);
    assert_eq!(plan.value_mode(p[7]), ShareMode::Local);
    assert_eq!(plan.value_mode(p[12]), ShareMode::Local);

    // Verifier rejects tampering any aliased operand back to Local.
    for v in [p[0], p[5], p[8], p[10], p[11]] {
        let mut bad = plan.clone();
        bad.value_modes.insert(v, ShareMode::Local);
        resign(&mut bad);
        assert!(matches!(
            verify_share_plan(&module, &roots, &bad),
            Err(ShareError::ContainerShareMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn gamma_selector_and_theta_condition_atom_short_circuit() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let bool_or_atom = ZirType::Union(vec![ZirType::Bool, ZirType::Atom(None)]);

    let (fid, r, p) = b
        .begin_function(
            interner.intern("ctrl_atom_r2"),
            &[
                ParamSpec::new(f(bool_or_atom.clone())), // 0: fallible gamma selector
                ParamSpec::new(f(ZirType::Bool)),        // 1: plain bool gamma selector
                ParamSpec::new(f(ZirType::Str)),         // 2: payload
                ParamSpec::new(f(bool_or_atom)),         // 3: fallible theta cond
                ParamSpec::new(f(ZirType::Bool)),        // 4: plain bool theta cond
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);

    // Gamma with fallible selector -> selector MUST link to outputs.
    let (ga0, ga0p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(ga0, &[ga0p[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, g_atom_out) = b
        .emit_gamma(r, p[0], &[p[2]], &[ga0], &[f(ZirType::Unknown)], sp)
        .map_err(ShareError::InvalidZir)?;

    // Gamma with plain bool selector -> selector stays Local!
    let (gb0, gb0p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(gb0, &[gb0p[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, g_bool_out) = b
        .emit_gamma(r, p[1], &[p[2]], &[gb0], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;

    // Theta with fallible condition -> condition MUST link to outputs.
    let (ta, tap) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(ta, &[p[3], tap[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_atom_out) = b
        .emit_theta(r, ta, &[p[2]], &[f(ZirType::Unknown)], sp)
        .map_err(ShareError::InvalidZir)?;

    // Theta with plain bool condition -> condition stays Local!
    let (tb, tbp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(tb, &[p[4], tbp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_bool_out) = b
        .emit_theta(r, tb, &[p[2]], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;

    b.set_region_results(
        r,
        &[g_atom_out[0], g_bool_out[0], t_atom_out[0], t_bool_out[0]],
    )
    .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new()
        .with_shared_value(g_atom_out[0])
        .with_shared_value(g_bool_out[0])
        .with_shared_value(t_atom_out[0])
        .with_shared_value(t_bool_out[0]);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    assert_eq!(plan.value_mode(p[0]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[3]), ShareMode::MaybeShared);
    assert_eq!(plan.value_mode(p[1]), ShareMode::Local);
    assert_eq!(plan.value_mode(p[4]), ShareMode::Local);

    // Adversarial: downgrading fallible Gamma selector or Theta condition fails verifier!
    for v in [p[0], p[3]] {
        let mut bad = plan.clone();
        bad.value_modes.insert(v, ShareMode::Local);
        resign(&mut bad);
        assert!(matches!(
            verify_share_plan(&module, &roots, &bad),
            Err(ShareError::ControlFlowShareMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn else_handle_reverse_catch_to_body_and_helper_escape() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let err_a = interner.intern("errWrap");
    let port = interner.intern("err_sink");
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let int_or_atom = ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]);
    let st_f = f(ZirType::State(port));

    // Top-level helper `make_err(arr: [str]) -> int | #_` outside `enclosing_else`.
    let (helper_fid, hr, hp) = b
        .begin_function(
            interner.intern("make_err"),
            &[ParamSpec::new(f(arr_ty.clone()))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, wrapped) = b
        .emit_prim(
            hr,
            PrimOp::AtomWrap(err_a),
            &[hp[0]],
            f(int_or_atom.clone()),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(hr, &[wrapped])
        .map_err(ShareError::InvalidZir)?;

    let (main_fid, r, p) = b
        .begin_function(
            interner.intern("main_else_rev"),
            &[
                ParamSpec::new(f(arr_ty.clone())),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);

    let (eb, ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f(arr_ty.clone()))])
        .map_err(ShareError::InvalidZir)?;
    let (_, e_call) = b
        .emit_apply(
            eb,
            ApplyTarget::Direct(helper_fid),
            &[ebp[0]],
            &[f(int_or_atom.clone())],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb, &[e_call[0]])
        .map_err(ShareError::InvalidZir)?;

    // Handler pushes `h0` (catch param) to port while normal `ElseHandle` output stays unused!
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(arr_ty)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    let _ = b
        .emit_port_call(
            eh,
            port,
            PortOp::Push,
            &[p[1], ehp[0]],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, zero) = b
        .emit_const(eh, ConstVal::Int(Int::zero()), f(int_or_atom.clone()), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh, &[zero])
        .map_err(ShareError::InvalidZir)?;

    let (_, eh_out) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            None,
            &[p[0]],
            &[f(int_or_atom)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[eh_out[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new();
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Reverse `h0 -> bres` propagates all the way into `make_err`'s `AtomWrap` and `p[0]`!
    for v in [ehp[0], e_call[0], wrapped, hp[0], p[0]] {
        assert_eq!(plan.value_mode(v), ShareMode::MaybeShared);
        assert_eq!(plan.rc_kind(&module, v), RcKind::Atomic);
    }

    // Adversarial: downgrading the entire body+helper chain while `h0` stays shared fails!
    let mut bad = plan;
    for v in [p[0], ebp[0], hp[0], wrapped, e_call[0], eh_out[0], zero] {
        bad.value_modes.insert(v, ShareMode::Local);
    }
    resign(&mut bad);
    assert!(matches!(
        verify_share_plan(&module, &roots, &bad),
        Err(ShareError::ControlFlowShareMismatch { .. })
    ));
    Ok(())
}
