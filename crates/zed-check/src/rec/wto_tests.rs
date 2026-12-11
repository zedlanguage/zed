//! Unit tests exercising recursive SCC WTO final narrowing and unsound-candidate widening in [`super`].

use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_types::is_subtype;

use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::standard_prelude_with_collections;

use super::{collect_scc_members, init_unannotated_bottoms, run_final_narrowing_pass};

#[test]
fn final_narrowing_pass_widens_underapproximated_candidate() {
    let src = "\
        type Alias = int;\n\
        cond: bool;\n\
        fixed_ok() -> int = 1;\n\
        stable_ok() = 7;\n\
        grow() = if cond { 42 } else { grow() + 1 };\n\
    ";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);

    if let Some(d) = resolved.decl_def(parsed.top_decls[1]) {
        env.set_def_type(d, env.arena.bool_ty);
    }
    for &idx in &[2usize, 3usize, 4usize] {
        if let Some(d) = resolved.decl_def(parsed.top_decls[idx])
            && let Some(info) = resolved.def(d)
        {
            let ret_ty = if idx == 2 {
                env.arena.int_ty
            } else {
                env.arena.any
            };
            let fn_ty = env.arena.func(Vec::new(), ret_ty);
            env.set_def_type(d, fn_ty);
            env.fn_sigs.insert(
                d,
                FnSig {
                    def_id: d,
                    name: info.name,
                    params: Vec::new(),
                    ret_ty,
                    is_method: false,
                    is_prelude: false,
                    span: info.span,
                    ret_span: None,
                },
            );
        }
    }
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    // Include `type Alias` (non-callable, non-bind), annotated `fixed_ok`, already-sound `stable_ok`,
    // and under-approximated `grow` in one pass to exercise every branch of `collect_scc_members`
    // and `widen_unsound_candidates`.
    let members = collect_scc_members(&inputs, &parsed.top_decls, &[0, 2, 3, 4]);
    let mut cands = init_unannotated_bottoms(&mut env, &inputs, &members);
    cands[2] = env.arena.int_ty; // `stable_ok` already sound while `grow` requires widening
    let mut widened = false;
    run_final_narrowing_pass(&mut env, &inputs, &members, &cands, &mut widened);
    assert!(widened);
    let d = members[3].def_id.unwrap_or(DefId(0));
    let got = env.fn_sigs.get(&d).map_or(env.arena.never, |s| s.ret_ty);
    let i42 = env.arena.int_singleton(Int::from(42i64));
    assert!(is_subtype(&env.arena, i42, got).unwrap_or(false));
}

#[test]
fn scc_member_fold_eligible_non_mu_wrappers() {
    let mut interner = Interner::new();
    let nil_sym = interner.intern("nil");
    let cons_sym = interner.intern("cons");
    let tag_sym = interner.intern("wrap");
    let f_sym = interner.intern("f");
    let mut arena = zed_types::TypeArena::new();

    let v0 = arena.mu_var(0);
    let nil = arena.atom(nil_sym);
    let cons_pair = arena.tuple([arena.int_ty, v0]);
    let cons = arena.atom_payload(cons_sym, cons_pair);
    let list_body = arena.union([nil, cons]);
    let good_mu = arena.mu(None, list_body).unwrap_or(arena.never);

    let bad_body = arena.func([v0], arena.int_ty);
    let bad_mu = arena.mu(None, bad_body).unwrap_or(arena.never);

    // Non-Mu returns false; direct Mu delegates to is_fold_eligible.
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena,
        arena.int_ty
    ));
    assert!(crate::rec::types::is_scc_member_fold_eligible(
        &arena, good_mu
    ));
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, bad_mu
    ));

    // Strictly positive non-Mu wrappers (Union, Tuple, Record, AtomPayload, Array, finite Morphism).
    let arr = arena.array(good_mu);
    let fin_map = arena.bounded_morphism(arena.never, arena.bool_ty, good_mu, true);
    let rec = arena.record([(f_sym, arr)]);
    let tup = arena.tuple([arena.int_ty, rec, fin_map, good_mu]);
    let wrapped = arena.atom_payload(tag_sym, tup);
    let union_ok = arena.union([nil, wrapped]);
    assert!(crate::rec::types::is_scc_member_fold_eligible(
        &arena, union_ok
    ));

    // Wrapped non-foldable Mu returns false.
    let bad_tup = arena.tuple([bad_mu]);
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, bad_tup
    ));

    // Morphism with Mu in guarantee/permission or non-finite permission returns false.
    let bad_g = arena.bounded_morphism(good_mu, arena.bool_ty, arena.int_ty, true);
    let bad_p = arena.bounded_morphism(arena.never, good_mu, arena.int_ty, true);
    let bad_inf = arena.bounded_morphism(arena.never, arena.int_ty, good_mu, false);
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, bad_g
    ));
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, bad_p
    ));
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, bad_inf
    ));

    // Wildcard non-container (Func) wrapping a Mu returns false.
    let fn_wrap = arena.func([good_mu], arena.int_ty);
    assert!(!crate::rec::types::is_scc_member_fold_eligible(
        &arena, fn_wrap
    ));
}
