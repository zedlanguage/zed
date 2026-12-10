//! Unit tests for [`super`] fuel-bridge term extractors and nested-loop step collection.

use super::*;
use zed_num::Int;

#[test]
fn fuel_bridge_term_extractors_and_reindex_edges() {
    let mut arena = TermArena::new();
    let sym = SymId(1);
    let lit = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let var = arena.alloc(Term::Var(sym));
    let lam_lit = arena.alloc(Term::Lambda {
        params: vec![sym],
        body: lit,
    });
    let tup_lit = arena.alloc(Term::Tuple(vec![lit]));
    let lam_tup = arena.alloc(Term::Lambda {
        params: vec![sym],
        body: tup_lit,
    });
    let mk_let = |a: &mut TermArena, v| {
        a.alloc(Term::Let {
            name: sym,
            value: v,
            body: lit,
        })
    };
    let (let_bad_pack, let_bad_tup, let_bad_lam) = (
        mk_let(&mut arena, lit),
        mk_let(&mut arena, lam_lit),
        mk_let(&mut arena, lam_tup),
    );
    let (mut pre, mut stack, mut tbl) = (FastHashMap::default(), Vec::new(), FuncFuelTable::new());
    assert!(extract_fn_body_term(&arena, &pre, lit).is_none());
    assert!(extract_z_combinator_body(&arena, lit).is_none());
    assert!(extract_z_combinator_body(&arena, lam_lit).is_none());
    assert!(extract_scc_tuple_member_body(&arena, &pre, lit, var).is_none());
    for bad_scc in [lit, let_bad_pack, let_bad_tup, let_bad_lam] {
        pre.insert(sym, bad_scc);
        assert!(extract_scc_tuple_member_body(&arena, &pre, var, lit).is_none());
    }
    let reindex = Term::Reindex {
        source: lit,
        key_var: sym,
        val_var: Some(sym),
        new_key: var,
        new_val: Some(lam_lit),
        witness: zed_kernel::ReindexWitness::Identity,
    };
    push_term_children(&reindex, &mut stack);
    assert_eq!(stack, vec![lit, var, lam_lit]);
    let gen_tid = arena.alloc(Term::Gen {
        state_var: sym,
        step_var: None,
        init: lit,
        step: var,
        guard: lam_lit,
        guard_pos: zed_kernel::GuardPos::Before,
    });
    collect_nested_loop_step_bodies(&arena, gen_tid, 3, &mut tbl);
    assert_eq!(tbl.gen_terms.get(&var), Some(&3));
}
