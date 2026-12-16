use super::*;

pub(super) fn build_gen_map_set_chain(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let st = interner.intern("st");
    let step_i = interner.intern("step");
    let mut arena = TermArena::new();

    let init = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let st_var = arena.alloc(Term::Var(st));
    let step_var = arena.alloc(Term::Var(step_i));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let limit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let val_expr = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![step_var, three],
    });
    let next_map = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![st_var, step_var, val_expr],
    });
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![step_var, limit],
    });
    let gen_t = arena.alloc(Term::Gen {
        state_var: st,
        step_var: Some(step_i),
        init,
        step: next_map,
        guard,
        guard_pos: GuardPos::Before,
    });
    let final_map = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![final_map],
    });
    EnvFixture {
        arena,
        root,
        atoms,
        env: BTreeMap::new(),
        expected: Value::Int(Int::from(n as i64)),
    }
}

pub(super) fn build_captured_family_all_misses(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let i = interner.intern("i");
    let mut arena = TermArena::new();

    let mut map = BTreeMap::new();
    for idx in 0..n {
        map.insert(
            Value::Int(Int::from(idx as i64)),
            Value::Int(Int::from(idx as i64)),
        );
    }
    let mut env = BTreeMap::new();
    env.insert(a, Value::Family(map));

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(n_lit),
        inclusive: false,
    });
    let a_var = arena.alloc(Term::Var(a));
    let i_var = arena.alloc(Term::Var(i));
    let miss_k = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![n_lit, i_var],
    });
    let body = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![a_var, miss_k],
    });
    let oob_lit = arena.alloc(Term::Lit(Value::atom(atoms.out_of_bounds)));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let is_a = arena.alloc(Term::Prim {
        prim: Prim::IsAtom,
        args: vec![body, oob_lit],
    });
    let check_body = arena.alloc(Term::If {
        cond: is_a,
        then_br: one,
        else_br: zero,
    });
    let check_val = arena.alloc(Term::Fam {
        domain: dom,
        key_var: i,
        body: check_body,
    });
    let sum_root = arena.alloc(Term::Fold {
        source: check_val,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    EnvFixture {
        arena,
        root: sum_root,
        atoms,
        env,
        expected: Value::Int(Int::from(n as i64)),
    }
}

pub(super) fn build_r3_02a_remap_fixture(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let m_sym = interner.intern("m");
    let edges_sym = interner.intern("edges");
    let v_sym = interner.intern("v");
    let mut arena = TermArena::new();

    let mut m_map = BTreeMap::new();
    let mut pairs = Vec::with_capacity(n);
    for i in 0..n {
        let k = Value::Int(Int::from(i as i64));
        let v = Value::Int(Int::from((i * 2 + 1) as i64));
        m_map.insert(k.clone(), v);
        let next = Value::Int(Int::from(((i + 1) % (n / 4).max(1)) as i64));
        pairs.push(Value::Tuple(vec![k, next]));
    }
    let mut env = BTreeMap::new();
    env.insert(m_sym, Value::Family(m_map));
    env.insert(edges_sym, Value::Tuple(pairs));

    let mv = arena.alloc(Term::Var(m_sym));
    let ev = arena.alloc(Term::Var(edges_sym));
    let inv = arena.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![mv],
    });
    let inv_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![inv],
    });
    let mod8 = arena.alloc(Term::Lit(Value::Int(Int::from(8))));
    let vv = arena.alloc(Term::Var(v_sym));
    let bucket = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![vv, mod8],
    });
    let key_fn = arena.alloc(Term::Lambda {
        params: vec![v_sym],
        body: bucket,
    });
    let grp = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![mv, key_fn],
    });
    let grp_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![grp],
    });
    let cls = arena.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![ev],
    });
    let cls_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![cls],
    });
    let sum1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![inv_ct, grp_ct],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![sum1, cls_ct],
    });
    // m values are odd (2i+1), so mod 8 hits {1, 3, 5, 7} (4 buckets); edges form 1 component.
    EnvFixture {
        arena,
        root,
        atoms,
        env,
        expected: Value::Int(Int::from((n as i64) + 4 + 1)),
    }
}

pub(super) fn build_shared_dag_fixture(n: usize) -> (TermArena, TermId, usize) {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let mut cur = arena.alloc(Term::Var(x));
    for _ in 0..n {
        cur = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![cur, cur],
        });
    }
    (arena, cur, 1)
}

pub(super) fn build_gen_pseq_chain(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let st = interner.intern("st");
    let t = interner.intern("t");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let limit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let empty_arr = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Int(Int::from(0))])));
    let seed_b = arena.alloc(Term::Lit(Value::Bytes(vec![7])));
    let init = arena.alloc(Term::Tuple(vec![empty_arr, seed_b]));
    let st_v = arena.alloc(Term::Var(st));
    let t_v = arena.alloc(Term::Var(t));
    let arr_cur = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![st_v, zero],
    });
    let bs_cur = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![st_v, one],
    });
    let arr_pushed = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![arr_cur, t_v],
    });
    let arr_updated = arena.alloc(Term::Prim {
        prim: Prim::ArraySet,
        args: vec![arr_pushed, zero, t_v],
    });
    let bs_next = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![bs_cur, seed_b],
    });
    let step = arena.alloc(Term::Tuple(vec![arr_updated, bs_next]));
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_v, limit],
    });
    let gen_t = arena.alloc(Term::Gen {
        state_var: st,
        step_var: Some(t),
        init,
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let last_pair = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    let final_arr = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![last_pair, zero],
    });
    let final_bs = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![last_pair, one],
    });
    let arr_len = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![final_arr],
    });
    let bs_len = arena.alloc(Term::Prim {
        prim: Prim::BytesLen,
        args: vec![final_bs],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![arr_len, bs_len],
    });
    EnvFixture {
        arena,
        root,
        atoms,
        env: BTreeMap::new(),
        expected: Value::Int(Int::from(((n + 1) * 2) as i64)),
    }
}
