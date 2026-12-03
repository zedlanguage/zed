//! Targeted regression and coverage suite for Wave 7d Part 1 multi-vendor
//! remediation across value traits, structural term hashing, ports, demand/slice
//! range collapsing, materialization, discard, persistent sequences, folds,
//! bounded fixpoint replay, lineage exact addresses, and port analysis.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BufferedPush, BuiltinAtoms, Closure, Commutes, DiscardMode, EvalConfig, EvalSession, FamilyId,
    FixKind, FoldOp, FoldPolicy, GuardPos, IntRange, KernelError, MatchArm, MemoryPorts, Pattern,
    PortHost, PortOp, PortTxMark, Prim, ReindexWitness, Term, TermArena, TermId, Value,
    eval_with_interner, eval_with_ports, eval_with_ports_and_interner, term_node_digest,
    term_node_digest_with_interner,
};
use zed_num::{CanonF64, Int, Rat};

fn mk_atoms(interner: &mut Interner) -> BuiltinAtoms {
    BuiltinAtoms::from_interner(interner)
}

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn lit_i(a: &mut TermArena, n: i64) -> TermId {
    a.alloc(Term::Lit(iv(n)))
}

fn mk_prim(a: &mut TermArena, prim: Prim, args: Vec<TermId>) -> TermId {
    a.alloc(Term::Prim { prim, args })
}

fn mk_range(a: &mut TermArena, lo: i64, hi: Option<i64>, inclusive: bool) -> TermId {
    let start = lit_i(a, lo);
    let end = hi.map(|h| lit_i(a, h));
    a.alloc(Term::Range {
        start,
        end,
        inclusive,
    })
}

fn mk_map(
    a: &mut TermArena,
    source: TermId,
    key_var: SymId,
    val_var: Option<SymId>,
    new_val: TermId,
) -> TermId {
    let new_key = a.alloc(Term::Var(key_var));
    a.alloc(Term::Reindex {
        source,
        key_var,
        val_var,
        new_key,
        new_val: Some(new_val),
        witness: ReindexWitness::Identity,
    })
}

fn hash_of<T: Hash>(v: &T) -> u64 {
    let mut h = DefaultHasher::new();
    v.hash(&mut h);
    h.finish()
}

struct MinimalPortHost {
    port: SymId,
    val: Value,
}

impl PortHost for MinimalPortHost {
    fn commutes(&self, port: SymId) -> Option<Commutes> {
        (port == self.port).then_some(Commutes::All)
    }

    fn is_log(&self, _port: SymId) -> bool {
        false
    }

    fn read(&mut self, port: SymId, _keypath: &[Value]) -> Result<Value, KernelError> {
        if port == self.port {
            Ok(self.val.clone())
        } else {
            Err(KernelError::UnknownPort(port))
        }
    }

    fn lookup(
        &mut self,
        port: SymId,
        _key: &Value,
        _keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        if port == self.port {
            Ok(self.val.clone())
        } else {
            Ok(Value::atom(atoms.not_found))
        }
    }

    fn push(
        &mut self,
        _port: SymId,
        _key: Option<Value>,
        _value: Value,
        _keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(Value::atom(atoms.ok))
    }

    fn begin_tx(&mut self) -> PortTxMark {
        PortTxMark(0)
    }

    fn rollback_tx(&mut self, _mark: PortTxMark) {}

    fn take_tx(&mut self, _mark: PortTxMark) -> Vec<BufferedPush> {
        Vec::new()
    }

    fn apply_committed(
        &mut self,
        _pushes: Vec<BufferedPush>,
        _atoms: BuiltinAtoms,
    ) -> Result<(), KernelError> {
        Ok(())
    }
}

#[test]
fn value_ord_hash_clone_drop_exhaustive() {
    let mut interner = Interner::new();
    let s_a = interner.intern("a");
    let s_b = interner.intern("b");
    let s_x = interner.intern("x");

    let r_empty_1 = IntRange {
        start: Int::from(5_i64),
        end: Some(Int::from(2_i64)),
        inclusive: false,
    };
    let r_empty_2 = IntRange {
        start: Int::from(9_i64),
        end: Some(Int::from(1_i64)),
        inclusive: true,
    };
    let r_closed_1 = IntRange {
        start: Int::from(0_i64),
        end: Some(Int::from(3_i64)),
        inclusive: false,
    };
    let r_closed_2 = IntRange {
        start: Int::from(0_i64),
        end: Some(Int::from(2_i64)),
        inclusive: true,
    };
    let r_open = IntRange {
        start: Int::from(0_i64),
        end: None,
        inclusive: false,
    };
    assert_eq!(r_empty_1.partial_cmp(&r_empty_2), Some(Ordering::Equal));
    assert_eq!(hash_of(&r_empty_1), hash_of(&r_empty_2));
    assert_eq!(r_closed_1.partial_cmp(&r_closed_2), Some(Ordering::Equal));
    assert_eq!(hash_of(&r_closed_1), hash_of(&r_closed_2));
    assert_eq!(r_empty_1.partial_cmp(&r_open), Some(Ordering::Less));

    let nested_rec = Value::Record(BTreeMap::from([
        (
            s_a,
            Value::Tuple(vec![iv(1), Value::Record(BTreeMap::new())]),
        ),
        (s_b, Value::KeyPath(vec![])),
    ]));
    let nested_fam = Value::Family(BTreeMap::from([(
        Value::Tuple(vec![iv(1)]),
        nested_rec.clone(),
    )]));
    let cl_a = Value::Closure(Closure {
        params: vec![s_a],
        body: TermId(1),
        captures: BTreeMap::from([(s_x, nested_rec.clone())]),
    });
    let cl_b = Value::Closure(Closure {
        params: vec![s_b],
        body: TermId(1),
        captures: BTreeMap::from([(s_x, iv(2))]),
    });
    let cl_c = Value::Closure(Closure {
        params: vec![s_a],
        body: TermId(2),
        captures: BTreeMap::new(),
    });
    let cl_d = Value::Closure(Closure {
        params: vec![s_a],
        body: TermId(1),
        captures: BTreeMap::from([(s_x, nested_rec.clone())]),
    });

    assert_eq!(cl_a.partial_cmp(&cl_b), Some(Ordering::Less));
    assert_eq!(cl_a.partial_cmp(&cl_c), Some(Ordering::Less));
    assert_eq!(cl_a.partial_cmp(&cl_d), Some(Ordering::Equal));
    assert_eq!(hash_of(&cl_a), hash_of(&cl_d));

    let atom_with_payload = Value::Atom {
        name: s_a,
        payload: vec![nested_rec.clone(), iv(7)],
    };
    let atom_other_name = Value::Atom {
        name: s_b,
        payload: vec![iv(7)],
    };
    assert_eq!(
        atom_with_payload.partial_cmp(&atom_other_name),
        Some(Ordering::Less)
    );

    let rat = Rat::new(Int::from(3_i64), Int::from(4_i64)).unwrap_or_default();
    let samples: Vec<Value> = vec![
        Value::Unit,
        Value::Bool(false),
        Value::Bool(true),
        iv(10),
        Value::Rat(rat),
        Value::F64(CanonF64::new(1.5)),
        Value::Str("hello".to_owned()),
        Value::Bytes(vec![1, 2, 3]),
        Value::atom(s_a),
        atom_with_payload,
        Value::Tuple(vec![]),
        Value::Tuple(vec![iv(1), iv(2)]),
        Value::Tuple(vec![nested_rec.clone()]),
        Value::Record(BTreeMap::new()),
        Value::Record(BTreeMap::from([(s_a, iv(1))])),
        nested_rec,
        Value::KeyPath(vec![]),
        Value::KeyPath(vec![iv(1), Value::Str("k".to_owned())]),
        Value::Range(r_closed_1),
        Value::Range(r_open),
        Value::Family(BTreeMap::new()),
        Value::Family(BTreeMap::from([(iv(1), iv(2))])),
        nested_fam,
        cl_c,
        cl_a,
        Value::Lazy(FamilyId(0)),
        Value::Lazy(FamilyId(1)),
        Value::UnboundKey,
    ];

    for (i, v) in samples.iter().enumerate() {
        let cloned = v.clone();
        assert_eq!(v, &cloned);
        assert_eq!(v.partial_cmp(&cloned), Some(Ordering::Equal));
        assert_eq!(hash_of(v), hash_of(&cloned));
        if let Some(next) = samples.get(i + 1) {
            assert_ne!(v.partial_cmp(next), None);
        }
        cloned.drop_iterative();
    }
    for v in samples {
        v.drop_iterative();
    }
}

#[test]
fn term_hash_all_terms_and_patterns_with_and_without_interner() {
    let mut interner = Interner::new();
    let s_x = interner.intern("x");
    let s_y = interner.intern("y");
    let s_err = interner.intern("err");
    let s_port = interner.intern("inp");
    let s_step = interner.intern("step");
    let s_state = interner.intern("st");
    let s_free = interner.intern("free_v");

    let mut a = TermArena::new();
    let free_var = a.alloc(Term::Var(s_free));
    let vx = a.alloc(Term::Var(s_x));
    let vy = a.alloc(Term::Var(s_y));
    let vstate = a.alloc(Term::Var(s_state));
    let lit_rec = a.alloc(Term::Lit(Value::Record(BTreeMap::from([
        (s_x, iv(1)),
        (s_y, iv(2)),
    ]))));
    let cl_val = Value::Closure(Closure {
        params: vec![s_x],
        body: free_var,
        captures: BTreeMap::from([(s_y, iv(9))]),
    });
    let lit_cl = a.alloc(Term::Lit(cl_val.clone()));

    let match_t = a.alloc(Term::Match {
        scrutinee: lit_rec,
        arms: vec![
            MatchArm {
                pattern: Pattern::Wildcard,
                body: lit_cl,
            },
            MatchArm {
                pattern: Pattern::Bind(s_x),
                body: vx,
            },
            MatchArm {
                pattern: Pattern::Lit(Value::Record(BTreeMap::from([(s_x, iv(1))]))),
                body: free_var,
            },
            MatchArm {
                pattern: Pattern::Lit(cl_val),
                body: free_var,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: s_err,
                    payload: vec![Pattern::Bind(s_y), Pattern::Lit(iv(3))],
                },
                body: vy,
            },
            MatchArm {
                pattern: Pattern::AnyAtom(Some(s_x)),
                body: vx,
            },
            MatchArm {
                pattern: Pattern::AnyAtom(None),
                body: free_var,
            },
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(s_x), Pattern::Wildcard]),
                body: vx,
            },
        ],
    });
    let else_t = a.alloc(Term::Else {
        expr: match_t,
        atoms: vec![s_err],
        bind: Some(s_x),
        fallback: vx,
    });
    let add_body = mk_prim(&mut a, Prim::Add, vec![vx, vy]);
    let add_fn = a.alloc(Term::Lambda {
        params: vec![s_x, s_y],
        body: add_body,
    });
    let fam = mk_range(&mut a, 0, Some(3), false);
    let zero = lit_i(&mut a, 0);
    let fold_tree = a.alloc(Term::Fold {
        source: fam,
        op: FoldOp::Func {
            func: add_fn,
            consumes_atoms: true,
        },
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::CanonicalTree,
    });
    let fold_comp = a.alloc(Term::Fold {
        source: fam,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    let lattice_fix = a.alloc(Term::Fix {
        self_var: s_x,
        init: zero,
        step: vx,
        kind: FixKind::Lattice { join: add_fn },
    });
    let fls = a.alloc(Term::Lit(Value::Bool(false)));
    let gen_with_step = a.alloc(Term::Gen {
        state_var: s_state,
        step_var: Some(s_step),
        init: zero,
        step: vstate,
        guard: fls,
        guard_pos: GuardPos::Before,
    });
    let p_read = a.alloc(Term::Port(PortOp::Read { port: s_port }));
    let one = lit_i(&mut a, 1);
    let p_lookup = a.alloc(Term::Port(PortOp::Lookup {
        port: s_port,
        key: one,
    }));
    let root_term = a.alloc(Term::Tuple(vec![
        else_t,
        fold_tree,
        fold_comp,
        lattice_fix,
        gen_with_step,
        p_read,
        p_lookup,
    ]));

    let root = Digest::from_bytes([7; 32]);
    let d_no_int = term_node_digest(&a, root_term, root);
    let d_with_int = term_node_digest_with_interner(&a, root_term, root, Some(&interner));
    assert_ne!(d_no_int, d_with_int);
    assert_eq!(d_no_int, term_node_digest(&a, root_term, root));
}

#[test]
fn port_trait_defaults_capacity_and_pure_region_reads() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let p_in = interner.intern("p_in");
    let p_none = interner.intern("p_none");
    let p_out = interner.intern("p_out");
    let p_inter = interner.intern("p_inter");

    let mut host = MinimalPortHost {
        port: p_in,
        val: iv(42),
    };
    assert_eq!(host.remaining_capacity(p_in), None);
    assert_eq!(host.read_with_interner(p_in, &[], None), Ok(iv(42)));
    assert_eq!(
        host.lookup_with_interner(p_in, &iv(0), &[], atoms, Some(&interner)),
        Ok(iv(42))
    );

    let mut mem = MemoryPorts::new();
    mem.add_input(p_in, iv(11), Commutes::All);
    mem.add_input(p_none, iv(99), Commutes::None);
    mem.add_interchangeable(p_inter, 1234);
    mem.add_output(p_out, Commutes::All, Some(1));
    assert_eq!(mem.read(p_in, &[]), Ok(iv(11)));
    assert_eq!(
        mem.push(p_out, None, iv(1), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(
        mem.push(p_out, None, iv(2), &[], atoms),
        Ok(Value::atom(atoms.full))
    );
    let draw_a = mem.read_with_interner(p_inter, &[Value::atom(p_in)], Some(&interner));
    let draw_b = mem.read_with_interner(p_inter, &[Value::atom(p_in)], Some(&interner));
    assert_eq!(draw_a, draw_b);

    // Port read inside Fold: Commutes::All succeeds, Commutes::None rejected (port_policy.rs:53).
    let mut arena = TermArena::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let dom = mk_range(&mut arena, 0, Some(2), false);
    let read_in = arena.alloc(Term::Port(PortOp::Read { port: p_in }));
    let vb = arena.alloc(Term::Var(b));
    let ok_body = mk_prim(&mut arena, Prim::Add, vec![read_in, vb]);
    let ok_func = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: ok_body,
    });
    let fold_ok = arena.alloc(Term::Fold {
        source: dom,
        op: FoldOp::Func {
            func: ok_func,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval_with_ports_and_interner(
            &arena,
            fold_ok,
            &mut env,
            &mut mem,
            atoms,
            EvalConfig::default(),
            &interner,
        ),
        Ok(iv(12))
    );

    let read_none = arena.alloc(Term::Port(PortOp::Read { port: p_none }));
    let bad_func = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: read_none,
    });
    let fold_bad = arena.alloc(Term::Fold {
        source: dom,
        op: FoldOp::Func {
            func: bad_func,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let err = eval_with_ports(
        &arena,
        fold_bad,
        &mut env,
        &mut mem,
        atoms,
        EvalConfig::default(),
    );
    assert!(matches!(
        err,
        Err(KernelError::DisallowedPortInPureRegion { .. })
    ));
}

#[test]
fn demand_take_slice_range_collapse_and_contains_key() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let k_sym = interner.intern("k");
    let v_sym = interner.intern("v");
    let self_sym = interner.intern("self");
    let s_z = interner.intern("z_atom");
    let s_a = interner.intern("a_atom");

    let mut a = TermArena::new();
    let r_incl = mk_range(&mut a, 0, Some(10), true);
    let r_open = mk_range(&mut a, 0, None, false);
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let z3 = lit_i(&mut a, 3);
    let z4 = lit_i(&mut a, 4);
    let z5 = lit_i(&mut a, 5);
    let z6 = lit_i(&mut a, 6);
    let z7 = lit_i(&mut a, 7);
    let z8 = lit_i(&mut a, 8);
    let z10 = lit_i(&mut a, 10);
    let z15 = lit_i(&mut a, 15);
    let z20 = lit_i(&mut a, 20);
    let z99 = lit_i(&mut a, 99);
    let z999 = lit_i(&mut a, 999);
    let vk = a.alloc(Term::Var(k_sym));
    let vv = a.alloc(Term::Var(v_sym));

    let dropped = mk_prim(&mut a, Prim::Drop, vec![r_incl, z2]);
    let mapped = mk_map(&mut a, dropped, k_sym, Some(v_sym), vv);
    let taken = mk_prim(&mut a, Prim::Take, vec![mapped, z6]);
    let sliced = mk_prim(&mut a, Prim::Slice, vec![taken, z1, z5]);
    let empty_slice = mk_prim(&mut a, Prim::Slice, vec![r_incl, z4, z2]);
    let empty_fam = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fix_dom = a.alloc(Term::Fix {
        self_var: self_sym,
        init: empty_fam,
        step: vk,
        kind: FixKind::Definedness {
            key_var: k_sym,
            domain: Some(r_incl),
        },
    });
    let fix_slice = mk_prim(&mut a, Prim::Slice, vec![fix_dom, z1, z4]);
    let open_slice = mk_prim(&mut a, Prim::Slice, vec![r_open, z2, z5]);

    let concrete = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (iv(10), iv(100)),
        (iv(20), iv(200)),
        (iv(30), iv(300)),
    ]))));
    let c_map = mk_map(&mut a, concrete, k_sym, Some(v_sym), vv);
    let c_fam = a.alloc(Term::Fam {
        domain: c_map,
        key_var: k_sym,
        body: vk,
    });
    let c_slice = mk_prim(&mut a, Prim::Slice, vec![c_fam, z1, z3]);
    let c_slice_short = mk_prim(&mut a, Prim::Slice, vec![c_fam, z5, z8]);
    let c_slice_tail = mk_prim(&mut a, Prim::Slice, vec![c_fam, z1, z10]);

    let gt_2 = mk_prim(&mut a, Prim::Gt, vec![vk, z2]);
    let disc = a.alloc(Term::Discard {
        source: r_incl,
        key_var: k_sym,
        val_var: v_sym,
        pred: gt_2,
        mode: DiscardMode::Shallow,
    });
    let disc_take = mk_prim(&mut a, Prim::Take, vec![disc, z4]);
    let empty_tup = a.alloc(Term::Tuple(vec![]));
    let pvec = mk_prim(&mut a, Prim::ArrayPush, vec![empty_tup, z7]);
    let r_small = mk_range(&mut a, 0, Some(2), false);
    let over_drop = mk_prim(&mut a, Prim::Drop, vec![r_small, z5]);
    let str_key = a.alloc(Term::Lit(Value::Str("bad".to_owned())));

    let c1 = mk_prim(&mut a, Prim::ContainsKey, vec![z4, sliced]);
    let c2 = mk_prim(&mut a, Prim::ContainsKey, vec![str_key, sliced]);
    let c3 = mk_prim(&mut a, Prim::ContainsKey, vec![z0, empty_slice]);
    let c4 = mk_prim(&mut a, Prim::At, vec![empty_slice, z0]);
    let c5 = mk_prim(&mut a, Prim::ContainsKey, vec![z2, fix_slice]);
    let c6 = mk_prim(&mut a, Prim::Count, vec![open_slice]);
    let c7 = mk_prim(&mut a, Prim::ContainsKey, vec![z3, open_slice]);
    let c8 = mk_prim(&mut a, Prim::ContainsKey, vec![z20, c_slice]);
    let c9 = mk_prim(&mut a, Prim::ContainsKey, vec![z15, c_slice]);
    let c10 = mk_prim(&mut a, Prim::ContainsKey, vec![z20, c_slice_short]);
    let c11 = mk_prim(&mut a, Prim::ContainsKey, vec![z99, c_slice_tail]);
    let c12 = mk_prim(&mut a, Prim::Count, vec![disc_take]);
    let c13 = mk_prim(&mut a, Prim::ContainsKey, vec![z1, disc]);
    let c14_err = mk_prim(&mut a, Prim::ContainsKey, vec![z0, pvec]);
    let c15 = mk_prim(&mut a, Prim::At, vec![concrete, z999]);
    let c16 = mk_prim(&mut a, Prim::At, vec![r_incl, str_key]);
    let c17 = mk_prim(&mut a, Prim::Count, vec![over_drop]);
    let checks = a.alloc(Term::Tuple(vec![
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c15, c16, c17,
    ]));

    let mut ports = MemoryPorts::new();
    let mut session = EvalSession::with_provenance(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        Digest::from_bytes([1; 32]),
    )
    .with_interner(&interner);
    let out = session.eval(checks);
    assert_eq!(
        out,
        Ok(Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
            Value::atom(atoms.not_found),
            Value::Bool(true),
            iv(3),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
            Value::Bool(false),
            iv(4),
            Value::Bool(false),
            Value::atom(atoms.not_found),
            Value::atom(atoms.out_of_bounds),
            iv(0),
        ]))
    );
    assert_eq!(
        session.eval(c14_err),
        Err(KernelError::TypeMismatch {
            prim: Prim::ContainsKey
        })
    );

    // PMap with symbol keys streamed under eval_with_interner (family_stream.rs:272).
    let mut a2 = TermArena::new();
    let empty_m = a2.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let az = a2.alloc(Term::Lit(Value::atom(s_z)));
    let aa = a2.alloc(Term::Lit(Value::atom(s_a)));
    let one = lit_i(&mut a2, 1);
    let two = lit_i(&mut a2, 2);
    let m1 = mk_prim(&mut a2, Prim::MapSet, vec![empty_m, az, one]);
    let m2 = mk_prim(&mut a2, Prim::MapSet, vec![m1, aa, two]);
    let ord_vals = mk_prim(&mut a2, Prim::OrderedValues, vec![m2]);
    let mut env = BTreeMap::new();
    assert_eq!(
        eval_with_interner(&a2, ord_vals, &mut env, atoms, &interner),
        Ok(Value::Family(BTreeMap::from([
            (iv(0), iv(2)),
            (iv(1), iv(1))
        ])))
    );
}

#[test]
fn round2_queries_demand_stream_pseq_edges() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let self_s = interner.intern("self");
    let m1_s = interner.intern("m1");
    let m2_s = interner.intern("m2");
    let f_s = interner.intern("f");
    let err_a = interner.intern("err_a");

    let mut a = TermArena::new();
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let z3 = lit_i(&mut a, 3);
    let z4 = lit_i(&mut a, 4);
    let z5 = lit_i(&mut a, 5);
    let z6 = lit_i(&mut a, 6);
    let z9 = lit_i(&mut a, 9);
    let z10 = lit_i(&mut a, 10);
    let z20 = lit_i(&mut a, 20);
    let z99 = lit_i(&mut a, 99);
    let z999 = lit_i(&mut a, 999);
    let vk = a.alloc(Term::Var(k));
    let vv = a.alloc(Term::Var(v));
    let fls = a.alloc(Term::Lit(Value::Bool(false)));
    let r2 = mk_range(&mut a, 0, Some(2), false);
    let r3 = mk_range(&mut a, 0, Some(3), false);
    let r5 = mk_range(&mut a, 0, Some(5), false);
    let r10 = mk_range(&mut a, 0, Some(10), false);
    let r_open = mk_range(&mut a, 0, None, false);
    let r5_incl = mk_range(&mut a, 0, Some(5), true);

    // 1. family_queries.rs: Last on empty Discard, Count on empty/clamped Drop/Slice, Last on empty PMap.
    let empty_disc = a.alloc(Term::Discard {
        source: r3,
        key_var: k,
        val_var: v,
        pred: fls,
        mode: DiscardMode::Shallow,
    });
    let q_last_disc = mk_prim(&mut a, Prim::Last, vec![empty_disc]);
    let s_empty = mk_prim(&mut a, Prim::Slice, vec![r5, z4, z2]);
    let q_cnt_empty_s = mk_prim(&mut a, Prim::Count, vec![s_empty]);
    let s_clamp = mk_prim(&mut a, Prim::Slice, vec![r5, z10, z20]);
    let q_cnt_clamp_s = mk_prim(&mut a, Prim::Count, vec![s_clamp]);
    let d_over = mk_prim(&mut a, Prim::Drop, vec![r2, z5]);
    let q_cnt_drop = mk_prim(&mut a, Prim::Count, vec![d_over]);
    // family_stream_step.rs: OrderedValues & First on lazy Fam over-dropped cursor!
    let fam_r2 = a.alloc(Term::Fam {
        domain: r2,
        key_var: k,
        body: vk,
    });
    let d_over_fam = mk_prim(&mut a, Prim::Drop, vec![fam_r2, z5]);
    let q_ord_drop = mk_prim(&mut a, Prim::OrderedValues, vec![d_over_fam]);
    let q_first_drop = mk_prim(&mut a, Prim::First, vec![d_over_fam]);
    let ef = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let pm_one = mk_prim(&mut a, Prim::MapSet, vec![ef, z0, z1]);
    let pm_empty = mk_prim(&mut a, Prim::MapRemove, vec![pm_one, z0]);
    let q_last_pm = mk_prim(&mut a, Prim::Last, vec![pm_empty]);

    // 2. family_demand_ops.rs: try_range_domain Drop+Slice+exclusive+open, domain_source_of Fix, classify_lookup.
    let fam_r10 = a.alloc(Term::Fam {
        domain: r10,
        key_var: k,
        body: vk,
    });
    let d1 = mk_prim(&mut a, Prim::Drop, vec![fam_r10, z1]);
    let sl1 = mk_prim(&mut a, Prim::Slice, vec![d1, z1, z6]);
    let tk1 = mk_prim(&mut a, Prim::Take, vec![sl1, z3]);
    let q_ck_excl = mk_prim(&mut a, Prim::ContainsKey, vec![z3, tk1]);
    let fam_open = a.alloc(Term::Fam {
        domain: r_open,
        key_var: k,
        body: vk,
    });
    let d_open = mk_prim(&mut a, Prim::Drop, vec![fam_open, z2]);
    let tk_open = mk_prim(&mut a, Prim::Take, vec![d_open, z5]);
    let tk_open2 = mk_prim(&mut a, Prim::Take, vec![tk_open, z3]);
    let q_ck_open = mk_prim(&mut a, Prim::ContainsKey, vec![z3, tk_open2]);
    // Also Take(Take(Fam(0..<5), 10), 4) -> lim >= old_excl in try_range_domain (family_demand_ops.rs:151).
    let fam_r5 = a.alloc(Term::Fam {
        domain: r5,
        key_var: k,
        body: vk,
    });
    let tk_wide = mk_prim(&mut a, Prim::Take, vec![fam_r5, z10]);
    let tk_narrow = mk_prim(&mut a, Prim::Take, vec![tk_wide, z4]);
    let q_ck_wide = mk_prim(&mut a, Prim::ContainsKey, vec![z2, tk_narrow]);
    let q_ck_open = a.alloc(Term::Tuple(vec![q_ck_open, q_ck_wide]));
    let non_int_dom = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (iv(10), iv(100)),
        (iv(30), iv(300)),
    ]))));
    let fix_non_r = a.alloc(Term::Fix {
        self_var: self_s,
        init: ef,
        step: vk,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(non_int_dom),
        },
    });
    let sl_fix = mk_prim(&mut a, Prim::Slice, vec![fix_non_r, z0, z2]);
    let q_ck_fix = mk_prim(&mut a, Prim::ContainsKey, vec![z10, sl_fix]);
    // Materialize a non-interval lazy family in-place, then index missing key -> classify_lookup:215,221!
    let lazy_non_int = mk_map(&mut a, non_int_dom, k, Some(v), vv);
    let vm_ni = a.alloc(Term::Var(m1_s));
    let eq_ni = mk_prim(&mut a, Prim::Eq, vec![vm_ni, vm_ni]);
    let at_ni_miss = mk_prim(&mut a, Prim::At, vec![vm_ni, z999]);
    let pair_ni = a.alloc(Term::Tuple(vec![eq_ni, at_ni_miss]));
    let q_at_conc = a.alloc(Term::Let {
        name: m1_s,
        value: lazy_non_int,
        body: pair_ni,
    });
    let drop_rng = mk_prim(&mut a, Prim::Drop, vec![r5_incl, z0]);
    let bad_s = a.alloc(Term::Lit(Value::Str("bad".to_owned())));
    let q_at_rng = mk_prim(&mut a, Prim::At, vec![drop_rng, bad_s]);
    // Cache hit on drop_first_kept_key (family_discard.rs:154) & TopDown boundary/error arms.
    let at_drop_1 = mk_prim(&mut a, Prim::At, vec![d_over_fam, z0]);
    let at_drop_2 = mk_prim(&mut a, Prim::At, vec![d_over_fam, z1]);
    let pair_drop_cache = a.alloc(Term::Tuple(vec![at_drop_1, at_drop_2]));
    let bnd_lit = a.alloc(Term::Lit(Value::atom(atoms.boundary)));
    let err_lit_d = a.alloc(Term::Lit(Value::atom(err_a)));
    let nested_td = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        iv(0),
        Value::Family(BTreeMap::from([
            (iv(1), iv(10)),
            (iv(2), iv(20)),
            (iv(3), iv(30)),
        ])),
    )]))));
    let kp_len = mk_prim(&mut a, Prim::PathLen, vec![vk]);
    let is_top = mk_prim(&mut a, Prim::Eq, vec![kp_len, z1]);
    let is_v10 = mk_prim(&mut a, Prim::Eq, vec![vv, z10]);
    let is_v20 = mk_prim(&mut a, Prim::Eq, vec![vv, z20]);
    let tr_lit = a.alloc(Term::Lit(Value::Bool(true)));
    let inner_br2 = a.alloc(Term::If {
        cond: is_v20,
        then_br: err_lit_d,
        else_br: fls,
    });
    let inner_br1 = a.alloc(Term::If {
        cond: is_v10,
        then_br: bnd_lit,
        else_br: inner_br2,
    });
    let td_pred = a.alloc(Term::If {
        cond: is_top,
        then_br: tr_lit,
        else_br: inner_br1,
    });
    let td_nested = a.alloc(Term::Discard {
        source: nested_td,
        key_var: k,
        val_var: v,
        pred: td_pred,
        mode: DiscardMode::TopDown,
    });
    let q_at_rng = a.alloc(Term::Tuple(vec![q_at_rng, pair_drop_cache, td_nested]));

    // 3. family_demand.rs: cached inner Map inside outer Map chain + Discard miss provenance.
    let add1 = mk_prim(&mut a, Prim::Add, vec![vv, z1]);
    let m1_t = mk_map(&mut a, r3, k, Some(v), add1);
    let vm1 = a.alloc(Term::Var(m1_s));
    let vm2 = a.alloc(Term::Var(m2_s));
    let mul2 = mk_prim(&mut a, Prim::Mul, vec![vv, z2]);
    let m2_t = mk_map(&mut a, vm1, k, Some(v), mul2);
    let at_m1 = mk_prim(&mut a, Prim::At, vec![vm1, z1]);
    let at_m2 = mk_prim(&mut a, Prim::At, vec![vm2, z1]);
    let pair_m = a.alloc(Term::Tuple(vec![at_m1, at_m2]));
    let let_m2 = a.alloc(Term::Let {
        name: m2_s,
        value: m2_t,
        body: pair_m,
    });
    let let_m1 = a.alloc(Term::Let {
        name: m1_s,
        value: m1_t,
        body: let_m2,
    });
    let gt0 = mk_prim(&mut a, Prim::Gt, vec![vk, z0]);
    let disc_gt0 = a.alloc(Term::Discard {
        source: r3,
        key_var: k,
        val_var: v,
        pred: gt0,
        mode: DiscardMode::Shallow,
    });
    let q_ck_disc_miss = mk_prim(&mut a, Prim::ContainsKey, vec![z99, disc_gt0]);
    let q_ck_disc_kept = mk_prim(&mut a, Prim::ContainsKey, vec![z2, disc_gt0]);
    let q_at_disc_drop = mk_prim(&mut a, Prim::At, vec![disc_gt0, z0]);

    // 4. coll_seq_prims.rs: ArrayConcat/ArraySet/ArrayPop/BytesConcat + atom-prop on Lazy PVec/PBytes.
    let err_t = a.alloc(Term::Lit(Value::atom(err_a)));
    let t1 = a.alloc(Term::Tuple(vec![z1]));
    let pv = mk_prim(&mut a, Prim::ArrayPush, vec![t1, z2]);
    let pv_cat = mk_prim(&mut a, Prim::ArrayConcat, vec![pv, pv]);
    let pv_set = mk_prim(&mut a, Prim::ArraySet, vec![pv_cat, z0, z9]);
    let pv_pop = mk_prim(&mut a, Prim::ArrayPop, vec![pv_set]);
    let pv_atom = mk_prim(&mut a, Prim::ArraySet, vec![pv, err_t, z1]);
    let b1 = a.alloc(Term::Lit(Value::Bytes(vec![1])));
    let b2 = a.alloc(Term::Lit(Value::Bytes(vec![2])));
    let pb = mk_prim(&mut a, Prim::BytesConcat, vec![b1, b2]);
    let pb_cat = mk_prim(&mut a, Prim::BytesConcat, vec![pb, pb]);
    let pb_atom = mk_prim(&mut a, Prim::BytesSlice, vec![pb, err_t, z1]);

    // 5. eval_frames.rs: Pattern::Tuple vs non-pvec Lazy (Fam) & Int + dynamic atom App.
    let fam_r3 = a.alloc(Term::Fam {
        domain: r3,
        key_var: k,
        body: vk,
    });
    let m_tup_lazy = a.alloc(Term::Match {
        scrutinee: fam_r3,
        arms: vec![
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(k)]),
                body: z0,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: z1,
            },
        ],
    });
    let m_tup_int = a.alloc(Term::Match {
        scrutinee: z9,
        arms: vec![
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(k)]),
                body: z0,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: z2,
            },
        ],
    });
    let vf = a.alloc(Term::Var(f_s));
    let call_vf = a.alloc(Term::App {
        callee: vf,
        args: vec![z1],
    });
    let dyn_atom_app = a.alloc(Term::Let {
        name: f_s,
        value: err_t,
        body: call_vf,
    });

    let all = a.alloc(Term::Tuple(vec![
        q_last_disc,
        q_cnt_empty_s,
        q_cnt_clamp_s,
        q_cnt_drop,
        q_ord_drop,
        q_first_drop,
        q_last_pm,
        q_ck_excl,
        q_ck_open,
        q_ck_fix,
        q_at_conc,
        q_at_rng,
        let_m1,
        q_ck_disc_miss,
        q_ck_disc_kept,
        q_at_disc_drop,
        pv_pop,
        pv_atom,
        pb_cat,
        pb_atom,
        m_tup_lazy,
        m_tup_int,
        dyn_atom_app,
    ]));
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::with_provenance(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        Digest::from_bytes([9; 32]),
    )
    .with_interner(&interner);
    let nf = Value::atom(atoms.not_found);
    let ea = Value::atom(err_a);
    let bt = Value::Bool(true);
    let td_exp = Value::Family(BTreeMap::from([(
        iv(0),
        Value::Family(BTreeMap::from([(iv(1), iv(1)), (iv(2), ea.clone())])),
    )]));
    let expected_all = Value::Tuple(vec![
        Value::atom(atoms.none),
        iv(0),
        iv(0),
        iv(0),
        Value::Family(BTreeMap::new()),
        Value::atom(atoms.none),
        Value::atom(atoms.none),
        bt.clone(),
        Value::Tuple(vec![bt.clone(), bt.clone()]),
        bt.clone(),
        Value::Tuple(vec![bt.clone(), nf.clone()]),
        Value::Tuple(vec![
            Value::atom(atoms.out_of_bounds),
            Value::Tuple(vec![nf.clone(), nf.clone()]),
            td_exp,
        ]),
        Value::Tuple(vec![iv(2), iv(4)]),
        Value::Bool(false),
        bt,
        nf,
        Value::Tuple(vec![Value::Tuple(vec![iv(9), iv(2), iv(1)]), iv(2)]),
        ea.clone(),
        Value::Bytes(vec![1, 2, 1, 2]),
        ea.clone(),
        iv(1),
        iv(2),
        ea,
    ]);
    assert_eq!(sess.eval(all), Ok(expected_all));
    assert!(!sess.take_lineage().unwrap().is_empty());
}
