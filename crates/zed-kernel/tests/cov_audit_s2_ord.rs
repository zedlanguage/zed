//! Targeted coverage suite for Slice 02 audit remediations across `value_ord.rs`,
//! `pmap.rs`, `fix_tx.rs`, `fix.rs`, `family_fold.rs`, `family_discard.rs`,
//! `family_stream.rs`, `eval_fix_gen.rs`, `coll_prims.rs`, `lineage.rs`,
//! `reduce.rs`, `family_demand.rs`, and `port.rs`.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Closure, Commutes, FamilyId, IntRange, MemoryPorts, PortHost, TermId, Value,
    canonical_value_cmp,
};
use zed_num::{CanonF64, Int, Rat};

#[test]
fn cov_value_ord_all_variants_and_port_sorting() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let z = interner.intern("z_sym");
    let a = interner.intern("a_sym");
    let m = interner.intern("m_sym");
    let p_log = interner.intern("log");
    assert!(z < a);

    let vals = vec![
        Value::Unit,
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(Int::from(1)),
        Value::Int(Int::from(2)),
        Value::Rat(Rat::from_int(Int::from(1))),
        Value::Rat(Rat::from_int(Int::from(2))),
        Value::F64(CanonF64::new(1.0)),
        Value::F64(CanonF64::new(2.0)),
        Value::Str("a".to_owned()),
        Value::Str("b".to_owned()),
        Value::Bytes(vec![1]),
        Value::Bytes(vec![2]),
        Value::Atom {
            name: a,
            payload: vec![Value::Int(Int::from(1))],
        },
        Value::Atom {
            name: a,
            payload: vec![Value::Int(Int::from(2))],
        },
        Value::Atom {
            name: z,
            payload: vec![],
        },
        Value::Tuple(vec![Value::atom(a)]),
        Value::Tuple(vec![Value::atom(z)]),
        Value::Record(BTreeMap::from([
            (a, Value::Int(Int::from(1))),
            (z, Value::Int(Int::from(2))),
        ])),
        Value::Record(BTreeMap::from([(z, Value::Int(Int::from(1)))])),
        Value::KeyPath(vec![Value::atom(a)]),
        Value::KeyPath(vec![Value::atom(z)]),
        Value::Range(IntRange::half_open(Int::from(0), Int::from(2))),
        Value::Range(IntRange::half_open(Int::from(0), Int::from(3))),
        Value::Family(BTreeMap::from([(Value::atom(a), Value::Int(Int::from(1)))])),
        Value::Family(BTreeMap::from([(Value::atom(z), Value::Int(Int::from(1)))])),
        Value::Closure(Closure {
            params: vec![a],
            body: TermId(0),
            captures: BTreeMap::from([(a, Value::Int(Int::from(1)))]),
        }),
        Value::Closure(Closure {
            params: vec![z],
            body: TermId(1),
            captures: BTreeMap::from([(z, Value::Int(Int::from(2)))]),
        }),
        Value::Lazy(FamilyId(0)),
        Value::Lazy(FamilyId(1)),
        Value::UnboundKey,
    ];
    for (i, vi) in vals.iter().enumerate() {
        assert_eq!(canonical_value_cmp(vi, vi, &interner), Ordering::Equal);
        for vj in &vals[(i + 1)..] {
            assert_eq!(canonical_value_cmp(vi, vj, &interner), Ordering::Less);
            assert_eq!(canonical_value_cmp(vj, vi, &interner), Ordering::Greater);
        }
    }

    // Port canonical_values_with_interner edge cases: missing port, key/no-key, keypath lengths, capacity outside tx.
    let mut ports = MemoryPorts::new();
    assert!(
        ports
            .canonical_values_with_interner(m, &interner)
            .is_empty()
    );
    ports.add_output(p_log, Commutes::All, Some(5));
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(z)),
                Value::Int(Int::from(2)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                None,
                Value::Int(Int::from(4)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                None,
                Value::Int(Int::from(1)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(a)),
                Value::Int(Int::from(3)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(a)),
                Value::Int(Int::from(0)),
                &[Value::atom(a), Value::atom(z)],
                atoms,
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    // Exceed capacity outside tx -> #full.
    assert_eq!(
        ports
            .push(p_log, None, Value::Int(Int::from(9)), &[], atoms)
            .unwrap(),
        Value::atom(atoms.full)
    );
    let ordered = ports.canonical_values_with_interner(p_log, &interner);
    assert_eq!(ordered.len(), 5);
    assert_eq!(ordered[0], Value::Int(Int::from(1)));
    assert_eq!(ordered[1], Value::Int(Int::from(4)));
    assert_eq!(ordered[2], Value::Int(Int::from(3)));
    assert_eq!(ordered[3], Value::Int(Int::from(2)));
    assert_eq!(ordered[4], Value::Int(Int::from(0)));
}
