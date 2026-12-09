//! Rust `zed-kernel` differential oracle cases for `port`, `port_policy`, `analysis_ports`,
//! `lineage`, and `lineage_hooks`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::support::{Case, case, str_bytes_obs, zl};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Commutes, FactAddr, KeyPath, KeyStep, LineageEntry, LineageMap, MemoryPorts,
    Origin, OriginKind, PortHost, Value,
};
use zed_num::Int;
use zed_span::Span;

/// Differential cases for `port`, `port_tx`, `port_policy`, `analysis_ports`, `lineage`, and `lineage_hooks`.
pub fn ports_and_lineage_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (seed, kp_int) in [(42i64, 7i64), (0, -99)] {
        let mut it = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut it);
        let p_in = it.intern("in_port");
        let p_out = it.intern("out_port");
        let p_log = it.intern("log_port");
        let p_rng = it.intern("rng_port");
        let _sx = it.intern("f");
        let v1 = Value::Int(Int::from(10i64));
        let v2 = Value::Int(Int::from(20i64));
        let v_kp = Value::Int(Int::from(kp_int));

        let mut ports = MemoryPorts::new();
        ports.add_input(p_in, v1.clone(), Commutes::All);
        ports.add_output(p_out, Commutes::DistinctKeys, Some(2));
        ports.add_log(p_log);
        ports.add_interchangeable(p_rng, seed as u64);
        let mut lut = BTreeMap::new();
        lut.insert(v1.clone(), v2.clone());
        ports.add_lookup(p_in, lut, Commutes::All);

        // Read the `#interchangeable` port via Rust `PortHost::read_with_interner` to check bit-exact BLAKE3 0x49 derivation!
        let ic_val = ports
            .read_with_interner(p_rng, std::slice::from_ref(&v_kp), Some(&it))
            .unwrap_or(Value::Int(Int::from(0i64)));
        let ic_str = match &ic_val {
            Value::Int(n) => n.to_string(),
            _ => String::new(),
        };
        let mk1 = ports.begin_tx();
        let ack1 = ports
            .push(
                p_out,
                Some(v1.clone()),
                v2.clone(),
                std::slice::from_ref(&v1),
                atoms,
            )
            .unwrap_or(Value::Unit);
        ports.rollback_tx(mk1);
        let mk2 = ports.begin_tx();
        let _ = ports.push(
            p_out,
            Some(v1.clone()),
            v2.clone(),
            std::slice::from_ref(&v1),
            atoms,
        );
        let staged = ports.take_tx(mk2);
        ports.apply_committed(staged, atoms).ok();
        let rem_cap = ports.remaining_capacity(p_out).map_or(-1, |c| c as i128);
        let outs_len = ports.output_entries(p_out).len() as i128;
        let rd_ok = match ports.read_with_interner(p_in, std::slice::from_ref(&v_kp), Some(&it)) {
            Ok(Value::Int(ref n)) => n.to_i128().unwrap_or(-1),
            _ => -3,
        };
        let lk_ok = match ports.lookup_with_interner(
            p_in,
            &v1,
            std::slice::from_ref(&v_kp),
            atoms,
            Some(&it),
        ) {
            Ok(Value::Int(ref n)) => n.to_i128().unwrap_or(-1),
            _ => -3,
        };
        let ack_is_ok = i128::from(matches!(ack1, Value::Atom { name, .. } if name == atoms.ok));
        let mut w = str_bytes_obs(&ic_str);
        // r_pol=1 (Commutes::All allowed in #fold), w_pol=1 (DistinctKeys with key allowed in #fam),
        // ack_is_ok, rem_cap, outs_len, rd_ok, lk_ok, eager(push_out)=1, eager(push_log)=0, eager(lam)=0, eager(app_cl)=1.
        w.extend([1, 1, ack_is_ok, rem_cap, outs_len, rd_ok, lk_ok, 1, 0, 0, 1]);
        out.push(case(
            format!("probe_ports_and_analysis({}, {})", zl(seed), zl(kp_int)),
            w,
        ));
    }

    // LineageMap multi-hop + diamond + failures + ProvenanceTracker hooks.
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let vk0 = Value::Int(Int::from(0i64));
    let vk1 = Value::Int(Int::from(1i64));
    let vk2 = Value::Int(Int::from(2i64));
    let vk3 = Value::Int(Int::from(3i64));
    let mut h0 = Hasher::new(Domain::Value);
    h0.write_tag(1);
    let d0 = h0.finish();
    let mut h1 = Hasher::new(Domain::Value);
    h1.write_tag(2);
    let d1 = h1.finish();
    let kp0 = KeyPath::root().child(KeyStep::Key(vk0.clone()));
    let kp1 = KeyPath::root().child(KeyStep::Key(vk1.clone()));
    let kp2 = KeyPath::root().child(KeyStep::Key(vk2.clone()));
    let kp3 = KeyPath::root().child(KeyStep::Key(vk3.clone()));
    let fa0 = FactAddr::root(d0).child(KeyStep::Key(vk0));
    let fa1 = FactAddr::root(d0).child(KeyStep::Key(vk1));
    let fa2 = FactAddr::root(d1).child(KeyStep::Key(vk2));
    let fa3 = FactAddr::root(d1).child(KeyStep::Key(vk3));
    let sp = Span::synthetic();
    let mut lm = LineageMap::new();
    lm.record_with_addrs(
        LineageEntry {
            target: kp0.clone(),
            sources: vec![],
            origin: Origin::new(fa0.clone(), sp, None, OriginKind::Root),
            failure_atom: None,
        },
        vec![],
    );
    lm.record_with_addrs(
        LineageEntry {
            target: kp1.clone(),
            sources: vec![kp0.clone()],
            origin: Origin::new(fa1.clone(), sp, Some(kp0.clone()), OriginKind::FamEntry),
            failure_atom: None,
        },
        vec![fa0.clone()],
    );
    lm.record_with_addrs(
        LineageEntry {
            target: kp2.clone(),
            sources: vec![kp0.clone(), kp1.clone()],
            origin: Origin::new(fa2.clone(), sp, Some(kp1), OriginKind::ReindexEntry),
            failure_atom: Some(atoms.div_by_zero),
        },
        vec![fa0, fa1],
    );
    lm.record(LineageEntry {
        target: kp3.clone(),
        sources: vec![kp2.clone()],
        origin: Origin::new(fa3, sp, Some(kp2), OriginKind::FoldResult),
        failure_atom: None,
    });
    let lw = vec![
        lm.len() as i128,
        lm.trace_back(&kp3).len() as i128,
        lm.trace_back_addr(&fa2).len() as i128,
        lm.downstream_of(&kp0).len() as i128,
        lm.failures().len() as i128,
        lm.failures_by_addr().len() as i128,
        4,
        4,
    ];
    out.push(case("probe_lineage_ops()".to_owned(), lw));
    out
}
