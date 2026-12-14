use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::Digest;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

use crate::dag::CompileNodeId;
use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};

use super::*;

#[test]
fn walk_else_default_propagate_fuel_and_corrupt_zir_fail_closed() {
    let mut interner = Interner::new();
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (atom_f, ps) = (
        EdgeFact::typed(ZirType::Atom(None)),
        [ParamSpec::new(int_f.clone())],
    );
    let one = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    if let Ok((f0, b0, p0)) = b.begin_function(interner.intern("f0"), &ps, true, sp)
        && let Ok((f1, b1, p1)) = b.begin_function(interner.intern("f1"), &ps, false, sp)
        && let Ok((eb, _)) = b.create_region(RegionKind::ElseBody, &[])
        && let Ok((_, c0)) =
            b.emit_const(eb, ConstVal::Int(zed_num::Int::zero()), int_f.clone(), sp)
        && b.set_region_results(eb, &[c0]).is_ok()
        && let Ok((ed, _)) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f)])
        && let Ok((_, rec)) = b.emit_apply(ed, ApplyTarget::Direct(f1), &[p0[0]], one, sp)
        && b.set_region_results(ed, &rec).is_ok()
        && let Ok((_, eo)) = b.emit_else_handle(b0, eb, &[], Some(ed), &[], one, sp)
        && b.set_region_results(b0, &eo).is_ok()
        && let Ok((_, o1)) = b.emit_apply(b1, ApplyTarget::Indirect, &[p1[0]], one, sp)
        && let Ok((_, o2)) = b.emit_prim(b1, PrimOp::SeqSort, &[o1[0], p1[0]], int_f.clone(), sp)
        && let Ok((_, o3)) = b.emit_apply(b1, ApplyTarget::Direct(f1), &[o2], one, sp)
        && b.set_region_results(b1, &o3).is_ok()
    {
        let mut m = b.finish();
        let mut seen = Vec::new();
        walk_direct_callees(&m, b0, |dst| seen.push(dst));
        assert_eq!(seen, vec![f1]);
        let mut prot = FastHashSet::default();
        assert!(propagate_fuel_protected_bases(
            &m,
            &[f0, FuncId(99)],
            &mut prot
        ));
        assert!(prot.contains(&f1) && region_has_fuel_sensitive_op(&m, b1));
        if let Some(func) = m.funcs.get_mut(f0) {
            func.body = RegionId(99);
        }
        let entry = SpecDedupEntry {
            id: CanonicalSpecId::Shared(0),
            hash: CanonicalSpecHash(Digest::ZERO),
            fact_digest: Digest::ZERO,
            source_def: DefId(0),
            zir_func: Some(f1),
            surviving_params: vec![0],
            effects: ExternalEffects::PURE,
            facts: FactSummary::empty(),
            is_cryptosafe: false,
            is_sanitizer: false,
            merged_keys: Vec::new(),
            merged_clones: vec![7],
        };
        let mut dedup = DeduplicatedSpecUnit::default();
        dedup.table.shared_entries.push(entry);
        let mut fx = RecEffectsTable::default();
        fx.sccs.push(VerifiedSccEffects {
            scc_id: 0,
            dag_node: CompileNodeId(0),
            members: vec![DefId(0)],
            cert: None,
            encoded_cert: None,
            report: None,
            verify_error: None,
        });
        let bad = certify_specialized_rec_sccs(&DenseMap::new(), 1, &dedup, &m, &mut fx, &interner);
        assert_eq!(bad, vec![7]);
    }
}

#[test]
fn index_shared_entries_skips_none_zir_func() {
    let mut entry = SpecDedupEntry {
        id: CanonicalSpecId::Shared(0),
        hash: CanonicalSpecHash(Digest::ZERO),
        fact_digest: Digest::ZERO,
        source_def: DefId(0),
        zir_func: None,
        surviving_params: vec![0],
        effects: ExternalEffects::PURE,
        facts: FactSummary::empty(),
        is_cryptosafe: false,
        is_sanitizer: false,
        merged_keys: Vec::new(),
        merged_clones: Vec::new(),
    };
    let mut table = crate::spec_dedup::SpecDedupTable::default();
    table.shared_entries.push(entry.clone());
    entry.zir_func = Some(FuncId(0));
    table.shared_entries.push(entry);
    let dedup = DeduplicatedSpecUnit {
        table,
        callsite_targets: FastHashMap::default(),
        canonical_to_func: FastHashMap::default(),
        clones_before: 0,
        shared_after: 0,
        duplicates_eliminated: 0,
        dead_params_eliminated: 0,
    };
    assert_eq!(index_shared_entries(&dedup).len(), 1);
}
