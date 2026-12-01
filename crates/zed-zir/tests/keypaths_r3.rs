//! R3-02a tests for `zed-zir` keypaths, α-invariant BLAKE3 hashing, and on-demand lineage maps.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    BINARY_FLAGS_FULL, ConstVal, EdgeFact, FactAddr, FactAddress, FuncId, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ValueKeyPath, ZirError, ZirModule, ZirType, alpha_hash_func, alpha_hash_module,
    alpha_hash_region, build_zir_lineage, encode_binary, encode_text, validate_module,
    value_fact_addr,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_rich_module(
    interner: &mut Interner,
    func_name: &str,
    param_name: &str,
    origin_label: &str,
    origin_span: Span,
    reverse_keypaths: bool,
    swap_independent_nodes: bool,
) -> Result<(ZirModule, ValueId, ValueId, ValueId), Box<dyn Error>> {
    let f_sym = interner.intern(func_name);
    let p_sym = interner.intern(param_name);
    let lbl_sym = interner.intern(origin_label);
    let fld_x = interner.intern("x");
    let atom_ok = interner.intern("ok");

    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, r0, params) = b.begin_function(
        f_sym,
        &[ParamSpec::named(p_sym, int_f.clone())],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let p0 = params[0];

    let (_, c1) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(1)),
        int_f.clone(),
        Span::synthetic(),
    )?;
    let (_, c2) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(2)),
        int_f.clone(),
        Span::synthetic(),
    )?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[p0, c1], int_f.clone(), Span::synthetic())?;
    let (_, prod) = b.emit_prim(r0, PrimOp::Mul, &[sum, c2], int_f, Span::synthetic())?;
    b.set_region_results(r0, &[prod])?;

    let kp_p0 = ValueKeyPath::root(
        p0,
        KeyPath::from_steps(vec![
            KeyStep::ConstKey(ConstVal::Atom(atom_ok)),
            KeyStep::Field(fld_x),
        ]),
        OriginDescriptor::new(Some(lbl_sym), origin_span),
    );
    let kp_sum = ValueKeyPath::derived(
        sum,
        p0,
        LineageTransform::Widen,
        KeyPath::from_steps(vec![
            KeyStep::DynamicKey(c1),
            KeyStep::Rank(0),
            KeyStep::Gen(-2),
            KeyStep::Wave {
                epoch: 1,
                coords: vec![2, 3],
            },
            KeyStep::Field(fld_x),
            KeyStep::SiteRank(4),
            KeyStep::SeqKey(5),
        ]),
        OriginDescriptor::new(Some(lbl_sym), origin_span),
    );
    let kp_prod = ValueKeyPath::derived(
        prod,
        sum,
        LineageTransform::Repack(vec![1, 0]),
        KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(c2)]),
        OriginDescriptor::with_span(origin_span),
    );

    let mut kps = vec![kp_p0, kp_sum, kp_prod];
    if reverse_keypaths {
        kps.reverse();
    }
    for kp in kps {
        b.attach_keypath(kp)?;
    }
    let mut m = b.finish();
    if swap_independent_nodes {
        let r = m.regions.get_mut(r0).ok_or("missing r0")?;
        r.nodes.swap(0, 1);
    }
    Ok((m, p0, sum, prod))
}

#[test]
fn keypath_descriptor_ops_and_fact_addr() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let atom_k = interner.intern("k");

    let root = KeyPath::root();
    assert!(root.is_empty());
    assert_eq!(root.len(), 0);
    assert!(root.last().is_none());
    assert!(root.parent().is_none());
    assert_eq!(root.show(&interner), "/");
    assert!(!root.has_dynamic_steps());

    let p = root
        .child(KeyStep::ConstKey(ConstVal::Int(Int::from(5))))
        .widen(KeyStep::Field(f_a))
        .child(KeyStep::Rank(1))
        .child(KeyStep::Gen(-4))
        .child(KeyStep::Wave {
            epoch: 2,
            coords: vec![7, 8],
        })
        .child(KeyStep::SiteRank(3))
        .child(KeyStep::SeqKey(9));
    assert_eq!(p.len(), 7);
    assert_eq!(p.last(), Some(&KeyStep::SeqKey(9)));
    assert_eq!(
        p.show(&interner),
        "/.a/key:5/@1/gen:-4/wave:2[7,8]/site:3/seq:9"
    );

    let pref = p.prefix(2);
    assert!(p.starts_with(&pref));
    let tail = p.strip_prefix(&pref).ok_or("strip prefix")?;
    assert_eq!(pref.concat(&tail), p);
    assert_eq!(p.truncate(2), pref);
    assert_eq!(p.parent().ok_or("parent")?.len(), 6);

    let small = KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::Field(f_a)]);
    assert_eq!(
        small.repack(&[1, 0]).ok_or("swap")?.as_slice(),
        &[KeyStep::Field(f_a), KeyStep::Rank(0)]
    );
    assert!(small.repack(&[0]).is_none());
    assert!(small.repack(&[0, 0]).is_none());
    assert!(small.repack(&[0, 2]).is_none());

    let d_static = p.static_digest(&interner).ok_or("static digest")?;
    let dyn_kp = p.child(KeyStep::DynamicKey(ValueId(0)));
    assert!(dyn_kp.has_dynamic_steps());
    assert!(dyn_kp.static_digest(&interner).is_none());
    assert!(dyn_kp.show(&interner).ends_with("/dyn:v0"));

    let const_variants = vec![
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::from(-3)),
        ConstVal::Rat(Rat::new(Int::from(1), Int::from(2))?),
        ConstVal::F64(CanonF64::new(2.5)),
        ConstVal::F32(CanonF32::new(1.25)),
        ConstVal::Str("hi".into()),
        ConstVal::Bytes(vec![0xde, 0xad]),
        ConstVal::Atom(atom_k),
    ];
    for cv in const_variants {
        let step = KeyStep::ConstKey(cv);
        assert!(step.dynamic_value().is_none());
        assert!(step.show(&interner).starts_with("key:"));
    }

    let fa = FactAddr::from_address(FactAddress(d_static), p);
    assert_eq!(fa.static_address(), FactAddress(d_static));
    assert!(fa.digest(&interner).is_some());
    assert!(fa.show(&interner).starts_with("zir:"));
    let fa_dyn = FactAddr::new(d_static, dyn_kp);
    assert!(fa_dyn.digest(&interner).is_none());

    let od_syn = OriginDescriptor::default();
    assert_eq!(od_syn.show(&interner), "<unnamed>@synthetic");
    let od_real = OriginDescriptor::new(Some(f_a), Span::new(FileId(2), BytePos(1), BytePos(9)));
    assert_eq!(od_real.show(&interner), "a@f2:1..9");
    Ok(())
}

#[test]
fn alpha_invariance_and_zero_overhead_for_keypaths() -> TestRes {
    let mut i1 = Interner::new();
    let (m1, _p1, _s1, prod1) = build_rich_module(
        &mut i1,
        "alpha_f",
        "x_param",
        "orig_a",
        Span::new(FileId(1), BytePos(10), BytePos(20)),
        false,
        false,
    )?;

    let mut i2 = Interner::new();
    let _p = i2.intern("pad1");
    let _q = i2.intern("pad2");
    let _r = i2.intern("pad3");
    let (m2, _p2, _s2, prod2) = build_rich_module(
        &mut i2,
        "beta_renamed_fn",
        "y_renamed",
        "different_label",
        Span::new(FileId(9), BytePos(300), BytePos(400)),
        true,
        true,
    )?;

    validate_module(&m1)?;
    validate_module(&m2)?;

    let h1 = alpha_hash_module(&m1, &i1)?;
    let h2 = alpha_hash_module(&m2, &i2)?;
    assert_eq!(h1, h2);
    assert_eq!(
        alpha_hash_func(&m1, FuncId(0), &i1)?,
        alpha_hash_func(&m2, FuncId(0), &i2)?
    );
    assert_eq!(
        alpha_hash_region(&m1, RegionId(0), &i1)?,
        alpha_hash_region(&m2, RegionId(0), &i2)?
    );

    let fa1 = value_fact_addr(&m1, prod1, &i1)?;
    let fa2 = value_fact_addr(&m2, prod2, &i2)?;
    assert_eq!(fa1.static_node_addr, fa2.static_node_addr);

    let mut m3 = m1.clone();
    m3.keypaths[1].transform = LineageTransform::Preserve;
    assert_ne!(alpha_hash_module(&m3, &i1)?, h1);

    let mut m4 = m1.clone();
    m4.keypaths[1].keypath = KeyPath::from_steps(vec![KeyStep::Rank(99)]);
    assert_ne!(alpha_hash_module(&m4, &i1)?, h1);

    let mut m_plain = m1;
    m_plain.keypaths.clear();
    let bin_plain = encode_binary(&m_plain, &i1)?;
    assert_eq!(
        u16::from_le_bytes([bin_plain[6], bin_plain[7]]),
        BINARY_FLAGS_FULL
    );
    let txt_plain = encode_text(&m_plain, &i1)?;
    assert!(!txt_plain.contains("(keypaths"));
    assert_ne!(alpha_hash_module(&m_plain, &i1)?, h1);
    Ok(())
}

#[test]
fn zir_lineage_map_trace_and_standalone_regions() -> TestRes {
    let mut interner = Interner::new();
    let (m, p0, sum, prod) = build_rich_module(
        &mut interner,
        "lin_fn",
        "x",
        "trace_lbl",
        Span::new(FileId(1), BytePos(5), BytePos(15)),
        true,
        false,
    )?;

    let lineage = build_zir_lineage(&m, &interner)?;
    assert_eq!(lineage.len(), 3);
    assert!(!lineage.is_empty());
    assert_eq!(lineage.downstream_of(p0), &[sum]);
    assert_eq!(lineage.downstream_of(sum), &[prod]);
    assert!(lineage.downstream_of(prod).is_empty());
    assert_eq!(lineage.trace_back(prod), vec![prod, sum, p0]);
    assert!(lineage.trace_back(ValueId(999)).is_empty());

    let origin = lineage.origin_of(prod).ok_or("prod origin")?;
    assert_eq!(origin.fact_addr().dynamic_keypath.len(), 2);
    assert_eq!(origin.transform(), &LineageTransform::Repack(vec![1, 0]));
    assert_eq!(origin.keypath().len(), 2);
    assert_eq!(origin.span(), Span::new(FileId(1), BytePos(5), BytePos(15)));
    assert!(origin.label().is_none());
    assert!(origin.show(&interner).contains("zir:"));

    let entry_sum = lineage.get(sum).ok_or("sum entry")?;
    assert_eq!(entry_sum.keypath().len(), 7);
    assert_eq!(
        entry_sum.span(),
        Span::new(FileId(1), BytePos(5), BytePos(15))
    );
    assert_eq!(lineage.fact_addr_of(sum), Some(&entry_sum.fact_addr));
    assert_eq!(lineage.iter().count(), 3);

    let mut m_empty = m;
    m_empty.keypaths.clear();
    let empty_lin = build_zir_lineage(&m_empty, &interner)?;
    assert!(empty_lin.is_empty());
    assert_eq!(
        value_fact_addr(&m_empty, prod, &interner)?.dynamic_keypath,
        KeyPath::root()
    );
    assert!(matches!(
        value_fact_addr(&m_empty, ValueId(999), &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f_solo = interner.intern("solo_fn");
    let (_, r_solo, ps) =
        b.begin_function(f_solo, &[ParamSpec::new(int_f)], false, Span::synthetic())?;
    b.set_region_results(r_solo, &[ps[0]])?;
    b.attach_keypath(ValueKeyPath::root(
        ps[0],
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    let solo_m = b.finish();
    let solo_lin = build_zir_lineage(&solo_m, &interner)?;
    assert_eq!(solo_lin.len(), 1);

    // Out-of-order keypath-only node dependency + PortCall effect node + cross-region param ref.
    let mut b2 = ModuleBuilder::new();
    let f_ord = interner.intern("ord_fn");
    let p_port = interner.intern("log");
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid2, r2, ps2) = b2.begin_function(
        f_ord,
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(EdgeFact::typed(ZirType::State(p_port))),
        ],
        true,
        Span::synthetic(),
    )?;
    b2.set_entry(fid2);
    // Param 1 validly derives from earlier Param 0 in same region.
    b2.attach_keypath(ValueKeyPath::derived(
        ps2[1],
        ps2[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(1)]),
        OriginDescriptor::synthetic(),
    ))?;
    let int_f2 = EdgeFact::typed(ZirType::Int);
    let (_, a_val) = b2.emit_const(
        r2,
        ConstVal::Int(Int::from(7)),
        int_f2.clone(),
        Span::synthetic(),
    )?;
    let (_, b_val) = b2.emit_const(
        r2,
        ConstVal::Int(Int::from(8)),
        int_f2.clone(),
        Span::synthetic(),
    )?;
    // Keypath-only dependency: b_val depends on a_val via source + DynamicKey.
    b2.attach_keypath(ValueKeyPath::derived(
        b_val,
        a_val,
        LineageTransform::Widen,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(a_val)]),
        OriginDescriptor::synthetic(),
    ))?;
    let st_f2 = EdgeFact::typed(ZirType::State(p_port));
    let (_, port_outs) = b2.emit_port_call(
        r2,
        p_port,
        zed_zir::PortOp::Push,
        &[ps2[1], b_val],
        std::slice::from_ref(&st_f2),
        Span::synthetic(),
    )?;
    b2.attach_keypath(ValueKeyPath::derived(
        port_outs[0],
        b_val,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::SiteRank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    // Child Gamma branch whose RegionParam references outer `a_val` and checks sibling scoping.
    let (br0, bp0) =
        b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f2.clone())])?;
    let (_, br0_out) = b2.emit_const(
        br0,
        ConstVal::Int(Int::from(1)),
        int_f2.clone(),
        Span::synthetic(),
    )?;
    b2.set_region_results(br0, &[br0_out])?;
    let (br1, _bp1) =
        b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f2.clone())])?;
    let (_, br1_out) = b2.emit_const(
        br1,
        ConstVal::Int(Int::from(2)),
        int_f2.clone(),
        Span::synthetic(),
    )?;
    b2.set_region_results(br1, &[br1_out])?;
    let (_, g_outs) = b2.emit_gamma(
        r2,
        ps2[0],
        &[a_val],
        &[br0, br1],
        std::slice::from_ref(&int_f2),
        Span::synthetic(),
    )?;
    b2.attach_keypath(ValueKeyPath::derived(
        bp0[0],
        a_val,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    b2.set_region_results(r2, &[g_outs[0]])?;

    let mut m_ord = b2.finish();
    // Build lineage over fan-out from a_val -> [b_val, bp0[0]] (exercises multi-downstream push).
    let lin_ord = build_zir_lineage(&m_ord, &interner)?;
    assert_eq!(lin_ord.downstream_of(a_val).len(), 2);
    let h_in_order = alpha_hash_module(&m_ord, &interner)?;
    // Reverse nodes a_val and b_val in region.nodes: RegionHasher topo-sorts via keypath dep!
    m_ord.regions.get_mut(r2).ok_or("r2")?.nodes.swap(0, 1);
    validate_module(&m_ord)?;
    assert_eq!(alpha_hash_module(&m_ord, &interner)?, h_in_order);

    // Cross-branch non-dominating NodeOutput keypath ref fails validation AND direct hashing.
    let mut m_bad_scope = m_ord;
    m_bad_scope.keypaths.push(ValueKeyPath::derived(
        br0_out,
        br1_out,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    assert!(matches!(
        validate_module(&m_bad_scope),
        Err(ZirError::ScopeViolation { .. })
    ));
    assert!(matches!(
        alpha_hash_module(&m_bad_scope, &interner),
        Err(ZirError::ScopeViolation { .. })
    ));
    // Param referencing non-dominating value directly hashed hits RegionParam error branch.
    let mut m_bad_param = m_bad_scope;
    m_bad_param.keypaths.pop();
    m_bad_param.keypaths[0].source = Some(br1_out);
    assert!(matches!(
        alpha_hash_module(&m_bad_param, &interner),
        Err(ZirError::ScopeViolation { .. })
    ));
    Ok(())
}
