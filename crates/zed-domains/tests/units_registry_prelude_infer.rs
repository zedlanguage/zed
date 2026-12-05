//! Comprehensive tests for `UnitDef`/`UnitSpelling` registry laws, cycle
//! detection, import coherence, the complete 948-entry `§4.5`–`§4.6` prelude
//! table, and exact sparse Gaussian elimination generic unit inference (`§4.1`).

use std::error::Error;

use zed_domains::units::{
    PRELUDE_INFO_SPELLING_COUNT, PRELUDE_PHYSICAL_SPELLING_COUNT, PRELUDE_TOTAL_SPELLING_COUNT,
    SI_IEC_PREFIXES, Unit, UnitAxisId, UnitDeclKind, UnitDef, UnitError, UnitInferSolver,
    UnitRegistry, UnitSpelling, UnitTerm, UnitVarId, UnitVec, build_prelude_registry,
    check_unit_cmp, lookup_prefix, register_prelude_into,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or_else(|_| Rat::zero())
}

#[test]
fn prelude_table_exact_948_collision_free_and_unicode_ascii_parity() -> TestRes {
    let mut int = Interner::new();
    let (mut reg, ids) = build_prelude_registry(&mut int)?;

    // Exact §4.4 rule 3 count: 877 physical + 71 info/text = 948 collision-free spellings!
    assert_eq!(PRELUDE_PHYSICAL_SPELLING_COUNT, 877);
    assert_eq!(PRELUDE_INFO_SPELLING_COUNT, 71);
    assert_eq!(PRELUDE_TOTAL_SPELLING_COUNT, 948);
    assert_eq!(reg.spelling_count(), PRELUDE_TOTAL_SPELLING_COUNT);
    assert!(reg.decl_count() > 100);
    assert!(reg.axis_count() > 50);
    assert_eq!(reg.axis_name(ids.meter), Some("m"));
    assert_eq!(reg.axis_name(ids.byte), Some("B"));
    assert_eq!(reg.axis_name(ids.char16), Some("char16"));
    assert_eq!(reg.axis_name(ids.codepoint), Some("codepoint"));
    reg.verify_lookalike_collision_free(&mut int)?;

    // Prefix table verification: 18 SI + 6 IEC = 24 normative prefixes.
    assert_eq!(SI_IEC_PREFIXES.len(), 24);
    assert_eq!(lookup_prefix("k").map(|p| p.factor()), Some(rat(1_000, 1)));
    assert_eq!(lookup_prefix("Ki").map(|p| p.factor()), Some(rat(1_024, 1)));
    assert_eq!(lookup_prefix("μ"), lookup_prefix("µ"));
    assert_eq!(lookup_prefix("μ"), lookup_prefix("u"));
    assert_eq!(lookup_prefix("da"), None);
    assert_eq!(lookup_prefix("h"), None);

    // Alias expansion vs scaled coordinates (§4.1).
    let joule = reg.resolve_text("J", &mut int)?;
    assert_eq!(joule, reg.resolve_text("N m", &mut int)?);
    assert_eq!(joule, reg.resolve_text("W s", &mut int)?);
    assert_eq!(joule, reg.resolve_text("kg m^2/s^2", &mut int)?);
    assert_ne!(
        reg.resolve_text("km", &mut int)?,
        reg.resolve_text("m", &mut int)?
    );

    // Whole-name lookup: `min` is minute (60 s), NEVER milli-inch.
    let min_res = reg.resolve_text_full("min", &mut int)?;
    assert_eq!(
        min_res.base_expansion.base_vec,
        UnitVec::from_axis(ids.second)
    );
    assert_eq!(min_res.base_expansion.rational_factor, rat(60, 1));

    // Angles and kinds (§4.8).
    assert_ne!(
        reg.resolve_text("rad/s", &mut int)?,
        reg.resolve_text("Hz", &mut int)?
    );
    assert_ne!(
        reg.resolve_text("rad^2", &mut int)?,
        reg.resolve_text("sr", &mut int)?
    );
    assert_ne!(reg.resolve_text("N m/rad", &mut int)?, joule);
    assert_ne!(
        reg.resolve_text("Hz", &mut int)?,
        reg.resolve_text("Bq", &mut int)?
    );
    assert_ne!(
        reg.resolve_text("Gy", &mut int)?,
        reg.resolve_text("Sv", &mut int)?
    );
    assert_ne!(joule, reg.resolve_text("N m #torque", &mut int)?);
    assert_eq!(
        reg.resolve_text("kBq", &mut int)?.kind,
        Some(ids.kind_activity)
    );
    assert_eq!(
        reg.resolve_text("Ci", &mut int)?.kind,
        Some(ids.kind_activity)
    );
    assert_eq!(
        reg.resolve_text("radiationRad", &mut int)?.kind,
        Some(ids.kind_absorbed_dose)
    );
    assert_eq!(
        reg.resolve_text("rem", &mut int)?.kind,
        Some(ids.kind_dose_equivalent)
    );
    assert_eq!(reg.resolve_text("%", &mut int)?.kind, Some(ids.kind_ratio));

    // Unicode / ASCII / word / spelling parity across SI, non-SI, and info/text units.
    let parity_groups: &[&[&str]] = &[
        &[
            "μm",
            "µm",
            "um",
            "micrometre",
            "microMetre",
            "micrometer",
            "microMeter",
            "micron",
        ],
        &["fm", "femtometre", "femtoMetre", "fermi", "Fermi"],
        &["kΩ", "kOhm", "kiloohm", "kiloOhm", "kilohm"],
        &["MΩ", "MOhm", "megaohm", "megaOhm", "megohm"],
        &[
            "Å",
            "Ang",
            "angstrom",
            "Angstrom",
            "angström",
            "Angström",
            "ångstrom",
            "Ångstrom",
            "ångström",
            "Ångström",
        ],
        &["°C", "degC", "℃", "celsius", "Celsius"],
        &["K", "kelvin", "Kelvin", "degK", "°K"],
        &["°", "deg", "degree"],
        &["′", "arcmin", "'", "arcminute"],
        &["″", "arcsec", "\"", "arcsecond"],
        &[
            "mL",
            "ml",
            "mℓ",
            "millilitre",
            "milliLitre",
            "milliliter",
            "milliLiter",
        ],
        &["KiB", "kibibyte", "kibiByte"],
        &["Mbit", "megabit", "megaBit"],
        &["A", "ampere", "Ampere", "ampère", "Ampère"],
        &["Oe", "oersted", "Oersted", "ørsted", "Ørsted"],
        &["R", "roentgen", "Roentgen", "röntgen", "Röntgen"],
        &["darcy", "Darcy"],
        &["svedberg", "Svedberg"],
    ];
    for group in parity_groups {
        let first = reg.resolve_text(group[0], &mut int)?;
        for &alias in &group[1..] {
            assert_eq!(
                reg.resolve_text(alias, &mut int)?,
                first,
                "parity mismatch between `{}` and `{alias}`",
                group[0]
            );
        }
    }

    // Text count units are pairwise incompatible base coordinates (§4.6).
    let b = reg.resolve_text("B", &mut int)?;
    let c16 = reg.resolve_text("char16", &mut int)?;
    let cp = reg.resolve_text("codepoint", &mut int)?;
    assert_ne!(b, c16);
    assert_ne!(b, cp);
    assert_ne!(c16, cp);

    // Exact symbolic base expansions (`bit`, `KiB`, `eV`, `pc`, `km^(1/2)`).
    let bit_full = reg.resolve_text_full("bit", &mut int)?;
    let byte_full = reg.resolve_text_full("B", &mut int)?;
    assert_eq!(
        bit_full
            .base_expansion
            .rational_ratio_to(&byte_full.base_expansion),
        Some(rat(1, 8))
    );
    let km_sqrt = reg.resolve_text_full("km^(1/2)", &mut int)?;
    let m_sqrt = reg.resolve_text_full("m^(1/2)", &mut int)?;
    assert!(
        !km_sqrt
            .base_expansion
            .has_rational_ratio_to(&m_sqrt.base_expansion)
    );
    let km_sq_back = km_sqrt
        .base_expansion
        .mul_pow(&km_sqrt.base_expansion, &Rat::one());
    assert_eq!(km_sq_back.rational_factor, rat(1_000, 1));
    assert!(km_sq_back.fractional_factors.is_empty());

    // BaseExpansion edge cases: exp==0, mismatched base_vec ratio, cancelling & accumulating radicals.
    assert_eq!(
        km_sqrt
            .base_expansion
            .mul_pow(&byte_full.base_expansion, &Rat::zero()),
        km_sqrt.base_expansion
    );
    assert_eq!(
        km_sqrt
            .base_expansion
            .rational_ratio_to(&byte_full.base_expansion),
        None
    );
    let km_cancel = km_sqrt
        .base_expansion
        .mul_pow(&km_sqrt.base_expansion, &rat(-1, 1));
    assert!(km_cancel.base_vec.is_one());
    assert!(km_cancel.fractional_factors.is_empty());
    let km_third = reg.resolve_text_full("km^(1/3)", &mut int)?;
    let km_two_thirds = km_third
        .base_expansion
        .mul_pow(&km_third.base_expansion, &Rat::one());
    assert_eq!(km_two_thirds.fractional_factors.len(), 1);
    assert_eq!(km_two_thirds.fractional_factors[0].1, rat(2, 3));

    // Regressions for P0 scale-factor overflow retention & P1 exact rational-root collapse.
    {
        // Overflowing integer powers MUST stay preserved in `fractional_factors` and fail closed.
        let km_10k = reg.resolve_text_full("km^5000 km^5000", &mut int)?;
        let m_10k = reg.resolve_text_full("m^10000", &mut int)?;
        assert!(!km_10k.base_expansion.fractional_factors.is_empty());
        assert_eq!(
            km_10k
                .base_expansion
                .rational_ratio_to(&m_10k.base_expansion),
            None
        );

        let km_5k_frac = reg.resolve_text_full("km^(1/2) km^(9999/2)", &mut int)?;
        let m_5k = reg.resolve_text_full("m^5000", &mut int)?;
        assert!(!km_5k_frac.base_expansion.fractional_factors.is_empty());
        assert_eq!(
            km_5k_frac
                .base_expansion
                .rational_ratio_to(&m_5k.base_expansion),
            None
        );

        // Identical overflowing powers still cancel exactly to 1.
        let km_5k = reg.resolve_text_full("km^5000", &mut int)?;
        assert_eq!(
            km_5k
                .base_expansion
                .rational_ratio_to(&km_5k.base_expansion),
            Some(Rat::one())
        );

        // Degree > MAX_ROOT_DEGREE and product bit-overflow fail closed cleanly.
        let km_r300 = reg.resolve_text_full("km^(1/300)", &mut int)?;
        let m_r300 = reg.resolve_text_full("m^(1/300)", &mut int)?;
        assert_eq!(
            km_r300
                .base_expansion
                .rational_ratio_to(&m_r300.base_expansion),
            None
        );
        let prod_ov = reg.resolve_text_full("km^(400/3) cm^(-400/3)", &mut int)?;
        assert_eq!(
            prod_ov
                .base_expansion
                .rational_ratio_to(&reg.resolve_text_full("1", &mut int)?.base_expansion),
            None
        );

        // Exact rational root ratios and `check_unit_cmp` across prelude units.
        let exact_root_cases: &[(&str, &str, Rat)] = &[
            ("ha^(1/2)", "m", rat(100, 1)),
            ("h^(1/2)", "s^(1/2)", rat(60, 1)),
            ("cm^(1/2)", "m^(1/2)", rat(1, 10)),
            ("MiB^(1/2)", "B^(1/2)", rat(1_024, 1)),
            ("km^(1/3)", "m^(1/3)", rat(10, 1)),
            ("km^(1/2)", "mm^(1/2)", rat(1_000, 1)),
            ("km^(1/2) mm^(1/2)", "m", Rat::one()),
            ("ha^(1/4) km^(1/3)", "m^(5/6)", rat(100, 1)),
        ];
        for &(lhs_txt, rhs_txt, ref want) in exact_root_cases {
            let l = reg.resolve_text_full(lhs_txt, &mut int)?;
            let r = reg.resolve_text_full(rhs_txt, &mut int)?;
            assert_eq!(
                l.base_expansion.rational_ratio_to(&r.base_expansion),
                Some(want.clone()),
                "ratio mismatch for `{lhs_txt}` vs `{rhs_txt}`"
            );
            assert_eq!(check_unit_cmp(&l.unit, &r.unit, &reg)?, Unit::one());
        }
        // Negative controls: irrational roots still rejected cleanly.
        assert_eq!(
            km_sqrt
                .base_expansion
                .rational_ratio_to(&m_sqrt.base_expansion),
            None
        );
        assert!(check_unit_cmp(&km_sqrt.unit, &m_sqrt.unit, &reg).is_err());
        let deg_full = reg.resolve_text_full("°", &mut int)?;
        let rad_full = reg.resolve_text_full("rad", &mut int)?;
        assert_eq!(
            deg_full
                .base_expansion
                .rational_ratio_to(&rad_full.base_expansion),
            None
        );
    }

    // Empty text, raw unknown axis expansion, out-of-bounds accessors, and non-matching repairs (`m02`).
    assert_eq!(reg.resolve_text("", &mut int)?, Unit::one());
    assert_eq!(reg.axis_name(UnitAxisId(99_999)), None);
    assert_eq!(reg.resolved_by_axis(UnitAxisId(99_999)), None);
    let raw_exp = reg.expand_vec_to_base(&UnitVec::from_axis(UnitAxisId(99_999)));
    assert_eq!(raw_exp.base_vec, UnitVec::from_axis(UnitAxisId(99_999)));
    assert!(matches!(
        reg.resolve_text("m02", &mut int),
        Err(UnitError::UndeclaredUnit { repairs, .. }) if repairs.is_empty()
    ));
    assert!(matches!(
        reg.resolve_text("m/unknownDenom", &mut int),
        Err(UnitError::UndeclaredUnit { .. })
    ));
    assert!(matches!(
        reg.resolve_text("m / s", &mut int),
        Err(UnitError::ParseError { .. })
    ));
    assert!(matches!(
        reg.resolve_text_full("m / s", &mut int),
        Err(UnitError::ParseError { .. })
    ));
    let mut empty_reg = UnitRegistry::new();
    assert!(matches!(
        empty_reg.resolve_text("KB", &mut int),
        Err(UnitError::UndeclaredUnit { repairs, .. }) if repairs.is_empty()
    ));

    // Undeclared closed repair suggestions (§4.2, §4.4, §4.6).
    let repair_cases: &[(&str, &[&str])] = &[
        ("m2", &["m^2"]),
        ("metres", &["metre"]),
        ("bytes", &["byte"]),
        ("bits", &["bit"]),
        ("codepoints", &["codepoint"]),
        ("KB", &["kB", "KiB"]),
        ("Kb", &["kbit", "Kibit"]),
        ("Mb", &["Mbit", "MB"]),
        ("Gb", &["Gbit", "GB"]),
        ("Tb", &["Tbit", "TB"]),
        ("char", &["char16", "codepoint"]),
        ("chars", &["char16", "codepoint"]),
        ("k\u{2126}", &["kΩ"]),
    ];
    for &(bad, want) in repair_cases {
        let err = reg.resolve_text(bad, &mut int);
        assert!(
            matches!(err, Err(UnitError::UndeclaredUnit { .. })),
            "expected UndeclaredUnit for `{bad}`, got {err:?}"
        );
        if let Err(UnitError::UndeclaredUnit { repairs, .. }) = err {
            for &w in want {
                assert!(
                    repairs.iter().any(|r| r == w),
                    "undeclared `{bad}` expected repair `{w}`, got {repairs:?}"
                );
            }
        }
    }

    // Point unit forbidden in compounds/powers/logs & conflicting kinds rejected.
    assert!(matches!(
        reg.resolve_text("°C m", &mut int),
        Err(UnitError::PointUnitInCompound { .. })
    ));
    assert!(matches!(
        reg.resolve_text("°C^2", &mut int),
        Err(UnitError::PointUnitInCompound { .. })
    ));
    assert!(matches!(
        reg.resolve_text("log(°C)", &mut int),
        Err(UnitError::PointUnitInCompound { .. })
    ));
    assert!(matches!(
        reg.resolve_text("log(Bq)", &mut int),
        Err(UnitError::InvalidOp { op: "log", .. })
    ));
    assert!(matches!(
        reg.resolve_text("Bq #other", &mut int),
        Err(UnitError::ConflictingKinds)
    ));
    assert_eq!(reg.resolve_text("log(1)", &mut int)?, Unit::one());
    Ok(())
}

#[test]
fn registry_laws_coherence_cycles_and_lookalike_collision_detection() -> TestRes {
    let mut int = Interner::new();
    let mut reg = UnitRegistry::new();

    // Law violations (§4.3).
    let mut neg_factor = UnitDef::derived("bad", "m");
    neg_factor.factor = Rat::zero();
    assert!(matches!(
        reg.register_def(neg_factor),
        Err(UnitError::NonPositiveFactor { .. })
    ));

    let mut bad_base = UnitDef::base("b1");
    bad_base.factor = rat(2, 1);
    assert!(matches!(
        reg.register_def(bad_base),
        Err(UnitError::BaseNotUnitScale { .. })
    ));

    let mut bad_point = UnitDef::derived("pt", "m");
    bad_point.offset = rat(10, 1);
    bad_point.prefixes = vec!["k".to_owned()];
    assert!(matches!(
        reg.register_def(bad_point),
        Err(UnitError::PointUnitHasPrefixes { .. })
    ));

    let mut bad_prefix = UnitDef::base("b2");
    bad_prefix.prefixes = vec!["da".to_owned()];
    assert!(matches!(
        reg.register_def(bad_prefix),
        Err(UnitError::UnknownPrefix { .. })
    ));

    let bad_name = UnitDef::base("1bad");
    assert!(matches!(
        reg.register_def(bad_name),
        Err(UnitError::InvalidUnitName { .. })
    ));
    let mut bad_ascii = UnitDef::base("ok1");
    bad_ascii.ascii = Some("bad name".to_owned());
    assert!(matches!(
        reg.register_def(bad_ascii),
        Err(UnitError::InvalidUnitName { .. })
    ));
    let mut bad_sym = UnitDef::base("ok2");
    bad_sym.symbols = vec!["9x".to_owned()];
    assert!(matches!(
        reg.register_def(bad_sym),
        Err(UnitError::InvalidUnitName { .. })
    ));

    // Diamond import idempotence vs conflicting redeclaration.
    let m_def = UnitDef::base("m");
    let id1 = reg.register_def(m_def.clone())?;
    let id2 = reg.register_def(m_def)?;
    assert_eq!(id1, id2);
    assert_eq!(
        reg.decl(id1).map(|d| d.classify()),
        Some(UnitDeclKind::Base)
    );

    let mut m_conflict = UnitDef::base("m");
    m_conflict.words = vec!["meter".to_owned()];
    assert!(matches!(
        reg.register_def(m_conflict),
        Err(UnitError::ConflictingDeclaration { .. })
    ));

    // Atomic rollback on intra-declaration or cross-declaration spelling collision.
    let mut self_col = UnitDef::base("x");
    self_col.symbols = vec!["kx".to_owned()];
    self_col.prefixes = vec!["k".to_owned()];
    let before = reg.decl_count();
    assert!(matches!(
        reg.register_def(self_col),
        Err(UnitError::SpellingCollision { .. })
    ));
    assert_eq!(reg.decl_count(), before);

    // Spelling diamond import vs conflict vs invalid name.
    let sp = UnitSpelling {
        spelling: "mtr".to_owned(),
        means: "m".to_owned(),
    };
    let s1 = reg.register_spelling(sp.clone())?;
    let s2 = reg.register_spelling(sp)?;
    assert_eq!(s1, s2);
    assert!(matches!(
        reg.register_spelling(UnitSpelling {
            spelling: "mtr".to_owned(),
            means: "m^2".to_owned(),
        }),
        Err(UnitError::ConflictingDeclaration { .. })
    ));
    assert!(matches!(
        reg.register_spelling(UnitSpelling {
            spelling: "1bad".to_owned(),
            means: "m".to_owned(),
        }),
        Err(UnitError::InvalidUnitName { .. })
    ));

    // Lookalike collision across distinct meanings caught in O(t log t).
    let mut reg_la = UnitRegistry::new();
    let _ = reg_la.register_def(UnitDef::base("\u{03A9}"))?;
    let _ = reg_la.register_def(UnitDef::base("\u{2126}"))?;
    assert!(matches!(
        reg_la.verify_lookalike_collision_free(&mut int),
        Err(UnitError::SpellingCollision { .. })
    ));

    // Cycle detection listing every declaration on the cycle (J -> W -> J).
    let mut cyc = UnitRegistry::new();
    let _ = cyc.register_def(UnitDef::base("s"))?;
    let _ = cyc.register_def(UnitDef::derived("J", "W s"))?;
    let _ = cyc.register_def(UnitDef::derived("W", "J/s"))?;
    let cyc_res = cyc.ensure_expanded(&mut int);
    assert!(
        matches!(cyc_res, Err(UnitError::AliasCycle { .. })),
        "expected AliasCycle, got {cyc_res:?}"
    );
    if let Err(UnitError::AliasCycle { cycle }) = cyc_res {
        assert_eq!(cycle.first(), cycle.last());
        assert!(cycle.contains(&"J".to_owned()));
        assert!(cycle.contains(&"W".to_owned()));
    }

    // Derived scaled/point referencing a point unit is rejected.
    let mut pt_bad = UnitRegistry::new();
    let _ = pt_bad.register_def(UnitDef::base("K"))?;
    let mut cel = UnitDef::derived("°C", "K");
    cel.offset = rat(27_315, 100);
    let _ = pt_bad.register_def(cel)?;
    let mut scaled_pt = UnitDef::derived("kC", "°C");
    scaled_pt.factor = rat(1_000, 1);
    let _ = pt_bad.register_def(scaled_pt)?;
    assert!(matches!(
        pt_bad.ensure_expanded(&mut int),
        Err(UnitError::PointUnitInCompound { .. })
    ));

    // Cross-collision between UnitDef and UnitSpelling in both directions.
    assert!(matches!(
        reg.register_spelling(UnitSpelling {
            spelling: "m".to_owned(),
            means: "m".to_owned(),
        }),
        Err(UnitError::SpellingCollision { .. })
    ));
    assert!(matches!(
        reg.register_def(UnitDef::base("mtr")),
        Err(UnitError::SpellingCollision { .. })
    ));

    // Spelling -> point unit expansion, spelling chains, diamond DAGs, and spelling cycles.
    let mut sp_reg = UnitRegistry::new();
    let _ = sp_reg.register_def(UnitDef::base("K"))?;
    let mut c_def = UnitDef::derived("°C", "K");
    c_def.offset = rat(27_315, 100);
    let _ = sp_reg.register_def(c_def)?;
    let _ = sp_reg.register_spelling(UnitSpelling {
        spelling: "celAlias".to_owned(),
        means: "°C".to_owned(),
    })?;
    let _ = sp_reg.register_def(UnitDef::derived("sq_k", "k_dup k_dup"))?;
    let _ = sp_reg.register_def(UnitDef::derived("k_dup", "K"))?;
    let _ = sp_reg.register_def(UnitDef::derived("from_sp", "sp_k"))?;
    let _ = sp_reg.register_spelling(UnitSpelling {
        spelling: "sp_k".to_owned(),
        means: "K".to_owned(),
    })?;
    let cel_full = sp_reg.resolve_text_full("celAlias", &mut int)?;
    assert!(cel_full.unit.is_point());
    assert_eq!(
        sp_reg.resolve_text("from_sp", &mut int)?,
        sp_reg.resolve_text("K", &mut int)?
    );

    let mut sp_cyc = UnitRegistry::new();
    let _ = sp_cyc.register_spelling(UnitSpelling {
        spelling: "sa".to_owned(),
        means: "sb".to_owned(),
    })?;
    let _ = sp_cyc.register_spelling(UnitSpelling {
        spelling: "sb".to_owned(),
        means: "sa".to_owned(),
    })?;
    assert!(matches!(
        sp_cyc.verify_lookalike_collision_free(&mut int),
        Err(UnitError::AliasCycle { .. })
    ));
    assert!(matches!(
        sp_cyc.resolve_text("sa", &mut int),
        Err(UnitError::AliasCycle { .. })
    ));
    assert!(matches!(
        sp_cyc.resolve_text_full("sa", &mut int),
        Err(UnitError::AliasCycle { .. })
    ));

    // Invalid parse / undeclared dep / point-in-compound inside a registered UnitDef expression.
    for expr in ["m / s", "noSuchUnit", "°C °C"] {
        let mut bad = UnitRegistry::new();
        let _ = bad.register_def(UnitDef::base("K"))?;
        let mut c2 = UnitDef::derived("°C", "K");
        c2.offset = rat(27_315, 100);
        let _ = bad.register_def(c2)?;
        let _ = bad.register_def(UnitDef::derived("broken", expr))?;
        assert!(bad.ensure_expanded(&mut int).is_err());
    }

    // register_prelude_into error propagation across def conflict, spelling conflict, cycle, and lookalike.
    {
        let mut r_def = UnitRegistry::new();
        let _ = r_def.register_def(UnitDef::base("m"))?;
        assert!(register_prelude_into(&mut r_def, &mut int).is_err());

        let mut r_sp = UnitRegistry::new();
        let _ = r_sp.register_spelling(UnitSpelling {
            spelling: "°K".to_owned(),
            means: "m".to_owned(),
        })?;
        assert!(register_prelude_into(&mut r_sp, &mut int).is_err());

        let mut r_cyc = UnitRegistry::new();
        let _ = r_cyc.register_def(UnitDef::derived("cycA", "cycB"))?;
        let _ = r_cyc.register_def(UnitDef::derived("cycB", "cycA"))?;
        assert!(matches!(
            register_prelude_into(&mut r_cyc, &mut int),
            Err(UnitError::AliasCycle { .. })
        ));

        let mut r_la = UnitRegistry::new();
        let _ = r_la.register_def(UnitDef::base("\u{2126}"))?;
        assert!(matches!(
            register_prelude_into(&mut r_la, &mut int),
            Err(UnitError::SpellingCollision { .. })
        ));
    }
    Ok(())
}

#[test]
fn gaussian_elimination_inference_polymorphic_rational_and_unsat() -> TestRes {
    let m = UnitAxisId(0);
    let s = UnitAxisId(1);
    let kg = UnitAxisId(2);
    let tm = UnitTerm::known(UnitVec::from_axis(m));
    let ts = UnitTerm::known(UnitVec::from_axis(s));
    let tkg = UnitTerm::known(UnitVec::from_axis(kg));

    // 1. sq(x) = x * x -> out = u_x^2 with kernel basis [u_x].
    {
        let mut solver = UnitInferSolver::new();
        let ux = solver.fresh_var();
        let uout = solver.fresh_var();
        solver.add_mul(UnitTerm::var(uout), UnitTerm::var(ux), UnitTerm::var(ux));
        let sol = solver.solve()?;
        assert_eq!(sol.free_vars, vec![ux]);
        assert_eq!(sol.get(uout), Some(&UnitTerm::var(ux).pow(&rat(2, 1))));
    }

    // 2. hypot(x, y): u_x == u_y == u_out -> 1 free var.
    {
        let mut solver = UnitInferSolver::new();
        let (ux, uy, uo) = (solver.fresh_var(), solver.fresh_var(), solver.fresh_var());
        solver.add_eq(UnitTerm::var(ux), UnitTerm::var(uy));
        solver.add_eq(UnitTerm::var(uo), UnitTerm::var(ux));
        let sol = solver.solve()?;
        assert_eq!(sol.free_vars.len(), 1);
        assert_eq!(sol.get(ux), sol.get(uy));
        assert_eq!(sol.get(uy), sol.get(uo));
    }

    // 3. kinetic_energy(mass, vel) = mass * vel^2 with mass=kg, vel=m/s -> kg m^2/s^2.
    {
        let mut solver = UnitInferSolver::new();
        let (um, uv, uv2, ue) = (
            solver.fresh_var(),
            solver.fresh_var(),
            solver.fresh_var(),
            solver.fresh_var(),
        );
        solver.add_eq(UnitTerm::var(um), tkg.clone());
        solver.add_div(UnitTerm::var(uv), tm.clone(), ts.clone());
        solver.add_pow(UnitTerm::var(uv2), UnitTerm::var(uv), &rat(2, 1));
        solver.add_mul(UnitTerm::var(ue), UnitTerm::var(um), UnitTerm::var(uv2));
        let sol = solver.solve()?;
        assert!(sol.free_vars.is_empty());
        let expected_j = tkg.mul(&tm.pow(&rat(2, 1))).div(&ts.pow(&rat(2, 1)));
        assert_eq!(sol.get(ue), Some(&expected_j));
        assert!(sol.get(ue).is_some_and(UnitTerm::is_concrete));
    }

    // 4. Rational exponent extraction: u^2 = m -> u = m^(1/2), and u = sqrt(m^3) -> m^(3/2).
    {
        let mut solver = UnitInferSolver::new();
        let u = solver.fresh_var();
        let w = solver.fresh_var();
        solver.add_eq(UnitTerm::var(u).pow(&rat(2, 1)), tm.clone());
        solver.add_sqrt(UnitTerm::var(w), tm.pow(&rat(3, 1)));
        let sol = solver.solve()?;
        assert_eq!(sol.get(u), Some(&tm.pow(&rat(1, 2))));
        assert_eq!(sol.get(w), Some(&tm.pow(&rat(3, 2))));
    }

    // 5. Dense 3x3 exact rational system: a*b = m^3, b*c = m^2 s, a*c = m s^-1.
    //    Exact unique solution: a = m / s, b = m^2 s, c = 1.
    {
        let mut solver = UnitInferSolver::new();
        let (a, b, c) = (solver.fresh_var(), solver.fresh_var(), solver.fresh_var());
        let (ta, tb, tc) = (UnitTerm::var(a), UnitTerm::var(b), UnitTerm::var(c));
        solver.add_eq(ta.mul(&tb), tm.pow(&rat(3, 1)));
        solver.add_eq(tb.mul(&tc), tm.pow(&rat(2, 1)).mul(&ts));
        solver.add_eq(ta.mul(&tc), tm.div(&ts));
        // Redundant consistent equation should be eliminated cleanly.
        solver.add_eq(ta.mul(&tb).mul(&tc), tm.pow(&rat(3, 1)));
        let sol = solver.solve()?;
        assert!(sol.free_vars.is_empty());
        assert_eq!(sol.get(a), Some(&tm.div(&ts)));
        assert_eq!(sol.get(b), Some(&tm.pow(&rat(2, 1)).mul(&ts)));
        assert_eq!(sol.get(c), Some(&UnitTerm::one()));
    }

    // 6. Underconstrained 2D kernel basis: verify algebraic identity on every equation!
    {
        let mut solver = UnitInferSolver::new();
        solver.ensure_vars(4);
        let vs: Vec<_> = (0..4).map(|i| UnitTerm::var(UnitVarId(i))).collect();
        let eqs = [
            (vs[0].mul(&vs[1]), tm.clone()),
            (vs[2].div(&vs[3]), ts.clone()),
        ];
        for (l, r) in &eqs {
            solver.add_eq(l.clone(), r.clone());
        }
        let sol = solver.solve()?;
        assert_eq!(sol.free_vars.len(), 2);
        for (l, r) in &eqs {
            assert_eq!(sol.apply(l), sol.apply(r));
        }
        // Unmapped higher var passes through sol.apply untouched.
        assert_eq!(
            sol.apply(&UnitTerm::var(UnitVarId(99))),
            UnitTerm::var(UnitVarId(99))
        );
    }

    // 7. Unsatisfiable systems report exact conflicting axes.
    {
        let mut s1 = UnitInferSolver::new();
        s1.add_eq(tm.clone(), ts.clone());
        let r1 = s1.solve();
        assert!(
            matches!(r1, Err(UnitError::DimensionMismatch { .. })),
            "expected DimensionMismatch, got {r1:?}"
        );
        if let Err(UnitError::DimensionMismatch {
            mismatch_axes,
            constraint_index,
            ..
        }) = r1
        {
            assert_eq!(constraint_index, 0);
            assert_eq!(mismatch_axes, vec![m, s]);
        }

        let mut s2 = UnitInferSolver::new();
        let u = s2.fresh_var();
        s2.add_eq(UnitTerm::var(u).pow(&rat(2, 1)), tm.clone());
        s2.add_eq(UnitTerm::var(u).pow(&rat(2, 1)), ts.clone());
        let r2 = s2.solve();
        assert!(
            matches!(r2, Err(UnitError::DimensionMismatch { .. })),
            "expected DimensionMismatch, got {r2:?}"
        );
        if let Err(UnitError::DimensionMismatch { mismatch_axes, .. }) = r2 {
            assert_eq!(mismatch_axes, vec![m, s]);
        }
    }

    // 8. Edge cases: UnitTerm pow(0)/pow(1)/add_scaled(0), trivial 0==0 row, observe_term growth,
    //    ensure_vars no-op shrink, and sparse column cancellation during elimination.
    {
        let v0 = UnitTerm::var(UnitVarId(0));
        assert_eq!(v0.pow(&Rat::zero()), UnitTerm::one());
        assert_eq!(v0.pow(&Rat::one()), v0);
        assert_eq!(v0.add_scaled(&tm, &Rat::zero()), v0);

        let mut solver = UnitInferSolver::default();
        solver.ensure_vars(2);
        solver.ensure_vars(1);
        solver.add_eq(tm.clone(), tm.clone());
        solver.add_eq(UnitTerm::var(UnitVarId(3)), tm.clone());
        let sol = solver.solve()?;
        assert_eq!(sol.get(UnitVarId(3)), Some(&tm));

        // Sparse column cancellation: a*b = m, a/b*c = s, a*b*c = m*s -> pivoting a cancels b in row 2.
        let mut sc = UnitInferSolver::new();
        let (a, b, c) = (sc.fresh_var(), sc.fresh_var(), sc.fresh_var());
        let (ta, tb, tc) = (UnitTerm::var(a), UnitTerm::var(b), UnitTerm::var(c));
        sc.add_eq(ta.mul(&tb), tm.clone());
        sc.add_eq(ta.div(&tb).mul(&tc), ts.clone());
        sc.add_eq(ta.mul(&tb).mul(&tc), tm.mul(&ts));
        let sol_sc = sc.solve()?;
        assert_eq!(sol_sc.get(c), Some(&ts));
        assert_eq!(sol_sc.apply(&ta.mul(&tb)), tm);
        assert_eq!(sol_sc.apply(&ta.div(&tb).mul(&tc)), ts);
    }
    Ok(())
}
