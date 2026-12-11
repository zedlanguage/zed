//! End-to-end verification of `@idempotentWrite` facet registration and the
//! static EOP combinator effect gate (`Retry`, `Hedge`, `Race`, `PurePar`)
//! (`R9-02c/eop-workflows`, `design/05-09 §§2–4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::idempotent::{E_EOP_NON_IDEMPOTENT_COMBINATOR, EopCombinatorKind};
use zed_check::effects::idempotent_ops::{
    EopCombinatorSite, check_eop_combinator_idempotency, check_unit_eop_combinators,
};
use zed_check::introspect::{DoubleColonCategory, classify_double_colon_read};
use zed_check::{
    CheckConfig, E_FACET_UNKNOWN, EffectTable, ExternalEffects, IdempotentWriteSummary,
    check_unit_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, CallArg, Expr};
use zed_syntax::{ParseOutput, parse_module_with_mode};
use zed_types::{
    FacetKind, FacetRegistry, LangFactCategory, PRELUDE_FACET_COUNT, language_defined_facts,
    prelude_facet_defs,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(16))
}

fn check_source_full(
    src: &str,
    cfg: CheckConfig,
) -> (Interner, ParseOutput, ResolvedUnit, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let prelude = standard_prelude_with_collections(&mut interner);
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, cfg.syntax_mode());
    assert!(
        parsed.errors.is_empty(),
        "parse errors on `{src}`: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors on `{src}`: {:?}",
        resolved.errors
    );
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        cfg,
    );
    (interner, parsed, resolved, typed)
}

#[test]
fn idempotent_write_registered_in_prelude_and_lang_facts() -> TestRes {
    let reg = FacetRegistry::with_prelude();
    assert_eq!(reg.facet_count(), PRELUDE_FACET_COUNT);
    assert_eq!(PRELUDE_FACET_COUNT, 25);

    let fdef = reg
        .get_by_name("idempotentWrite")
        .ok_or("missing prelude facet `idempotentWrite`")?;
    assert_eq!(fdef.kind, FacetKind::Evidence);
    assert!(fdef.has_holds);
    assert!(!fdef.removable);
    fdef.lattice.verify_laws()?;
    assert!(
        prelude_facet_defs()
            .iter()
            .any(|d| d.name == "idempotentWrite")
    );

    let ldef = reg
        .lookup_lang_fact("idempotentWrite")
        .ok_or("missing LANG_FACTS entry `idempotentWrite`")?;
    assert_eq!(ldef.category, LangFactCategory::Effects);
    assert!(!ldef.repeatable);
    assert_eq!(ldef.union_result_atom, None);
    assert!(
        language_defined_facts()
            .iter()
            .any(|f| f.name == "idempotentWrite")
    );

    assert_eq!(
        classify_double_colon_read("idempotentWrite", &reg),
        Some(DoubleColonCategory::AttachedFact)
    );
    Ok(())
}

#[test]
fn eop_combinator_full_effect_matrix_and_negative_controls() {
    assert_eq!(
        EopCombinatorKind::from_name("retry"),
        Some(EopCombinatorKind::Retry)
    );
    assert_eq!(
        EopCombinatorKind::from_name("hedge"),
        Some(EopCombinatorKind::Hedge)
    );
    assert_eq!(
        EopCombinatorKind::from_name("race"),
        Some(EopCombinatorKind::Race)
    );
    assert_eq!(EopCombinatorKind::from_name("other"), None);
    assert_eq!(EopCombinatorKind::Retry.label(), "retry");
    assert_eq!(EopCombinatorKind::Hedge.label(), "hedge");
    assert_eq!(EopCombinatorKind::Race.label(), "race");
    assert_eq!(EopCombinatorKind::PurePar.label(), "&&& / |||");

    let pure_sum = IdempotentWriteSummary::pure();
    let idemp_write = IdempotentWriteSummary::single_idempotent();
    let non_idemp_write = IdempotentWriteSummary::non_idempotent("ledger.debit");

    assert!(pure_sum.allows_pure_par(false));
    assert!(!pure_sum.allows_pure_par(true));
    assert!(!idemp_write.allows_pure_par(false));
    assert!(!non_idemp_write.allows_pure_par(false));

    // Exhaustive matrix over (readsExternal, writesExternal, idempotentWrite, hasKey) x 4 kinds.
    let cases = [
        ("pure", ExternalEffects::PURE, &pure_sum, false),
        ("read_only", ExternalEffects::READS, &pure_sum, false),
        ("write_idemp", ExternalEffects::WRITES, &idemp_write, false),
        ("rw_idemp", ExternalEffects::READ_WRITE, &idemp_write, false),
        (
            "write_non_idemp",
            ExternalEffects::WRITES,
            &non_idemp_write,
            false,
        ),
        (
            "rw_non_idemp",
            ExternalEffects::READ_WRITE,
            &non_idemp_write,
            false,
        ),
        (
            "write_non_idemp_with_key",
            ExternalEffects::WRITES,
            &non_idemp_write,
            true,
        ),
    ];

    for kind in [
        EopCombinatorKind::PurePar,
        EopCombinatorKind::Retry,
        EopCombinatorKind::Hedge,
        EopCombinatorKind::Race,
    ] {
        for &(name, effects, idempotency, has_idempotency_key) in &cases {
            let site = EopCombinatorSite {
                kind,
                effects,
                idempotency,
                has_idempotency_key,
                op_name: name,
                span: sp(),
            };
            let res = check_eop_combinator_idempotency(&site);
            let expected_ok = match kind {
                EopCombinatorKind::PurePar => !effects.reads_external && !effects.writes_external,
                EopCombinatorKind::Retry | EopCombinatorKind::Hedge | EopCombinatorKind::Race => {
                    !effects.writes_external || idempotency.idempotent_write || has_idempotency_key
                }
            };
            assert_eq!(
                res.is_ok(),
                expected_ok,
                "mismatch for kind={kind:?} case={name}: got {res:?}"
            );
            if let Err(diag) = res {
                assert_eq!(diag.code.as_str(), E_EOP_NON_IDEMPOTENT_COMBINATOR);
                if kind != EopCombinatorKind::PurePar {
                    assert!(!diag.repairs.is_empty());
                }
            }
        }
    }
}

#[test]
fn standalone_idempotent_write_passes_both_syntax_modes_with_zero_diags() {
    let legacy_src = r#"
@idempotentWrite
safe_put(x: int) -> int = x + 1;

use_facet(x: int) -> int = {
    local v = x with idempotentWrite(#holds);
    safe_put(v)
};

main() -> int = use_facet(41);
"#;
    let dot_src = r#"
@idempotentWrite
safe_put(x: int) -> int = x + 1;

use_facet(x: int) -> int {
    v = x with idempotentWrite(#holds);
    return safe_put(v);
}

main() -> int = use_facet(41);
"#;
    for (src, cfg) in [
        (legacy_src, CheckConfig::UNIFORM_BLOCKS),
        (dot_src, CheckConfig::DOT_ASSIGN),
    ] {
        let (interner, parsed, resolved, typed) = check_source_full(src, cfg);
        assert!(
            typed.diags.as_slice().is_empty(),
            "expected 0 errors & 0 warnings for standalone `@idempotentWrite`, got {:?}",
            typed.diags
        );
        assert!(
            !typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == E_FACET_UNKNOWN)
        );
        let gate_diags =
            check_unit_eop_combinators(&parsed.arena, &resolved, &typed.effects, &interner);
        assert!(
            gate_diags.is_empty(),
            "unexpected gate diags: {gate_diags:?}"
        );
    }
}

#[test]
fn zed_unit_eop_combinators_gate_retry_hedge_race_and_pure_par() {
    let src = r#"
@foreign(writesExternal: true, idempotentWrite: true)
@idempotentWrite
idemp_put(k: Utf8String, v: Utf8String) -> int = 0;

@foreign(writesExternal: true)
raw_append(msg: Utf8String) -> int = 0;

@foreign(readsExternal: true, writesExternal: false)
ext_read() -> bool = true;

retry(f: () -> int) -> int = f();
hedge(f: () -> int) -> int = f();
race(a: () -> int, b: () -> int) -> int {
    x = a();
    y = b();
    return x + y;
}

ok_combinators() -> bool {
    _ = retry(() -> idemp_put("k", "v"));
    _ = hedge(() -> idemp_put("k", "v"));
    _ = race(() -> idemp_put("k", "a"), () -> idemp_put("k", "b"));
    return (1 == 1) &&& (2 == 2);
}

bad_combinators() -> bool {
    _ = retry(() -> raw_append("x"));
    _ = hedge(() -> raw_append("y"));
    _ = race(() -> idemp_put("k", "ok"), () -> raw_append("bad"));
    return ext_read() &&& true;
}

main() -> int = 0;
"#;
    let (interner, parsed, resolved, typed) = check_source_full(src, CheckConfig::DOT_ASSIGN);
    // Explicitly test the unit-level EOP combinator gate across all sites!
    let gate_diags =
        check_unit_eop_combinators(&parsed.arena, &resolved, &typed.effects, &interner);
    // Expect exactly 4 E_EOP_NON_IDEMPOTENT_COMBINATOR diagnostics:
    // retry(raw_append), hedge(raw_append), race(..., raw_append), and ext_read() &&& true!
    let eop_diags: Vec<&str> = gate_diags
        .iter()
        .filter(|d| d.code.as_str() == E_EOP_NON_IDEMPOTENT_COMBINATOR)
        .map(|d| d.headline.as_str())
        .collect();
    assert_eq!(eop_diags.len(), 4, "got gate diags: {gate_diags:?}");
    assert!(
        eop_diags
            .iter()
            .any(|h| h.contains("`retry`") && h.contains("raw_append"))
    );
    assert!(
        eop_diags
            .iter()
            .any(|h| h.contains("`hedge`") && h.contains("raw_append"))
    );
    assert!(
        eop_diags
            .iter()
            .any(|h| h.contains("`race`") && h.contains("raw_append"))
    );
    assert!(
        eop_diags
            .iter()
            .any(|h| h.contains("&&& / |||") && h.contains("ext_read"))
    );
}

#[test]
fn check_unit_eop_combinators_method_calls_keys_blocks_and_fallbacks() {
    // Directly exercise remaining AST shapes in `check_unit_eop_combinators` & `resolve_eop_thunk`:
    // MethodCall (`retry`/`race` with `idempotencyKey:`), Annotated, empty Block with tail,
    // Name target, Call with non-Name callee, non-EOP calls/methods, and unknown-write fallback.
    let mut interner = Interner::new();
    let retry_s = interner.intern("retry");
    let race_s = interner.intern("race");
    let other_s = interner.intern("other_fn");
    let key_s = interner.intern("idempotencyKey");
    let target_s = interner.intern("ghost_write");
    let annot_s = interner.intern("idempotentWrite");

    let mut ast = AstArena::new();
    let e_lit = ast.alloc_expr(Expr::Bool(true), sp());
    let e_name = ast.alloc_expr(Expr::Name(target_s), sp());
    let e_ann = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![zed_syntax::ast::Annot {
                name: annot_s,
                args: Vec::new(),
                has_parens: false,
                span: sp(),
            }],
            expr: e_name,
        },
        sp(),
    );
    let e_blk = ast.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: Some(e_ann),
        },
        sp(),
    );
    let e_dyn_call = ast.alloc_expr(
        Expr::Call {
            callee: e_lit,
            args: Vec::new(),
        },
        sp(),
    );
    // MethodCall `e_blk.race(e_dyn_call)` without key -> both fail closed when writes_external!
    let _m_bad = ast.alloc_expr(
        Expr::MethodCall {
            receiver: e_blk,
            method: race_s,
            args: vec![CallArg {
                label: None,
                value: Some(e_dyn_call),
                span: sp(),
            }],
        },
        sp(),
    );
    // MethodCall with `idempotencyKey:` -> admitted!
    let _m_keyed = ast.alloc_expr(
        Expr::MethodCall {
            receiver: e_blk,
            method: retry_s,
            args: vec![CallArg {
                label: Some(key_s),
                value: Some(e_lit),
                span: sp(),
            }],
        },
        sp(),
    );
    // Non-EOP Call and MethodCall -> skipped cleanly.
    let e_other = ast.alloc_expr(Expr::Name(other_s), sp());
    let _c_other = ast.alloc_expr(
        Expr::Call {
            callee: e_other,
            args: Vec::new(),
        },
        sp(),
    );
    let _m_other = ast.alloc_expr(
        Expr::MethodCall {
            receiver: e_lit,
            method: other_s,
            args: Vec::new(),
        },
        sp(),
    );
    // Direct Call with literal expr target (fallback pure).
    let e_retry = ast.alloc_expr(Expr::Name(retry_s), sp());
    let _c_pure = ast.alloc_expr(
        Expr::Call {
            callee: e_retry,
            args: vec![CallArg {
                label: None,
                value: Some(e_lit),
                span: sp(),
            }],
        },
        sp(),
    );

    let mut effects = EffectTable::new();
    effects
        .expr_effects
        .insert(e_name.0, ExternalEffects::WRITES);
    effects
        .expr_effects
        .insert(e_dyn_call.0, ExternalEffects::WRITES);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&ast, &[], &interner, &prelude);

    let diags = check_unit_eop_combinators(&ast, &resolved, &effects, &interner);
    assert_eq!(
        diags.len(),
        2,
        "expected 2 diagnostics for unkeyed race receiver+arg: {diags:?}"
    );
    assert!(
        diags
            .iter()
            .all(|d| d.code.as_str() == E_EOP_NON_IDEMPOTENT_COMBINATOR)
    );
}
