//! Compile-time dead-field projection pruning and rule-level tree-shaking for
//! `struct ... grammar` (`docs/TODO.md §6.0` UMP-8 & Buffa `MessageView` study).
//!
//! Given a target root rule and a set of live projected fields, prunes unused
//! decoded fields, emits a direct static-offset zero-allocation decoder for
//! fixed-width binary structs (skipping dead fields completely), and shakes
//! unreachable rules, scanners, and constant-pool entries from `parser_zir`
//! and `printer_zir`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::Interner;
use zed_syntax::user_grammar::{
    GExpr, GExprId, GrammarExecError, GrammarMode, RelationalConstraint, RuleKind, UserGrammarSpec,
    parse_user_grammar_spec,
};
use zed_zir::{FuncId, TreeShakeRoots, ZirModule, ZirType, validate_module};

use crate::StageLimits;
use crate::grammar_mix::project_emit::{analyze_fixed_binary_layout, emit_direct_projected_parser};
use crate::grammar_mix::{GrammarMixError, stage_user_grammar};
use crate::tree_shake::{prune_unreachable_consts, shake_grammar_module};

/// Projection specification naming a root grammar rule and the subset of its
/// fields needed by downstream consumers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarFieldProjection {
    /// Target root rule to retain and specialize.
    pub root_rule: String,
    /// Set of field names needed from `root_rule` (unused fields are pruned).
    pub live_fields: BTreeSet<String>,
}

impl GrammarFieldProjection {
    /// Builds a projection for `root_rule` retaining `live_fields`.
    #[must_use]
    pub fn new<S, I, F>(root_rule: S, live_fields: I) -> Self
    where
        S: Into<String>,
        I: IntoIterator<Item = F>,
        F: Into<String>,
    {
        Self {
            root_rule: root_rule.into(),
            live_fields: live_fields.into_iter().map(Into::into).collect(),
        }
    }
}

/// Static wire layout for a single live projected field inside a fixed-width
/// binary `struct ... grammar`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectedFieldLayout {
    /// Declared field name.
    pub name: String,
    /// Exact zero-based byte offset in the wire frame.
    pub byte_offset: usize,
    /// Exact byte width (`1`, `2`, `4`, or `8`).
    pub byte_len: usize,
    /// Whether two's-complement sign extension applies (`i8`/`i16`/`i32`/`i64`).
    pub signed: bool,
    /// Byte order (`true` = big-endian, `false` = little-endian).
    pub big_endian: bool,
    /// Lowered ZIR value type.
    pub zir_type: ZirType,
}

/// Output of [`stage_user_grammar_projected`]: pruned & tree-shaken parser and
/// printer ZIR modules plus exact dead-field and compaction telemetry.
#[derive(Clone, Debug)]
pub struct ProjectedGrammarPlan {
    /// Strict grammar mode (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Specialized root rule name.
    pub root_rule: String,
    /// Sorted list of retained fields (requested live fields + constraint deps).
    pub retained_fields: Vec<String>,
    /// Sorted list of dead fields skipped during specialization.
    pub pruned_fields: Vec<String>,
    /// Direct static-offset layouts when fixed-width binary fast path applied.
    pub direct_field_layouts: Vec<ProjectedFieldLayout>,
    /// Exact total wire frame size in bytes when fixed-width binary fast path applied.
    pub total_fixed_bytes: Option<usize>,
    /// Interner backing symbol IDs inside `parser_zir` and `printer_zir`.
    pub zir_interner: Interner,
    /// Validated, pruned, and tree-shaken parser ZIR module.
    pub parser_zir: ZirModule,
    /// Validated and tree-shaken printer ZIR module.
    pub printer_zir: ZirModule,
    /// Parser function count before projection/shaking.
    pub funcs_before: usize,
    /// Parser function count after projection/shaking.
    pub funcs_after: usize,
    /// Parser node count before projection/shaking.
    pub nodes_before: usize,
    /// Parser node count after projection/shaking.
    pub nodes_after: usize,
    /// Total unreachable constant-pool entries compacted across parser + printer.
    pub consts_removed: usize,
}

/// Stages `spec` specialized to `projection`: skips dead fields (emitting a
/// direct static-offset zero-alloc decoder for fixed-width binary structs) and
/// tree-shakes unreachable rules, scanners, and dead constants.
pub fn stage_user_grammar_projected(
    spec: &UserGrammarSpec,
    projection: &GrammarFieldProjection,
    limits: StageLimits,
) -> Result<ProjectedGrammarPlan, GrammarMixError> {
    let rule = spec
        .rules
        .iter()
        .find(|r| spec.sym_str(r.name) == projection.root_rule)
        .ok_or_else(|| {
            GrammarMixError::Exec(GrammarExecError::UnknownRule {
                name: projection.root_rule.clone(),
            })
        })?;
    let base = stage_user_grammar(spec, limits)?;
    let funcs_before = base.parser_zir.funcs.len();
    let nodes_before = base.parser_zir.nodes.len();

    let rule_name = spec.sym_str(rule.name).to_owned();
    let all_fields = collect_rule_field_names(spec, rule.body);
    let retained_set = compute_retained_fields(
        &all_fields,
        &projection.live_fields,
        &rule_name,
        &base.constraints,
    );
    let retained_fields: Vec<String> = retained_set.iter().cloned().collect();
    let pruned_fields: Vec<String> = all_fields
        .iter()
        .filter(|f| !retained_set.contains(f.as_str()))
        .cloned()
        .collect();

    let mut interner = base.zir_interner;
    let printer_fid = find_rule_func(&base.printer_zir, &interner, &rule_name, base.mode, false);
    let (printer_zir, printer_consts_removed) = shake_single_root(base.printer_zir, printer_fid)?;

    let (parser_zir, parser_consts, direct_field_layouts, total_fixed_bytes) = if base.mode
        == GrammarMode::Binary
        && rule.kind == RuleKind::BinaryStruct
        && let Some(layout) = analyze_fixed_binary_layout(spec, rule, &retained_set)
    {
        let mut pz = emit_direct_projected_parser(&mut interner, &rule_name, &layout)?;
        let c_rem = prune_unreachable_consts(&mut pz);
        validate_module(&pz)?;
        (pz, c_rem, layout.live_fields, Some(layout.total_bytes))
    } else {
        let pfid = find_rule_func(&base.parser_zir, &interner, &rule_name, base.mode, true);
        let (mut pz, c_rem) = shake_single_root(base.parser_zir, pfid)?;
        if pz.entry.is_none() {
            pz.entry = pz.funcs.iter_enumerated().next().map(|(f, _)| f);
        }
        (pz, c_rem, Vec::new(), None)
    };
    let funcs_after = parser_zir.funcs.len();
    let nodes_after = parser_zir.nodes.len();
    Ok(ProjectedGrammarPlan {
        mode: base.mode,
        root_rule: rule_name,
        retained_fields,
        pruned_fields,
        direct_field_layouts,
        total_fixed_bytes,
        zir_interner: interner,
        parser_zir,
        printer_zir,
        funcs_before,
        funcs_after,
        nodes_before,
        nodes_after,
        consts_removed: parser_consts + printer_consts_removed,
    })
}

/// Parses Zed grammar source text and stages it with dead-field projection pruning.
pub fn stage_user_grammar_source_projected(
    source: &str,
    projection: &GrammarFieldProjection,
    limits: StageLimits,
) -> Result<ProjectedGrammarPlan, GrammarMixError> {
    let spec = parse_user_grammar_spec(source)?;
    stage_user_grammar_projected(&spec, projection, limits)
}

fn shake_single_root(
    module: ZirModule,
    root: Option<FuncId>,
) -> Result<(ZirModule, usize), GrammarMixError> {
    let Some(fid) = root else {
        return Ok((module, 0));
    };
    match shake_grammar_module(module, &TreeShakeRoots::Explicit(vec![fid])) {
        Ok((shaken, _stats, consts_removed)) => Ok((shaken, consts_removed)),
        Err(_) => Err(GrammarMixError::Zir(zed_zir::ZirError::EmptyGraph)),
    }
}

fn find_rule_func(
    module: &ZirModule,
    interner: &Interner,
    rule_name: &str,
    mode: GrammarMode,
    is_parser: bool,
) -> Option<FuncId> {
    let suffix = match (is_parser, mode) {
        (true, GrammarMode::Text) => "parse_text",
        (true, GrammarMode::Binary) => "parse_bytes",
        (false, GrammarMode::Text) => "serialize_text",
        (false, GrammarMode::Binary) => "serialize_bytes",
    };
    let target = format!("{rule_name}__{suffix}");
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(target.as_str()))
        .map(|(fid, _)| fid)
}

fn collect_rule_field_names(spec: &UserGrammarSpec, root: GExprId) -> BTreeSet<String> {
    let mut fields = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match spec.exprs[eid.0 as usize] {
            GExpr::Seq { start, len } | GExpr::Choice { start, len } => {
                for &c in spec.child_slice(start, len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item {
                capture, primary, ..
            } => {
                if let Some(sym) = capture {
                    fields.insert(spec.sym_str(sym).to_owned());
                }
                stack.push(primary);
            }
            GExpr::Literal(_)
            | GExpr::BytesLit(_)
            | GExpr::CharClass(_)
            | GExpr::Scalar(_)
            | GExpr::RuleRef(_) => {}
        }
    }
    fields
}

fn compute_retained_fields(
    all_fields: &BTreeSet<String>,
    requested: &BTreeSet<String>,
    rule_name: &str,
    constraints: &[RelationalConstraint],
) -> BTreeSet<String> {
    let mut retained: BTreeSet<String> = requested
        .iter()
        .filter(|f| all_fields.contains(f.as_str()))
        .cloned()
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for c in constraints {
            match c {
                RelationalConstraint::FieldCount {
                    rule,
                    list_field,
                    count_field,
                    ..
                } if rule == rule_name
                    && retained.contains(list_field)
                    && all_fields.contains(count_field) =>
                {
                    if retained.insert(count_field.clone()) {
                        changed = true;
                    }
                }
                RelationalConstraint::TaggedUnion {
                    rule,
                    branch_field,
                    tag_field,
                    ..
                } if rule == rule_name
                    && retained.contains(branch_field)
                    && all_fields.contains(tag_field) =>
                {
                    if retained.insert(tag_field.clone()) {
                        changed = true;
                    }
                }
                _ => {}
            }
        }
    }
    retained
}

#[cfg(test)]
mod tests {
    use zed_zir::validate_module;

    use super::{GrammarFieldProjection, stage_user_grammar_source_projected};
    use crate::StageLimits;
    use crate::grammar_mix::GrammarMixError;

    #[expect(clippy::panic, reason = "test assertion helper")]
    fn must_ok<T, E: std::fmt::Debug>(res: Result<T, E>) -> T {
        match res {
            Ok(v) => v,
            Err(e) => panic!("unexpected err: {e:?}"),
        }
    }

    const WIRE_SRC: &str = r#"
        struct UnusedSibling grammar {
            u0: u32 with endian(#big)
            u1: u32 with endian(#big)
        }
        struct TelemetryFrame grammar {
            bytes(0x5A, 0x45)
            ver: u8
            flags: u8
            seq: u32 with endian(#big)
            temp_c: i16 with endian(#little)
            voltage_mv: u16 with endian(#big)
            crc: u32 with endian(#big)
        }
    "#;

    #[test]
    fn projects_single_and_multi_fields_from_fixed_binary_struct() {
        let p1 = stage_user_grammar_source_projected(
            WIRE_SRC,
            &GrammarFieldProjection::new("TelemetryFrame", ["temp_c"]),
            StageLimits::default(),
        );
        let plan = must_ok(p1);
        {
            assert_eq!(plan.retained_fields, vec!["temp_c"]);
            assert_eq!(plan.pruned_fields.len(), 5);
            assert_eq!(plan.total_fixed_bytes, Some(16));
            assert_eq!(plan.direct_field_layouts.len(), 1);
            assert_eq!(plan.direct_field_layouts[0].byte_offset, 8);
            assert!(plan.direct_field_layouts[0].signed);
            assert!(!plan.direct_field_layouts[0].big_endian);
            assert_eq!(plan.funcs_after, 1);
            assert!(plan.funcs_after < plan.funcs_before);
            assert!(plan.nodes_after < plan.nodes_before);
            assert!(validate_module(&plan.parser_zir).is_ok());
            assert!(validate_module(&plan.printer_zir).is_ok());
        }

        let p2 = stage_user_grammar_source_projected(
            WIRE_SRC,
            &GrammarFieldProjection::new("TelemetryFrame", ["ver", "voltage_mv"]),
            StageLimits::default(),
        );
        let plan = must_ok(p2);
        {
            assert_eq!(plan.direct_field_layouts.len(), 2);
            assert_eq!(plan.pruned_fields.len(), 4);
            assert!(validate_module(&plan.parser_zir).is_ok());
        }

        let p0 = stage_user_grammar_source_projected(
            WIRE_SRC,
            &GrammarFieldProjection::new("TelemetryFrame", std::iter::empty::<&str>()),
            StageLimits::default(),
        );
        let plan = must_ok(p0);
        {
            assert!(plan.direct_field_layouts.is_empty());
            assert_eq!(plan.pruned_fields.len(), 6);
            assert!(validate_module(&plan.parser_zir).is_ok());
        }
    }

    #[test]
    fn retains_constraint_deps_and_shakes_variable_and_text_grammars() {
        let var_bin = r#"
            struct DeadRule grammar { a: u16 with endian(#big) }
            struct Packet grammar {
                n: u8
                xs: u8* with length(n)
                tag: u8
                body: (u8 | u16 with endian(#big)) with tagged(tag, 1, 2)
            }
        "#;
        let pv = stage_user_grammar_source_projected(
            var_bin,
            &GrammarFieldProjection::new("Packet", ["xs", "body"]),
            StageLimits::default(),
        );
        let plan = must_ok(pv);
        {
            assert_eq!(plan.retained_fields, vec!["body", "n", "tag", "xs"]);
            assert!(plan.direct_field_layouts.is_empty());
            assert!(plan.funcs_after < plan.funcs_before);
            assert!(validate_module(&plan.parser_zir).is_ok());
        }

        let text_src = r#"
            struct UnusedText grammar { "dead" a: int }
            struct Pair grammar { "(" x: int "," y: int ")" }
        "#;
        let pt = stage_user_grammar_source_projected(
            text_src,
            &GrammarFieldProjection::new("Pair", ["x"]),
            StageLimits::default(),
        );
        let plan = must_ok(pt);
        {
            assert_eq!(plan.retained_fields, vec!["x"]);
            assert_eq!(plan.pruned_fields, vec!["y"]);
            assert!(plan.funcs_after < plan.funcs_before);
            assert!(validate_module(&plan.parser_zir).is_ok());
        }

        let missing = stage_user_grammar_source_projected(
            WIRE_SRC,
            &GrammarFieldProjection::new("DoesNotExist", ["x"]),
            StageLimits::default(),
        );
        assert!(matches!(missing, Err(GrammarMixError::Exec(_))));
    }
}
