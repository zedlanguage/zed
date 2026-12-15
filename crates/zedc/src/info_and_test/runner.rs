//! Execute selected rows and properties, sharing native code across cache misses.
#![forbid(unsafe_code)]
use super::{
    CacheOptions, GardelTestOptions, PropertyOptions, TestArgs, harness,
    mutate_sites::collect_mutation_sites,
    property,
    verdict::{Cache, MutantSummary, MutantVerdict, UnitKeys, mutant_verdict_key},
};
use crate::repl::native;
use anyhow::{Context, Result, bail};
use zed_codegen::JitModule;
use zed_driver::{
    CompiledUnit, SyntaxMode, TestCaseOutcome, TestSuiteReport, check_black_box_unit,
    format_word_surface, render_black_box_report,
};
use zed_hash::{Digest, FastHashMap};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

fn is_selected(args: &TestArgs, name: &str) -> bool {
    args.only.as_ref().is_none_or(|v| name.contains(v))
        && args.skip.as_ref().is_none_or(|v| !name.contains(v))
}

pub(super) fn run(
    args: &TestArgs,
    opts: &CacheOptions,
    prop: &PropertyOptions,
    gardel: GardelTestOptions,
) -> Result<(TestSuiteReport, usize, Option<MutantSummary>)> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let suite = harness::open(&args.file, mode, false)?;
    if gardel.black_box {
        let bb = check_black_box_unit(&suite.unit, suite.source_len);
        if !bb.passed {
            bail!("{}", render_black_box_report(&bb, args.json));
        }
    }
    let keys = UnitKeys::new(&suite.unit, mode, args.stack_limit)?;
    let cache = opts.open(&args.file);
    let (mut hits, mut cases, mut jit) = (0, Vec::new(), None);
    for row in &suite.rows {
        if is_selected(args, &row.label) {
            let names = row.names;
            let key = keys.key("row", &names, &[]);
            cases.push(cached(
                &cache,
                key,
                &row.label,
                &mut hits,
                &mut jit,
                &suite.unit,
                |j| compare(j, &suite.unit, names, &row.label, args.stack_limit),
            )?);
        }
    }
    run_suite_props(
        &suite, &keys, &cache, args, prop, &mut hits, &mut jit, &mut cases,
    )?;
    let passed = cases.iter().filter(|c| c.passed).count();
    let failed = cases.len() - passed;
    let mutations = if args.mutate && failed == 0 {
        Some(run_cached_mutations_with_suite(
            &suite,
            &keys,
            &cache,
            args,
            prop,
            gardel.max_mutants,
        )?)
    } else {
        None
    };
    Ok((
        TestSuiteReport {
            passed,
            failed,
            cases,
        },
        hits,
        mutations,
    ))
}

#[expect(clippy::too_many_arguments, reason = "internal test-runner pass state")]
fn run_suite_props(
    suite: &harness::Suite,
    keys: &UnitKeys,
    cache: &Cache,
    args: &TestArgs,
    prop: &PropertyOptions,
    hits: &mut usize,
    jit: &mut Option<JitModule>,
    cases: &mut Vec<TestCaseOutcome>,
) -> Result<()> {
    for &(name, def, _) in &suite
        .unit
        .elaborated()
        .context("missing test unit")?
        .kernel
        .functions
    {
        let label = suite.unit.interner.resolve_or_empty(name);
        if label.starts_with("prop_") && is_selected(args, label) {
            let key = keys.key("property", &[name], &[prop.seed, prop.trials as u64]);
            cases.push(cached(cache, key, label, hits, jit, &suite.unit, |j| {
                property::run(&suite.unit, j, name, def, prop, args.stack_limit)
            })?);
        }
    }
    Ok(())
}

fn selected_suite_syms(suite: &harness::Suite, args: &TestArgs) -> Vec<SymId> {
    let mut syms = Vec::new();
    for row in &suite.rows {
        if is_selected(args, &row.label) {
            syms.extend_from_slice(&row.names);
        }
    }
    for &(name, _, _) in suite
        .unit
        .elaborated()
        .map_or(&[][..], |e| e.kernel.functions.as_slice())
    {
        let label = suite.unit.interner.resolve_or_empty(name);
        if label.starts_with("prop_") && is_selected(args, label) {
            syms.push(name);
        }
    }
    syms
}

#[cfg(test)]
pub(super) fn run_cached_mutations(
    args: &TestArgs,
    opts: &CacheOptions,
    prop: &PropertyOptions,
) -> Result<MutantSummary> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let suite = harness::open(&args.file, mode, false)?;
    let keys = UnitKeys::new(&suite.unit, mode, args.stack_limit)?;
    let cache = opts.open(&args.file);
    run_cached_mutations_with_suite(&suite, &keys, &cache, args, prop, None)
}

fn checked_mutant_hash(
    label: &str,
    mutated: &str,
    mode: SyntaxMode,
) -> Option<(CompiledUnit, Digest)> {
    let m_base = native::check(label, mutated, mode).ok()?;
    let elab_hash = m_base
        .elaborated()
        .and_then(|e| zed_zir::alpha_hash_module(&e.module, &m_base.interner).ok())?;
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Cert);
    h.write_str("zedc.mutant.zir.v2");
    h.write_digest(elab_hash);
    if let Some(res) = m_base.residual() {
        let res_hash = zed_zir::alpha_hash_module(&res.residual_module, &m_base.interner).ok()?;
        h.write_bool(true);
        h.write_digest(res_hash);
    } else {
        h.write_bool(false);
    }
    Some((m_base, h.finish()))
}

fn compile_mutant_harness(
    label: &str,
    mutated: &str,
    mode: SyntaxMode,
    m_base: CompiledUnit,
) -> Result<(CompiledUnit, Vec<harness::Case>, JitModule)> {
    let (m_unit, m_rows) = harness::build(label, mutated, mode, m_base)?;
    let jit = native::compile(&m_unit)?;
    Ok((m_unit, m_rows, jit))
}

fn run_cached_mutations_with_suite(
    suite: &harness::Suite,
    keys: &UnitKeys,
    cache: &Cache,
    args: &TestArgs,
    prop: &PropertyOptions,
    max_mutants: Option<usize>,
) -> Result<MutantSummary> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let syms = selected_suite_syms(suite, args);
    let suite_hash = keys.suite_alpha_hash(&syms);
    let source = suite
        .unit
        .sources
        .get(suite.unit.file_id)
        .and_then(|f| f.text().get(..suite.source_len))
        .unwrap_or("");
    let mut sites = collect_mutation_sites(source, mode);
    let discovered_total = sites.len();
    let truncated = max_mutants.is_some_and(|cap| sites.len() > cap);
    if let Some(cap) = max_mutants {
        sites.truncate(cap);
    }
    let label = args.file.display().to_string();
    let mut summary = MutantSummary {
        total: sites.len(),
        discovered_total,
        truncated,
        ..MutantSummary::default()
    };
    let mut mem_cache: FastHashMap<Digest, MutantVerdict> = FastHashMap::default();
    for site in &sites {
        let mut mutated = String::with_capacity(source.len() + site.replacement.len() + 4);
        mutated.push_str(&source[..site.start]);
        mutated.push_str(&site.replacement);
        mutated.push_str(&source[site.end..]);
        let Some((m_base, m_hash)) = checked_mutant_hash(&label, &mutated, mode) else {
            summary.record(MutantVerdict::CompileRejected);
            summary
                .compile_rejected_sites
                .push((site.rule, site.start, site.replacement.clone()));
            continue;
        };
        let key = suite_hash.map(|sh| {
            mutant_verdict_key(m_hash, sh, mode, args.stack_limit, prop.seed, prop.trials)
        });
        if let Some(verdict) = key.and_then(|k| cache.read_mutant(k, &mut mem_cache)) {
            summary.cached_hits += 1;
            summary.record(verdict);
            if verdict == MutantVerdict::Survived {
                summary
                    .surviving_sites
                    .push((site.rule, site.start, site.replacement.clone()));
            }
            continue;
        }
        let verdict = evaluate_mutant(&label, &mutated, mode, m_base, args, prop, &mut summary);
        if let Some(k) = key {
            cache.write_mutant(k, verdict, site.rule, &mut mem_cache)?;
        }
        summary.record(verdict);
        if verdict == MutantVerdict::Survived {
            summary
                .surviving_sites
                .push((site.rule, site.start, site.replacement.clone()));
        }
    }
    Ok(summary)
}

fn evaluate_mutant(
    label: &str,
    mutated: &str,
    mode: SyntaxMode,
    m_base: CompiledUnit,
    args: &TestArgs,
    prop: &PropertyOptions,
    summary: &mut MutantSummary,
) -> MutantVerdict {
    let Ok((m_unit, m_rows, jit)) = compile_mutant_harness(label, mutated, mode, m_base) else {
        return MutantVerdict::Skipped;
    };
    summary.jit_compiles += 1;
    for row in m_rows {
        if !is_selected(args, &row.label) {
            continue;
        }
        if !compare(&jit, &m_unit, row.names, &row.label, args.stack_limit).is_ok_and(|o| o.passed)
        {
            return MutantVerdict::Killed;
        }
    }
    for &(name, def, _) in m_unit
        .elaborated()
        .map_or(&[][..], |e| e.kernel.functions.as_slice())
    {
        let fn_label = m_unit.interner.resolve_or_empty(name);
        if fn_label.starts_with("prop_")
            && is_selected(args, fn_label)
            && !property::run(&m_unit, &jit, name, def, prop, args.stack_limit)
                .is_ok_and(|o| o.passed)
        {
            return MutantVerdict::Killed;
        }
    }
    MutantVerdict::Survived
}

fn cached(
    cache: &Cache,
    key: Option<Digest>,
    name: &str,
    hits: &mut usize,
    jit: &mut Option<JitModule>,
    unit: &CompiledUnit,
    execute: impl FnOnce(&JitModule) -> Result<TestCaseOutcome>,
) -> Result<TestCaseOutcome> {
    if let Some((actual, expected)) = key.and_then(|k| cache.read(k)) {
        *hits += 1;
        return Ok(TestCaseOutcome {
            name: name.into(),
            passed: true,
            actual,
            expected,
        });
    }
    let result = execute(compiled(jit, unit)?)?;
    if let Some(k) = key
        && result.passed
    {
        cache.write(k, &result.actual, &result.expected)?;
    }
    Ok(result)
}

fn compiled<'a>(jit: &'a mut Option<JitModule>, unit: &CompiledUnit) -> Result<&'a JitModule> {
    Ok(match jit {
        Some(jit) => jit,
        slot => slot.insert(native::compile(unit)?),
    })
}

fn compare(
    jit: &JitModule,
    unit: &CompiledUnit,
    names: [SymId; 2],
    label: &str,
    limit: u32,
) -> Result<TestCaseOutcome> {
    let mut rt = RtContext::new(limit);
    let result = compare_in_context(&mut rt, jit, unit, names, label);
    native::check_heap(&rt)?;
    result
}

fn compare_in_context(
    rt: &mut RtContext,
    jit: &JitModule,
    unit: &CompiledUnit,
    names: [SymId; 2],
    label: &str,
) -> Result<TestCaseOutcome> {
    let left = jit.call_by_name_owned(names[0], rt, &[])?;
    let right = match jit.call_by_name_owned(names[1], rt, &[]) {
        Ok(word) => word,
        Err(e) => {
            native::check_release(&rt.heap.release(left))?;
            return Err(e.into());
        }
    };
    let result = compare_values(rt, unit, &left, &right, label);
    native::check_release(&release_pair(rt, [left, right]))?;
    result
}

// Release both results before inspecting either release error.
fn release_pair(rt: &mut RtContext, pair: [OwnedWord; 2]) -> Result<(), zed_rt::ReleaseError> {
    let [left, right] = pair.map(|word| rt.heap.release(word));
    left.and(right)
}

fn compare_values(
    rt: &RtContext,
    unit: &CompiledUnit,
    left: &zed_rt::OwnedWord,
    right: &zed_rt::OwnedWord,
    label: &str,
) -> Result<TestCaseOutcome> {
    let a = left.as_ref(&rt.heap)?;
    let b = right.as_ref(&rt.heap)?;
    Ok(TestCaseOutcome {
        name: label.into(),
        passed: zed_codegen::rt_owned::word_ref_surface_eq(rt, a, b)?,
        actual: format_word_surface(rt, a, &unit.interner),
        expected: format_word_surface(rt, b, &unit.interner),
    })
}

#[cfg(test)]
#[path = "runner_tests.rs"]
mod tests;
