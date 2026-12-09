//! Execute selected rows and properties, sharing native code across cache misses.
#![forbid(unsafe_code)]
use super::{
    CacheOptions, PropertyOptions, TestArgs, harness, property,
    verdict::{Cache, UnitKeys},
};
use crate::repl::native;
use anyhow::{Context, Result};
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, TestCaseOutcome, TestSuiteReport, format_word_surface};
use zed_hash::Digest;
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

pub(super) fn run(
    args: &TestArgs,
    opts: &CacheOptions,
    prop: &PropertyOptions,
) -> Result<(TestSuiteReport, usize)> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let harness::Suite {
        unit, rows: plan, ..
    } = harness::open(&args.file, mode, false)?;
    let keys = UnitKeys::new(&unit, mode, args.stack_limit)?;
    let cache = opts.open(&args.file);
    let mut hits = 0;
    let mut cases = Vec::new();
    let mut jit = None;
    let selected = |n: &str| {
        args.only.as_ref().is_none_or(|v| n.contains(v))
            && args.skip.as_ref().is_none_or(|v| !n.contains(v))
    };
    for row in plan {
        if !selected(&row.label) {
            continue;
        }
        let names = row.names;
        let key = keys.key("row", &names, &[]);
        let result = cached(&cache, key, &row.label, &mut hits, &mut jit, &unit, |jit| {
            compare(jit, &unit, names, &row.label, args.stack_limit)
        })?;
        cases.push(result);
    }
    for &(name, def, _) in &unit
        .elaborated()
        .context("missing test unit")?
        .kernel
        .functions
    {
        let label = unit.interner.resolve_or_empty(name);
        if label.starts_with("prop_") && selected(label) {
            let key = keys.key("property", &[name], &[prop.seed, prop.trials as u64]);
            cases.push(cached(
                &cache,
                key,
                label,
                &mut hits,
                &mut jit,
                &unit,
                |jit| property::run(&unit, jit, name, def, prop, args.stack_limit),
            )?);
        }
    }
    let passed = cases.iter().filter(|c| c.passed).count();
    Ok((
        TestSuiteReport {
            passed,
            failed: cases.len() - passed,
            cases,
        },
        hits,
    ))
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
