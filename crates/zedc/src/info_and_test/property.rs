//! Deterministic integer property generation and coordinate-wise shrinking.
#![forbid(unsafe_code)]
use crate::repl::native;
use anyhow::{Context, Result, bail, ensure};
use clap::Args;
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, TestCaseOutcome};
use zed_hash::SplitMix64;
use zed_intern::SymId;
use zed_rt::OwnedWord;
use zed_types::TypeNode;

#[derive(Args, Debug)]
pub(crate) struct PropertyOptions {
    /// Replay seed for generated integer properties.
    #[arg(long, default_value_t = 0)]
    pub seed: u64,
    /// Number of generated examples per property.
    #[arg(long, default_value_t = 100)]
    pub trials: usize,
}
impl Default for PropertyOptions {
    fn default() -> Self {
        Self {
            seed: 0,
            trials: 100,
        }
    }
}

pub(super) fn run(
    unit: &CompiledUnit,
    jit: &JitModule,
    name: SymId,
    def: zed_resolve::DefId,
    opts: &PropertyOptions,
    limit: u32,
) -> Result<TestCaseOutcome> {
    ensure!(opts.trials > 0, "--trials must be positive");
    let typed = &unit.staged.typed;
    let ty = typed.def_type(def).and_then(|t| typed.arena.get(t));
    let Some(TypeNode::Fn { params, .. }) = ty else {
        bail!("expected a callable property")
    };
    let mut bounds = Vec::new();
    for &param in params {
        let Some(TypeNode::Int(d)) = typed.arena.get(param) else {
            bail!("property parameters must be integers")
        };
        bounds.push(IntegerSamples::new(d)?);
    }
    let mut rng = SplitMix64::new(opts.seed);
    let name_text = unit.interner.resolve_or_empty(name);
    let values = |positions: &[i128]| -> Vec<i64> {
        positions
            .iter()
            .zip(&bounds)
            .map(|(&pos, domain)| domain.value(pos))
            .collect()
    };
    let fails = |positions: &[i128]| -> Result<bool> {
        let args: Vec<_> = values(positions).into_iter().map(OwnedWord::int).collect();
        let refs = args.iter().collect::<Vec<_>>();
        let value = native::call(jit, unit, name, &refs, limit)?;
        match value.boolean {
            Some(pass) => Ok(!pass),
            None => bail!(
                "property {name_text} returned {}, expected bool",
                value.text
            ),
        }
    };
    for trial in 0..opts.trials {
        let mut xs: Vec<_> = bounds
            .iter()
            .map(|domain| i128::from(rng.next_u64()) % domain.count)
            .collect();
        if fails(&xs)? {
            let original = values(&xs);
            shrink(&mut xs, &bounds, &fails)?;
            let xs = values(&xs);
            let actual = format!(
                "counterexample {xs:?} (original {original:?}, seed {}, trial {})",
                opts.seed,
                trial + 1
            );
            return Ok(TestCaseOutcome {
                name: name_text.into(),
                passed: false,
                actual,
                expected: "true".into(),
            });
        }
    }
    Ok(TestCaseOutcome {
        name: name_text.into(),
        passed: true,
        actual: "true".into(),
        expected: "true".into(),
    })
}

fn shrink(
    xs: &mut [i128],
    bounds: &[IntegerSamples],
    fails: &impl Fn(&[i128]) -> Result<bool>,
) -> Result<()> {
    loop {
        let mut changed = false;
        for (i, domain) in bounds.iter().enumerate() {
            let origin = domain.origin;
            let start = xs[i];
            if start == origin {
                continue;
            }
            xs[i] = origin;
            if fails(xs)? {
                changed = true;
                continue;
            }
            let sign = (start - origin).signum();
            let (mut good, mut bad) = (0, (start - origin).abs());
            while bad - good > 1 {
                let mid = good + (bad - good) / 2;
                xs[i] = origin + sign * mid;
                if fails(xs)? {
                    bad = mid;
                } else {
                    good = mid;
                }
            }
            xs[i] = origin + sign * bad;
            changed |= xs[i] != start;
        }
        if !changed {
            return Ok(());
        }
    }
}

/// Rank integers in the intersection of the inferred domain and the native test range.
/// Both random sampling and shrinking operate on ranks, so every trial stays in-domain.
pub(crate) struct IntegerSamples {
    finite: Vec<i64>,
    first: i128,
    step: i128,
    count: i128,
    origin: i128,
}

impl IntegerSamples {
    pub(crate) fn new(d: &zed_domains::IntDomain) -> Result<Self> {
        let interval = d
            .interval()
            .meet(&zed_domains::Interval::from_i64(i64::MIN, i64::MAX));
        let d = zed_domains::IntDomain::reduce(
            interval,
            d.congruence().clone(),
            d.finite_set().cloned(),
        )
        .context("property domain has no signed 64-bit examples")?;
        if let Some(set) = d.finite_set() {
            let finite: Vec<_> = set.iter().filter_map(|n| n.to_i64()).collect();
            let origin = finite
                .iter()
                .enumerate()
                .min_by_key(|(_, x)| x.unsigned_abs())
                .context("empty finite property domain")?
                .0 as i128;
            return Ok(Self {
                count: finite.len() as i128,
                finite,
                first: 0,
                step: 1,
                origin,
            });
        }
        let endpoint = |v: Option<&zed_domains::Bound>| {
            v.and_then(|b| b.as_finite())
                .and_then(|n| n.to_i64())
                .map(i128::from)
        };
        let first = endpoint(d.interval().lo()).context("missing lower property bound")?;
        let last = endpoint(d.interval().hi()).context("missing upper property bound")?;
        let step = d
            .congruence()
            .modulus
            .to_i128()
            .context("property stride exceeds native range")?;
        let count = (last - first) / step + 1;
        let origin = ((-first + step / 2).div_euclid(step)).clamp(0, count - 1);
        Ok(Self {
            finite: Vec::new(),
            first,
            step,
            count,
            origin,
        })
    }

    fn value(&self, rank: i128) -> i64 {
        if self.finite.is_empty() {
            (self.first + self.step * rank) as i64
        } else {
            self.finite[rank as usize]
        }
    }
}
