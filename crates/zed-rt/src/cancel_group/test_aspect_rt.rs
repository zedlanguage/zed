//! Composable deterministic [`TestAspectRunner`] for `R9-02c/eop-workflows`
//! and `zedc test` integration (`timeout`, `repeat`, and SplitMix64 `seeded`
//! aspects bound to [`TestClockRt`]).

#![forbid(unsafe_code)]

use thiserror::Error;

use super::CancelToken;
use super::test_clock_rt::{FiredTimer, TestClockError, TestClockRt};

/// Composable test execution aspect bound by [`TestAspectRunner`] (`zedc test`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TestAspect {
    /// Enforce a virtual elapsed-time ceiling (`#timeout`).
    Timeout {
        /// Maximum virtual milliseconds permitted per attempt.
        limit_ms: u64,
    },
    /// Repeat the test body `count` times (must be `>= 1`).
    Repeat {
        /// Positive repetition count.
        count: usize,
    },
    /// Fix the deterministic SplitMix64 PRNG root seed.
    Seeded {
        /// Base 64-bit deterministic seed.
        seed: u64,
    },
}

/// Typed failure returned by [`TestAspectRunner::run`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TestAspectError<E> {
    /// Invalid aspect configuration (e.g., `Repeat { count: 0 }`).
    #[error("invalid test aspect configuration: {detail}")]
    InvalidConfig {
        /// Static diagnostic explanation.
        detail: &'static str,
    },
    /// Attempt exceeded its virtual [`TestAspect::Timeout`] limit (`#timeout`).
    #[error("#timeout: attempt {attempt} used {elapsed_ms}ms virtual time (limit {limit_ms}ms)")]
    Timeout {
        /// Zero-based attempt index.
        attempt: usize,
        /// Observed virtual elapsed milliseconds.
        elapsed_ms: u64,
        /// Strictest composed timeout limit in milliseconds.
        limit_ms: u64,
    },
    /// Attempt hit virtual clock hang detection (`#clockHang`).
    #[error(transparent)]
    ClockHang(#[from] TestClockError),
    /// Test body returned an error on `attempt`.
    #[error("test body failed on attempt {attempt} (seed={seed:#x})")]
    BodyFailed {
        /// Zero-based attempt index.
        attempt: usize,
        /// Deterministic seed active for this attempt.
        seed: u64,
        /// Underlying body error.
        #[source]
        error: E,
    },
}

/// Per-attempt virtual execution context handed to test bodies by [`TestAspectRunner`].
pub struct TestAspectCtx<'a> {
    clock: &'a mut TestClockRt,
    attempt: usize,
    seed: u64,
    rng_state: u64,
    cancel: CancelToken,
    timeout_limit_ms: Option<u64>,
}

impl<'a> TestAspectCtx<'a> {
    /// Zero-based attempt index within the composed repeat schedule.
    #[inline]
    #[must_use]
    pub const fn attempt(&self) -> usize {
        self.attempt
    }

    /// Deterministic seed derived for this attempt.
    #[inline]
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Returns the next deterministic SplitMix64 pseudo-random `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.rng_state = self.rng_state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        splitmix64(self.rng_state)
    }

    /// Mutable access to this attempt's [`TestClockRt`].
    #[inline]
    pub fn clock_mut(&mut self) -> &mut TestClockRt {
        self.clock
    }

    /// Shared access to this attempt's [`TestClockRt`].
    #[inline]
    #[must_use]
    pub fn clock(&self) -> &TestClockRt {
        self.clock
    }

    /// Cooperative cancellation token for this attempt.
    #[inline]
    #[must_use]
    pub fn cancel_token(&self) -> &CancelToken {
        &self.cancel
    }

    /// Current virtual timestamp in milliseconds.
    #[inline]
    #[must_use]
    pub fn now_ms(&self) -> u64 {
        self.clock.now_ms()
    }

    /// Advances virtual time by `delta_ms` and returns any fired timers.
    pub fn adjust_ms(&mut self, delta_ms: u64) -> Vec<FiredTimer> {
        let fired = self.clock.adjust_ms(delta_ms);
        if let Some(limit) = self.timeout_limit_ms
            && self.clock.now_ms() > limit
        {
            self.cancel.cancel();
        }
        fired
    }
}

/// Summary produced when all composed attempts succeed under [`TestAspectRunner::run`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestAspectReport<T> {
    /// Total attempts executed.
    pub attempts: usize,
    /// Value returned by the final attempt.
    pub final_value: T,
    /// Cumulative virtual milliseconds advanced across all attempts.
    pub total_virtual_ms: u64,
    /// Deterministic seeds used per attempt in execution order.
    pub seeds_used: Vec<u64>,
}

/// Composable runner binding [`TestClockRt`], `timeout`, `repeat`, and `seeded`
/// aspects for deterministic `zedc test` execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestAspectRunner {
    timeout_limit_ms: Option<u64>,
    repeat_count: usize,
    invalid_zero_repeat: bool,
    base_seed: u64,
    hang_threshold: Option<u32>,
}

impl Default for TestAspectRunner {
    fn default() -> Self {
        Self::new()
    }
}

impl TestAspectRunner {
    /// Creates a default single-attempt runner with no timeout and seed `0`.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            timeout_limit_ms: None,
            repeat_count: 1,
            invalid_zero_repeat: false,
            base_seed: 0,
            hang_threshold: None,
        }
    }

    /// Composes one [`TestAspect`] onto this runner.
    ///
    /// Multiple timeouts keep the strictest minimum; multiple repeats multiply.
    #[must_use]
    pub const fn with_aspect(mut self, aspect: TestAspect) -> Self {
        match aspect {
            TestAspect::Timeout { limit_ms } => {
                self.timeout_limit_ms = match self.timeout_limit_ms {
                    Some(prev) if prev < limit_ms => Some(prev),
                    _ => Some(limit_ms),
                };
            }
            TestAspect::Repeat { count } => {
                if count == 0 {
                    self.invalid_zero_repeat = true;
                    self.repeat_count = 0;
                } else if !self.invalid_zero_repeat {
                    self.repeat_count = self.repeat_count.saturating_mul(count);
                }
            }
            TestAspect::Seeded { seed } => {
                self.base_seed = seed;
            }
        }
        self
    }

    /// Shorthand for composing [`TestAspect::Timeout`].
    #[must_use]
    pub const fn with_timeout(self, limit_ms: u64) -> Self {
        self.with_aspect(TestAspect::Timeout { limit_ms })
    }

    /// Shorthand for composing [`TestAspect::Repeat`].
    #[must_use]
    pub const fn with_repeat(self, count: usize) -> Self {
        self.with_aspect(TestAspect::Repeat { count })
    }

    /// Shorthand for composing [`TestAspect::Seeded`].
    #[must_use]
    pub const fn with_seed(self, seed: u64) -> Self {
        self.with_aspect(TestAspect::Seeded { seed })
    }

    /// Configures a custom `#clockHang` poll threshold for each attempt's clock.
    #[must_use]
    pub const fn with_hang_threshold(mut self, threshold: u32) -> Self {
        self.hang_threshold = Some(threshold);
        self
    }

    /// Executes `body` across all composed aspects deterministically.
    pub fn run<T, E, F>(&self, mut body: F) -> Result<TestAspectReport<T>, TestAspectError<E>>
    where
        F: FnMut(&mut TestAspectCtx<'_>) -> Result<T, E>,
    {
        self.run_dyn(&mut body)
    }

    fn validate_repeat(&self) -> Result<usize, &'static str> {
        if self.invalid_zero_repeat || self.repeat_count == 0 {
            Err("TestAspect::Repeat requires count >= 1")
        } else {
            Ok(self.repeat_count)
        }
    }

    fn init_attempt(&self, attempt: usize) -> (TestClockRt, u64, CancelToken) {
        let mut clock = TestClockRt::new();
        if let Some(th) = self.hang_threshold {
            clock = clock.with_hang_threshold(th);
        }
        let seed = splitmix64(self.base_seed ^ (attempt as u64));
        (clock, seed, CancelToken::new())
    }

    fn check_attempt_timeout(
        &self,
        attempt: usize,
        elapsed_ms: u64,
        cancel: &CancelToken,
    ) -> Result<(), (usize, u64, u64)> {
        if let Some(limit_ms) = self.timeout_limit_ms
            && elapsed_ms > limit_ms
        {
            cancel.cancel();
            return Err((attempt, elapsed_ms, limit_ms));
        }
        Ok(())
    }

    fn run_dyn<T, E>(
        &self,
        body: &mut dyn FnMut(&mut TestAspectCtx<'_>) -> Result<T, E>,
    ) -> Result<TestAspectReport<T>, TestAspectError<E>> {
        let repeat_count = self
            .validate_repeat()
            .map_err(|detail| TestAspectError::InvalidConfig { detail })?;
        let mut seeds_used = Vec::with_capacity(repeat_count);
        let mut total_virtual_ms = 0u64;
        let mut attempt = 0usize;
        loop {
            let (mut clock, seed, cancel) = self.init_attempt(attempt);
            seeds_used.push(seed);
            let mut ctx = TestAspectCtx {
                clock: &mut clock,
                attempt,
                seed,
                rng_state: seed,
                cancel,
                timeout_limit_ms: self.timeout_limit_ms,
            };
            let outcome = body(&mut ctx);
            let elapsed_ms = ctx.clock.now_ms();
            if let Err((att, el, lim)) =
                self.check_attempt_timeout(attempt, elapsed_ms, &ctx.cancel)
            {
                return Err(TestAspectError::Timeout {
                    attempt: att,
                    elapsed_ms: el,
                    limit_ms: lim,
                });
            }
            match outcome {
                Ok(val) => {
                    total_virtual_ms = total_virtual_ms.saturating_add(elapsed_ms);
                    attempt += 1;
                    if attempt == repeat_count {
                        return Ok(TestAspectReport {
                            attempts: repeat_count,
                            final_value: val,
                            total_virtual_ms,
                            seeds_used,
                        });
                    }
                }
                Err(error) => {
                    return Err(TestAspectError::BodyFailed {
                        attempt,
                        seed,
                        error,
                    });
                }
            }
        }
    }
}

#[inline]
const fn splitmix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
