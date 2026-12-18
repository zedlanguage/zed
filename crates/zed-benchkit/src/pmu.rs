//! Process-wide multi-thread Linux hardware PMU instruction counter aggregation
//! (`perf_event_open` via `perf-event2`, 100% safe Rust, zero allocations inside
//! metered regions).

#[cfg(target_os = "linux")]
use std::ffi::OsString;
#[cfg(target_os = "linux")]
use std::path::Path;

use crate::measure::validate_pmu_count_and_time;

/// Parses the OS thread ID (`tid`) from the leading token of Linux
/// `/proc/thread-self/stat` (format: `"<tid> (<comm>) <state> ..."`).
#[must_use]
pub(crate) fn parse_proc_stat_tid(stat: &str) -> Option<i32> {
    stat.split_whitespace()
        .next()?
        .parse::<i32>()
        .ok()
        .filter(|&tid| tid > 0)
}

/// Validates a sibling thread's raw PMU sample against kernel multiplexing.
///
/// Unlike the calling thread, a sibling pool worker may remain parked for the
/// entire measurement window (`count == 0`, `time_enabled == 0`, `time_running == 0`),
/// which is valid and contributes `0` instructions. Any multiplexed reading
/// (`time_running != time_enabled`) is rejected as `None`.
#[must_use]
pub(crate) fn validate_sibling_pmu_count_and_time(
    count: u64,
    time_enabled: u64,
    time_running: u64,
) -> Option<u64> {
    (time_running == time_enabled && (time_running > 0 || count == 0)).then_some(count)
}

/// Linux `ESRCH` (`No such process`), returned by `perf_event_open(2)` when a
/// sibling thread exits between `/proc/self/task` scan and counter open.
pub(crate) const LINUX_ESRCH: i32 = 3;

const MAX_EINTR_RETRIES: usize = 64;

/// Retries a fallible syscall wrapper on `ErrorKind::Interrupted` (`EINTR`),
/// bounded to prevent livelock under continuous signal storms.
pub(crate) fn retry_eintr<T>(mut op: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    for _ in 0..MAX_EINTR_RETRIES {
        match op() {
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            res => return res,
        }
    }
    op()
}

#[must_use]
pub(crate) fn is_exited_thread_error(err: &std::io::Error) -> bool {
    err.raw_os_error() == Some(LINUX_ESRCH)
}

/// Sums validated retired-instruction counts from the calling thread and every
/// observed sibling thread, failing closed (`None`) if any counter was
/// multiplexed or overflowed, or if total retired instructions is zero.
#[must_use]
pub(crate) fn aggregate_thread_pmu_counts(
    self_sample: Option<u64>,
    sibling_samples: impl IntoIterator<Item = Option<u64>>,
) -> Option<u64> {
    let mut total = self_sample?;
    for sample in sibling_samples {
        total = total.checked_add(sample?)?;
    }
    (total > 0).then_some(total)
}

#[cfg(target_os = "linux")]
pub(crate) fn collect_sibling_tids<I>(self_tid: i32, entries: I) -> std::io::Result<Vec<i32>>
where
    I: IntoIterator<Item = std::io::Result<OsString>>,
{
    let mut tids = Vec::new();
    for entry in entries {
        let name = entry?;
        if let Some(tid) = name.to_str().and_then(|s| s.parse::<i32>().ok())
            && tid > 0
            && tid != self_tid
        {
            tids.push(tid);
        }
    }
    tids.sort_unstable();
    Ok(tids)
}

#[cfg(target_os = "linux")]
pub(crate) fn discover_sibling_tids_in(
    stat_path: &Path,
    task_dir: &Path,
) -> std::io::Result<Vec<i32>> {
    let stat = std::fs::read_to_string(stat_path)?;
    let self_tid = parse_proc_stat_tid(&stat).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "failed to parse current tid from /proc stat",
        )
    })?;
    let entries = std::fs::read_dir(task_dir)?;
    collect_sibling_tids(self_tid, entries.map(|res| res.map(|e| e.file_name())))
}

#[cfg(target_os = "linux")]
fn build_thread_counter(tid: Option<i32>) -> std::io::Result<perf_event::Counter> {
    retry_eintr(|| {
        let mut builder = perf_event::Builder::new(perf_event::events::Hardware::INSTRUCTIONS);
        if let Some(pid) = tid {
            builder.observe_pid(pid);
        }
        builder
            .inherit(true)
            .read_format(
                perf_event::ReadFormat::TOTAL_TIME_ENABLED
                    | perf_event::ReadFormat::TOTAL_TIME_RUNNING,
            )
            .build()
    })
}

/// Opens `self` plus optional sibling counters using `open_one`, skipping
/// already-exited threads (`ErrorKind::NotFound`) and failing closed (`None`)
/// on any other error so live worker threads are never silently dropped.
pub(crate) fn collect_thread_counters<C>(
    include_process_threads: bool,
    sibling_tids: &[i32],
    mut open_one: impl FnMut(Option<i32>) -> std::io::Result<C>,
) -> Option<(C, Vec<C>)> {
    let self_counter = open_one(None).ok()?;
    let mut sibling_counters = Vec::new();
    if include_process_threads {
        for &tid in sibling_tids {
            if tid <= 0 {
                return None;
            }
            match open_one(Some(tid)) {
                Ok(counter) => sibling_counters.push(counter),
                Err(err) if is_exited_thread_error(&err) => {}
                Err(_) => return None,
            }
        }
    }
    Some((self_counter, sibling_counters))
}

/// Prepared hardware PMU counter set for one measurement sample.
///
/// All `/proc` scans and `Vec<Counter>` allocations happen in [`Self::open`]
/// strictly *outside* the metered allocation window so [`Self::enable`] and
/// [`Self::stop_and_read`] perform zero heap allocations.
pub(crate) struct PmuSession {
    #[cfg(target_os = "linux")]
    self_counter: Option<perf_event::Counter>,
    #[cfg(target_os = "linux")]
    sibling_counters: Vec<perf_event::Counter>,
}

impl PmuSession {
    /// Opens PMU counters for the calling thread and, when
    /// `include_process_threads` is `true`, every live numeric sibling thread
    /// entry in `/proc/self/task` (skipping non-numeric entry names), failing
    /// closed to disabled counters if thread discovery encounters any stat
    /// parse error or directory/entry I/O error.
    #[cfg(target_os = "linux")]
    pub(crate) fn open(include_process_threads: bool) -> Self {
        Self::open_with_paths(
            include_process_threads,
            Path::new("/proc/thread-self/stat"),
            Path::new("/proc/self/task"),
        )
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn open_with_paths(
        include_process_threads: bool,
        stat_path: &Path,
        task_dir: &Path,
    ) -> Self {
        let tids = if include_process_threads {
            let Ok(tids) = discover_sibling_tids_in(stat_path, task_dir) else {
                return Self {
                    self_counter: None,
                    sibling_counters: Vec::new(),
                };
            };
            tids
        } else {
            Vec::new()
        };
        let (self_counter, sibling_counters) =
            collect_thread_counters(include_process_threads, &tids, build_thread_counter)
                .map_or((None, Vec::new()), |(s, sibs)| (Some(s), sibs));
        Self {
            self_counter,
            sibling_counters,
        }
    }

    #[cfg(test)]
    pub(crate) fn disabled() -> Self {
        #[cfg(target_os = "linux")]
        {
            Self {
                self_counter: None,
                sibling_counters: Vec::new(),
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            Self {}
        }
    }

    #[cfg(not(target_os = "linux"))]
    pub(crate) fn open(_include_process_threads: bool) -> Self {
        Self {}
    }

    /// Resets and enables all opened counters without heap allocation or
    /// reopening `perf_event_open(2)` file descriptors across repetitions.
    #[cfg(target_os = "linux")]
    #[inline]
    pub(crate) fn enable(&mut self) -> bool {
        self.self_counter.as_mut().is_some_and(|self_c| {
            retry_eintr(|| self_c.reset()).is_ok()
                && retry_eintr(|| self_c.enable()).is_ok()
                && self.sibling_counters.iter_mut().all(|c| {
                    retry_eintr(|| c.reset()).is_ok() && retry_eintr(|| c.enable()).is_ok()
                })
        })
    }

    #[cfg(not(target_os = "linux"))]
    #[inline]
    pub(crate) fn enable(&mut self) -> bool {
        false
    }

    /// Disables and reads all counters without heap allocation, summing
    /// validated retired instructions across the calling and sibling threads.
    #[cfg(target_os = "linux")]
    pub(crate) fn stop_and_read(&mut self) -> Option<u64> {
        let self_counter = self.self_counter.as_mut()?;
        let mut disabled_ok = retry_eintr(|| self_counter.disable()).is_ok();
        for counter in &mut self.sibling_counters {
            disabled_ok &= retry_eintr(|| counter.disable()).is_ok();
        }
        let self_sample = disabled_ok.then(|| {
            validate_counter_read(
                retry_eintr(|| self_counter.read_count_and_time())
                    .map(|ct| (ct.count, ct.time_enabled, ct.time_running)),
                false,
            )
        });
        let self_val = self_sample.flatten();
        let sibling_vals = self.sibling_counters.iter_mut().map(|c| {
            validate_counter_read(
                retry_eintr(|| c.read_count_and_time())
                    .map(|ct| (ct.count, ct.time_enabled, ct.time_running)),
                true,
            )
        });
        aggregate_thread_pmu_counts(self_val, sibling_vals)
    }

    #[cfg(not(target_os = "linux"))]
    pub(crate) fn stop_and_read(&mut self) -> Option<u64> {
        None
    }
}

/// Converts a raw counter read result into a validated instruction sample,
/// failing closed (`None`) on any I/O or multiplexing error.
#[must_use]
pub(crate) fn validate_counter_read(
    sample: std::io::Result<(u64, u64, u64)>,
    is_sibling: bool,
) -> Option<u64> {
    let (count, enabled, running) = sample.ok()?;
    if is_sibling {
        validate_sibling_pmu_count_and_time(count, enabled, running)
    } else {
        validate_pmu_count_and_time(count, enabled, running)
    }
}
