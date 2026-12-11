//! Plain-text and RFC 8259 JSON rendering for `zedc test` hardening probes
//! (`--distrust`, `--hostile`, `--fault-all`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_driver::JsonWriter;

use super::hardening::{DistrustFnResult, FaultAllSummary, HostileProfileVerdict};

pub(super) fn render_json(
    file: &str,
    ok: bool,
    distrust: Option<&[DistrustFnResult]>,
    hostile: Option<&[HostileProfileVerdict]>,
    fault: Option<&FaultAllSummary>,
) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.test.hardening.v1");
    w.field_str("file", file);
    w.field_bool("ok", ok);
    if let Some(ds) = distrust {
        w.begin_field_obj("distrust");
        let total_probes: usize = ds.iter().map(|r| r.probes_run).sum();
        let total_failures: usize = ds.iter().map(|r| r.failures.len()).sum();
        w.field_usize("functions_probed", ds.len());
        w.field_usize("probes_run", total_probes);
        w.field_usize("failures", total_failures);
        w.begin_field_arr("results");
        for r in ds {
            w.begin_obj();
            w.field_str("function", &r.name);
            w.field_usize("probes_run", r.probes_run);
            w.field_bool("passed", r.failures.is_empty());
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
    }
    if let Some(hs) = hostile {
        w.begin_field_obj("hostile");
        let passed = hs.iter().filter(|v| v.passed).count();
        let failed = hs.len() - passed;
        w.field_bool("universal", failed == 0);
        w.field_usize("passed_count", passed);
        w.field_usize("failed_count", failed);
        w.begin_field_arr("profiles");
        for v in hs {
            w.begin_obj();
            w.field_str("profile", v.profile);
            w.field_bool("passed", v.passed);
            w.field_str("detail", &v.detail);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
    }
    if let Some(fa) = fault {
        w.begin_field_obj("fault_all");
        w.field_usize("site_count", fa.sites.len());
        w.field_usize("total_combinations", fa.total_combinations);
        w.field_usize("explored_count", fa.explored_count);
        w.field_bool("truncated_by_budget", fa.truncated_by_budget);
        w.field_usize("budget", fa.budget);
        w.field_usize("unhandled_sites", fa.unhandled_sites);
        w.end_obj();
    }
    w.end_obj();
    w.finish()
}

pub(super) fn render_plain(
    file: &str,
    ok: bool,
    distrust: Option<&[DistrustFnResult]>,
    hostile: Option<&[HostileProfileVerdict]>,
    fault: Option<&FaultAllSummary>,
) -> String {
    let mut out = format!("hardening {} ({})", file, if ok { "PASS" } else { "FAIL" });
    if let Some(ds) = distrust {
        let probes: usize = ds.iter().map(|r| r.probes_run).sum();
        let fails: usize = ds.iter().map(|r| r.failures.len()).sum();
        let _ = write!(
            out,
            "\n  distrust: {} fn(s), {} probe(s), {} failure(s)",
            ds.len(),
            probes,
            fails
        );
        for r in ds {
            for msg in &r.failures {
                let _ = write!(out, "\n    FAIL {msg}");
            }
        }
    }
    if let Some(hs) = hostile {
        let passed = hs.iter().filter(|v| v.passed).count();
        let _ = write!(
            out,
            "\n  hostile: universal={} ({}/{} passed)",
            passed == hs.len(),
            passed,
            hs.len()
        );
        for v in hs {
            let tag = if v.passed { "PASS" } else { "FAIL" };
            let _ = write!(out, "\n    {tag} {}: {}", v.profile, v.detail);
        }
    }
    if let Some(fa) = fault {
        let _ = write!(
            out,
            "\n  fault-all: {} site(s), {}/{} combo(s) explored (truncated={}, unhandled={})",
            fa.sites.len(),
            fa.explored_count,
            fa.total_combinations,
            fa.truncated_by_budget,
            fa.unhandled_sites
        );
    }
    out
}
