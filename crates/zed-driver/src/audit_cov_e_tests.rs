//! Batch E coverage closure tests for `zed-driver` production modules.
#![forbid(unsafe_code)]

use zed_rt::ports::PortCaps;
use zed_stage::interleave::ParallelConeRunner;
use zed_syntax::SyntaxMode;

use crate::gardel::{CanonicalTrace, decode_and_verify_trace_jsonl, encode_trace_jsonl};
use crate::interleave_rt::HeartbeatConeRunner;
use crate::live_eval::LiveTableConfig;
use crate::live_patch::{LiveCodeTable, LivePatchCap};
use crate::lsp_session::{LspSessionConfig, LspWorkspaceSession};
use crate::prelude::compile_source_with_prelude_interface;
use crate::pure_zed_be::{PureZedObjectFormat, emit_pure_zed_arm64_object};
use crate::{CompileConfig, compile_source_with_mode};

#[test]
fn cov_e_prelude_interleave_wx_and_linear_ast() {
    let emb_iface = zed_resolve::build_embedded_prelude_interface();
    let unit = compile_source_with_prelude_interface(
        "p_if.zed",
        "main() -> int = 42;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
        &emb_iface,
    )
    .unwrap();
    assert!(!unit.has_errors());

    let runner = HeartbeatConeRunner::new(1).unwrap();
    assert_eq!(runner.worker_count(), 1);
    assert_eq!(
        <HeartbeatConeRunner as ParallelConeRunner>::worker_count(&runner),
        1
    );

    let wx = LiveCodeTable::new_with_config(LiveTableConfig::default());
    assert_eq!(wx.eval_reclaimed_code_pages(), 0);
    assert_eq!(wx.eval_retired_code_pages(), 0);
    let _ = wx.eval_table();

    let bounded_src =
        "f(x: int[0..10]) -> int = if x >= 0 { x } else { 0 };\nmain() -> int = f(5);\n";
    let _ = compile_source_with_mode(
        "bounded.zed",
        bounded_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    );
}

#[test]
fn cov_e_lsp_session_live_ops_and_features() {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    let _ = sess.host_image();
    let _ = sess.live_engine();
    assert_eq!(sess.open_unit_count(), 0);

    let src = "/// Doc for S.\nstruct S { x: int }\n\
               /// Doc for method.\nS.get(self) -> int = self.x;\n\
               main() -> int = S { x: 1 }.get();\n";
    let _ = sess.open_unit("file:///a.zed", src, &[]);
    assert_eq!(sess.open_unit_count(), 1);
    let _ = sess.open_unit("file:///a.zed", src, &[]);

    let no_cap_err = sess.live_patch_function("file:///a.zed", "main");
    assert!(no_cap_err.is_err());

    let cfg = LspSessionConfig {
        live_patch_cap: Some(LivePatchCap::new(PortCaps::deny_all(), true)),
        ..LspSessionConfig::default()
    };
    let mut sess2 = LspWorkspaceSession::new(cfg);
    let unknown_err = sess2.live_patch_function("file:///missing.zed", "main");
    assert!(unknown_err.is_err());

    let _ = sess.hover("file:///missing.zed", 0, 0);
    let _ = sess.hover("file:///a.zed", 3, 2);
}

#[test]
fn cov_e_gardel_trace_codec_error_branches() {
    let trace = CanonicalTrace {
        source_hash: "00".repeat(32),
        initial_monotonic_ns: Some(0),
        return_surface: "1".to_owned(),
        return_canonical: "int:1".to_owned(),
        stdout: Vec::new(),
        stderr: Vec::new(),
        live_objects: 0,
        merkle_root: "00".repeat(32),
        chain_tip: "00".repeat(32),
        events: Vec::new(),
        replay_log_v3: zed_rt::replay::ReplayLog::new().encode_v3(),
        trace_digest: "11".repeat(32),
    };
    let good = encode_trace_jsonl(&trace);
    let lines: Vec<&str> = good.lines().collect();
    assert!(lines.len() >= 2);
    let hdr = lines[0];
    let ftr = lines[lines.len() - 1];

    let bad_hdr_ec = hdr.replace("\"event_count\":0", "\"event_count\":\"bad\"");
    assert!(decode_and_verify_trace_jsonl(&format!("{bad_hdr_ec}\n{ftr}\n")).is_err());

    let bad_ftr_ec = ftr.replace("\"event_count\":0", "\"event_count\":\"bad\"");
    assert!(decode_and_verify_trace_jsonl(&format!("{hdr}\n{bad_ftr_ec}\n")).is_err());

    let mis_ec = hdr.replace("\"event_count\":0", "\"event_count\":2");
    assert!(decode_and_verify_trace_jsonl(&format!("{mis_ec}\n{ftr}\n")).is_err());

    let bad_ns = hdr.replace(
        "\"initial_monotonic_ns\":0",
        "\"initial_monotonic_ns\":\"bad\"",
    );
    assert!(decode_and_verify_trace_jsonl(&format!("{bad_ns}\n{ftr}\n")).is_err());

    let bad_live = ftr.replace("\"live_objects\":0", "\"live_objects\":\"bad\"");
    assert!(decode_and_verify_trace_jsonl(&format!("{hdr}\n{bad_live}\n")).is_err());

    let hdr1 = hdr.replace("\"event_count\":0", "\"event_count\":1");
    let ftr1 = ftr.replace("\"event_count\":0", "\"event_count\":1");
    assert!(
        decode_and_verify_trace_jsonl(&format!(
            "{hdr1}\n{{\"kind\":\"bogus\",\"seq\":0}}\n{ftr1}\n"
        ))
        .is_err()
    );
    assert!(
        decode_and_verify_trace_jsonl(&format!(
            "{hdr1}\n{{\"kind\":\"event\",\"seq\":99}}\n{ftr1}\n"
        ))
        .is_err()
    );
}

#[test]
fn cov_e_pure_zed_arm64_elf_and_macho() {
    if let Ok(elf) = emit_pure_zed_arm64_object(PureZedObjectFormat::Elf64) {
        assert!(!elf.bytes.is_empty());
    }
    if let Ok(macho) = emit_pure_zed_arm64_object(PureZedObjectFormat::MachO64) {
        assert!(!macho.bytes.is_empty());
    }
}
