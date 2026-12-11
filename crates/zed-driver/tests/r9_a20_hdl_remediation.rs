//! Regression suite for HDL right-shift (`SHR`) width-mismatch rejection and
//! matching-width RTL/simulator bit-exact parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const HDL_MODULES: [&str; 7] = [
    "zed/backend/hdl/targets.zed",
    "zed/backend/hdl/digest.zed",
    "zed/backend/hdl/graph.zed",
    "zed/backend/hdl/pipeline.zed",
    "zed/backend/hdl/circuits.zed",
    "zed/backend/hdl/verilog.zed",
    "zed/backend/hdl.zed",
];

fn load_hdl_bundle() -> Result<String, Box<dyn Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in HDL_MODULES {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    Ok(out)
}

const HDL_SHR_PROBE: &str = r#"
main() -> int = {
    // 1. Mismatched INPUT(16-bit) -> SHR(p=8, 8-bit) -> OUTPUT(8-bit) MUST fail with code 11 / #widthMismatch.
    bad_g = HdlGraph(
        num_nodes: 3,
        node_op: [HDL_OP_INPUT(), HDL_OP_SHR(), HDL_OP_OUTPUT()],
        node_width: [16, 8, 8],
        node_param: [0, 8, 0],
        edge_src: [0, 1],
        edge_dst: [1, 2],
        edge_slot: [0, 0],
        edge_delay: [0, 0],
    );
    bad_code_ok = hdl_graph_validate_code(bad_g, 1) == 11;
    bad_atom_ok = match hdl_graph_validate(bad_g, 1) {
        #widthMismatch -> true,
        _ -> false,
    };
    bad_sched_rej = match hdl_schedule_pipeline(bad_g, 1, 2) {
        #malformedGraph -> true,
        _ -> false,
    };

    // 2. Matching INPUT(16-bit) -> SHR(p=8, 16-bit) -> OUTPUT(8-bit) succeeds & simulates 0xFF00 >> 8 == 0xFF.
    good_g = HdlGraph(
        num_nodes: 3,
        node_op: [HDL_OP_INPUT(), HDL_OP_SHR(), HDL_OP_OUTPUT()],
        node_width: [16, 16, 8],
        node_param: [0, 8, 0],
        edge_src: [0, 1],
        edge_dst: [1, 2],
        edge_slot: [0, 0],
        edge_delay: [0, 0],
    );
    good_code_ok = hdl_graph_validate_code(good_g, 1) == 0;
    good_atom_ok = match hdl_graph_validate(good_g, 1) {
        #invalidHdlTarget -> false, #malformedGraph -> false, #invalidOp -> false,
        #bitWidthOverflow -> false, #invalidNodeId -> false, #negativeEdgeDelay -> false,
        #queueBoundExceeded -> false, #invalidSlot -> false, #duplicateSlot -> false,
        #missingOperand -> false, #widthMismatch -> false,
        n -> n == 3,
    };
    sim_ok = match hdl_schedule_pipeline(good_g, 1, 2) {
        #invalidHdlTarget -> false, #malformedGraph -> false, #invalidOp -> false,
        #bitWidthOverflow -> false, #invalidNodeId -> false, #negativeEdgeDelay -> false,
        #queueBoundExceeded -> false, #invalidSlot -> false, #duplicateSlot -> false,
        #missingOperand -> false, #invalidStageDepth -> false, #scheduleMismatch -> false,
        #scheduleOrderViolation -> false, #regDelayViolation -> false,
        #combinationalLoopRejected -> false, #logicDepthExceeded -> false,
        sched -> match hdl_sim_cycles(good_g, sched, 1, 2, 1, 1, 1, [65280]) {
            #invalidHdlTarget -> false, #malformedGraph -> false, #invalidOp -> false,
            #bitWidthOverflow -> false, #invalidNodeId -> false, #negativeEdgeDelay -> false,
            #queueBoundExceeded -> false, #invalidSlot -> false, #duplicateSlot -> false,
            #missingOperand -> false, #invalidStageDepth -> false, #scheduleMismatch -> false,
            #scheduleOrderViolation -> false, #regDelayViolation -> false,
            #combinationalLoopRejected -> false, #logicDepthExceeded -> false,
            #simWidthExceeded -> false, #invalidTraceLen -> false,
            wave -> (wave[0] else #outOfBounds -> -1) == 255,
        },
    };

    if bad_code_ok && bad_atom_ok && bad_sched_rej && good_code_ok && good_atom_ok && sim_ok
    then 1 else 0
};
"#;

#[test]
fn hdl_shr_width_mismatch_rejected_and_matching_width_bit_exact() -> TestRes {
    let base = load_hdl_bundle()?;
    let src = format!("{base}\n{HDL_SHR_PROBE}");
    let unit = compile_source_with_mode(
        "r9_a20_hdl.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(
        "r9_a20_hdl",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1");
    assert_eq!(rep.jit_post_pe_canonical, "int:1");
    assert_eq!(rep.aot_canonical, "int:1");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
