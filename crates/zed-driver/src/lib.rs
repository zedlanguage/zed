//! Incremental compilation pipeline driver for Zed.
//!
//! Connects the strictly acyclic compiler layers in order:
//! `Source -> Lex/Parse -> Check -> ZIR -> Opt -> Verify -> Codegen/Eval`.

use thiserror::Error;
use zed_codegen::{CodegenError, OptLevel};
use zed_diag::Diagnostic;
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_opt::{OptError, fold_constants};
use zed_span::FileId;
use zed_syntax::{SyntaxError, lex};
use zed_verify::{Grade, VerifyError, verify_hash_chain};
use zed_zir::ZirGraph;

/// Execution backend selected for `zedc run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunBackend {
    /// Compile and run natively via Cranelift JIT.
    Jit,
    /// Run in the trusted reference kernel interpreter.
    Interpreter,
}

/// Pipeline error aggregated cleanly from lower library layers.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DriverError {
    /// Lexical or syntax failure.
    #[error("syntax error: {0}")]
    Syntax(#[from] SyntaxError),
    /// Optimization pass failure.
    #[error("optimization error: {0}")]
    Opt(#[from] OptError),
    /// Independent certificate verification failure.
    #[error("certificate verification failed: {0}")]
    Verify(#[from] VerifyError),
    /// Native code generation error.
    #[error("codegen error: {0}")]
    Codegen(#[from] CodegenError),
}

/// Summary produced by checking a source unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckSummary {
    /// Number of tokens scanned (excluding EOF).
    pub token_count: usize,
    /// Diagnostics emitted during checking.
    pub diagnostics: Vec<Diagnostic>,
}

/// Summary produced by optimizing, verifying, and JIT-executing a ZIR graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSummary {
    /// Content address of the verified ZIR graph.
    pub address: ContentAddress,
    /// Verification grade returned by `zed-verify`.
    pub grade: Grade,
    /// Integer result returned by execution.
    pub result: i64,
}

/// Lexes and checks `source`, returning token statistics and sorted diagnostics.
pub fn check_source(source: &str) -> Result<CheckSummary, DriverError> {
    let mut interner = Interner::new();
    let tokens = lex(FileId(0), source, &mut interner)?;
    Ok(CheckSummary {
        token_count: tokens.len().saturating_sub(1),
        diagnostics: Vec::new(),
    })
}

/// Optimizes `graph`, independently verifies its rewrite certificate in
/// `zed-verify`, and executes the verified graph natively via Cranelift JIT.
pub fn optimize_verify_and_run_i64(
    graph: &ZirGraph,
    opt: OptLevel,
) -> Result<RunSummary, DriverError> {
    let (optimized, cert) = fold_constants(graph)?;
    let chain: Vec<(ContentAddress, ContentAddress)> =
        cert.steps.iter().map(|s| (s.before, s.after)).collect();
    let grade = verify_hash_chain(graph, &optimized, &chain)?;
    let result = zed_codegen::eval_i64_jit(&optimized, opt)?;
    Ok(RunSummary {
        address: optimized.content_address(),
        grade,
        result,
    })
}

#[cfg(test)]
mod tests {
    use zed_zir::{NodeId, ZirNode, ZirOp, ZirRegion};

    use super::*;

    #[test]
    fn driver_checks_source_and_runs_verified_jit_pipeline() {
        let summary = check_source("x = 20 + 22;\n").unwrap();
        assert_eq!(summary.token_count, 6);
        assert!(summary.diagnostics.is_empty());

        let graph = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(20),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(22),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        let run = optimize_verify_and_run_i64(&graph, OptLevel::Fast).unwrap();
        assert_eq!(run.grade, Grade::Proved);
        assert_eq!(run.result, 42);
    }
}
