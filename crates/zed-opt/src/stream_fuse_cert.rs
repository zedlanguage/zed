//! Rolling cryptographic transcript builder for [`StreamFuseCert`]
//! (`R5-02a/stream-fuse`, `O(1)` per step).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_verify::{
    StreamFuseCert, StreamFuseStep, StreamFuseStepKind, compute_stream_fuse_cert_digest,
    compute_stream_fuse_step_digest,
};

/// Incrementally builds a cryptographically chained [`StreamFuseCert`] in `O(1)` per step.
#[derive(Clone, Debug)]
pub(super) struct StreamFuseCertBuilder {
    before_digest: Digest,
    running_chain: Digest,
    steps: Vec<StreamFuseStep>,
}

impl StreamFuseCertBuilder {
    #[inline]
    pub(super) const fn new(before_digest: Digest) -> Self {
        Self {
            before_digest,
            running_chain: before_digest,
            steps: Vec::new(),
        }
    }

    pub(super) fn push(&mut self, kind: StreamFuseStepKind) {
        let before_chain_digest = self.running_chain;
        let after_chain_digest = compute_stream_fuse_step_digest(before_chain_digest, &kind);
        self.running_chain = after_chain_digest;
        self.steps.push(StreamFuseStep {
            kind,
            before_chain_digest,
            after_chain_digest,
        });
    }

    pub(super) fn finish(self, after_digest: Digest) -> StreamFuseCert {
        let mut cert = StreamFuseCert {
            before_digest: self.before_digest,
            after_digest,
            final_chain_digest: self.running_chain,
            steps: self.steps,
            cert_digest: Digest::ZERO,
        };
        cert.cert_digest = compute_stream_fuse_cert_digest(&cert);
        cert
    }
}
