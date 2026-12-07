//! Cross-port `RetainedPort` reactive staging algebra, Rule-6 resource-bounded
//! admission planner, deterministic `mustConsume` handle pool, and concrete
//! DOM, GPU, and SQL retained-port adapters (`design/05-07 §§7–9`).
//!
//! Unifies immediate-mode, stored-mode, and retained-mode execution across
//! capability port boundaries under the five-tier [`PortStratum`] lattice,
//! four-axis [`PortRetentionProfile`], non-overridable `@cryptosafe`/`#secret`
//! and `#untrusted` safety ceilings, and the bit-exact Retained Port
//! Commutation Law (`invoke(patch(retain(s), delta_d), hot) == submit_immediate(s, d, hot)`).

#![forbid(unsafe_code)]

mod dom;
mod gpu;
mod handle_table;
mod planner;
mod pool;
mod pool_lru;
mod sql;
mod types;

pub use dom::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomRenderOutput, DomStaticNode, DomTemplate,
};
pub use gpu::{GpuFrameOutput, GpuHotParticles, GpuPortAdapter, GpuShaderMesh, GpuUniforms};
pub use planner::{
    PortRetentionDecision, PortRetentionPlan, PortRetentionRemark, PortSiteCandidate,
    plan_port_retention,
};
pub use pool::{RetainedHandlePool, WaveDispatchKind, WaveDispatchOutcome};
pub use sql::{SqlFilterParams, SqlHotCursor, SqlPortAdapter, SqlQueryAst, SqlQueryOutput};
pub use types::{
    HandleId, PORT_PLAN_HASH_TAG, PortId, PortRetentionAction, PortRetentionProfile,
    PortRetentionProfileKind, PortRetentionRejectReason, PortSafety, PortStratum, RetainedKey,
    RetainedPortAdapter, RetainedPortError, RetainedPortStats, SiteId, hash_port_payload,
};
