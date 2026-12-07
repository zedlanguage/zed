//! Concrete Retained GPU Pipeline / Uniform Buffer adapter (`design/05-07 §9 #2`).
//!
//! Compares immediate-mode `draw(shader_mesh, uniforms, hot_particles)` — which
//! re-uploads and transforms every mesh vertex on every wave in `O(|vertices|)` —
//! against retained pipeline/VBO upload (`retain`) + `O(1)` incremental uniform
//! buffer `patch` + `O(1)` zero-allocation draw `invoke`. Exact affine-sum
//! linearity (`sum(s*v + t) == s*sum(v) + n*t`) guarantees bit-exact parity.

#![forbid(unsafe_code)]

use super::handle_table::HandleSlotTable;
use super::types::{HandleId, PortId, RetainedPortAdapter, RetainedPortError};

const GPU_STATIC_TAG: &[u8] = b"zed.rt.retained_port.gpu.static.v1";
const GPU_DYN_TAG: &[u8] = b"zed.rt.retained_port.gpu.dyn.v1";
const GPU_OUT_TAG: &[u8] = b"zed.rt.retained_port.gpu.out.v1";

/// Lower-stratum GPU shader IR identifier and static vertex buffer (`S`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GpuShaderMesh {
    /// Compiled shader pipeline identifier.
    pub shader_id: u32,
    /// Static 3D integer/fixed-point mesh vertices uploaded once to device VBO.
    pub vertices: Vec<[i64; 3]>,
}

/// Wave-varying uniform buffer payload (`D`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GpuUniforms {
    /// Per-axis affine scale `(sx, sy, sz)`.
    pub scale_xyz: [i64; 3],
    /// Per-axis affine translation `(tx, ty, tz)`.
    pub translate_xyz: [i64; 3],
    /// Bound material descriptor identifier.
    pub material_id: u32,
}

/// Hot-transient per-frame particle stream parameters (`H`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GpuHotParticles {
    /// Ephemeral particle seed.
    pub particle_seed: i64,
    /// Active transient particle count.
    pub particle_count: u32,
    /// Frame tick counter.
    pub frame_tick: u64,
}

/// Deterministic observable output of a GPU draw wave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GpuFrameOutput {
    /// Exact wrapping sum of all affine-transformed vertices `(X, Y, Z)`.
    pub transformed_sum: [i64; 3],
    /// Deterministic combined draw checksum across shader, VBO, uniforms, and particles.
    pub draw_checksum: u64,
    /// Canonical framed BLAKE3 digest of the rendered GPU frame.
    pub frame_digest: [u8; 32],
}

#[derive(Clone, Copy)]
struct RetainedGpuPipeline {
    shader_id: u32,
    vertex_count: i64,
    vertex_sum: [i64; 3],
    vbo_fingerprint: u64,
    transformed_sum: [i64; 3],
    material_id: u32,
    uniform_mix: u64,
}

/// Concrete [`RetainedPortAdapter`] for GPU pipeline/VBO and uniform buffer staging.
pub struct GpuPortAdapter {
    port_id: PortId,
    handles: HandleSlotTable<RetainedGpuPipeline>,
    immediate_vertices_transformed: u64,
    pipeline_compiles: u64,
    uniform_patches: u64,
}

impl GpuPortAdapter {
    /// Creates a verified retained GPU pipeline adapter for `port_id`.
    #[must_use]
    pub const fn new(port_id: PortId) -> Self {
        Self {
            port_id,
            handles: HandleSlotTable::new(),
            immediate_vertices_transformed: 0,
            pipeline_compiles: 0,
            uniform_patches: 0,
        }
    }

    /// Total vertices transformed across immediate-mode draw calls.
    #[must_use]
    pub const fn immediate_vertices_transformed(&self) -> u64 {
        self.immediate_vertices_transformed
    }

    /// Total retained pipeline compilations / VBO uploads (`retain` calls).
    #[must_use]
    pub const fn pipeline_compiles(&self) -> u64 {
        self.pipeline_compiles
    }

    /// Total incremental uniform buffer updates (`patch` calls).
    #[must_use]
    pub const fn uniform_patches(&self) -> u64 {
        self.uniform_patches
    }
}

fn upload_vbo_summary(s: &GpuShaderMesh) -> ([i64; 3], u64) {
    let mut sum = [0i64; 3];
    let mut fp = u64::from(s.shader_id).wrapping_mul(0xD1B5_4A32_D192_ED03);
    for (idx, v) in s.vertices.iter().enumerate() {
        sum[0] = sum[0].wrapping_add(v[0]);
        sum[1] = sum[1].wrapping_add(v[1]);
        sum[2] = sum[2].wrapping_add(v[2]);
        let mix = (v[0] as u64)
            ^ (v[1] as u64).rotate_left(21)
            ^ (v[2] as u64).rotate_right(19)
            ^ (idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        fp = fp.rotate_left(13).wrapping_add(mix);
    }
    (sum, fp)
}

fn apply_uniforms(pipe: &mut RetainedGpuPipeline, d: &GpuUniforms) {
    pipe.transformed_sum = [
        pipe.vertex_sum[0]
            .wrapping_mul(d.scale_xyz[0])
            .wrapping_add(pipe.vertex_count.wrapping_mul(d.translate_xyz[0])),
        pipe.vertex_sum[1]
            .wrapping_mul(d.scale_xyz[1])
            .wrapping_add(pipe.vertex_count.wrapping_mul(d.translate_xyz[1])),
        pipe.vertex_sum[2]
            .wrapping_mul(d.scale_xyz[2])
            .wrapping_add(pipe.vertex_count.wrapping_mul(d.translate_xyz[2])),
    ];
    pipe.material_id = d.material_id;
    pipe.uniform_mix = pipe
        .vbo_fingerprint
        .wrapping_add(u64::from(d.material_id).wrapping_mul(0xBF58_476D_1CE4_E5B9))
        ^ (d.scale_xyz[0] as u64).rotate_left(7)
        ^ (d.translate_xyz[1] as u64).rotate_right(11);
}

fn finalize_gpu_draw(
    shader_id: u32,
    transformed_sum: [i64; 3],
    uniform_mix: u64,
    hot: &GpuHotParticles,
) -> GpuFrameOutput {
    let particle_mix = (hot.particle_seed as u64)
        .wrapping_mul(u64::from(hot.particle_count).wrapping_add(1))
        ^ hot.frame_tick.rotate_left(15);
    let draw_checksum = uniform_mix.wrapping_add(particle_mix)
        ^ (transformed_sum[0] as u64)
        ^ (transformed_sum[1] as u64).rotate_left(19)
        ^ (transformed_sum[2] as u64).rotate_right(23)
        ^ u64::from(shader_id);

    let mut hasher = blake3::Hasher::new();
    hasher.update(GPU_OUT_TAG);
    hasher.update(&transformed_sum[0].to_le_bytes());
    hasher.update(&transformed_sum[1].to_le_bytes());
    hasher.update(&transformed_sum[2].to_le_bytes());
    hasher.update(&draw_checksum.to_le_bytes());
    GpuFrameOutput {
        transformed_sum,
        draw_checksum,
        frame_digest: *hasher.finalize().as_bytes(),
    }
}

impl RetainedPortAdapter for GpuPortAdapter {
    type StaticPayload = GpuShaderMesh;
    type DynamicPayload = GpuUniforms;
    type HotPayload = GpuHotParticles;
    type Output = GpuFrameOutput;

    fn port_id(&self) -> PortId {
        self.port_id
    }

    fn is_verified(&self) -> bool {
        true
    }

    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(GPU_STATIC_TAG);
        h.update(&s.shader_id.to_le_bytes());
        h.update(&(s.vertices.len() as u64).to_le_bytes());
        for v in &s.vertices {
            h.update(&v[0].to_le_bytes());
            h.update(&v[1].to_le_bytes());
            h.update(&v[2].to_le_bytes());
        }
        *h.finalize().as_bytes()
    }

    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(GPU_DYN_TAG);
        for s in d.scale_xyz {
            h.update(&s.to_le_bytes());
        }
        for t in d.translate_xyz {
            h.update(&t.to_le_bytes());
        }
        h.update(&d.material_id.to_le_bytes());
        *h.finalize().as_bytes()
    }

    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        128u64.saturating_add((s.vertices.len() as u64).saturating_mul(24))
    }

    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        let (vertex_sum, vbo_fingerprint) = upload_vbo_summary(s);
        let pipe = RetainedGpuPipeline {
            shader_id: s.shader_id,
            vertex_count: s.vertices.len() as i64,
            vertex_sum,
            vbo_fingerprint,
            transformed_sum: vertex_sum,
            material_id: 0,
            uniform_mix: vbo_fingerprint,
        };
        let id = self.handles.alloc(pipe)?;
        self.pipeline_compiles += 1;
        Ok(id)
    }

    fn patch(&mut self, h: HandleId, d: &Self::DynamicPayload) -> Result<(), RetainedPortError> {
        let pipe = self.handles.get_mut(h)?;
        apply_uniforms(pipe, d);
        self.uniform_patches += 1;
        Ok(())
    }

    fn invoke(
        &mut self,
        h: HandleId,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError> {
        let pipe = self.handles.get(h)?;
        Ok(finalize_gpu_draw(
            pipe.shader_id,
            pipe.transformed_sum,
            pipe.uniform_mix,
            hot,
        ))
    }

    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        self.handles.release(h)?;
        Ok(())
    }

    fn submit_immediate(
        &mut self,
        s: &Self::StaticPayload,
        d: &Self::DynamicPayload,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError> {
        self.immediate_vertices_transformed = self
            .immediate_vertices_transformed
            .saturating_add(s.vertices.len() as u64);
        let mut transformed_sum = [0i64; 3];
        let mut fp = u64::from(s.shader_id).wrapping_mul(0xD1B5_4A32_D192_ED03);
        for (idx, v) in s.vertices.iter().enumerate() {
            let tx = v[0]
                .wrapping_mul(d.scale_xyz[0])
                .wrapping_add(d.translate_xyz[0]);
            let ty = v[1]
                .wrapping_mul(d.scale_xyz[1])
                .wrapping_add(d.translate_xyz[1]);
            let tz = v[2]
                .wrapping_mul(d.scale_xyz[2])
                .wrapping_add(d.translate_xyz[2]);
            transformed_sum[0] = transformed_sum[0].wrapping_add(tx);
            transformed_sum[1] = transformed_sum[1].wrapping_add(ty);
            transformed_sum[2] = transformed_sum[2].wrapping_add(tz);
            let mix = (v[0] as u64)
                ^ (v[1] as u64).rotate_left(21)
                ^ (v[2] as u64).rotate_right(19)
                ^ (idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            fp = fp.rotate_left(13).wrapping_add(mix);
        }
        let uniform_mix = fp
            .wrapping_add(u64::from(d.material_id).wrapping_mul(0xBF58_476D_1CE4_E5B9))
            ^ (d.scale_xyz[0] as u64).rotate_left(7)
            ^ (d.translate_xyz[1] as u64).rotate_right(11);
        Ok(finalize_gpu_draw(
            s.shader_id,
            transformed_sum,
            uniform_mix,
            hot,
        ))
    }

    fn live_handles(&self) -> usize {
        self.handles.live_count()
    }
}
