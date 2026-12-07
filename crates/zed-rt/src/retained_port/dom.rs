//! Concrete Retained Browser DOM / UI Scene Patcher adapter (`design/05-07 §9 #1`).
//!
//! Compares immediate-mode `render(template, attrs, cursor)` — which traverses
//! the entire static DOM skeleton every wave in `O(|nodes|)` — against retained
//! template mounting (`retain`) + surgical `O(1)` attribute `patch` + `O(1)`
//! zero-allocation cursor `invoke`, guaranteeing bit-exact observational parity.

#![forbid(unsafe_code)]

use super::handle_table::HandleSlotTable;
use super::types::{HandleId, PortId, RetainedPortAdapter, RetainedPortError};

const DOM_STATIC_TAG: &[u8] = b"zed.rt.retained_port.dom.static.v1";
const DOM_DYN_TAG: &[u8] = b"zed.rt.retained_port.dom.dyn.v1";
const DOM_OUT_TAG: &[u8] = b"zed.rt.retained_port.dom.out.v1";

/// One static element in a declarative UI/DOM template (`S_0` / `I_1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomStaticNode {
    /// Element tag identifier (e.g. div/span/button/svg).
    pub tag_id: u32,
    /// Intrinsic layout width in logical pixels.
    pub base_width: i64,
    /// Intrinsic layout height in logical pixels.
    pub base_height: i64,
    /// Pre-hashed constant class/CSS fingerprint.
    pub style_hash: u64,
}

/// Lower-stratum immutable DOM template skeleton (`S`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomTemplate {
    /// Stable template identifier.
    pub template_id: u32,
    /// Static element nodes mounted once into the retained DOM tree.
    pub static_nodes: Vec<DomStaticNode>,
}

/// Wave-varying dynamic DOM/UI attributes (`D`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomDynamicAttrs {
    /// Active theme / DPI integer scale factor.
    pub theme_scale: i64,
    /// Active vertical scroll offset.
    pub scroll_offset: i64,
    /// Active visibility bitmask over layout bands.
    pub visible_flags: u64,
}

/// Hot-transient per-frame cursor / hover coordinates (`H`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomHotCursor {
    /// Pointer X coordinate in logical pixels.
    pub cursor_x: i64,
    /// Pointer Y coordinate in logical pixels.
    pub cursor_y: i64,
    /// Ephemeral hover slot hint.
    pub hover_slot: u32,
}

/// Deterministic observable output of a DOM render wave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomRenderOutput {
    /// Exact combined layout checksum across static tree, dynamic attrs, and cursor.
    pub layout_checksum: u64,
    /// Deterministically selected hit node index (`0` when template is empty).
    pub hit_node: u32,
    /// Exact scaled viewport area sum across all template nodes.
    pub viewport_area: i64,
    /// Canonical framed BLAKE3 digest of the rendered frame state.
    pub frame_digest: [u8; 32],
}

#[derive(Clone, Copy)]
struct MountedDomTree {
    template_id: u32,
    node_count: u32,
    total_width: i64,
    total_height: i64,
    tree_fingerprint: u64,
    patched_scale: i64,
    patched_scroll: i64,
    patched_flags: u64,
    scaled_area: i64,
    attr_mix: u64,
}

/// Concrete [`RetainedPortAdapter`] for browser DOM / UI scene patching.
pub struct DomPortAdapter {
    port_id: PortId,
    verified: bool,
    handles: HandleSlotTable<MountedDomTree>,
    immediate_nodes_scanned: u64,
    retained_mounts: u64,
    surgical_patches: u64,
}

impl DomPortAdapter {
    /// Creates a verified retained DOM adapter for `port_id`.
    #[must_use]
    pub const fn new(port_id: PortId) -> Self {
        Self {
            port_id,
            verified: true,
            handles: HandleSlotTable::new(),
            immediate_nodes_scanned: 0,
            retained_mounts: 0,
            surgical_patches: 0,
        }
    }

    /// Creates an adapter with explicit verification flag (for testing unverified refusal).
    #[must_use]
    pub const fn with_verified(port_id: PortId, verified: bool) -> Self {
        Self {
            port_id,
            verified,
            handles: HandleSlotTable::new(),
            immediate_nodes_scanned: 0,
            retained_mounts: 0,
            surgical_patches: 0,
        }
    }

    /// Total static template nodes scanned across immediate-mode submissions.
    #[must_use]
    pub const fn immediate_nodes_scanned(&self) -> u64 {
        self.immediate_nodes_scanned
    }

    /// Total retained DOM template mounts performed (`retain` calls).
    #[must_use]
    pub const fn retained_mounts(&self) -> u64 {
        self.retained_mounts
    }

    /// Total surgical dynamic attribute patches applied (`patch` calls).
    #[must_use]
    pub const fn surgical_patches(&self) -> u64 {
        self.surgical_patches
    }
}

fn summarize_template(s: &DomTemplate) -> (u32, i64, i64, u64) {
    let mut total_w = 0i64;
    let mut total_h = 0i64;
    let mut fp = u64::from(s.template_id).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for (idx, node) in s.static_nodes.iter().enumerate() {
        total_w = total_w.wrapping_add(node.base_width);
        total_h = total_h.wrapping_add(node.base_height);
        let elem = (u64::from(node.tag_id) << 32)
            ^ (idx as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9)
            ^ node.style_hash
            ^ (node.base_width as u64).rotate_left(13)
            ^ (node.base_height as u64).rotate_right(7);
        fp = fp.rotate_left(17).wrapping_add(elem);
    }
    (s.static_nodes.len() as u32, total_w, total_h, fp)
}

fn apply_attrs(tree: &mut MountedDomTree, d: &DomDynamicAttrs) {
    tree.patched_scale = d.theme_scale;
    tree.patched_scroll = d.scroll_offset;
    tree.patched_flags = d.visible_flags;
    let w_scaled = tree.total_width.wrapping_mul(d.theme_scale);
    let h_scaled = tree.total_height.wrapping_mul(d.theme_scale);
    tree.scaled_area = w_scaled.wrapping_add(h_scaled);
    tree.attr_mix = tree
        .tree_fingerprint
        .wrapping_add((d.theme_scale as u64).wrapping_mul(0x94D0_49BB_1331_11EB))
        ^ (d.scroll_offset as u64).rotate_left(9)
        ^ d.visible_flags.rotate_right(11);
}

fn finalize_dom_output(tree: &MountedDomTree, hot: &DomHotCursor) -> DomRenderOutput {
    let hit_node = if tree.node_count == 0 {
        0
    } else {
        let coord = (hot.cursor_x.wrapping_add(tree.patched_scroll) ^ hot.cursor_y).unsigned_abs();
        let mixed = coord.wrapping_add(u64::from(hot.hover_slot));
        (mixed % u64::from(tree.node_count)) as u32
    };
    let layout_checksum = tree
        .attr_mix
        .wrapping_add((hot.cursor_x as u64).rotate_left(5))
        .wrapping_add((hot.cursor_y as u64).rotate_left(11))
        ^ u64::from(hit_node).wrapping_mul(0x517C_C1B7_2722_0A95)
        ^ u64::from(tree.template_id);

    let mut hasher = blake3::Hasher::new();
    hasher.update(DOM_OUT_TAG);
    hasher.update(&layout_checksum.to_le_bytes());
    hasher.update(&hit_node.to_le_bytes());
    hasher.update(&tree.scaled_area.to_le_bytes());
    DomRenderOutput {
        layout_checksum,
        hit_node,
        viewport_area: tree.scaled_area,
        frame_digest: *hasher.finalize().as_bytes(),
    }
}

impl RetainedPortAdapter for DomPortAdapter {
    type StaticPayload = DomTemplate;
    type DynamicPayload = DomDynamicAttrs;
    type HotPayload = DomHotCursor;
    type Output = DomRenderOutput;

    fn port_id(&self) -> PortId {
        self.port_id
    }

    fn is_verified(&self) -> bool {
        self.verified
    }

    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(DOM_STATIC_TAG);
        h.update(&s.template_id.to_le_bytes());
        h.update(&(s.static_nodes.len() as u64).to_le_bytes());
        for node in &s.static_nodes {
            h.update(&node.tag_id.to_le_bytes());
            h.update(&node.base_width.to_le_bytes());
            h.update(&node.base_height.to_le_bytes());
            h.update(&node.style_hash.to_le_bytes());
        }
        *h.finalize().as_bytes()
    }

    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(DOM_DYN_TAG);
        h.update(&d.theme_scale.to_le_bytes());
        h.update(&d.scroll_offset.to_le_bytes());
        h.update(&d.visible_flags.to_le_bytes());
        *h.finalize().as_bytes()
    }

    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        64u64.saturating_add((s.static_nodes.len() as u64).saturating_mul(16))
    }

    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        let (node_count, total_width, total_height, tree_fingerprint) = summarize_template(s);
        let mounted = MountedDomTree {
            template_id: s.template_id,
            node_count,
            total_width,
            total_height,
            tree_fingerprint,
            patched_scale: 1,
            patched_scroll: 0,
            patched_flags: 0,
            scaled_area: total_width.wrapping_add(total_height),
            attr_mix: tree_fingerprint,
        };
        let id = self.handles.alloc(mounted)?;
        self.retained_mounts += 1;
        Ok(id)
    }

    fn patch(&mut self, h: HandleId, d: &Self::DynamicPayload) -> Result<(), RetainedPortError> {
        let tree = self.handles.get_mut(h)?;
        apply_attrs(tree, d);
        self.surgical_patches += 1;
        Ok(())
    }

    fn invoke(
        &mut self,
        h: HandleId,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError> {
        let tree = self.handles.get(h)?;
        Ok(finalize_dom_output(tree, hot))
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
        self.immediate_nodes_scanned = self
            .immediate_nodes_scanned
            .saturating_add(s.static_nodes.len() as u64);
        let (node_count, total_width, total_height, tree_fingerprint) = summarize_template(s);
        let mut ephemeral = MountedDomTree {
            template_id: s.template_id,
            node_count,
            total_width,
            total_height,
            tree_fingerprint,
            patched_scale: 1,
            patched_scroll: 0,
            patched_flags: 0,
            scaled_area: 0,
            attr_mix: 0,
        };
        apply_attrs(&mut ephemeral, d);
        Ok(finalize_dom_output(&ephemeral, hot))
    }

    fn live_handles(&self) -> usize {
        self.handles.live_count()
    }
}
