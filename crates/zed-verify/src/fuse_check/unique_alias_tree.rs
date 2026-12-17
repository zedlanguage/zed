//! Execution-order-aware nested `Gamma` consume-tree checks backing
//! [`super::unique_alias`].

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{NodeId, RegionId};

use super::unique_alias::{RegionOwners, UseSite};

pub(super) enum ConsumeNode {
    Leaf(usize),
    GammaSplit {
        gamma_nid: NodeId,
        gamma_pos: usize,
        branches: FxHashMap<usize, ConsumeNode>,
    },
}

pub(super) enum ConsumeSummary {
    None,
    Single(RegionId, usize),
    GammaTree(ConsumeNode),
}

fn gamma_path_to_def(
    owners: &RegionOwners,
    def_reg: RegionId,
    def_scope: Option<RegionId>,
    opt_ur: Option<RegionId>,
) -> Option<Vec<(NodeId, usize, usize)>> {
    let ur = opt_ur?;
    if owners.non_branch_owner.get(ur.index()).copied().flatten() != def_scope {
        return None;
    }
    let mut path = Vec::new();
    let mut cur = ur;
    while cur != def_reg {
        let (g_nid, bi, g_pos) = owners.gamma_owner.get(cur.index()).copied().flatten()?;
        let (p_reg, _, _) = owners.parent_ctrl.get(cur.index()).copied().flatten()?;
        path.push((g_nid, bi, g_pos));
        cur = p_reg;
    }
    path.reverse();
    Some(path)
}

fn ctrl_path_to_def(
    owners: &RegionOwners,
    rid: RegionId,
    def_reg: RegionId,
) -> Option<Vec<(NodeId, Option<usize>, usize)>> {
    let mut path = Vec::new();
    let mut cur = rid;
    while cur != def_reg {
        let (p_reg, p_nid, p_pos) = owners.parent_ctrl.get(cur.index()).copied().flatten()?;
        let br = owners
            .gamma_owner
            .get(cur.index())
            .copied()
            .flatten()
            .filter(|&(g_nid, _, _)| g_nid == p_nid)
            .map(|(_, bi, _)| bi);
        path.push((p_nid, br, p_pos));
        cur = p_reg;
    }
    path.reverse();
    Some(path)
}

fn build_consume_chain(path: &[(NodeId, usize, usize)], leaf_pos: usize) -> ConsumeNode {
    let mut node = ConsumeNode::Leaf(leaf_pos);
    for &(gamma_nid, bi, gamma_pos) in path.iter().rev() {
        let mut branches = FxHashMap::default();
        branches.insert(bi, node);
        node = ConsumeNode::GammaSplit {
            gamma_nid,
            gamma_pos,
            branches,
        };
    }
    node
}

fn insert_consume_path(
    node: &mut ConsumeNode,
    path: &[(NodeId, usize, usize)],
    leaf_pos: usize,
) -> bool {
    let Some(&(g_nid, bi, _)) = path.first() else {
        return false;
    };
    let ConsumeNode::GammaSplit {
        gamma_nid,
        branches,
        ..
    } = node
    else {
        return false;
    };
    if *gamma_nid != g_nid {
        return false;
    }
    if let Some(child) = branches.get_mut(&bi) {
        insert_consume_path(child, &path[1..], leaf_pos)
    } else {
        branches.insert(bi, build_consume_chain(&path[1..], leaf_pos));
        true
    }
}

pub(super) fn summarize_consuming_sites(
    def_reg: RegionId,
    def_scope: Option<RegionId>,
    use_sites: &[UseSite],
    owners: &RegionOwners,
) -> Option<ConsumeSummary> {
    let mut first: Option<(Option<RegionId>, usize)> = None;
    let mut tree: Option<ConsumeNode> = None;
    for &site in use_sites {
        let UseSite::Consuming(opt_ur, pos) = site else {
            continue;
        };
        if let Some(ref mut root) = tree {
            let path = gamma_path_to_def(owners, def_reg, def_scope, opt_ur)?;
            if !insert_consume_path(root, &path, pos) {
                return None;
            }
        } else if let Some((f_ur, f_pos)) = first {
            let p1 = gamma_path_to_def(owners, def_reg, def_scope, f_ur)?;
            let p2 = gamma_path_to_def(owners, def_reg, def_scope, opt_ur)?;
            let mut root = build_consume_chain(&p1, f_pos);
            if !insert_consume_path(&mut root, &p2, pos) {
                return None;
            }
            tree = Some(root);
        } else {
            first = Some((opt_ur, pos));
        }
    }
    if let Some(root) = tree {
        return Some(ConsumeSummary::GammaTree(root));
    }
    match first {
        None | Some((None, _)) => Some(ConsumeSummary::None),
        Some((Some(ur), pos)) => {
            if owners.non_branch_owner.get(ur.index()).copied().flatten() != def_scope {
                return None;
            }
            if let Some(path) = gamma_path_to_def(owners, def_reg, def_scope, Some(ur)) {
                return Some(ConsumeSummary::GammaTree(build_consume_chain(&path, pos)));
            }
            Some(ConsumeSummary::Single(ur, pos))
        }
    }
}

fn read_safe_before_node(
    node: &ConsumeNode,
    r_path: &[(NodeId, Option<usize>, usize)],
    pos_read: usize,
) -> bool {
    match node {
        ConsumeNode::Leaf(p_c) => r_path
            .first()
            .map_or(pos_read < *p_c, |&(_, _, c_pos)| c_pos < *p_c),
        ConsumeNode::GammaSplit {
            gamma_nid,
            gamma_pos,
            branches,
        } => {
            let Some(&(c_nid, c_br, c_pos)) = r_path.first() else {
                return pos_read < *gamma_pos;
            };
            if c_nid != *gamma_nid {
                return c_pos < *gamma_pos;
            }
            let Some(bi) = c_br else {
                return false;
            };
            branches
                .get(&bi)
                .is_none_or(|sub| read_safe_before_node(sub, &r_path[1..], pos_read))
        }
    }
}

fn read_safe_before_single(
    def_reg: RegionId,
    r_read: RegionId,
    pos_read: usize,
    r_c: RegionId,
    p_c: usize,
    owners: &RegionOwners,
) -> bool {
    let (Some(rp), Some(cp)) = (
        ctrl_path_to_def(owners, r_read, def_reg),
        ctrl_path_to_def(owners, r_c, def_reg),
    ) else {
        return false;
    };
    let mut i = 0usize;
    while i < rp.len() && i < cp.len() && rp[i] == cp[i] {
        i += 1;
    }
    match (rp.get(i), cp.get(i)) {
        (None, None) => pos_read < p_c,
        (None, Some(&(_, _, c_pos))) => pos_read < c_pos,
        (Some(&(_, _, r_pos)), None) => r_pos < p_c,
        (Some(&(r_nid, r_br, r_pos)), Some(&(c_nid, c_br, c_pos))) => {
            (r_nid == c_nid && r_br.is_some() && r_br != c_br) || r_pos < c_pos
        }
    }
}

pub(super) fn borrowed_read_safe_before(
    def_reg: RegionId,
    r_read: RegionId,
    pos_read: usize,
    summary: &ConsumeSummary,
    owners: &RegionOwners,
) -> bool {
    match summary {
        ConsumeSummary::None => true,
        ConsumeSummary::Single(r_c, p_c) => {
            read_safe_before_single(def_reg, r_read, pos_read, *r_c, *p_c, owners)
        }
        ConsumeSummary::GammaTree(root) => ctrl_path_to_def(owners, r_read, def_reg)
            .is_some_and(|r_path| read_safe_before_node(root, &r_path, pos_read)),
    }
}
