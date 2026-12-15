//! White-box unit tests for internal helpers in `port_host_ext.rs`,
//! `abi_resource_table.rs`, `abi_dbsp_ops.rs`, and `abi_rpc_transport.rs`.

use crate::abi_dbsp_ops::write_dbsp_word;
use crate::abi_dbsp_word::DbspVal;
use crate::abi_resource_table::RtResourceTable;
use crate::abi_rpc_transport::{
    RtRpcError, bind_loopback_listener, encode_frame_len, wait_server_ready,
};
use crate::heap::{RtError, RtHeap};
use crate::iter_drop::{ResourceError, ResourceId};
use crate::port_cap::PortError;
use crate::port_fs::FsError;
use crate::port_host_ext::{map_fs_err, map_log_err, map_net_err, map_proc_err};
use crate::port_log::LogError;
use crate::port_net::NetError;
use crate::port_proc::ProcError;
use crate::port_types::IoReason;
use crate::word::Word;

#[test]
fn port_host_ext_error_mappers_and_resource_table_oob_unit_edges() {
    // Exhaustive `map_fs_err` variants.
    assert!(matches!(
        map_fs_err(FsError::PermissionDenied {
            capability: "fs.read",
            target: "a".to_owned(),
        }),
        PortError::PermissionDenied { .. }
    ));
    assert!(matches!(
        map_fs_err(FsError::BudgetExceeded {
            bytes: 10,
            limit: 5,
        }),
        PortError::BudgetExceeded {
            bytes: 10,
            limit: 5,
        }
    ));
    assert!(matches!(
        map_fs_err(FsError::Io {
            op: "fs.list",
            path: "m".to_owned(),
            reason: IoReason::NotFound,
            text: "missing".to_owned(),
        }),
        PortError::NotFound { .. }
    ));
    assert!(matches!(
        map_fs_err(FsError::Io {
            op: "fs.list",
            path: "d".to_owned(),
            reason: IoReason::NotADirectory,
            text: "enotdir".to_owned(),
        }),
        PortError::Io { .. }
    ));

    // Exhaustive `map_net_err` variants.
    let res_err = ResourceError::UnknownResource { id: ResourceId(1) };
    assert!(matches!(
        map_net_err(NetError::PermissionDenied {
            capability: "net.listen",
            target: "127.0.0.1:0".to_owned(),
        }),
        PortError::PermissionDenied { .. }
    ));
    assert!(matches!(
        map_net_err(NetError::BudgetExceeded { bytes: 8, limit: 4 }),
        PortError::BudgetExceeded { bytes: 8, limit: 4 }
    ));
    assert!(matches!(
        map_net_err(NetError::Timeout {
            op: "net.tcp.recv",
            addr: "127.0.0.1:1".to_owned(),
        }),
        PortError::Io { .. }
    ));
    assert!(matches!(
        map_net_err(NetError::Io {
            op: "net.tcp.send",
            addr: "127.0.0.1:1".to_owned(),
            reason: IoReason::Lost,
            text: "rst".to_owned(),
        }),
        PortError::Io { .. }
    ));
    assert!(matches!(
        map_net_err(NetError::ClosedHandle { slot: 3 }),
        PortError::NotFound { .. }
    ));
    assert!(matches!(
        map_net_err(NetError::Resource(res_err.clone())),
        PortError::Io { .. }
    ));

    // Exhaustive `map_proc_err` variants.
    assert!(matches!(
        map_proc_err(ProcError::PermissionDenied {
            capability: "proc.spawn",
            target: "/bin/x".to_owned(),
        }),
        PortError::PermissionDenied { .. }
    ));
    assert!(matches!(
        map_proc_err(ProcError::BudgetExceeded {
            bytes: 16,
            limit: 8,
        }),
        PortError::BudgetExceeded {
            bytes: 16,
            limit: 8,
        }
    ));
    assert!(matches!(
        map_proc_err(ProcError::Io {
            op: "proc.run",
            target: "/bin/missing".to_owned(),
            reason: IoReason::NotFound,
            text: "enoent".to_owned(),
        }),
        PortError::NotFound { .. }
    ));
    assert!(matches!(
        map_proc_err(ProcError::Io {
            op: "proc.run",
            target: "/bin/bad".to_owned(),
            reason: IoReason::NotExecutable,
            text: "eacces".to_owned(),
        }),
        PortError::Io { .. }
    ));
    assert!(matches!(
        map_proc_err(ProcError::InvalidGrace),
        PortError::Io { .. }
    ));
    assert!(matches!(
        map_proc_err(ProcError::ClosedHandle { slot: 2 }),
        PortError::NotFound { .. }
    ));
    assert!(matches!(
        map_proc_err(ProcError::Resource(res_err)),
        PortError::Io { .. }
    ));

    // Exhaustive `map_log_err` variants.
    assert!(matches!(
        map_log_err(LogError::PermissionDenied),
        PortError::PermissionDenied { .. }
    ));
    assert!(matches!(
        map_log_err(LogError::BudgetExceeded {
            bytes: 20,
            limit: 10,
        }),
        PortError::BudgetExceeded {
            bytes: 20,
            limit: 10,
        }
    ));
    assert!(matches!(
        map_log_err(LogError::Io {
            op: "log.write",
            reason: IoReason::Lost,
            text: "epipe".to_owned(),
        }),
        PortError::Io { .. }
    ));

    // `RtResourceTable` OOB slot lookup, generational reclamation, and stale token rejection.
    let mut tbl = RtResourceTable::default();
    assert!(matches!(tbl.slot(7), Err(RtError::OutOfBounds { .. })));
    tbl.close_slot_on_drop(7);
    let tok0 = tbl
        .push_slot(crate::abi_resource_table::RtResourceSlot::new(
            1, 10, false, None, None,
        ))
        .expect("push tok0");
    assert!(tbl.slot(tok0).is_ok());
    tbl.close_slot_on_drop(tok0);
    // Double drop with stale generation is a safe no-op and `slot(tok0)` fails closed!
    tbl.close_slot_on_drop(tok0);
    assert!(matches!(tbl.slot(tok0), Err(RtError::RefCount { .. })));
    let tok1 = tbl
        .push_slot(crate::abi_resource_table::RtResourceSlot::new(
            2, 20, false, None, None,
        ))
        .expect("push tok1");
    assert_ne!(tok0, tok1);
    assert_eq!(tbl.allocated_slots(), 1);
    assert!(matches!(tbl.slot(tok0), Err(RtError::RefCount { .. })));
    assert!(tbl.slot(tok1).is_ok());

    // `write_dbsp_word` Unit variant.
    let mut heap = RtHeap::default();
    assert_eq!(write_dbsp_word(&mut heap, &DbspVal::Unit), Ok(Word::unit()));
    assert_eq!(heap.live_objects(), 0);

    // `abi_rpc_transport` internal bind/length/startup-disconnect error helpers.
    assert!(matches!(
        bind_loopback_listener("999.999.999.999:0"),
        Err(RtRpcError::Transport { .. })
    ));
    assert_eq!(encode_frame_len(4), Ok(4u32.to_be_bytes()));
    #[cfg(target_pointer_width = "64")]
    assert!(matches!(
        encode_frame_len(usize::MAX),
        Err(RtRpcError::MalformedFrame { .. })
    ));
    let (tx, rx) = std::sync::mpsc::channel::<Result<(), RtRpcError>>();
    drop(tx);
    let h = std::thread::spawn(|| {});
    assert!(matches!(
        wait_server_ready(rx, h),
        Err(RtRpcError::Transport { .. })
    ));
}

#[test]
#[expect(
    unsafe_code,
    reason = "white-box coverage of shallow 2-tuple fast drop and atomic-child fallbacks"
)]
fn shallow_tuple2_fast_drop_covers_all_fallback_and_recycling_branches() -> Result<(), RtError> {
    use crate::heap::ObjTag;
    use crate::iter_drop::layout_on_cycle;

    for tag in [ObjTag::IntervalSet, ObjTag::FlatI64, ObjTag::FlatF64] {
        assert!(!layout_on_cycle(tag));
    }

    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference is balanced.
    unsafe {
        // 1. Non-Tuple (Array) and wrong-len Tuple (1-tuple, 3-tuple) -> fast drop false.
        let arr = heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let t1 = heap.alloc_tuple(&[Word::int(1)])?;
        let t3 = heap.alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        heap.dec_rc(arr)?;
        heap.dec_rc(t1)?;
        heap.dec_rc(t3)?;

        // 2. Cloned 2-tuple (`rc == 2 != 1`) -> fast drop false on first dec, true on second.
        let t_shared = heap.alloc_tuple(&[Word::int(10), Word::int(20)])?;
        heap.inc_rc(t_shared)?;
        heap.dec_rc(t_shared)?;
        heap.dec_rc(t_shared)?;

        // 3. Slot 0 shared + slot 1 scalar; slot 0 scalar + slot 1 shared; slot 1 unique.
        let a = heap.alloc_tuple(&[Word::int(3)])?;
        let b = heap.alloc_tuple(&[Word::int(4)])?;
        let t_l = heap.alloc_tuple(&[a, Word::int(0)])?;
        let t_r = heap.alloc_tuple(&[Word::int(0), b])?;
        heap.dec_rc(t_l)?;
        heap.dec_rc(t_r)?;
        let u1 = heap.alloc_tuple(&[Word::int(5)])?;
        let t_u1 = heap.alloc_tuple(&[Word::int(0), u1])?;
        heap.dec_rc(u1)?;
        heap.dec_rc(t_u1)?;

        // 4. Same child `p0 == p1` with `rc == 2` (`< 3`) -> fallback!
        let dup_c = heap.alloc_tuple(&[Word::int(6)])?;
        let t_same2 = heap.alloc_tuple(&[dup_c, dup_c])?;
        heap.dec_rc(dup_c)?;
        heap.dec_rc(t_same2)?;

        // 5. Atomic child in slot 0 and in slot 1 -> fallback on `rc_is_atomic`.
        let at0 = heap.alloc_tuple(&[Word::int(7)])?;
        let at1 = heap.alloc_tuple(&[Word::int(8)])?;
        heap.promote_rc_atomic(at0)?;
        heap.promote_rc_atomic(at1)?;
        let t_at0 = heap.alloc_tuple(&[at0, Word::int(0)])?;
        let t_at1 = heap.alloc_tuple(&[Word::int(0), at1])?;
        heap.dec_rc(t_at0)?;
        heap.dec_rc(t_at1)?;
        heap.dec_rc(at0)?;
        heap.dec_rc(at1)?;
        heap.dec_rc(a)?;
        heap.dec_rc(b)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
