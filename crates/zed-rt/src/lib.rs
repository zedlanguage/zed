//! Standalone minimal Zed native runtime (`R1-03a` + `R1-03b`).
//!
//! Intentionally depends on **zero compiler, kernel, or Cranelift crates** so
//! compiled Zed executables stay well under 1 MB and decoupled from the compiler.
//!
//! # Architecture
//! - [`word`]: 16-byte `#[repr(C)]` tagged [`Word`] ABI (`Unit`, `Bool`, `Int`,
//!   `F64` with canonical quiet NaN, bare `Atom`, and `HeapPtr`) plus inline scalar ops.
//! - [`heap`]: Single-allocation `[RcHeader | payload]` precise RC heap (`RtHeap`)
//!   with iterative `O(1)`-stack deallocation, Perceus uniqueness & in-place reuse,
//!   and explicit memory-budget accounting.
//! - [`rope`]: AVL-balanced immutable UTF-8 rope strings with `O(1)` amortized
//!   concatenation and `O(log N)` byte/char indexing and boundary-checked splitting.
//! - [`objects`]: Tuples, flat arrays, boxed arbitrary-precision integers, tagged
//!   failure atom payloads, and closures.
//! - [`limits`]: Checked `MainLimits` resource configuration and [`LimitTracker`].
//! - [`ports`]: Capability-based R1 ports (`stdio`, `fs`, `clock`) with [`MemoryPortHost`]
//!   and [`StdPortHost`].
//! - [`replay`]: Lossless binary [`ReplayLog`], [`RecordingHost`], and [`ReplayHost`].
//! - [`stack`]: Explicit recursion depth [`StackGuard`] and per-execution [`RtContext`].
//! - [`abi`]: Unmangled `extern "C" fn zed_rt_*` entrypoints for Cranelift JIT & AOT.

pub mod abi;
pub mod abi_codecs;
pub mod abi_collections;
pub mod abi_dbsp;
pub mod abi_dbsp_fix;
pub mod abi_dbsp_ops;
pub mod abi_dbsp_plan;
pub mod abi_dbsp_state;
pub mod abi_dbsp_wave;
pub mod abi_dbsp_word;
mod abi_dbsp_word_plan;
pub mod abi_fuel;
pub mod abi_gen;
pub mod abi_gen_patch;
mod abi_gen_patch_map;
pub mod abi_gen_wave;
pub mod abi_keypath;
pub mod abi_maps;
pub mod abi_memo;
mod abi_memo_par;
pub mod abi_objects;
pub mod abi_par_fold;
pub mod abi_persist_store;
pub mod abi_ports;
pub mod abi_ports_ext;
pub mod abi_ports_net;
pub mod abi_ports_resilience;
pub mod abi_ports_store;
pub mod abi_reactive;
pub mod abi_reactive_port;
pub mod abi_resource;
mod abi_resource_table;
pub mod abi_rpc_split;
pub mod abi_rpc_transport;
pub mod abi_rt_compile;
pub mod abi_str;
pub mod abi_tls;
pub mod abi_user_grammar;
pub mod bytes;
pub mod cancel_group;
pub mod cancel_group_abi;
mod cancel_group_clone;
mod cancel_group_clone_mat;
mod cancel_group_par;
pub mod codec_archive;
pub mod codec_bin;
pub mod codec_text;
pub mod codec_value;
mod codec_value_archive;
mod codec_value_offset;
mod codec_value_text;
pub mod cpu_features;
pub mod dag_exec;
pub mod dag_exec_abi;
pub mod dag_exec_abi_dag;
mod dag_exec_clone;
pub mod dbsp;
mod dbsp_delay;
mod dbsp_fix;
mod dbsp_fix_reach;
mod dbsp_fix_runner;
mod dbsp_plan;
mod dbsp_plan_exec;
mod dbsp_plan_ops;
mod dbsp_plan_spec;
mod dbsp_sched;
mod dbsp_wave;
mod dbsp_window;
pub mod ffi_arena;
pub mod ffi_handle;
pub mod ffi_isolate;
pub mod ffi_runtime;
pub mod ffi_runtime_desc;
pub mod ffi_runtime_dl;
pub mod flat_vec;
mod flat_vec_api;
mod flat_vec_fold;
mod flat_vec_ops;
pub mod frame_ring;
mod frame_ring_ops;
pub mod fuel;
pub mod heap;
mod heap_api;
mod heap_api_coll;
mod heap_atomic;
mod heap_coll;
mod heap_pam_diff;
mod heap_pam_seq;
mod heap_pam_seq_bal;
mod heap_raw;
pub mod heartbeat;
mod heartbeat_clock;
mod heartbeat_ctx;
mod heartbeat_deque;
mod heartbeat_job;
mod heartbeat_pool;
pub mod interval_set;
pub mod iter_drop;
mod iter_drop_exit;
mod iter_drop_raw;
mod iter_drop_resources;
mod iter_drop_retire;
pub mod join;
mod keypath_fmt;
mod keypath_shard;
pub mod limits;
pub mod memo;
pub mod objects;
pub mod owned;
mod owned_inspect;
pub mod pam;
mod pam_balance;
mod pam_bulk;
mod pam_f64;
mod pam_iter;
mod pam_join;
mod pam_join3;
pub mod pam_monoid;
mod pam_mutate;
mod pam_node;
#[cfg(test)]
mod pam_node_tests;
pub mod pam_ops;
mod pam_scan;
mod pam_split;
mod pam_types;
pub mod par_fold;
mod par_fold_exec;
mod par_fold_f64;
pub mod par_fold_rt;
mod par_fold_rt_ops;
mod par_fold_scan;
mod par_fold_seq;
pub mod patch;
mod patch_fn;
mod patch_map;
mod patch_pmap;
mod patch_seq;
mod patch_seq_apply;
mod patch_seq_plan;
mod patch_vec;
pub mod persist_store;
pub mod persist_store_host;
pub mod pmap;
mod pmap_balance;
mod pmap_ops;
mod pmap_remove;
pub mod pmu_abi;
pub mod pmu_port;
mod port_cap;
pub mod port_fs;
mod port_host_ext;
mod port_io_reason;
pub mod port_log;
pub mod port_mock;
pub mod port_net;
mod port_net_mock;
pub mod port_policy;
mod port_policy_retry;
mod port_policy_ring;
mod port_policy_route;
pub mod port_proc;
mod port_std;
pub mod port_types;
pub mod ports;
pub mod pset;
pub mod pvec;
mod pvec_pop;
mod pvec_push;
pub mod range;
pub mod reactive_dag;
pub mod record;
pub mod replay;
mod replay_codec;
mod replay_err;
mod replay_ext;
mod replay_ext_rec;
mod replay_record;
pub mod resource;
pub mod retained_port;
pub mod rope;
mod rope_balance;
mod rope_ops;
mod rope_text;
pub mod rt_compile_hook;
pub mod rt_state_ext;
pub mod seq;
mod seq_bounds;
mod seq_chunk;
mod seq_iter;
mod seq_ops;
mod seq_order;
mod seq_range;
mod seq_rev;
mod seq_slice;
mod seq_sort;
pub mod stack;
pub mod store;
mod store_handshake;
mod store_schema;
mod store_txn;
pub mod tls_chain;
pub mod tls_tcp;
pub mod user_grammar_rt;
pub mod vfs;
pub mod wavefront;
mod wavefront_grid;
mod wavefront_stencil;
pub mod word;
pub mod word_cmp;
mod word_cmp_key;
pub mod zset;
mod zset_altneu;
mod zset_float;
mod zset_float_forest;
mod zset_ops;
mod zset_trace;

pub use abi_resource::{
    INTERNAL_RESOURCE_TAG, RESOURCE_HEADER_FLAG, RtResourceStats, RtResourceTable,
};
pub use abi_rpc_split::{
    RT_RPC_CHECKSUM_BYTES, RT_RPC_FRAME_DOMAIN, RT_RPC_HEADER_BYTES, RT_RPC_KIND_ERROR,
    RT_RPC_KIND_REQUEST, RT_RPC_KIND_RESPONSE, RT_RPC_MAGIC, RT_RPC_MAX_PAYLOAD_BYTES,
    RT_RPC_VERSION, RtRpcClient, RtRpcError, RtRpcFrame, RtRpcLoopbackServer, RtRpcPipeClient,
    RtRpcTcpClient, rt_decode_rpc_frame, rt_encode_rpc_frame, rt_rpc_frame_checksum,
};
pub use cancel_group::{
    CancelGroup, CancelToken, ParBoolLaneResult, ParBoolOutcome, RtParBoolOp, TaskPriority,
    eval_par_bool_parallel, eval_par_bool_serial, eval_par_bool_with_group,
};
pub use codec_archive::{
    ArchiveEntry, ArchiveError, ArchiveIndex, ArchiveKind, ArchiveLimits, Bzip2Codec,
    CompressionCodec, CompressionKind, EntryKind, GzipCodec, IdentityCodec, InnerCodec, RarMethod,
    TarArchiveCodec, ThenCodec, Utf8TextCodec, XzCodec, ZipMethod, bzip2_decode, bzip2_encode,
    crc32_bzip2, crc32_ieee, crc64_xz, deflate_raw, detect_archive, detect_compression,
    extract_archive, fetch_archive_entry, gzip_decode, gzip_encode, inflate_raw, list_archive,
    normalize_archive_path, rar_decode, rar5_encode, sha256, tar_decode_auto, tar_decode_raw,
    tar_encode, unwrap_compressed, xz_decode, xz_encode, zip_decode, zip_encode,
};
pub use codec_bin::{
    Base64Decoder, BinCodecError, BinCursor, CANON_F32_NAN_BITS, DelimitedDecoder, Endian,
    FixedSizeDecoder, FrameSlice, HeapFrameSlice, HexDecoder, LengthPrefixedDecoder, LengthWidth,
    MAX_VARINT_BYTES, OwnedFrame, VarintDecoder, canonicalize_f32, canonicalize_f64, decode_base64,
    decode_base64_into, decode_delimited_slice, decode_f32, decode_f32_canonical, decode_f64,
    decode_f64_canonical, decode_f64_word, decode_fixed_size_heap, decode_fixed_size_slice,
    decode_hex, decode_hex_into, decode_i8, decode_i16, decode_i32, decode_i64,
    decode_length_prefixed_heap, decode_length_prefixed_slice, decode_sleb128, decode_u8,
    decode_u16, decode_u32, decode_u64, decode_uleb128, encode_base64, encode_delimited,
    encode_f32, encode_f64, encode_fixed_size, encode_hex, encode_i8, encode_i16, encode_i32,
    encode_i64, encode_length_prefixed, encode_sleb128, encode_u8, encode_u16, encode_u32,
    encode_u64, encode_uleb128, encode_uleb128_buf, zigzag_decode, zigzag_encode,
};
pub use codec_text::{
    CsvConfig, CsvHeaderSchema, CsvRow, CsvStreamDecoder, DelimitedTextDecoder,
    DelimitedTextSliceIter, EscapedStreamDecoder, InvalidMode, LinesSliceIter, LinesStreamDecoder,
    NewlineMode, OwnedLine, RawLinesSliceIter, RawLinesStreamDecoder, TextCodecError, TextPosition,
    TextSlice, Utf8StreamDecoder, Utf16StreamDecoder, Utf32StreamDecoder, decode_csv,
    decode_csv_heap, decode_csv_with_headers, decode_escaped, decode_lines_heap,
    decode_lines_slice, decode_raw_lines_slice, decode_text_delimited_slice, decode_utf8,
    decode_utf16, decode_utf16_units, decode_utf32, encode_csv, encode_csv_row,
    encode_csv_with_header, encode_escaped, encode_lines, encode_raw_lines, encode_text_delimited,
    encode_utf8, encode_utf16, encode_utf16_units, encode_utf32, needs_escape, utf8_resync_index,
};
pub use cpu_features::{
    CPU_FEATURE_OVERRIDE_ENV, CpuFeatureOverride, active_cpu_feature_mask, cpu_feat,
    detect_native_host_features, host_cpu_feature_mask, parse_feature_mask_str, select_tier_index,
};
pub use dag_exec::{
    DagChunkOutcome, DagExecError, DagExecFailure, DagExecPlan, DagExecScratch, ParForkOutcome,
    SpecBranchResult, SpecExecStats, SpecPolicyRuntime, SpecPortTx, eval_par_fork_all,
    eval_par_fork_all_serial, eval_par_fork_cancel, eval_speculative_select,
    eval_speculative_select_serial, execute_dag_parallel, execute_dag_serial,
    execute_dag_serial_with_scratch,
};
pub use dag_exec_abi::{zed_rt_par_fork_all, zed_rt_par_fork_spec_select};
pub use dag_exec_abi_dag::{DagChunkFn, RtDagScheduleDesc, zed_rt_dag_schedule_run};
pub use dbsp::{
    ClosedWindow, DbspDistinctPipeline, DbspError, DbspKWayJoinCircuit, FirstArrivalDedupWindow,
    FixConfig, FixOutcome, FrontierAntichain, KeyedCoalescer, LatePolicy, LatestSignal,
    MergeStream, MergeTag, NestedFixRunner, OrderMode, PathGraph, PathSummary, TaggedEvent,
    TumblingWindow, WaveScheduler, WaveStamp, WindowEventOutcome, ZDelay, ZDifferentiator,
    ZIntegrator,
};
pub use ffi_runtime::{
    FfiRuntimeState, ZED_ISOLATE_WORKER_ARG, dispatch_ffi_isolate_payload,
    run_ffi_isolate_child_worker,
};
pub use ffi_runtime_desc::{DecodedFfiDesc, candidate_library_paths, decode_ffi_desc};
pub use ffi_runtime_dl::ExportInvokeArg;
pub use flat_vec::{FLAT_PAYLOAD_OFFSET, FlatKind, canon_f64_bits};
pub use frame_ring::{FrameBank, FrameRetention, FrameRing, FrameRingError};
pub use fuel::{FuelScope, FuelScopeStack, INLINE_FUEL_DEPTH};
pub use heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap, RtStats};
pub use heap_atomic::{RC_ATOMIC_BIT, RC_COUNT_MASK, SharedHeapView, rc_count_of, rc_is_atomic};
pub use heap_coll::{
    BytesSliceBody, PMapNodeBody, PVecRootBody, PamSeqNodeBody, RANGE_FLAG_INCLUSIVE,
    RANGE_FLAG_OPEN, RangeBody,
};
pub use heap_pam_diff::PMapDiffAtoms;
pub use heap_raw::object_layout;
pub use heartbeat::{
    DEFAULT_HEARTBEAT_INTERVAL, DEFAULT_INITIAL_DEQUE_CAP, DEFAULT_MAX_DEQUE_CAP,
    DEFAULT_MAX_UNFOLDING_DEPTH, DEFAULT_MIN_GRAIN, DEFAULT_TIMED_CHECK_STRIDE, DequeError,
    HeartbeatClockHandle, HeartbeatConfig, HeartbeatError, HeartbeatMode, HeartbeatScheduler,
    HeartbeatStats, MAX_HEARTBEAT_WORKERS, MIN_DEQUE_CAPACITY, SplitResult, Steal, WorkStealer,
    WorkWorker, WorkerCtx, canonical_tree_split, is_deterministic_mode, work_deque,
};
pub use interval_set::{RT_INTERVAL_LINEAR_LIMIT, RtInterval};
pub use iter_drop::{
    CYCLIC_TAG_COUNT, DrainStats, DropTelemetry, ExitReclaimError, ExitReclaimPolicy,
    ExitReclaimReport, IntrusiveDropQueue, QuantumDropOutcome, ResourceError,
    ResourceFinalizerRegistry, ResourceId, RetireEnqueueOutcome, RetireQueue, exit_reclaim_owned,
    exit_reclaim_raw, layout_on_cycle,
};
pub use limits::{LimitError, LimitTracker, MainLimits};
pub use memo::{
    ArenaPolicy, ConcurrentHit, ConcurrentInsertOutcome, ConcurrentMemoArena, CutoffResult,
    FactAddr, FactDomain, FactHasher, KeyCoordinate, MemoArena, MemoCallInput, MemoContextId,
    MemoEntryMeta, MemoError, MemoLimits, MemoScopeStack, MemoStats, PromotedWord,
    canonical_f64_key_bits,
};
pub use owned::{OwnedWord, ReleaseError, WordRef};
pub use pam::{
    Join3Policy, JoinRegion, PamBudget, PamError, PamIter, PamOrder, PamStats, PamTree,
    RegionPolicy, StdOrd, WB_DELTA, WB_GAMMA, WordOrder, is_wb_balanced,
};
pub use pam_monoid::{
    AsF64, AsI64, AugMonoid, CanonicalF64Sum, CheckedExactF64Sum, CheckedSumI64, ExactF64Acc,
    ExactF64Sum, MinMax, NumericWordError, PairMonoid, SizeOnly, SumI64, TryAsF64, TryAsI64,
};
pub use par_fold::{
    F64ReduceOp, NeumaierPair, ScanKind, f64_max_ieee, f64_min_ieee, fold_canonical_serial,
    par_fold_canonical_tree, par_fold_f64_canonical, par_fold_f64_canonical_with_init,
    par_fold_f64_compensated, par_fold_f64_compensated_with_init, par_fold_f64_exact,
    par_fold_f64_exact_acc, par_fold_map, par_fold_map_ctx, par_fold_pam, par_fold_pam_cached,
    par_fold_pam_map, par_fold_seq, par_fold_seq_cached, par_fold_seq_canonical,
    par_fold_seq_exact_cached, par_fold_seq_f64_canonical, par_fold_seq_f64_compensated,
    par_fold_seq_f64_exact, par_fold_seq_map, par_fold_seq_range_summary, par_scan_canonical,
    par_scan_canonical_with_total, try_par_fold_canonical_tree, try_par_fold_map,
    try_par_fold_map_ctx, try_par_fold_seq_canonical, try_par_scan_canonical,
};
pub use par_fold_rt::{
    PAR_FOLD_FLAG_EMPTY_ATOM, PAR_FOLD_MIN_PARALLEL_ELEMS, PAR_FOLD_WORKERS_ENV, par_fold_carrier,
    par_fold_op, par_fold_policy, resolve_par_fold_workers,
};
pub use patch::{
    DeferredEdit, EditOp, EditRank, FoldSlot, FunctionOverrideSlot, FunctionPatchOverlay,
    HeapEditOp, HeapIndexEdit, HeapKeyedEdit, HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey,
    HeapUpdateFn, KeyedEdit, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING, PATCH_ATOM_OUT_OF_BOUNDS,
    PatchAtoms, PatchError, PatchValue, RankPatchOutcome, RankedEdit, SpliceOutcome,
    SplicePosSummary, SpliceShiftEntry, UpdateFn, compute_splice_shifts, fold_ranked_edits,
    patch_pam_tree, patch_pam_tree_budgeted, patch_pam_tree_by_budgeted, patch_pmap_owned,
    patch_pvec_owned, splice_pvec_owned,
};
pub use persist_store_host::{
    PersistOpCode, PersistStoreRegistry, RtStoreVal, StoreAtomKind, StoreSymTable, ZST1_MAGIC,
    parse_migration_plan_spec, parse_versioned_schema_spec,
};
pub use pmu_port::{
    MAX_OPEN_PMU_HANDLES, PmuError, PmuReading, PmuRegistry, ScriptedPmuPlan, ScriptedPmuStep,
    map_linux_read_error, validate_pmu_reading,
};
pub use port_mock::{
    FaultScript, FaultTarget, FsDirEvent, LogEvent, MockFault, MockFs, MockFsNode, MockNet,
    MockPortHost, MockProc, MockStore, NetEvent, PolicyEvent, ProcEvent, RandomEvent,
    ReplayFormatVersion, ReplayFsDirOp, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome,
    ReplayStoreOp, ReplayWaveStamp, StoreEvent, StoreReplayResult,
};
pub use port_policy::{
    BackoffSchedule, BoundedPortQueue, BreakerState, CircuitBreaker, CoalesceJoin,
    ConcurrencyBound, ConcurrencyOutcome, Deadline, HedgeLegResult, HedgeOutcome, HedgePolicy,
    HedgeWinner, InFlightCoalescer, ManualClock, PeerAssignMode, PeerRouter, PolicyClock,
    PolicyError, QueuePushOutcome, RateLimiter, RetryOutcome, RetryPolicy, TimeoutPolicy,
    WriteIdempotencyPolicy,
};
pub use port_types::{
    CommitStrength, CommutesClass, FailureAction, IoReason, IoReasonFault, OverflowPolicy, PortAck,
    PortDescriptor, PortDescriptorError, PortDirection, PortKind, PurityRegionTag,
    ResourceConsumeContract, ResourceContractError, StreamDescriptor, retry_on_eintr,
};
pub use ports::{
    ClockReading, DurableWrite, MemoryPortHost, PortCaps, PortError, RtPortHost, ScalarStdPortHost,
    StdPortHost, normalize_port_path,
};
pub use range::RangeIter;
pub use record::RecordField;
pub use replay::{RecordingHost, ReplayEvent, ReplayHost, ReplayLog};
pub use resource::{
    ErasedManagedHandle, ErasedResourceNode, FailureAtom, ManagedResource, ManagedResourceId,
    ResourceAccessError, ResourceDropQueueStats, ResourceEvent, ResourceEventKind,
    ResourceHookMeta, ResourceRegistry, ResourceSpec, ResourceTracker, drop_queue_stats,
};
pub use rt_compile_hook::{RtCompileHookResult, RtCompileHost};
pub use seq::{
    OrderTag, Seq, SeqChunk, SeqError, SeqIter, SeqRevIter, SortStrategy, decide_sort_strategy,
};
pub use stack::{DEFAULT_STACK_LIMIT, RtContext, StackGuard};
pub use store::{
    CatalogHandshakeReport, Store, StoreAccessMode, StoreColType, StoreColumn, StoreError,
    StoreKind, StoreRow, StoreSchema, StoreTxn, StoreValue, TxnLifecycleState, TxnWrite,
    UnconsumedTxnViolation, verify_catalog_handshake,
};
pub use tls_chain::{
    BasicConstraints, KeyUsage, MAX_CERT_DER_BYTES, MAX_CHAIN_LEN, MAX_RSA_MODULUS_BYTES,
    MIN_RSA_MODULUS_BYTES, RsaPrivateKey, RsaPublicKey, TlsChainError, TrustStore, VerifiedChain,
    X509BuildParams, X509Certificate, X509SigAlg, build_signed_x509_v3_der, ct_eq_bytes,
    is_valid_dns_hostname, match_dns_pattern, rsa_pkcs1_sha256_sign, rsa_pkcs1_sha256_verify,
    rsa_pss_sha256_sign, rsa_pss_sha256_verify, tls13_server_cert_verify_input,
    verify_certificate_chain,
};
pub use tls_tcp::{
    MAX_TLS_CIPHERTEXT, TLS_CT_HANDSHAKE, TLS_MAX_PLAINTEXT_BYTES, TlsClientConfig,
    TlsReceivedPayload, TlsRecordState, TlsServerConfig, TlsTaintLabel, TlsTcpError,
    TlsTcpListener, TlsTcpStream, X25519_BASEPOINT, chacha20_block, chacha20_poly1305_open,
    chacha20_poly1305_seal, chacha20_xor, derive_secret, finished_verify_data, hkdf_expand,
    hkdf_expand_label, hkdf_extract, hmac_sha256, poly1305_mac, tls_record_nonce, wipe_bytes,
    x25519, x25519_public_key,
};
pub use user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarRule, RtGrammarSyntaxError, RtGrammarVal, RtRepeatKind, RtRuleKind, RtScalarType,
    ZUG1_MAGIC, decode_zug1, parse_bytes as rt_grammar_parse_bytes,
    parse_text as rt_grammar_parse_text, parse_text_recovering as rt_grammar_parse_text_recovering,
    serialize_bytes as rt_grammar_serialize_bytes, serialize_text as rt_grammar_serialize_text,
};
pub use wavefront::{
    CellOutcome, DpDep2D, HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace,
    PAR_CELL_THRESHOLD, SkewSchedule2D, Stencil2DConfig, StencilDep1D, StencilHalo1D,
    StencilRing1D, UnswitchedRegions1D, UnswitchedRegions2D, WavefrontError,
    edit_distance_memo_pull, edit_distance_wavefront, par_patch_pvec_owned, par_seq_update,
    par_stencil_1d_step_unswitched, plan_wavefront_hyperplane, plan_wavefront_skew_2d,
    tile_middle_unswitch_boundaries, tile_middle_unswitch_boundaries_2d, validate_stencil_deps_1d,
    wavefront_grid_step, wavefront_grid_step_general, wavefront_hyperplane_step,
    wavefront_stencil_2d_step,
};
pub use word::{CANON_NAN_BITS, Word, builtin_atom, tag};
pub use zset::{
    AltNeu, AltNeuInput, CanonF64, FloatFoldPolicy, ZArrangement, ZBatch, ZEntry, ZFloatTree,
    ZSetError, altneu_join_k_delta, altneu_join2_delta, altneu_join3_delta,
};

/// Execution scheduler interface (serial baseline or heartbeat work-stealing).
pub trait Scheduler {
    /// Runs two independent computations and returns both results.
    fn join<A: Send, B: Send, FA: FnOnce() -> A + Send, FB: FnOnce() -> B + Send>(
        &self,
        fa: FA,
        fb: FB,
    ) -> (A, B);

    /// Returns an `O(1)` atomic count of spare idle background workers (`0` when serial/saturated).
    fn idle_workers(&self) -> usize {
        0
    }
}

/// Deterministic single-threaded baseline scheduler.
#[derive(Clone, Copy, Debug, Default)]
pub struct SerialScheduler;

impl Scheduler for SerialScheduler {
    fn join<A: Send, B: Send, FA: FnOnce() -> A + Send, FB: FnOnce() -> B + Send>(
        &self,
        fa: FA,
        fb: FB,
    ) -> (A, B) {
        (fa(), fb())
    }
}
pub use crate::abi_gen_wave::WavefrontCellCb;

#[cfg(test)]
extern crate self as zed_rt;

#[cfg(test)]
#[path = "../tests/cov_unit/mod.rs"]
mod wave1b_cov_unit;

#[cfg(test)]
mod wave2_cov_tests;
