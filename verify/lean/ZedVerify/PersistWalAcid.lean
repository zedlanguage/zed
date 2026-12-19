/-
  ZedVerify.PersistWalAcid — Machine-checked zero-trust Lean 4 proofs (`--trust=0`):
  Soundness of `zed/selfhost/rt/persist_store/`:
  1. WAL commit/rollback atomicity — truncated, uncommitted, or rejected transactions
     leave recovered state identical to the last committed checkpoint, and committed
     hash-chained frames round-trip identically through recovery.
  2. Crash-recovery idempotence — `recover(recover(wal)) == recover(wal)` on both
     the recovered state and the truncated canonical WAL journal.
  3. Schema-fingerprint handshake — version, hash, kind, commit-strength downgrade,
     or primary-key mismatches fail closed before any table mutation.
  4. Unique-index invariant — holds across every committed insert, update, delete,
     multi-write atomic batch (including cross-key unique-key swaps), and full WAL
     crash recovery, while preserving NULL-distinct semantics.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 sorry, 0 custom axioms).
-/

namespace ZedVerify.PersistWalAcid

/-! ## Part 1: Core Data Model (Schemas, Rows, Tables, WAL, Errors) -/

/-- Persistent store error cases relevant to ACID, recovery, schema, and uniqueness. -/
inductive PersistErr where
  | schemaMismatch
  | uniqueCollision
  | corruptFrame
  | truncatedTail
  | ioFailure
  deriving DecidableEq, Repr

/-- Result type for persistent store operations. -/
inductive PersistRes (α : Type) where
  | ok (val : α)
  | err (e : PersistErr)
  deriving DecidableEq, Repr

/-- Monadic bind on `PersistRes`. -/
def PersistRes.bind {α β : Type} : PersistRes α → (α → PersistRes β) → PersistRes β
  | .ok a, f => f a
  | .err e, _ => .err e

/-- Schema fingerprint and catalog contract metadata (mirrors `schema.zed` & `store_handshake.zed`). -/
structure SchemaFingerprint where
  version    : Nat
  schemaHash : Nat
  storeKind  : Nat
  commitRank : Nat
  pkCols     : List Nat
  deriving DecidableEq, Repr

/-- Exact version + BLAKE3 schema hash match (mirrors `check_schema_matches`). -/
def schemaMatches (expected persisted : SchemaFingerprint) : Bool :=
  expected.version == persisted.version && expected.schemaHash == persisted.schemaHash

/-- Bidirectional startup catalog handshake check (mirrors `verify_catalog_handshake`). -/
def catalogHandshake (pinned live : SchemaFingerprint) : PersistRes SchemaFingerprint :=
  if pinned.storeKind != live.storeKind then
    .err .schemaMismatch
  else if live.commitRank < pinned.commitRank then
    .err .schemaMismatch
  else if pinned.pkCols != live.pkCols then
    .err .schemaMismatch
  else if !schemaMatches pinned live then
    .err .schemaMismatch
  else
    .ok live

/-- Row value with an optional unique-index key tuple (`none` = SQL/Zed NULL-distinct). -/
structure Row where
  payload : Nat
  uniqKey : Option Nat
  deriving DecidableEq, Repr

/-- Canonical association-list model of live rows in `VersionedTable`. -/
abbrev Table := List (Nat × Row)

/-- Look up the latest committed row for primary key `k`. -/
def tableGet : Table → Nat → Option Row
  | [], _ => none
  | (k', r) :: rest, k => if k == k' then some r else tableGet rest k

/-- Delete primary key `k` from `t`. -/
def tableDel (t : Table) (k : Nat) : Table :=
  t.filter (fun p => p.1 != k)

/-- Insert or update primary key `k` with row `r` in `t`. -/
def tablePut (t : Table) (k : Nat) (r : Row) : Table :=
  (k, r) :: tableDel t k

/-- Unique-index invariant: no two distinct live primary keys share a non-null `uniqKey`. -/
def UniqueIndexInv (t : Table) : Prop :=
  ∀ k₁ k₂ r₁ r₂ u,
    tableGet t k₁ = some r₁ →
    tableGet t k₂ = some r₂ →
    r₁.uniqKey = some u →
    r₂.uniqKey = some u →
    k₁ = k₂

/-- Atomic WAL write operation (mirrors `WalWriteEntry` / `WalOp`). -/
inductive WalOp where
  | put (key : Nat) (row : Row)
  | delete (key : Nat)
  deriving DecidableEq, Repr

/-- Primary key targeted by a `WalOp`. -/
def WalOp.targetKey : WalOp → Nat
  | .put k _ => k
  | .delete k => k

/-- Check whether any key `k' ≠ k` in `t` currently owns unique key `u`. -/
def hasExternalUniqueConflict (t : Table) (k : Nat) (u : Nat) : Bool :=
  t.any (fun p => p.1 != k && p.2.uniqKey == some u)

/-- Validate a single `WalOp` against `t` before any mutation. -/
def validateOp (t : Table) : WalOp → PersistRes Unit
  | .delete _ => .ok ()
  | .put k r =>
    match r.uniqKey with
    | none => .ok ()
    | some u =>
      if hasExternalUniqueConflict t k u then
        .err .uniqueCollision
      else
        .ok ()

/-- Apply an already-validated single `WalOp` to `t`. -/
def applyOpRaw (t : Table) : WalOp → Table
  | .put k r => tablePut t k r
  | .delete k => tableDel t k

/-- Validate and atomically apply a single `WalOp`. -/
def commitOp (t : Table) (op : WalOp) : PersistRes Table :=
  match validateOp t op with
  | .err e => .err e
  | .ok () => .ok (applyOpRaw t op)

/-- Extract the list of target keys written by a batch. -/
def batchKeys (ops : List WalOp) : List Nat :=
  ops.map WalOp.targetKey

/-- Remove all keys touched by a batch (Phase 1 of `table_apply_batch` in `table.zed`). -/
def removeBatchKeys (t : Table) (keys : List Nat) : Table :=
  t.filter (fun p => !keys.contains p.1)

/-- Check whether `ops` has duplicate non-null unique keys among its `.put` entries. -/
def hasBatchInternalDup : List WalOp → List Nat → Bool
  | [], _ => false
  | .delete _ :: rest, seen => hasBatchInternalDup rest seen
  | .put _ r :: rest, seen =>
    match r.uniqKey with
    | none => hasBatchInternalDup rest seen
    | some u =>
      if seen.contains u then true
      else hasBatchInternalDup rest (u :: seen)

/-- Check whether any `.put` in `ops` collides with a non-overwritten key in `t`. -/
def hasBatchExternalConflict (t : Table) (wkeys : List Nat) : List WalOp → Bool
  | [] => false
  | .delete _ :: rest => hasBatchExternalConflict t wkeys rest
  | .put _ r :: rest =>
    match r.uniqKey with
    | none => hasBatchExternalConflict t wkeys rest
    | some u =>
      if t.any (fun p => !wkeys.contains p.1 && p.2.uniqKey == some u) then true
      else hasBatchExternalConflict t wkeys rest

/-- Check whether all target keys in a batch are pairwise distinct (canonical map order). -/
def batchKeysDistinct : List Nat → Bool
  | [] => true
  | k :: rest => !rest.contains k && batchKeysDistinct rest

/-- Validate a multi-op transaction batch before any WAL or table mutation
    (mirrors `validate_unique_batch` in `table.zed`). -/
def validateBatch (t : Table) (ops : List WalOp) : PersistRes Unit :=
  let wkeys := batchKeys ops
  if !batchKeysDistinct wkeys then
    .err .uniqueCollision
  else if hasBatchExternalConflict t wkeys ops then
    .err .uniqueCollision
  else if hasBatchInternalDup ops [] then
    .err .uniqueCollision
  else
    .ok ()

/-- Phase 2 of `table_apply_batch`: apply all ops onto the Phase-1 pruned table. -/
def applyBatchOps (t : Table) : List WalOp → Table
  | [] => t
  | op :: rest => applyBatchOps (applyOpRaw t op) rest

/-- Two-phase atomic batch commit (mirrors `table_validate_batch` + `table_apply_batch`). -/
def commitBatch (t : Table) (ops : List WalOp) : PersistRes Table :=
  match validateBatch t ops with
  | .err e => .err e
  | .ok () => .ok (applyBatchOps (removeBatchKeys t (batchKeys ops)) ops)

/-! ## Part 2: Hash-Chained WAL, Checkpoints, Commit/Rollback & Recovery Model -/

/-- Deterministic hash-chain accumulator modeling BLAKE3 frame chaining (`format_wal.zed`). -/
def opHash : WalOp → Nat
  | .put k r =>
    let uTag := match r.uniqKey with | none => 0 | some u => u + 1
    (k + 1) * 131 + (r.payload + 1) * 17 + uTag * 31 + 1
  | .delete k => (k + 1) * 131 + 2

/-- Deterministic hash of a WAL op list. -/
def opsHash : List WalOp → Nat
  | [] => 0
  | op :: rest => opHash op + 257 * opsHash rest

/-- Hash-chain step linking `prevHash`, `gen`, `schema`, and `ops`. -/
def chainHash (prevHash gen : Nat) (sch : SchemaFingerprint) (ops : List WalOp) : Nat :=
  prevHash * 31 + gen * 17 + sch.version * 7 + sch.schemaHash * 13 + opsHash ops + 1

/-- Header hash anchoring a fresh WAL at `(schema, baseGen)`. -/
def walHeaderHash (sch : SchemaFingerprint) (baseGen : Nat) : Nat :=
  sch.version * 37 + sch.schemaHash * 19 + baseGen * 11 + 5

/-- Individual physical record in the WAL byte stream. -/
inductive WalRecord where
  | commit (gen : Nat) (schema : SchemaFingerprint) (prevHash : Nat)
      (frameHash : Nat) (ops : List WalOp)
  | uncommitted (ops : List WalOp)
  | truncatedTail
  | corruptChecksum (gen : Nat) (schema : SchemaFingerprint)
  deriving DecidableEq, Repr

/-- Recovery mode for torn/truncated WAL tails (mirrors `RecoveryMode`). -/
inductive RecoveryMode where
  | strict
  | truncateTornTail
  deriving DecidableEq, Repr

/-- Paged snapshot checkpoint (mirrors `DecodedSnapshot`). -/
structure Snapshot where
  schema     : SchemaFingerprint
  generation : Nat
  table      : Table
  deriving DecidableEq, Repr

/-- Hash-chained WAL log anchored at `(headerSchema, baseGen, headerHash)`. -/
structure WalLog where
  headerSchema : SchemaFingerprint
  baseGen      : Nat
  headerHash   : Nat
  records      : List WalRecord
  deriving DecidableEq, Repr

/-- Complete durable journal state (snapshot + WAL). -/
structure JournalState where
  snapshot : Snapshot
  wal      : WalLog
  deriving DecidableEq, Repr

/-- Result of decoding and hash-chain-verifying WAL records. -/
structure DecodedWal where
  validRecords : List WalRecord
  endGen       : Nat
  endHash      : Nat
  truncated    : Bool
  deriving DecidableEq, Repr

/-- Decode and cryptographically verify hash-chained WAL records (mirrors `decode_wal`). -/
def decodeWalRecords (activeSchema : SchemaFingerprint) (mode : RecoveryMode)
    (expectedGen prevHash : Nat) : List WalRecord → PersistRes DecodedWal
  | [] =>
    .ok { validRecords := [], endGen := expectedGen, endHash := prevHash, truncated := false }
  | .truncatedTail :: _ =>
    match mode with
    | .truncateTornTail =>
      .ok { validRecords := [], endGen := expectedGen, endHash := prevHash, truncated := true }
    | .strict => .err .truncatedTail
  | .uncommitted _ :: _ =>
    match mode with
    | .truncateTornTail =>
      .ok { validRecords := [], endGen := expectedGen, endHash := prevHash, truncated := true }
    | .strict => .err .truncatedTail
  | .corruptChecksum _ _ :: _ => .err .corruptFrame
  | .commit gen sch pHash fHash ops :: rest =>
    if !schemaMatches activeSchema sch then
      .err .schemaMismatch
    else if gen != expectedGen + 1 then
      .err .corruptFrame
    else if pHash != prevHash then
      .err .corruptFrame
    else if fHash != chainHash prevHash gen sch ops then
      .err .corruptFrame
    else
      match decodeWalRecords activeSchema mode gen fHash rest with
      | .err e => .err e
      | .ok dec =>
        .ok {
          validRecords := .commit gen sch pHash fHash ops :: dec.validRecords,
          endGen := dec.endGen,
          endHash := dec.endHash,
          truncated := dec.truncated
        }

/-- Replay verified WAL commit records onto `t` (mirrors `replay_wal_frames`). -/
def replayValidRecords (t : Table) : List WalRecord → PersistRes Table
  | [] => .ok t
  | .commit _ _ _ _ ops :: rest =>
    match commitBatch t ops with
    | .err e => .err e
    | .ok t' => replayValidRecords t' rest
  | _ :: _ => .err .corruptFrame

/-- Recovered store state plus the cleaned (tail-truncated) durable journal. -/
structure RecoveredState where
  schema         : SchemaFingerprint
  generation     : Nat
  walTailHash    : Nat
  table          : Table
  cleanedJournal : JournalState
  deriving DecidableEq, Repr

/-- Full crash recovery from `(expectedSchema, mode, journal)` (mirrors `recover_backend_state`). -/
def recover (expectedSchema : SchemaFingerprint) (mode : RecoveryMode)
    (j : JournalState) : PersistRes RecoveredState :=
  if !schemaMatches expectedSchema j.snapshot.schema then
    .err .schemaMismatch
  else if !schemaMatches expectedSchema j.wal.headerSchema then
    .err .schemaMismatch
  else if j.wal.baseGen != j.snapshot.generation then
    .err .corruptFrame
  else if j.wal.headerHash != walHeaderHash j.wal.headerSchema j.wal.baseGen then
    .err .corruptFrame
  else
    match decodeWalRecords expectedSchema mode j.wal.baseGen j.wal.headerHash j.wal.records with
    | .err e => .err e
    | .ok dec =>
      match replayValidRecords j.snapshot.table dec.validRecords with
      | .err e => .err e
      | .ok finalTable =>
        let cleanedWal : WalLog := { j.wal with records := dec.validRecords }
        .ok {
          schema := expectedSchema,
          generation := dec.endGen,
          walTailHash := dec.endHash,
          table := finalTable,
          cleanedJournal := { j with wal := cleanedWal }
        }

/-- Live persistent store state (mirrors `PersistStore`). -/
structure LiveStore where
  schema      : SchemaFingerprint
  generation  : Nat
  walTailHash : Nat
  table       : Table
  journal     : JournalState
  deriving DecidableEq, Repr

/-- Construct an empty fresh `LiveStore` anchored at generation 0. -/
def liveStoreNew (sch : SchemaFingerprint) : LiveStore :=
  let h0 := walHeaderHash sch 0
  let snap : Snapshot := { schema := sch, generation := 0, table := [] }
  let wal : WalLog := { headerSchema := sch, baseGen := 0, headerHash := h0, records := [] }
  { schema := sch, generation := 0, walTailHash := h0, table := [],
    journal := { snapshot := snap, wal := wal } }

/-- Rollback an uncommitted transaction (staged ops discarded without touching store/WAL). -/
def rollbackTxn (s : LiveStore) (_stagedOps : List WalOp) : LiveStore := s

/-- Atomically commit a transaction with schema handshake and optional IO failure injection
    (mirrors `persist_store_commit_txn` + `commit_validated_batch`). -/
def commitTxn (s : LiveStore) (txnSchema : SchemaFingerprint) (ops : List WalOp)
    (ioOk : Bool) : PersistRes LiveStore :=
  if !schemaMatches s.schema txnSchema then
    .err .schemaMismatch
  else
    match commitBatch s.table ops with
    | .err e => .err e
    | .ok nextTable =>
      if !ioOk then
        .err .ioFailure
      else
        let nextGen := s.generation + 1
        let fHash := chainHash s.walTailHash nextGen s.schema ops
        let frame : WalRecord := .commit nextGen s.schema s.walTailHash fHash ops
        let nextWal : WalLog := { s.journal.wal with records := s.journal.wal.records ++ [frame] }
        .ok {
          schema := s.schema,
          generation := nextGen,
          walTailHash := fHash,
          table := nextTable,
          journal := { s.journal with wal := nextWal }
        }

/-- Atomic checkpoint: persist current live table as snapshot and reset WAL to empty
    (mirrors `persist_store_checkpoint`). -/
def checkpointStore (s : LiveStore) : LiveStore :=
  let h := walHeaderHash s.schema s.generation
  let snap : Snapshot := { schema := s.schema, generation := s.generation, table := s.table }
  let wal : WalLog := { headerSchema := s.schema, baseGen := s.generation, headerHash := h, records := [] }
  { s with walTailHash := h, journal := { snapshot := snap, wal := wal } }

/-! ## Part 3: Auxiliary Table & Unique-Index Lemmas -/

private theorem tableGet_del (t : Table) (k k' : Nat) :
    tableGet (tableDel t k) k' = if k' == k then none else tableGet t k' := by
  induction t with
  | nil =>
    simp [tableDel, tableGet]
  | cons p rest ih =>
    rcases p with ⟨pk, pr⟩
    by_cases hpk : pk = k
    · subst hpk
      simp only [tableDel, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hk' : k' = pk
      · subst hk'
        simp [tableDel] at ih ⊢
        exact ih
      · have hne : (k' == pk) = false := beq_false_of_ne hk'
        simp [tableGet, hne, tableDel] at ih ⊢
        exact ih
    · have hne_pk : (pk != k) = true := bne_iff_ne.mpr hpk
      simp only [tableDel, List.filter_cons, hne_pk, ↓reduceIte, tableGet]
      by_cases hk'pk : k' = pk
      · subst hk'pk
        have hk'k : (k' == k) = false := beq_false_of_ne hpk
        simp [hk'k]
      · have hne1 : (k' == pk) = false := beq_false_of_ne hk'pk
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem tableGet_put (t : Table) (k k' : Nat) (r : Row) :
    tableGet (tablePut t k r) k' = if k' == k then some r else tableGet t k' := by
  unfold tablePut
  rw [tableGet]
  by_cases h : k' = k
  · subst h
    simp
  · have hne : (k' == k) = false := beq_false_of_ne h
    simp [hne, tableGet_del]

private theorem tableGet_some_mem {t : Table} {k : Nat} {r : Row}
    (h : tableGet t k = some r) : (k, r) ∈ t := by
  induction t with
  | nil => simp [tableGet] at h
  | cons p rest ih =>
    rcases p with ⟨pk, pr⟩
    unfold tableGet at h
    by_cases heq : k = pk
    · subst heq
      simp at h
      subst h
      exact List.mem_cons_self
    · have hne : (k == pk) = false := beq_false_of_ne heq
      simp [hne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem tableGet_removeBatchKeys (t : Table) (keys : List Nat) (k : Nat) :
    tableGet (removeBatchKeys t keys) k =
      if keys.contains k then none else tableGet t k := by
  induction t with
  | nil => simp [removeBatchKeys, tableGet]
  | cons p rest ih =>
    rcases p with ⟨pk, pr⟩
    unfold removeBatchKeys
    simp only [List.filter_cons]
    cases hmem : keys.contains pk with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k = pk
      · subst hk
        have ih' : tableGet (removeBatchKeys rest keys) k = none := by
          rw [ih, hmem]; rfl
        rw [hmem]
        exact ih'
      · have hne : (k == pk) = false := beq_false_of_ne hk
        rw [tableGet, hne]
        exact ih
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [tableGet]
      by_cases hk : k = pk
      · subst hk
        rw [hmem]
        simp [tableGet]
      · have hne : (k == pk) = false := beq_false_of_ne hk
        simp only [tableGet, hne, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem batchKeys_eq_map (ops : List WalOp) : batchKeys ops = ops.map WalOp.targetKey := rfl

private theorem applyBatchOps_not_in_keys (t : Table) (ops : List WalOp) (k : Nat)
    (hnot : (batchKeys ops).contains k = false) :
    tableGet (applyBatchOps t ops) k = tableGet t k := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    simp only [batchKeys, List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hnot
    rcases hnot with ⟨hneq, hrest⟩
    have hstep : tableGet (applyOpRaw t op) k = tableGet t k := by
      cases op with
      | put ok r =>
        simp only [WalOp.targetKey] at hneq
        have hne : (k == ok) = false := beq_false_of_ne (fun h => by subst h; simp at hneq)
        simp [applyOpRaw, tableGet_put, hne]
      | delete ok =>
        simp only [WalOp.targetKey] at hneq
        have hne : (k == ok) = false := beq_false_of_ne (fun h => by subst h; simp at hneq)
        simp [applyOpRaw, tableGet_del, hne]
    rw [applyBatchOps, ih (applyOpRaw t op) hrest, hstep]

private theorem applyBatchOps_get_put_mem {t : Table} {ops : List WalOp} {k : Nat} {r : Row}
    (hdist : batchKeysDistinct (batchKeys ops) = true)
    (hget : tableGet (applyBatchOps t ops) k = some r)
    (hin : (batchKeys ops).contains k = true) :
    WalOp.put k r ∈ ops := by
  induction ops generalizing t with
  | nil => simp [batchKeys] at hin
  | cons op rest ih =>
    simp only [batchKeys, List.map_cons, batchKeysDistinct, Bool.and_eq_true,
      Bool.not_eq_true'] at hdist
    rcases hdist with ⟨hnotInRest, hrestDist⟩
    simp only [batchKeys, List.map_cons, List.contains_cons, Bool.or_eq_true] at hin
    cases hin with
    | inl heq =>
      have hk : k = op.targetKey := beq_iff_eq.mp heq
      have hnot : (batchKeys rest).contains k = false := by
        rw [hk]; exact hnotInRest
      rw [applyBatchOps, applyBatchOps_not_in_keys _ rest k hnot] at hget
      cases op with
      | put ok orow =>
        simp only [WalOp.targetKey] at hk
        subst hk
        simp [applyOpRaw, tableGet_put] at hget
        subst hget
        exact List.mem_cons_self
      | delete ok =>
        simp only [WalOp.targetKey] at hk
        subst hk
        simp [applyOpRaw, tableGet_del] at hget
    | inr hInRest =>
      rw [applyBatchOps] at hget
      exact List.mem_cons_of_mem _ (ih hrestDist hget hInRest)

private theorem hasBatchInternalDup_false_seen_mem {ops : List WalOp} {seen : List Nat}
    {k : Nat} {r : Row} {u : Nat}
    (hdup : hasBatchInternalDup ops seen = false)
    (hmem : WalOp.put k r ∈ ops)
    (hu : r.uniqKey = some u) :
    seen.contains u = false := by
  induction ops generalizing seen with
  | nil => cases hmem
  | cons op rest ih =>
    cases hmem with
    | head =>
      simp only [hasBatchInternalDup, hu] at hdup
      split at hdup
      · cases hdup
      · rename_i hnot
        cases h : seen.contains u <;> simp_all
    | tail _ htail =>
      cases op with
      | delete _ =>
        exact ih hdup htail
      | put _ r0 =>
        simp only [hasBatchInternalDup] at hdup
        cases hr0 : r0.uniqKey with
        | none =>
          simp only [hr0] at hdup
          exact ih hdup htail
        | some u0 =>
          simp only [hr0] at hdup
          cases hc : seen.contains u0 with
          | true => simp only [hc, ↓reduceIte] at hdup; cases hdup
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdup
            have hsub := ih hdup htail
            simp only [List.contains_cons, Bool.or_eq_false_iff] at hsub
            exact hsub.2

private theorem hasBatchInternalDup_false_unique {ops : List WalOp} {seen : List Nat}
    {k₁ k₂ : Nat} {r₁ r₂ : Row} {u : Nat}
    (hdist : batchKeysDistinct (batchKeys ops) = true)
    (hdup : hasBatchInternalDup ops seen = false)
    (h₁ : WalOp.put k₁ r₁ ∈ ops)
    (h₂ : WalOp.put k₂ r₂ ∈ ops)
    (hu₁ : r₁.uniqKey = some u)
    (hu₂ : r₂.uniqKey = some u) :
    k₁ = k₂ := by
  induction ops generalizing seen with
  | nil => cases h₁
  | cons op rest ih =>
    simp only [batchKeys, List.map_cons, batchKeysDistinct, Bool.and_eq_true,
      Bool.not_eq_true'] at hdist
    rcases hdist with ⟨hnotInRest, hrestDist⟩
    cases h₁ with
    | head =>
      cases h₂ with
      | head => rfl
      | tail _ h₂tail =>
        simp only [hasBatchInternalDup, hu₁] at hdup
        cases hc : seen.contains u with
        | true => simp only [hc, ↓reduceIte] at hdup; cases hdup
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdup
          have hfalse := hasBatchInternalDup_false_seen_mem hdup h₂tail hu₂
          simp at hfalse
    | tail _ h₁tail =>
      cases h₂ with
      | head =>
        simp only [hasBatchInternalDup, hu₂] at hdup
        cases hc : seen.contains u with
        | true => simp only [hc, ↓reduceIte] at hdup; cases hdup
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdup
          have hfalse := hasBatchInternalDup_false_seen_mem hdup h₁tail hu₁
          simp at hfalse
      | tail _ h₂tail =>
        cases op with
        | delete _ =>
          exact ih hrestDist hdup h₁tail h₂tail
        | put _ r0 =>
          simp only [hasBatchInternalDup] at hdup
          cases hr0 : r0.uniqKey with
          | none =>
            simp only [hr0] at hdup
            exact ih hrestDist hdup h₁tail h₂tail
          | some u0 =>
            simp only [hr0] at hdup
            cases hc : seen.contains u0 with
            | true => simp only [hc, ↓reduceIte] at hdup; cases hdup
            | false =>
              simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdup
              exact ih hrestDist hdup h₁tail h₂tail

private theorem hasBatchExternalConflict_false_no_hit {t : Table} {wkeys : List Nat}
    {ops : List WalOp} {k₁ k₂ : Nat} {r₁ r₂ : Row} {u : Nat}
    (hext : hasBatchExternalConflict t wkeys ops = false)
    (hmemOp : WalOp.put k₁ r₁ ∈ ops)
    (hu₁ : r₁.uniqKey = some u)
    (hmemT : (k₂, r₂) ∈ t)
    (hnotIn : wkeys.contains k₂ = false)
    (hu₂ : r₂.uniqKey = some u) : False := by
  induction ops with
  | nil => cases hmemOp
  | cons op rest ih =>
    cases hmemOp with
    | head =>
      simp only [hasBatchExternalConflict, hu₁] at hext
      have hany : t.any (fun p => !wkeys.contains p.1 && p.2.uniqKey == some u) = true := by
        rw [List.any_eq_true]
        exact ⟨(k₂, r₂), hmemT, by simp only [Bool.and_eq_true, Bool.not_eq_true', hnotIn, hu₂, beq_self_eq_true, and_self]⟩
      simp only [hany, ↓reduceIte] at hext
      cases hext
    | tail _ htail =>
      cases op with
      | delete _ => exact ih hext htail
      | put _ r0 =>
        simp only [hasBatchExternalConflict] at hext
        cases hr0 : r0.uniqKey with
        | none =>
          simp only [hr0] at hext
          exact ih hext htail
        | some u0 =>
          simp only [hr0] at hext
          split at hext
          · cases hext
          · exact ih hext htail

/-! ## Part 4: Pillar 4 Theorems — Unique-Index Invariant Preservation -/

/-- Theorem 1: Empty table trivially satisfies the unique-index invariant. -/
theorem unique_inv_empty : UniqueIndexInv [] := by
  intro k₁ k₂ r₁ r₂ u h₁
  simp [tableGet] at h₁

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_empty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_empty

/-- Theorem 2: Deleting any key preserves `UniqueIndexInv`. -/
theorem unique_inv_preserved_delete (t : Table) (k : Nat) (hinv : UniqueIndexInv t) :
    UniqueIndexInv (tableDel t k) := by
  intro k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂
  rw [tableGet_del] at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · exact hinv k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_preserved_delete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_preserved_delete

/-- Theorem 3: Every committed single-op insert, update, or delete preserves `UniqueIndexInv`. -/
theorem unique_inv_preserved_commitOp (t t' : Table) (op : WalOp)
    (hinv : UniqueIndexInv t) (hok : commitOp t op = .ok t') :
    UniqueIndexInv t' := by
  cases op with
  | delete k =>
    simp [commitOp, validateOp, applyOpRaw] at hok
    subst hok
    exact unique_inv_preserved_delete t k hinv
  | put k r =>
    simp only [commitOp, validateOp] at hok
    cases hr : r.uniqKey with
    | none =>
      simp only [hr, applyOpRaw, PersistRes.ok.injEq] at hok
      subst hok
      intro k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂
      rw [tableGet_put] at h₁ h₂
      by_cases hk₁ : k₁ = k
      · subst hk₁
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₁
        subst h₁
        rw [hr] at hu₁
        cases hu₁
      · by_cases hk₂ : k₂ = k
        · subst hk₂
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₂
          subst h₂
          rw [hr] at hu₂
          cases hu₂
        · have hn1 : (k₁ == k) = false := beq_false_of_ne hk₁
          have hn2 : (k₂ == k) = false := beq_false_of_ne hk₂
          simp only [hn1, hn2, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
          exact hinv k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂
    | some u0 =>
      simp only [hr] at hok
      cases hconf : hasExternalUniqueConflict t k u0 with
      | true => simp [hconf] at hok
      | false =>
        simp only [hconf, Bool.false_eq_true, ↓reduceIte, applyOpRaw, PersistRes.ok.injEq] at hok
        subst hok
        have hnoConf : ∀ p ∈ t, p.1 ≠ k → p.2.uniqKey ≠ some u0 := by
          intro p hp hne heq
          have hany : hasExternalUniqueConflict t k u0 = true := by
            unfold hasExternalUniqueConflict
            rw [List.any_eq_true]
            exact ⟨p, hp, by simp [bne_iff_ne.mpr hne, heq]⟩
          rw [hconf] at hany; cases hany
        intro k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂
        rw [tableGet_put] at h₁ h₂
        by_cases hk₁ : k₁ = k
        · rw [hk₁] at h₁ ⊢
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₁
          subst h₁
          rw [hr] at hu₁
          have huEq : u0 = u := Option.some.inj hu₁
          subst huEq
          by_cases hk₂ : k₂ = k
          · exact hk₂.symm
          · have hn2 : (k₂ == k) = false := beq_false_of_ne hk₂
            simp only [hn2, Bool.false_eq_true, ↓reduceIte] at h₂
            exact False.elim (hnoConf (k₂, r₂) (tableGet_some_mem h₂) hk₂ hu₂)
        · by_cases hk₂ : k₂ = k
          · rw [hk₂] at h₂
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₂
            subst h₂
            rw [hr] at hu₂
            have huEq : u0 = u := Option.some.inj hu₂
            subst huEq
            have hn1 : (k₁ == k) = false := beq_false_of_ne hk₁
            simp only [hn1, Bool.false_eq_true, ↓reduceIte] at h₁
            exact False.elim (hnoConf (k₁, r₁) (tableGet_some_mem h₁) hk₁ hu₁)
          · have hn1 : (k₁ == k) = false := beq_false_of_ne hk₁
            have hn2 : (k₂ == k) = false := beq_false_of_ne hk₂
            simp only [hn1, hn2, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
            exact hinv k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_preserved_commitOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_preserved_commitOp

/-- Theorem 4: NULL-distinct semantics — putting a row with `uniqKey = none` always succeeds
    and preserves `UniqueIndexInv` even when other rows also have `uniqKey = none`. -/
theorem unique_inv_null_distinct (t : Table) (k payload : Nat) (hinv : UniqueIndexInv t) :
    let r : Row := { payload := payload, uniqKey := none }
    commitOp t (.put k r) = .ok (tablePut t k r) ∧ UniqueIndexInv (tablePut t k r) := by
  dsimp only
  have hok : commitOp t (.put k { payload := payload, uniqKey := none }) =
      .ok (tablePut t k { payload := payload, uniqKey := none }) := by
    simp [commitOp, validateOp, applyOpRaw]
  exact ⟨hok, unique_inv_preserved_commitOp t _ _ hinv hok⟩

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_null_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_null_distinct

/-- Theorem 5: Every committed multi-write atomic batch (including cross-key unique-key swaps)
    preserves `UniqueIndexInv`. -/
theorem unique_inv_preserved_commitBatch (t t' : Table) (ops : List WalOp)
    (hinv : UniqueIndexInv t) (hok : commitBatch t ops = .ok t') :
    UniqueIndexInv t' := by
  unfold commitBatch validateBatch at hok
  dsimp only at hok
  cases hdist : batchKeysDistinct (batchKeys ops) with
  | false => simp [hdist] at hok
  | true =>
    cases hext : hasBatchExternalConflict t (batchKeys ops) ops with
    | true => simp [hdist, hext] at hok
    | false =>
      cases hdup : hasBatchInternalDup ops [] with
      | true => simp [hdist, hext, hdup] at hok
      | false =>
        simp only [hdist, hext, hdup, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          PersistRes.ok.injEq] at hok
        subst hok
        intro k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂
        cases hc1 : (batchKeys ops).contains k₁ with
        | true =>
          have hmem1 := applyBatchOps_get_put_mem hdist h₁ hc1
          cases hc2 : (batchKeys ops).contains k₂ with
          | true =>
            have hmem2 := applyBatchOps_get_put_mem hdist h₂ hc2
            exact hasBatchInternalDup_false_unique hdist hdup hmem1 hmem2 hu₁ hu₂
          | false =>
            rw [applyBatchOps_not_in_keys _ ops k₂ hc2, tableGet_removeBatchKeys, hc2] at h₂
            simp only [Bool.false_eq_true, ↓reduceIte] at h₂
            exact False.elim (hasBatchExternalConflict_false_no_hit hext hmem1 hu₁
              (tableGet_some_mem h₂) hc2 hu₂)
        | false =>
          rw [applyBatchOps_not_in_keys _ ops k₁ hc1, tableGet_removeBatchKeys, hc1] at h₁
          simp only [Bool.false_eq_true, ↓reduceIte] at h₁
          cases hc2 : (batchKeys ops).contains k₂ with
          | true =>
            have hmem2 := applyBatchOps_get_put_mem hdist h₂ hc2
            exact False.elim (hasBatchExternalConflict_false_no_hit hext hmem2 hu₂
              (tableGet_some_mem h₁) hc1 hu₁)
          | false =>
            rw [applyBatchOps_not_in_keys _ ops k₂ hc2, tableGet_removeBatchKeys, hc2] at h₂
            simp only [Bool.false_eq_true, ↓reduceIte] at h₂
            exact hinv k₁ k₂ r₁ r₂ u h₁ h₂ hu₁ hu₂

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_preserved_commitBatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_preserved_commitBatch

/-- Theorem 6: Replaying any sequence of verified WAL frames preserves `UniqueIndexInv`. -/
theorem unique_inv_preserved_replay (t t' : Table) (recs : List WalRecord)
    (hinv : UniqueIndexInv t) (hok : replayValidRecords t recs = .ok t') :
    UniqueIndexInv t' := by
  induction recs generalizing t with
  | nil =>
    simp [replayValidRecords] at hok
    subst hok
    exact hinv
  | cons rec rest ih =>
    cases rec with
    | commit gen sch pHash fHash ops =>
      simp only [replayValidRecords] at hok
      cases hbatch : commitBatch t ops with
      | err e => simp [hbatch] at hok
      | ok t1 =>
        simp only [hbatch] at hok
        exact ih t1 (unique_inv_preserved_commitBatch t t1 ops hinv hbatch) hok
    | uncommitted _ => simp [replayValidRecords] at hok
    | truncatedTail => simp [replayValidRecords] at hok
    | corruptChecksum _ _ => simp [replayValidRecords] at hok

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_preserved_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_preserved_replay

/-- Theorem 7: Full crash recovery preserves `UniqueIndexInv` whenever the snapshot satisfies it. -/
theorem unique_inv_preserved_recovery (expected : SchemaFingerprint) (mode : RecoveryMode)
    (j : JournalState) (rec : RecoveredState)
    (hsnap : UniqueIndexInv j.snapshot.table)
    (hrec : recover expected mode j = .ok rec) :
    UniqueIndexInv rec.table := by
  unfold recover at hrec
  split at hrec
  · cases hrec
  · split at hrec
    · cases hrec
    · split at hrec
      · cases hrec
      · split at hrec
        · cases hrec
        · cases hdec : decodeWalRecords expected mode j.wal.baseGen j.wal.headerHash j.wal.records with
          | err e => simp [hdec] at hrec
          | ok dec =>
            simp only [hdec] at hrec
            cases hrep : replayValidRecords j.snapshot.table dec.validRecords with
            | err e => simp [hrep] at hrec
            | ok finalTable =>
              simp only [hrep, PersistRes.ok.injEq] at hrec
              subst hrec
              exact unique_inv_preserved_replay j.snapshot.table finalTable dec.validRecords hsnap hrep

/--
info: 'ZedVerify.PersistWalAcid.unique_inv_preserved_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.unique_inv_preserved_recovery

/-! ## Part 5: Pillar 3 Theorems — Schema-Fingerprint Mismatch Fails Closed -/

/-- Theorem 8: Snapshot schema-fingerprint mismatch fails closed before any WAL/table replay. -/
theorem schema_mismatch_snapshot_fails_closed (expected : SchemaFingerprint)
    (mode : RecoveryMode) (j : JournalState)
    (hmis : schemaMatches expected j.snapshot.schema = false) :
    recover expected mode j = .err .schemaMismatch := by
  simp [recover, hmis]

/--
info: 'ZedVerify.PersistWalAcid.schema_mismatch_snapshot_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.schema_mismatch_snapshot_fails_closed

/-- Theorem 9: WAL header schema-fingerprint mismatch fails closed before any frame replay. -/
theorem schema_mismatch_wal_header_fails_closed (expected : SchemaFingerprint)
    (mode : RecoveryMode) (j : JournalState)
    (hsnap : schemaMatches expected j.snapshot.schema = true)
    (hmis : schemaMatches expected j.wal.headerSchema = false) :
    recover expected mode j = .err .schemaMismatch := by
  simp [recover, hsnap, hmis]

/--
info: 'ZedVerify.PersistWalAcid.schema_mismatch_wal_header_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.schema_mismatch_wal_header_fails_closed

/-- Theorem 10: A WAL commit frame carrying a mismatched schema fails closed during decode. -/
theorem schema_mismatch_wal_frame_fails_closed (active sch : SchemaFingerprint)
    (mode : RecoveryMode) (expGen prevHash gen pHash fHash : Nat)
    (ops : List WalOp) (rest : List WalRecord)
    (hmis : schemaMatches active sch = false) :
    decodeWalRecords active mode expGen prevHash
      (.commit gen sch pHash fHash ops :: rest) = .err .schemaMismatch := by
  simp [decodeWalRecords, hmis]

/--
info: 'ZedVerify.PersistWalAcid.schema_mismatch_wal_frame_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.schema_mismatch_wal_frame_fails_closed

/-- Theorem 11: Attempting to commit a transaction under a mismatched schema fails closed
    before any validation, WAL append, or table mutation. -/
theorem schema_mismatch_commit_fails_closed (s : LiveStore) (txnSch : SchemaFingerprint)
    (ops : List WalOp) (ioOk : Bool)
    (hmis : schemaMatches s.schema txnSch = false) :
    commitTxn s txnSch ops ioOk = .err .schemaMismatch := by
  simp [commitTxn, hmis]

/--
info: 'ZedVerify.PersistWalAcid.schema_mismatch_commit_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.schema_mismatch_commit_fails_closed

/-- Theorem 12: Startup catalog handshake fails closed on any kind, commit-strength downgrade,
    primary-key, version, or schema-hash mismatch. -/
theorem catalog_handshake_fails_closed (pinned live : SchemaFingerprint)
    (hbad : pinned.storeKind ≠ live.storeKind ∨
            live.commitRank < pinned.commitRank ∨
            pinned.pkCols ≠ live.pkCols ∨
            schemaMatches pinned live = false) :
    catalogHandshake pinned live = .err .schemaMismatch := by
  unfold catalogHandshake
  rcases hbad with hkind | hrank | hpk | hsch
  · have hk : (pinned.storeKind != live.storeKind) = true := bne_iff_ne.mpr hkind
    simp [hk]
  · by_cases hk : (pinned.storeKind != live.storeKind) = true
    · simp [hk]
    · simp [hk, hrank]
  · by_cases hk : (pinned.storeKind != live.storeKind) = true
    · simp [hk]
    · by_cases hr : live.commitRank < pinned.commitRank
      · simp [hk, hr]
      · have hp : (pinned.pkCols != live.pkCols) = true := bne_iff_ne.mpr hpk
        simp [hk, hr, hp]
  · by_cases hk : (pinned.storeKind != live.storeKind) = true
    · simp [hk]
    · by_cases hr : live.commitRank < pinned.commitRank
      · simp [hk, hr]
      · by_cases hp : (pinned.pkCols != live.pkCols) = true
        · simp [hk, hr, hp]
        · simp [hk, hr, hp, hsch]

/--
info: 'ZedVerify.PersistWalAcid.catalog_handshake_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.catalog_handshake_fails_closed

/-! ## Part 6: Pillar 1 Theorems — WAL Commit / Rollback Atomicity & Durability -/

/-- Helper: appending a commit frame to a clean decoded WAL prefix extends `decodeWalRecords`. -/
private theorem decodeWalRecords_append_commit
    (active sch : SchemaFingerprint) (mode : RecoveryMode)
    (expGen prevHash : Nat) (prefixRecs : List WalRecord) (dec : DecodedWal)
    (ops : List WalOp)
    (hdec : decodeWalRecords active mode expGen prevHash prefixRecs = .ok dec)
    (hnotTrunc : dec.truncated = false)
    (hsch : schemaMatches active sch = true) :
    let nextGen := dec.endGen + 1
    let fHash := chainHash dec.endHash nextGen sch ops
    let frame := WalRecord.commit nextGen sch dec.endHash fHash ops
    decodeWalRecords active mode expGen prevHash (prefixRecs ++ [frame]) =
      .ok {
        validRecords := dec.validRecords ++ [frame],
        endGen := nextGen,
        endHash := fHash,
        truncated := false
      } := by
  induction prefixRecs generalizing expGen prevHash dec with
  | nil =>
    simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
    subst hdec
    simp [decodeWalRecords, hsch]
  | cons rec rest ih =>
    cases rec with
    | truncatedTail =>
      cases mode with
      | strict => simp [decodeWalRecords] at hdec
      | truncateTornTail =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec
        simp at hnotTrunc
    | uncommitted _ =>
      cases mode with
      | strict => simp [decodeWalRecords] at hdec
      | truncateTornTail =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec
        simp at hnotTrunc
    | corruptChecksum _ _ =>
      simp [decodeWalRecords] at hdec
    | commit g s p h o =>
      simp only [decodeWalRecords] at hdec
      by_cases hs : schemaMatches active s = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
        by_cases hg : g = expGen + 1
        · subst hg
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
          by_cases hp : p = prevHash
          · subst hp
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
            by_cases hf : h = chainHash p (expGen + 1) s o
            · subst hf
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
              cases hrest : decodeWalRecords active mode (expGen + 1)
                  (chainHash p (expGen + 1) s o) rest with
              | err e => simp [hrest] at hdec
              | ok decRest =>
                simp only [hrest, PersistRes.ok.injEq] at hdec
                subst hdec
                have ihRes := ih (expGen + 1) (chainHash p (expGen + 1) s o) decRest hrest hnotTrunc
                simp only [List.cons_append, decodeWalRecords, hs, Bool.not_true,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                rw [ihRes]
            · have hne : (h != chainHash p (expGen + 1) s o) = true := bne_iff_ne.mpr hf
              simp [hne] at hdec
          · have hne : (p != prevHash) = true := bne_iff_ne.mpr hp
            simp [hne] at hdec
        · have hne : (g != expGen + 1) = true := bne_iff_ne.mpr hg
          simp [hne] at hdec
      · have hsf : (!schemaMatches active s) = true := by simp [hs]
        simp [hsf] at hdec

/-- Helper: appending a truncated or uncommitted tail after a clean valid prefix is invisible
    in `truncateTornTail` mode. -/
private theorem decodeWalRecords_append_torn_tail
    (active : SchemaFingerprint) (expGen prevHash : Nat)
    (prefixRecs tailRecs : List WalRecord) (dec : DecodedWal)
    (torn : WalRecord)
    (htorn : torn = .truncatedTail ∨ ∃ ops, torn = .uncommitted ops)
    (hdec : decodeWalRecords active .truncateTornTail expGen prevHash prefixRecs = .ok dec)
    (hnotTrunc : dec.truncated = false) :
    decodeWalRecords active .truncateTornTail expGen prevHash
      (prefixRecs ++ torn :: tailRecs) =
      .ok { dec with truncated := true } := by
  induction prefixRecs generalizing expGen prevHash dec with
  | nil =>
    simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
    subst hdec
    rcases htorn with rfl | ⟨ops, rfl⟩ <;> simp [decodeWalRecords]
  | cons rec rest ih =>
    cases rec with
    | truncatedTail =>
      simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
      subst hdec
      simp at hnotTrunc
    | uncommitted _ =>
      simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
      subst hdec
      simp at hnotTrunc
    | corruptChecksum _ _ =>
      simp [decodeWalRecords] at hdec
    | commit g s p h o =>
      simp only [decodeWalRecords] at hdec
      by_cases hs : schemaMatches active s = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
        by_cases hg : g = expGen + 1
        · subst hg
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
          by_cases hp : p = prevHash
          · subst hp
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
            by_cases hf : h = chainHash p (expGen + 1) s o
            · subst hf
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
              cases hrest : decodeWalRecords active .truncateTornTail (expGen + 1)
                  (chainHash p (expGen + 1) s o) rest with
              | err e => simp [hrest] at hdec
              | ok decRest =>
                simp only [hrest, PersistRes.ok.injEq] at hdec
                subst hdec
                have ihRes := ih (expGen + 1) (chainHash p (expGen + 1) s o) decRest hrest hnotTrunc
                simp only [List.cons_append, decodeWalRecords, hs, Bool.not_true,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                rw [ihRes]
            · have hne : (h != chainHash p (expGen + 1) s o) = true := bne_iff_ne.mpr hf
              simp [hne] at hdec
          · have hne : (p != prevHash) = true := bne_iff_ne.mpr hp
            simp [hne] at hdec
        · have hne : (g != expGen + 1) = true := bne_iff_ne.mpr hg
          simp [hne] at hdec
      · have hsf : (!schemaMatches active s) = true := by simp [hs]
        simp [hsf] at hdec

private theorem replayValidRecords_append (t : Table) (a b : List WalRecord) (t1 : Table)
    (ha : replayValidRecords t a = .ok t1) :
    replayValidRecords t (a ++ b) = replayValidRecords t1 b := by
  induction a generalizing t with
  | nil =>
    simp [replayValidRecords] at ha
    subst ha
    rfl
  | cons rec rest ih =>
    cases rec with
    | commit gen sch pHash fHash ops =>
      simp only [replayValidRecords] at ha
      cases hstep : commitBatch t ops with
      | err e => simp [hstep] at ha
      | ok tMid =>
        simp only [hstep] at ha
        simp only [List.cons_append, replayValidRecords, hstep]
        exact ih tMid ha
    | uncommitted _ => simp [replayValidRecords] at ha
    | truncatedTail => simp [replayValidRecords] at ha
    | corruptChecksum _ _ => simp [replayValidRecords] at ha

/-- Theorem 13: Rollback atomicity — rolling back any staged transaction leaves store and
    recovered state completely unchanged. -/
theorem wal_rollback_preserves_state (s : LiveStore) (stagedOps : List WalOp) :
    rollbackTxn s stagedOps = s ∧
    recover s.schema .truncateTornTail (rollbackTxn s stagedOps).journal =
      recover s.schema .truncateTornTail s.journal := by
  exact ⟨rfl, rfl⟩

/--
info: 'ZedVerify.PersistWalAcid.wal_rollback_preserves_state' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.wal_rollback_preserves_state

/-- Theorem 14: Uncommitted or truncated WAL tails after a checkpoint recover the EXACT
    last committed checkpoint state (`table`, `generation`, `walTailHash`). -/
theorem wal_truncated_or_uncommitted_recovers_checkpoint
    (s : LiveStore) (torn : WalRecord) (garbage : List WalRecord)
    (htorn : torn = .truncatedTail ∨ ∃ ops, torn = .uncommitted ops) :
    let cp := checkpointStore s
    let crashedJournal : JournalState := {
      cp.journal with
      wal := { cp.journal.wal with records := torn :: garbage }
    }
    recover s.schema .truncateTornTail crashedJournal =
      .ok {
        schema := s.schema,
        generation := s.generation,
        walTailHash := walHeaderHash s.schema s.generation,
        table := s.table,
        cleanedJournal := cp.journal
      } := by
  dsimp only
  unfold recover checkpointStore
  have hsm : schemaMatches s.schema s.schema = true := by
    simp [schemaMatches]
  simp only [hsm, Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rcases htorn with rfl | ⟨ops, rfl⟩ <;> simp [decodeWalRecords, replayValidRecords]

/--
info: 'ZedVerify.PersistWalAcid.wal_truncated_or_uncommitted_recovers_checkpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.wal_truncated_or_uncommitted_recovers_checkpoint

/-- Theorem 15: Appending a truncated or uncommitted tail after any valid committed WAL
    prefix leaves recovered `(table, generation, walTailHash, cleanedJournal)` identical to
    recovering the committed prefix alone. -/
theorem wal_torn_tail_invisible_after_committed_prefix
    (expected : SchemaFingerprint) (j : JournalState) (rec : RecoveredState)
    (torn : WalRecord) (garbage : List WalRecord)
    (htorn : torn = .truncatedTail ∨ ∃ ops, torn = .uncommitted ops)
    (hclean : ∃ dec,
      decodeWalRecords expected .truncateTornTail j.wal.baseGen j.wal.headerHash j.wal.records = .ok dec ∧
      dec.truncated = false)
    (hrec : recover expected .truncateTornTail j = .ok rec) :
    let jCrashed : JournalState := {
      j with wal := { j.wal with records := j.wal.records ++ torn :: garbage }
    }
    recover expected .truncateTornTail jCrashed = .ok rec := by
  rcases hclean with ⟨dec, hdec, hnotTrunc⟩
  dsimp only
  unfold recover at hrec ⊢
  split at hrec
  · cases hrec
  · rename_i h1
    split at hrec
    · cases hrec
    · rename_i h2
      split at hrec
      · cases hrec
      · rename_i h3
        split at hrec
        · cases hrec
        · rename_i h4
          simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
          have hdecCrash := decodeWalRecords_append_torn_tail expected j.wal.baseGen
            j.wal.headerHash j.wal.records garbage dec torn htorn hdec hnotTrunc
          rw [hdec] at hrec
          rw [hdecCrash]
          exact hrec

/--
info: 'ZedVerify.PersistWalAcid.wal_torn_tail_invisible_after_committed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.wal_torn_tail_invisible_after_committed_prefix

/-- Theorem 16: Commit durability round-trip — if a live store's journal recovers to the store
    cleanly (with `truncated = false`), committing a transaction produces a journal that
    recovers to the EXACT post-commit `(table, generation, walTailHash)`. -/
theorem wal_commit_durability_roundtrip
    (s s' : LiveStore) (ops : List WalOp) (mode : RecoveryMode)
    (hpre : ∃ dec,
      schemaMatches s.schema s.journal.snapshot.schema = true ∧
      schemaMatches s.schema s.journal.wal.headerSchema = true ∧
      s.journal.wal.baseGen = s.journal.snapshot.generation ∧
      s.journal.wal.headerHash = walHeaderHash s.journal.wal.headerSchema s.journal.wal.baseGen ∧
      decodeWalRecords s.schema mode s.journal.wal.baseGen s.journal.wal.headerHash
        s.journal.wal.records = .ok dec ∧
      dec.truncated = false ∧
      dec.endGen = s.generation ∧
      dec.endHash = s.walTailHash ∧
      replayValidRecords s.journal.snapshot.table dec.validRecords = .ok s.table)
    (hcommit : commitTxn s s.schema ops true = .ok s') :
    recover s'.schema mode s'.journal =
      .ok {
        schema := s'.schema,
        generation := s'.generation,
        walTailHash := s'.walTailHash,
        table := s'.table,
        cleanedJournal := {
          s'.journal with
          wal := {
            s'.journal.wal with
            records := (match decodeWalRecords s.schema mode s.journal.wal.baseGen
              s.journal.wal.headerHash s.journal.wal.records with
              | .ok d => d.validRecords
              | .err _ => []) ++
              [.commit (s.generation + 1) s.schema s.walTailHash
                (chainHash s.walTailHash (s.generation + 1) s.schema ops) ops]
          }
        }
      } := by
  rcases hpre with ⟨dec, hsnapSch, hwalSch, hbaseGen, hhdrHash, hdec, hnotTrunc, hgen, hhash, hrep⟩
  have hsm : schemaMatches s.schema s.schema = true := by simp [schemaMatches]
  unfold commitTxn at hcommit
  simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcommit
  cases hbatch : commitBatch s.table ops with
  | err e => simp [hbatch] at hcommit
  | ok nextTable =>
    simp only [hbatch, PersistRes.ok.injEq] at hcommit
    subst hcommit
    unfold recover
    simp only [hsnapSch, hwalSch, hbaseGen, hhdrHash, Bool.not_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hdecNext := decodeWalRecords_append_commit s.schema s.schema mode
      s.journal.snapshot.generation (walHeaderHash s.journal.wal.headerSchema s.journal.snapshot.generation)
      s.journal.wal.records dec ops (by simpa [hbaseGen, hhdrHash] using hdec) hnotTrunc hsm
    dsimp only at hdecNext
    rw [hgen, hhash] at hdecNext
    rw [hdecNext]
    dsimp only
    have hrepNext : replayValidRecords s.journal.snapshot.table
        (dec.validRecords ++ [.commit (s.generation + 1) s.schema s.walTailHash
          (chainHash s.walTailHash (s.generation + 1) s.schema ops) ops]) = .ok nextTable := by
      rw [replayValidRecords_append s.journal.snapshot.table dec.validRecords _ s.table hrep]
      simp [replayValidRecords, hbatch]
    rw [hrepNext]
    have hdec' : decodeWalRecords s.schema mode s.journal.snapshot.generation
        (walHeaderHash s.journal.wal.headerSchema s.journal.snapshot.generation)
        s.journal.wal.records = .ok dec := by
      simpa [hbaseGen, hhdrHash] using hdec
    rw [hdec']

/--
info: 'ZedVerify.PersistWalAcid.wal_commit_durability_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.wal_commit_durability_roundtrip

/-- Theorem 17: IO failure during WAL append fails closed with `.err .ioFailure` without
    producing a mutated store. -/
theorem wal_io_failure_atomic_fail_closed (s : LiveStore) (ops : List WalOp)
    (tNext : Table) (hbatch : commitBatch s.table ops = .ok tNext) :
    commitTxn s s.schema ops false = .err .ioFailure := by
  have hsm : schemaMatches s.schema s.schema = true := by simp [schemaMatches]
  simp [commitTxn, hsm, hbatch]

/--
info: 'ZedVerify.PersistWalAcid.wal_io_failure_atomic_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.wal_io_failure_atomic_fail_closed

/-! ## Part 7: Pillar 2 Theorems — Crash-Recovery Idempotence (`recover(recover(wal)) == recover(wal)`) -/

/-- Helper: re-decoding the `validRecords` output by `decodeWalRecords` is a fixed point
    with `truncated = false`. -/
private theorem decodeWalRecords_validRecords_idempotent
    (active : SchemaFingerprint) (mode : RecoveryMode)
    (expGen prevHash : Nat) (recs : List WalRecord) (dec : DecodedWal)
    (hdec : decodeWalRecords active mode expGen prevHash recs = .ok dec) :
    decodeWalRecords active mode expGen prevHash dec.validRecords =
      .ok { dec with truncated := false } := by
  induction recs generalizing expGen prevHash dec with
  | nil =>
    simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
    subst hdec
    rfl
  | cons rec rest ih =>
    cases rec with
    | truncatedTail =>
      cases mode with
      | strict => simp [decodeWalRecords] at hdec
      | truncateTornTail =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec
        rfl
    | uncommitted _ =>
      cases mode with
      | strict => simp [decodeWalRecords] at hdec
      | truncateTornTail =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec
        rfl
    | corruptChecksum _ _ =>
      simp [decodeWalRecords] at hdec
    | commit g s p h o =>
      simp only [decodeWalRecords] at hdec
      by_cases hs : schemaMatches active s = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
        by_cases hg : g = expGen + 1
        · subst hg
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
          by_cases hp : p = prevHash
          · subst hp
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
            by_cases hf : h = chainHash p (expGen + 1) s o
            · subst hf
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
              cases hrest : decodeWalRecords active mode (expGen + 1)
                  (chainHash p (expGen + 1) s o) rest with
              | err e => simp [hrest] at hdec
              | ok decRest =>
                simp only [hrest, PersistRes.ok.injEq] at hdec
                subst hdec
                have ihRes := ih (expGen + 1) (chainHash p (expGen + 1) s o) decRest hrest
                simp only [decodeWalRecords, hs, Bool.not_true, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte]
                rw [ihRes]
            · have hne : (h != chainHash p (expGen + 1) s o) = true := bne_iff_ne.mpr hf
              simp [hne] at hdec
          · have hne : (p != prevHash) = true := bne_iff_ne.mpr hp
            simp [hne] at hdec
        · have hne : (g != expGen + 1) = true := bne_iff_ne.mpr hg
          simp [hne] at hdec
      · have hsf : (!schemaMatches active s) = true := by simp [hs]
        simp [hsf] at hdec

/-- Theorem 18: Crash-recovery idempotence — running `recover` again on `rec.cleanedJournal`
    produces the exact same `RecoveredState` (`recover(recover(wal)) == recover(wal)`). -/
theorem recover_idempotent (expected : SchemaFingerprint) (mode : RecoveryMode)
    (j : JournalState) (rec : RecoveredState)
    (hrec : recover expected mode j = .ok rec) :
    recover expected mode rec.cleanedJournal = .ok rec := by
  unfold recover at hrec ⊢
  split at hrec
  · cases hrec
  · rename_i h1
    split at hrec
    · cases hrec
    · rename_i h2
      split at hrec
      · cases hrec
      · rename_i h3
        split at hrec
        · cases hrec
        · rename_i h4
          cases hdec : decodeWalRecords expected mode j.wal.baseGen j.wal.headerHash j.wal.records with
          | err e => simp [hdec] at hrec
          | ok dec =>
            simp only [hdec] at hrec
            cases hrep : replayValidRecords j.snapshot.table dec.validRecords with
            | err e => simp [hrep] at hrec
            | ok finalTable =>
              simp only [hrep, PersistRes.ok.injEq] at hrec
              subst hrec
              simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
              have hidem := decodeWalRecords_validRecords_idempotent expected mode
                j.wal.baseGen j.wal.headerHash j.wal.records dec hdec
              rw [hidem]
              dsimp only
              rw [hrep]

/--
info: 'ZedVerify.PersistWalAcid.recover_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.recover_idempotent

/-- Theorem 19: Monadic end-to-end recovery idempotence for both `.ok` and `.err` outcomes:
    `(recover expected mode j).bind (fun r => recover expected mode r.cleanedJournal)
      = recover expected mode j`. -/
theorem recover_twice_eq_once (expected : SchemaFingerprint) (mode : RecoveryMode)
    (j : JournalState) :
    (recover expected mode j).bind (fun r => recover expected mode r.cleanedJournal) =
      recover expected mode j := by
  cases h : recover expected mode j with
  | err e => rfl
  | ok rec =>
    simp only [PersistRes.bind]
    exact recover_idempotent expected mode j rec h

/--
info: 'ZedVerify.PersistWalAcid.recover_twice_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.recover_twice_eq_once

/-- Theorem 20: Recovering a cleaned journal in `strict` mode after `truncateTornTail`
    recovery succeeds with the exact same `RecoveredState` (no residual torn tail). -/
theorem recover_cleaned_passes_strict (expected : SchemaFingerprint)
    (j : JournalState) (rec : RecoveredState)
    (hrec : recover expected .truncateTornTail j = .ok rec) :
    recover expected .strict rec.cleanedJournal = .ok rec := by
  have hdecStrict : ∀ (expGen prevHash : Nat) (recs : List WalRecord) (dec : DecodedWal),
      decodeWalRecords expected .truncateTornTail expGen prevHash recs = .ok dec →
      decodeWalRecords expected .strict expGen prevHash dec.validRecords =
        .ok { dec with truncated := false } := by
    intro expGen prevHash recs dec hdec
    induction recs generalizing expGen prevHash dec with
    | nil =>
      simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
      subst hdec; rfl
    | cons r rs ih =>
      cases r with
      | truncatedTail =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec; rfl
      | uncommitted _ =>
        simp only [decodeWalRecords, PersistRes.ok.injEq] at hdec
        subst hdec; rfl
      | corruptChecksum _ _ => simp [decodeWalRecords] at hdec
      | commit g s p h o =>
        simp only [decodeWalRecords] at hdec
        by_cases hs : schemaMatches expected s = true
        · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
          by_cases hg : g = expGen + 1
          · subst hg
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
            by_cases hp : p = prevHash
            · subst hp
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
              by_cases hf : h = chainHash p (expGen + 1) s o
              · subst hf
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
                cases hrest : decodeWalRecords expected .truncateTornTail (expGen + 1)
                    (chainHash p (expGen + 1) s o) rs with
                | err e => simp [hrest] at hdec
                | ok decRest =>
                  simp only [hrest, PersistRes.ok.injEq] at hdec
                  subst hdec
                  simp only [decodeWalRecords, hs, Bool.not_true, bne_self_eq_false,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [ih (expGen + 1) (chainHash p (expGen + 1) s o) decRest hrest]
              · have hne : (h != chainHash p (expGen + 1) s o) = true := bne_iff_ne.mpr hf
                simp [hne] at hdec
            · have hne : (p != prevHash) = true := bne_iff_ne.mpr hp
              simp [hne] at hdec
          · have hne : (g != expGen + 1) = true := bne_iff_ne.mpr hg
            simp [hne] at hdec
        · have hsf : (!schemaMatches expected s) = true := by simp [hs]
          simp [hsf] at hdec
  unfold recover at hrec ⊢
  split at hrec
  · cases hrec
  · rename_i h1
    split at hrec
    · cases hrec
    · rename_i h2
      split at hrec
      · cases hrec
      · rename_i h3
        split at hrec
        · cases hrec
        · rename_i h4
          cases hdec : decodeWalRecords expected .truncateTornTail j.wal.baseGen
              j.wal.headerHash j.wal.records with
          | err e => simp [hdec] at hrec
          | ok dec =>
            simp only [hdec] at hrec
            cases hrep : replayValidRecords j.snapshot.table dec.validRecords with
            | err e => simp [hrep] at hrec
            | ok finalTable =>
              simp only [hrep, PersistRes.ok.injEq] at hrec
              subst hrec
              simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
              rw [hdecStrict _ _ _ _ hdec]
              dsimp only
              rw [hrep]

/--
info: 'ZedVerify.PersistWalAcid.recover_cleaned_passes_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.recover_cleaned_passes_strict

/-! ## Part 8: Fail-Closed Negative Controls (Concrete Witness Theorems) -/

private def sampleSchemaV1 : SchemaFingerprint :=
  { version := 1, schemaHash := 0xA1B2C3, storeKind := 1, commitRank := 2, pkCols := [0] }

private def sampleSchemaV2 : SchemaFingerprint :=
  { version := 2, schemaHash := 0xD4E5F6, storeKind := 1, commitRank := 2, pkCols := [0] }

/-- Theorem 21 (Negative Control 1): Torn tail in `strict` mode fails closed, and corrupted
    frame checksum fails closed even in `truncateTornTail` mode. -/
theorem neg_torn_strict_and_corrupt_checksum_fail_closed :
    let s0 := liveStoreNew sampleSchemaV1
    let jTorn : JournalState := {
      s0.journal with wal := { s0.journal.wal with records := [.truncatedTail] }
    }
    let jCorrupt : JournalState := {
      s0.journal with wal := { s0.journal.wal with records := [.corruptChecksum 1 sampleSchemaV1] }
    }
    recover sampleSchemaV1 .strict jTorn = .err .truncatedTail ∧
    recover sampleSchemaV1 .truncateTornTail jCorrupt = .err .corruptFrame := by
  decide

/--
info: 'ZedVerify.PersistWalAcid.neg_torn_strict_and_corrupt_checksum_fail_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.neg_torn_strict_and_corrupt_checksum_fail_closed

/-- Theorem 22 (Negative Control 2): Schema-fingerprint mismatch fails closed on both recovery
    and commit without mutating the table. -/
theorem neg_schema_mismatch_fails_closed :
    let s0 := liveStoreNew sampleSchemaV1
    let op := WalOp.put 1 { payload := 42, uniqKey := some 7 }
    recover sampleSchemaV2 .truncateTornTail s0.journal = .err .schemaMismatch ∧
    commitTxn s0 sampleSchemaV2 [op] true = .err .schemaMismatch ∧
    catalogHandshake sampleSchemaV1 sampleSchemaV2 = .err .schemaMismatch := by
  decide

/--
info: 'ZedVerify.PersistWalAcid.neg_schema_mismatch_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.neg_schema_mismatch_fails_closed

/-- Theorem 23 (Negative Control 3): Duplicate unique key fails closed across both single-op
    and multi-op commits, while a cross-key unique-key swap inside one batch succeeds. -/
theorem neg_unique_collision_and_positive_swap :
    let t0 : Table := [(1, { payload := 10, uniqKey := some 100 }),
                       (2, { payload := 20, uniqKey := some 200 })]
    let dupOp := WalOp.put 3 { payload := 30, uniqKey := some 100 }
    let swapOps := [WalOp.put 1 { payload := 11, uniqKey := some 200 },
                    WalOp.put 2 { payload := 22, uniqKey := some 100 }]
    commitOp t0 dupOp = .err .uniqueCollision ∧
    commitBatch t0 [dupOp] = .err .uniqueCollision ∧
    (match commitBatch t0 swapOps with
     | .ok t' => tableGet t' 1 = some { payload := 11, uniqKey := some 200 } &&
                 tableGet t' 2 = some { payload := 22, uniqKey := some 100 }
     | .err _ => false) = true := by
  decide

/--
info: 'ZedVerify.PersistWalAcid.neg_unique_collision_and_positive_swap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.neg_unique_collision_and_positive_swap

/-- Theorem 24 (Negative Control 4): Non-contiguous WAL generation (`gen = 2` when `baseGen = 0`)
    fails closed with `.err .corruptFrame`. -/
theorem neg_non_contiguous_gen_fails_closed :
    let s0 := liveStoreNew sampleSchemaV1
    let h0 := s0.walTailHash
    let badFrame := WalRecord.commit 2 sampleSchemaV1 h0
      (chainHash h0 2 sampleSchemaV1 []) []
    let jBad : JournalState := {
      s0.journal with wal := { s0.journal.wal with records := [badFrame] }
    }
    recover sampleSchemaV1 .truncateTornTail jBad = .err .corruptFrame := by
  decide

/--
info: 'ZedVerify.PersistWalAcid.neg_non_contiguous_gen_fails_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PersistWalAcid.neg_non_contiguous_gen_fails_closed

end ZedVerify.PersistWalAcid
