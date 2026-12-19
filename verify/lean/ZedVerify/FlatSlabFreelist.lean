/-
  ZedVerify.FlatSlabFreelist — Machine-checked Lean 4 (`--trust=0`) soundness proofs
  for `crates/zed-rt/src/flat_slab.rs` and `crates/zed-rt/src/heap_unique_drop.rs`:

  1. Exact-capacity bucketing (`1 <= cap <= 64`, `HEADER_SIZE = 24`, 8-byte slots)
     is injective, agrees between `bucketForCap` and `bucketForSize`, rejects
     unaligned/out-of-range sizes, and never returns an undersized block.
  2. Full 24-byte `RcHeader` reinitialization leaves zero stale `refcount`, `tag`,
     `aux`, `flags` (including `DEAD_SLAB_FLAG = 0x2000`), `len`, `cap`, or `reserved`
     bytes across cross-tag reuse (plus a negative control for partial reinit).
  3. Budget/OOM check before freelist pop guarantees `live_objects` and `live_bytes`
     conservation with zero leaked pooled blocks across alloc, recycle, OOM, and
     `drainDealloc` (plus a negative control proving pop-before-budget leaks a block).
  4. `ZED_RT_ASSERT_UNIQUE=1` poisoned-heap check detects any `rc != 1` unique-drop
     violation fail-closed before freeing, and `DEAD_SLAB_FLAG` blocks double-free
     (plus a negative counterexample proving freelist poisoning without the check).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`), zero `sorry`/
  `admit`/custom axioms, and `#guard_msgs in #print axioms` on every theorem.
-/

namespace ZedVerify.FlatSlabFreelist

/-! ## Constants mirroring `crates/zed-rt/src/flat_slab.rs`, `heap_raw.rs`, `rc_fast.rs` -/

/-- Fixed 24-byte `RcHeader` size (`8 + 1 + 1 + 2 + 4 + 4 + 4 = 24`). -/
def HEADER_SIZE : Nat := 24

/-- Element slot stride for `FlatI64` / `FlatF64` / `Word` (8 bytes). -/
def SLOT_BYTES : Nat := 8

/-- Maximum exact-capacity flat-array element count pooled by `FlatSlab`. -/
def FLAT_SLAB_MAX_CAP : Nat := 64

/-- Number of exact-capacity buckets (`cap = 1..=64`). -/
def BUCKET_COUNT : Nat := 64

/-- Maximum dead blocks retained per exact-capacity bucket. -/
def BUCKET_POOL_LIMIT : Nat := 64

/-- Flag bit set in `RcHeader.flags` while a dead block sits inside `FlatSlab`. -/
def DEAD_SLAB_FLAG : Nat := 0x2000

/-- Object tag discriminant matching `crates/zed-rt/src/heap.rs::ObjTag`. -/
inductive ObjTag where
  | flatI64
  | flatF64
  | tuple
  | record
  | array
  deriving DecidableEq, Repr

/-- Exact byte size of a flat-array allocation `[RcHeader (24 B) | [u64; cap]]`. -/
def flatLayoutBytes (cap : Nat) : Nat :=
  HEADER_SIZE + cap * SLOT_BYTES

/-- Bucket index for exact flat-array capacity (`1 <= cap <= 64`), mirroring `bucket_for_cap`. -/
def bucketForCap (cap : Nat) : Option Nat :=
  if cap == 0 || cap > FLAT_SLAB_MAX_CAP then none else some (cap - 1)

/-- Bucket index for exact freed byte size, mirroring `bucket_for_size`. -/
def bucketForSize (bytes : Nat) : Option Nat :=
  if bytes < HEADER_SIZE + SLOT_BYTES then
    none
  else if (bytes - (HEADER_SIZE + SLOT_BYTES)) % SLOT_BYTES != 0 then
    none
  else if (bytes - (HEADER_SIZE + SLOT_BYTES)) / SLOT_BYTES < BUCKET_COUNT then
    some ((bytes - (HEADER_SIZE + SLOT_BYTES)) / SLOT_BYTES)
  else
    none

/-! ## Part 1: Exact-Capacity Bucketing Injectivity & Size Safety -/

/-- Theorem 1: `bucketForCap` and `bucketForSize ∘ flatLayoutBytes` agree identically for all `cap`. -/
theorem bucketForCap_eq_bucketForSize (cap : Nat) :
    bucketForCap cap = bucketForSize (flatLayoutBytes cap) := by
  unfold bucketForCap bucketForSize flatLayoutBytes HEADER_SIZE SLOT_BYTES FLAT_SLAB_MAX_CAP BUCKET_COUNT
  by_cases h0 : cap = 0
  · subst h0; decide
  · by_cases h64 : cap ≤ 64
    · have h2 : ¬ (24 + cap * 8 < 24 + 8) := by omega
      have h3 : (24 + cap * 8 - (24 + 8)) % 8 = 0 := by omega
      have h4 : (24 + cap * 8 - (24 + 8)) / 8 = cap - 1 := by omega
      have h5 : cap - 1 < 64 := by omega
      have h6 : ¬ (cap > 64) := by omega
      simp [h0, h2, h3, h4, h5, h6]
    · have h1 : ¬ (24 + cap * 8 < 24 + 8) := by omega
      have h2 : (24 + cap * 8 - (24 + 8)) % 8 = 0 := by omega
      have h3 : ¬ ((24 + cap * 8 - (24 + 8)) / 8 < 64) := by omega
      have h4 : cap > 64 := by omega
      simp [h1, h2, h3, h4]

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForCap_eq_bucketForSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForCap_eq_bucketForSize

/-- Theorem 2: `bucketForCap` is injective on all valid capacities. -/
theorem bucketForCap_injective {c1 c2 b : Nat}
    (h1 : bucketForCap c1 = some b) (h2 : bucketForCap c2 = some b) : c1 = c2 := by
  unfold bucketForCap FLAT_SLAB_MAX_CAP at h1 h2
  by_cases ha : c1 = 0 ∨ c1 > 64
  · rcases ha with rfl | hgt
    · simp at h1
    · have : (c1 == 0 || decide (c1 > 64)) = true := by simp [hgt]
      simp [this] at h1
  · by_cases hb : c2 = 0 ∨ c2 > 64
    · rcases hb with rfl | hgt
      · simp at h2
      · have : (c2 == 0 || decide (c2 > 64)) = true := by simp [hgt]
        simp [this] at h2
    · have h1' : ¬ (c1 = 0) ∧ ¬ (c1 > 64) := by omega
      have h2' : ¬ (c2 = 0) ∧ ¬ (c2 > 64) := by omega
      simp [h1'.1, h1'.2] at h1
      simp [h2'.1, h2'.2] at h2
      omega

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForCap_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForCap_injective

/-- Theorem 3: Every size mapped to bucket `b` equals `flatLayoutBytes (b + 1)` exactly. -/
theorem bucketForSize_exact_bytes {bytes b : Nat} (h : bucketForSize bytes = some b) :
    bytes = flatLayoutBytes (b + 1) ∧ b < BUCKET_COUNT := by
  unfold bucketForSize HEADER_SIZE SLOT_BYTES BUCKET_COUNT at h
  unfold flatLayoutBytes HEADER_SIZE SLOT_BYTES BUCKET_COUNT
  split at h
  · contradiction
  · rename_i hge
    split at h
    · contradiction
    · rename_i hmod
      have hmod0 : (bytes - (24 + 8)) % 8 = 0 := by
        simpa [bne_iff_ne] using hmod
      split at h
      · rename_i hlt
        injection h with hb
        omega
      · contradiction

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForSize_exact_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForSize_exact_bytes

/-- Theorem 4: `bucketForSize` is injective on all valid block sizes. -/
theorem bucketForSize_injective {s1 s2 b : Nat}
    (h1 : bucketForSize s1 = some b) (h2 : bucketForSize s2 = some b) : s1 = s2 := by
  have ⟨e1, _⟩ := bucketForSize_exact_bytes h1
  have ⟨e2, _⟩ := bucketForSize_exact_bytes h2
  rw [e1, e2]

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForSize_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForSize_injective

/-- Theorem 5: Every mapped capacity satisfies `1 <= cap <= 64`, `b < 64`, and `cap = b + 1`. -/
theorem bucketForCap_bounds {cap b : Nat} (h : bucketForCap cap = some b) :
    1 ≤ cap ∧ cap ≤ FLAT_SLAB_MAX_CAP ∧ b < BUCKET_COUNT ∧ cap = b + 1 := by
  unfold bucketForCap FLAT_SLAB_MAX_CAP at h
  unfold FLAT_SLAB_MAX_CAP BUCKET_COUNT
  by_cases ha : cap = 0 ∨ cap > 64
  · rcases ha with rfl | hgt
    · simp at h
    · have : (cap == 0 || decide (cap > 64)) = true := by simp [hgt]
      simp [this] at h
  · have h' : ¬ (cap = 0) ∧ ¬ (cap > 64) := by omega
    simp [h'.1, h'.2] at h
    omega

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForCap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForCap_bounds

/-- Theorem 6: Unaligned or out-of-range byte sizes are rejected (`none`) by `bucketForSize`. -/
theorem bucketForSize_rejects_invalid (bytes : Nat)
    (h : bytes < 32 ∨ (bytes - 32) % 8 ≠ 0 ∨ bytes > 536) :
    bucketForSize bytes = none := by
  unfold bucketForSize HEADER_SIZE SLOT_BYTES BUCKET_COUNT
  rcases h with hlo | hmod | hhi
  · have : bytes < 24 + 8 := by omega
    simp [this]
  · by_cases hlt : bytes < 24 + 8
    · simp [hlt]
    · have hne : (bytes - (24 + 8)) % 8 ≠ 0 := by omega
      simp [hlt, hne]
  · have hge : ¬ (bytes < 24 + 8) := by omega
    by_cases hmod : (bytes - (24 + 8)) % 8 = 0
    · have hbig : ¬ ((bytes - (24 + 8)) / 8 < 64) := by omega
      simp [hge, hmod, hbig]
    · simp [hge, hmod]

/--
info: 'ZedVerify.FlatSlabFreelist.bucketForSize_rejects_invalid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.bucketForSize_rejects_invalid

/-- Theorem 7: Any block stored in bucket `b` under the exact-bucket invariant has exact size
    `flatLayoutBytes cap` when popped for `cap` — never undersized and never oversized. -/
theorem recycled_block_never_undersized {reqBytes blkBytes b : Nat}
    (hReq : bucketForSize reqBytes = some b)
    (hBlk : blkBytes = flatLayoutBytes (b + 1)) :
    blkBytes = reqBytes ∧ blkBytes ≥ reqBytes := by
  have ⟨heq, _⟩ := bucketForSize_exact_bytes hReq
  omega

/--
info: 'ZedVerify.FlatSlabFreelist.recycled_block_never_undersized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.recycled_block_never_undersized

/-! ## Part 2: 24-Byte `RcHeader` Full Reinitialization Across Reuse -/

/-- Exact 24-byte C-ABI `RcHeader` model matching `crates/zed-rt/src/heap.rs::RcHeader`. -/
structure RcHeader where
  refcount : Nat    -- 8 bytes (offset 0..8)
  tag      : ObjTag -- 1 byte  (offset 8..9)
  aux      : Nat    -- 1 byte  (offset 9..10)
  flags    : Nat    -- 2 bytes (offset 10..12)
  len      : Nat    -- 4 bytes (offset 12..16)
  cap      : Nat    -- 4 bytes (offset 16..20)
  reserved : Nat    -- 4 bytes (offset 20..24)
  deriving DecidableEq, Repr

/-- Exact C-ABI byte width of `RcHeader`. -/
def rcHeaderLayoutBytes : Nat := 8 + 1 + 1 + 2 + 4 + 4 + 4

/-- Theorem 8: `RcHeader` field widths sum to `HEADER_SIZE = 24` bytes. -/
theorem rcHeader_is_24_bytes : rcHeaderLayoutBytes = HEADER_SIZE := by
  rfl

/--
info: 'ZedVerify.FlatSlabFreelist.rcHeader_is_24_bytes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.rcHeader_is_24_bytes

/-- Mark a freed block dead-in-`FlatSlab` with bit-62 tagged intrusive link and `DEAD_SLAB_FLAG`. -/
def markDeadInSlab (old : RcHeader) (taggedNextLink : Nat) : RcHeader :=
  { old with
    refcount := taggedNextLink
    flags := old.flags ||| DEAD_SLAB_FLAG }

/-- Full 24-byte `RcHeader` overwrite (`ptr.as_ptr().write(hdr)` in `heap.rs::alloc_raw`). -/
def reinitHeader (_old : RcHeader) (tag : ObjTag) (len cap : Nat) : RcHeader :=
  { refcount := 1
    tag := tag
    aux := 0
    flags := 0
    len := len
    cap := cap
    reserved := 0 }

/-- Theorem 9: Full 24-byte `RcHeader` reinitialization is completely independent of the
    previous allocation's header bytes (zero stale bytes survive reuse). -/
theorem reinitHeader_independent_of_old (old1 old2 : RcHeader) (tag : ObjTag) (len cap : Nat) :
    reinitHeader old1 tag len cap = reinitHeader old2 tag len cap := by
  rfl

/--
info: 'ZedVerify.FlatSlabFreelist.reinitHeader_independent_of_old' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.reinitHeader_independent_of_old

/-- Theorem 10: Reinitializing a dead-in-slab header clears `DEAD_SLAB_FLAG`, resets `refcount = 1`,
    zeroes `aux`/`flags`/`reserved`, and installs the exact new `(tag, len, cap)`. -/
theorem reinitHeader_after_dead_slab_zero_stale
    (old : RcHeader) (taggedLink : Nat) (newTag : ObjTag) (newLen cap : Nat) :
    let h := reinitHeader (markDeadInSlab old taggedLink) newTag newLen cap
    h.refcount = 1 ∧ h.tag = newTag ∧ h.aux = 0 ∧ h.flags = 0 ∧
    (h.flags &&& DEAD_SLAB_FLAG) = 0 ∧ h.len = newLen ∧ h.cap = cap ∧ h.reserved = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  show (0 &&& DEAD_SLAB_FLAG) = 0
  decide

/--
info: 'ZedVerify.FlatSlabFreelist.reinitHeader_after_dead_slab_zero_stale' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.reinitHeader_after_dead_slab_zero_stale

/-- Buggy partial reinitialization (negative control): only resets `refcount := 1`. -/
def buggyPartialReinit (old : RcHeader) : RcHeader :=
  { old with refcount := 1 }

/-- Theorem 11 (Negative Control): Partial reinitialization leaks `DEAD_SLAB_FLAG`, old `tag`,
    and old `len` across cross-tag reuse. -/
theorem neg_partial_reinit_leaks_stale_header :
    let dead := markDeadInSlab
      { refcount := 1, tag := .flatI64, aux := 7, flags := 0, len := 19, cap := 32, reserved := 99 }
      0x4000_0000_0000_0004
    let reused := buggyPartialReinit dead
    (reused.flags &&& DEAD_SLAB_FLAG) ≠ 0 ∧ reused.tag ≠ .flatF64 ∧ reused.len = 19 := by
  decide

/--
info: 'ZedVerify.FlatSlabFreelist.neg_partial_reinit_leaks_stale_header' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.neg_partial_reinit_leaks_stale_header

/-! ## Part 3: Budget/OOM Check Before Pop & `live_objects` / `live_bytes` Conservation -/

/-- Abstract heap block with exact capacity, byte size, and 24-byte header. -/
structure SlabBlock where
  id    : Nat
  cap   : Nat
  bytes : Nat
  hdr   : RcHeader
  deriving DecidableEq, Repr

/-- Sum of bucket lengths over buckets `0 .. k-1`. -/
def totalPooledUpTo (buckets : Nat → List SlabBlock) : Nat → Nat
  | 0 => 0
  | k + 1 => (buckets k).length + totalPooledUpTo buckets k

/-- Total blocks pooled across all 64 exact-capacity buckets. -/
def totalPooled (buckets : Nat → List SlabBlock) : Nat :=
  totalPooledUpTo buckets BUCKET_COUNT

/-- Update a single bucket `b` in the bucket array. -/
def updBucket (buckets : Nat → List SlabBlock) (b : Nat) (xs : List SlabBlock) :
    Nat → List SlabBlock :=
  fun i => if i == b then xs else buckets i

/-- Helper: updating bucket `b ≥ k` does not change `totalPooledUpTo buckets k`. -/
private theorem totalPooledUpTo_upd_ge (buckets : Nat → List SlabBlock) (b k : Nat)
    (xs : List SlabBlock) (hge : k ≤ b) :
    totalPooledUpTo (updBucket buckets b xs) k = totalPooledUpTo buckets k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold totalPooledUpTo
    have hne : (k == b) = false := beq_false_of_ne (by omega)
    simp [updBucket, hne, ih (by omega)]

/-- Theorem 12: Pushing a block onto bucket `b < 64` increases `totalPooled` by exactly 1. -/
theorem totalPooled_push (buckets : Nat → List SlabBlock) (b : Nat) (blk : SlabBlock)
    (hbk : b < BUCKET_COUNT) :
    totalPooled (updBucket buckets b (blk :: buckets b)) = totalPooled buckets + 1 := by
  unfold totalPooled
  suffices ∀ k, b < k →
      totalPooledUpTo (updBucket buckets b (blk :: buckets b)) k = totalPooledUpTo buckets k + 1 from
    this BUCKET_COUNT hbk
  intro k hlt
  induction k with
  | zero => omega
  | succ k ih =>
    unfold totalPooledUpTo
    by_cases hEq : k = b
    · subst hEq
      have hRest := totalPooledUpTo_upd_ge buckets k k (blk :: buckets k) (Nat.le_refl k)
      simp [updBucket, hRest]
      omega
    · have hne : (k == b) = false := beq_false_of_ne hEq
      simp [updBucket, hne, ih (by omega)]
      omega

/--
info: 'ZedVerify.FlatSlabFreelist.totalPooled_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.totalPooled_push

/-- Theorem 13: Popping the head block from bucket `b < 64` decreases `totalPooled` by exactly 1. -/
theorem totalPooled_pop (buckets : Nat → List SlabBlock) (b : Nat)
    (blk : SlabBlock) (rest : List SlabBlock)
    (hbk : b < BUCKET_COUNT) (hEq : buckets b = blk :: rest) :
    totalPooled (updBucket buckets b rest) + 1 = totalPooled buckets := by
  unfold totalPooled
  suffices ∀ k, b < k →
      totalPooledUpTo (updBucket buckets b rest) k + 1 = totalPooledUpTo buckets k from
    this BUCKET_COUNT hbk
  intro k hlt
  induction k with
  | zero => omega
  | succ k ih =>
    unfold totalPooledUpTo
    by_cases hkb : k = b
    · subst hkb
      have hRest := totalPooledUpTo_upd_ge buckets k k rest (Nat.le_refl k)
      simp [updBucket, hEq, hRest]
      omega
    · have hne : (k == b) = false := beq_false_of_ne hkb
      have hSub := ih (by omega)
      simp [updBucket, hne]
      omega

/--
info: 'ZedVerify.FlatSlabFreelist.totalPooled_pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.totalPooled_pop

/-- Heap state modeling `RtHeap` + `FlatSlab` accounting and `max_live_bytes` budget. -/
structure PoolHeapState where
  buckets       : Nat → List SlabBlock
  liveObjects   : Nat
  liveBytes     : Nat
  maxLiveBytes  : Option Nat
  totalAllocs   : Nat
  totalDeallocs : Nat
  nextId        : Nat

/-- Empty initial `PoolHeapState` with optional memory limit. -/
def initPoolHeap (limit : Option Nat) : PoolHeapState :=
  { buckets := fun _ => []
    liveObjects := 0
    liveBytes := 0
    maxLiveBytes := limit
    totalAllocs := 0
    totalDeallocs := 0
    nextId := 1 }

/-- Budget check executed BEFORE popping from `FlatSlab` (`heap.rs::alloc_raw`). -/
def budgetAllows (st : PoolHeapState) (bytes : Nat) : Bool :=
  match st.maxLiveBytes with
  | none => true
  | some lim => decide (st.liveBytes + bytes ≤ lim)

/-- Global conservation & bucket-exactness invariant for `PoolHeapState`. -/
structure PoolHeapInv (st : PoolHeapState) : Prop where
  budgetOk : ∀ lim, st.maxLiveBytes = some lim → st.liveBytes ≤ lim
  bucketExact : ∀ b, b < BUCKET_COUNT →
    (st.buckets b).length ≤ BUCKET_POOL_LIMIT ∧
    ∀ blk ∈ st.buckets b, blk.bytes = flatLayoutBytes (b + 1)
  conserved : st.liveObjects + totalPooled st.buckets + st.totalDeallocs = st.totalAllocs

/-- Allocation outcome: either `.ok block newState` or `.oom unchangedState`. -/
inductive AllocResult where
  | ok (blk : SlabBlock) (st : PoolHeapState)
  | oom (st : PoolHeapState)

/-- Allocate a flat array block: checks `maxLiveBytes` BEFORE popping from `FlatSlab`,
    reinitializes all 24 `RcHeader` bytes on reuse, and updates `liveObjects`/`liveBytes`. -/
def allocFlat (st : PoolHeapState) (tag : ObjTag) (cap len : Nat) : AllocResult :=
  let bytes := flatLayoutBytes cap
  if !budgetAllows st bytes then
    .oom st
  else
    match bucketForSize bytes with
    | some b =>
      match st.buckets b with
      | blk :: rest =>
        let newHdr := reinitHeader blk.hdr tag len cap
        let reused : SlabBlock := { blk with cap := cap, hdr := newHdr }
        .ok reused { st with
          buckets := updBucket st.buckets b rest
          liveObjects := st.liveObjects + 1
          liveBytes := st.liveBytes + bytes }
      | [] =>
        let fresh : SlabBlock :=
          { id := st.nextId, cap := cap, bytes := bytes
            hdr := { refcount := 1, tag := tag, aux := 0, flags := 0
                     len := len, cap := cap, reserved := 0 } }
        .ok fresh { st with
          liveObjects := st.liveObjects + 1
          liveBytes := st.liveBytes + bytes
          totalAllocs := st.totalAllocs + 1
          nextId := st.nextId + 1 }
    | none =>
      let fresh : SlabBlock :=
        { id := st.nextId, cap := cap, bytes := bytes
          hdr := { refcount := 1, tag := tag, aux := 0, flags := 0
                   len := len, cap := cap, reserved := 0 } }
      .ok fresh { st with
        liveObjects := st.liveObjects + 1
        liveBytes := st.liveBytes + bytes
        totalAllocs := st.totalAllocs + 1
        nextId := st.nextId + 1 }

/-- Release a live block: decrements `liveObjects`/`liveBytes` and either recycles into its
    exact-size bucket (if `< BUCKET_POOL_LIMIT`) or deallocates directly. -/
def releaseBlock (st : PoolHeapState) (blk : SlabBlock) (taggedLink : Nat) : PoolHeapState :=
  match bucketForSize blk.bytes with
  | some b =>
    if (st.buckets b).length < BUCKET_POOL_LIMIT then
      let deadBlk : SlabBlock := { blk with hdr := markDeadInSlab blk.hdr taggedLink }
      { st with
        buckets := updBucket st.buckets b (deadBlk :: st.buckets b)
        liveObjects := st.liveObjects - 1
        liveBytes := st.liveBytes - blk.bytes }
    else
      { st with
        liveObjects := st.liveObjects - 1
        liveBytes := st.liveBytes - blk.bytes
        totalDeallocs := st.totalDeallocs + 1 }
  | none =>
    { st with
      liveObjects := st.liveObjects - 1
      liveBytes := st.liveBytes - blk.bytes
      totalDeallocs := st.totalDeallocs + 1 }

/-- Drain all 64 buckets on `RtHeap::drop` (`FlatSlab::drain_dealloc`). -/
def drainDealloc (st : PoolHeapState) : PoolHeapState :=
  { st with
    buckets := fun _ => []
    totalDeallocs := st.totalDeallocs + totalPooled st.buckets }

/-- Helper: `totalPooledUpTo` of empty buckets is 0. -/
private theorem totalPooledUpTo_empty (k : Nat) :
    totalPooledUpTo (fun _ => []) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold totalPooledUpTo
    simp [ih]

/-- Theorem 14: `initPoolHeap` satisfies `PoolHeapInv` for any optional memory limit. -/
theorem initPoolHeap_inv (limit : Option Nat) : PoolHeapInv (initPoolHeap limit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lim _; simp [initPoolHeap]
  · intro b _; simp [initPoolHeap, BUCKET_POOL_LIMIT]
  · unfold totalPooled
    simp [initPoolHeap, totalPooledUpTo_empty]

/--
info: 'ZedVerify.FlatSlabFreelist.initPoolHeap_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.initPoolHeap_inv

/-- Theorem 15: When `allocFlat` rejects an allocation due to `maxLiveBytes` OOM,
    zero pooled blocks are popped or leaked and `PoolHeapInv` is preserved identically. -/
theorem allocFlat_oom_zero_leak (st : PoolHeapState) (tag : ObjTag) (cap len : Nat)
    (hInv : PoolHeapInv st) (hOom : budgetAllows st (flatLayoutBytes cap) = false) :
    allocFlat st tag cap len = .oom st ∧
    PoolHeapInv st := by
  refine ⟨?_, hInv⟩
  unfold allocFlat
  simp [hOom]

/--
info: 'ZedVerify.FlatSlabFreelist.allocFlat_oom_zero_leak' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.allocFlat_oom_zero_leak

/-- Theorem 16: Successful `allocFlat` (both recycled pop and fresh allocation) preserves
    `PoolHeapInv`, returns an exact-sized block with clean 24-byte `RcHeader`, and
    updates `liveObjects` and `liveBytes` by `+1` and `+flatLayoutBytes cap`. -/
theorem allocFlat_ok_preserves_inv (st : PoolHeapState) (tag : ObjTag) (cap len : Nat)
    (blk : SlabBlock) (st' : PoolHeapState)
    (hInv : PoolHeapInv st) (hOk : allocFlat st tag cap len = .ok blk st') :
    PoolHeapInv st' ∧
    st'.liveObjects = st.liveObjects + 1 ∧
    st'.liveBytes = st.liveBytes + flatLayoutBytes cap ∧
    blk.bytes = flatLayoutBytes cap ∧
    blk.hdr.refcount = 1 ∧ blk.hdr.tag = tag ∧ blk.hdr.flags = 0 ∧ blk.hdr.len = len := by
  unfold allocFlat at hOk
  cases hBud : budgetAllows st (flatLayoutBytes cap) with
  | false =>
    simp [hBud] at hOk
  | true =>
    have hBudLe : ∀ lim, st.maxLiveBytes = some lim → st.liveBytes + flatLayoutBytes cap ≤ lim := by
      intro lim hLim
      unfold budgetAllows at hBud
      simp [hLim] at hBud
      exact hBud
    simp [hBud] at hOk
    cases hBkt : bucketForSize (flatLayoutBytes cap) with
    | none =>
      simp [hBkt] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro lim hLim; exact hBudLe lim hLim
      · exact hInv.bucketExact
      · dsimp only; have hc := hInv.conserved; omega
    | some b =>
      have ⟨hExactBytes, hBktLt⟩ := bucketForSize_exact_bytes hBkt
      simp [hBkt] at hOk
      cases hList : st.buckets b with
      | nil =>
        simp [hList] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro lim hLim; exact hBudLe lim hLim
        · exact hInv.bucketExact
        · dsimp only; have hc := hInv.conserved; omega
      | cons head rest =>
        simp [hList] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        have ⟨hLen, hMem⟩ := hInv.bucketExact b hBktLt
        have hHeadBytes : head.bytes = flatLayoutBytes (b + 1) := by
          apply hMem head
          simp [hList]
        have hPop := totalPooled_pop st.buckets b head rest hBktLt hList
        refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
        · intro lim hLim; exact hBudLe lim hLim
        · intro i hi
          by_cases hEq : i = b
          · subst hEq
            simp [updBucket]
            refine ⟨?_, ?_⟩
            · rw [hList] at hLen; simp at hLen; omega
            · intro x hx
              apply hMem x
              rw [hList]
              exact List.mem_cons_of_mem head hx
          · have hne : (i == b) = false := beq_false_of_ne hEq
            simp [updBucket, hne]
            exact hInv.bucketExact i hi
        · dsimp only; have hc := hInv.conserved; omega
        · dsimp only; omega

/--
info: 'ZedVerify.FlatSlabFreelist.allocFlat_ok_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.allocFlat_ok_preserves_inv

/-- Theorem 17: Releasing a live block preserves `PoolHeapInv` (both when recycled into its
    exact-capacity bucket and when deallocated directly because the bucket is full or out of range). -/
theorem releaseBlock_preserves_inv (st : PoolHeapState) (blk : SlabBlock) (taggedLink : Nat)
    (hInv : PoolHeapInv st) (hLive : 1 ≤ st.liveObjects) (hBytes : blk.bytes ≤ st.liveBytes) :
    let st' := releaseBlock st blk taggedLink
    PoolHeapInv st' ∧
    st'.liveObjects = st.liveObjects - 1 ∧
    st'.liveBytes = st.liveBytes - blk.bytes := by
  dsimp only
  unfold releaseBlock
  cases hBkt : bucketForSize blk.bytes with
  | none =>
    dsimp only
    refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
    · intro lim hLim
      dsimp only
      have := hInv.budgetOk lim hLim
      omega
    · exact hInv.bucketExact
    · dsimp only; have hc := hInv.conserved; omega
  | some b =>
    have ⟨hExactBytes, hBktLt⟩ := bucketForSize_exact_bytes hBkt
    by_cases hCap : (st.buckets b).length < BUCKET_POOL_LIMIT
    · simp only [hCap, ↓reduceIte]
      have hPush := totalPooled_push st.buckets b
        { blk with hdr := markDeadInSlab blk.hdr taggedLink } hBktLt
      refine ⟨⟨?_, ?_, ?_⟩, trivial, trivial⟩
      · intro lim hLim
        dsimp only
        have := hInv.budgetOk lim hLim
        omega
      · intro i hi
        by_cases hEq : i = b
        · subst hEq
          simp [updBucket]
          exact ⟨by omega, hExactBytes, (hInv.bucketExact i hi).2⟩
        · have hne : (i == b) = false := beq_false_of_ne hEq
          simp [updBucket, hne]
          exact hInv.bucketExact i hi
      · dsimp only; have hc := hInv.conserved; omega
    · simp only [hCap, ↓reduceIte]
      refine ⟨⟨?_, ?_, ?_⟩, trivial, trivial⟩
      · intro lim hLim
        dsimp only
        have := hInv.budgetOk lim hLim
        omega
      · exact hInv.bucketExact
      · dsimp only; have hc := hInv.conserved; omega

/--
info: 'ZedVerify.FlatSlabFreelist.releaseBlock_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.releaseBlock_preserves_inv

/-- Theorem 18: `drainDealloc` preserves `PoolHeapInv`, empties all 64 buckets, and when
    `liveObjects = 0` proves `totalDeallocs = totalAllocs` (zero leaked blocks). -/
theorem drainDealloc_zero_leak (st : PoolHeapState) (hInv : PoolHeapInv st) :
    let st' := drainDealloc st
    PoolHeapInv st' ∧
    totalPooled st'.buckets = 0 ∧
    (st.liveObjects = 0 → st'.totalDeallocs = st'.totalAllocs) := by
  have hEmpty : totalPooled (fun _ => []) = 0 := by
    unfold totalPooled; exact totalPooledUpTo_empty BUCKET_COUNT
  refine ⟨⟨?_, ?_, ?_⟩, hEmpty, ?_⟩
  · exact hInv.budgetOk
  · intro b _; simp [drainDealloc, BUCKET_POOL_LIMIT]
  · simp only [drainDealloc, hEmpty]
    have hc := hInv.conserved
    omega
  · intro hZero
    simp only [drainDealloc]
    have hc := hInv.conserved
    omega

/--
info: 'ZedVerify.FlatSlabFreelist.drainDealloc_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.drainDealloc_zero_leak

/-- Buggy allocator (negative control): pops from `FlatSlab` BEFORE checking `maxLiveBytes`
    and drops the popped block on OOM without pushing it back. -/
def buggyPopBeforeBudget (st : PoolHeapState) (cap : Nat) : PoolHeapState :=
  let bytes := flatLayoutBytes cap
  match bucketForSize bytes with
  | some b =>
    match st.buckets b with
    | _ :: rest =>
      let stPopped := { st with buckets := updBucket st.buckets b rest }
      if !budgetAllows stPopped bytes then stPopped else stPopped
    | [] => st
  | none => st

/-- Theorem 19 (Negative Control): Popping from `FlatSlab` before checking `maxLiveBytes`
    strictly violates block conservation on OOM (leaks 1 pooled block). -/
theorem neg_pop_before_budget_leaks_pooled_block :
    let blk : SlabBlock :=
      { id := 1, cap := 3, bytes := 48
        hdr := markDeadInSlab
          { refcount := 1, tag := .flatI64, aux := 0, flags := 0, len := 3, cap := 3, reserved := 0 }
          0x4000_0000_0000_0004 }
    let st : PoolHeapState :=
      { buckets := updBucket (fun _ => []) 2 [blk]
        liveObjects := 1
        liveBytes := 48
        maxLiveBytes := some 48
        totalAllocs := 2
        totalDeallocs := 0
        nextId := 3 }
    let stBug := buggyPopBeforeBudget st 3
    st.liveObjects + totalPooled st.buckets + st.totalDeallocs = st.totalAllocs ∧
    stBug.liveObjects + totalPooled stBug.buckets + stBug.totalDeallocs < stBug.totalAllocs := by
  decide

/--
info: 'ZedVerify.FlatSlabFreelist.neg_pop_before_budget_leaks_pooled_block' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.neg_pop_before_budget_leaks_pooled_block

/-! ## Part 4: `ZED_RT_ASSERT_UNIQUE=1` Poisoned-Heap UAF/Double-Free Detection -/

/-- Runtime error outcomes for `drop_unique_inner` (`crates/zed-rt/src/heap_unique_drop.rs`). -/
inductive UniqueDropErr where
  | deadSlabUaf
  | poisonedRcNotOne
  deriving DecidableEq, Repr

/-- Single heap slot state tracked for unique-drop / poisoned-heap verification. -/
structure SlotState where
  slotId     : Nat
  hdr        : RcHeader
  liveRefs   : Nat
  inFreelist : Bool
  deriving DecidableEq, Repr

/-- Heap snapshot for `drop_unique_inner` verification. -/
structure UniqueDropHeap where
  assertUniquePoison : Bool
  uniquePoisonTrips  : Nat
  liveObjects        : Nat
  liveBytes          : Nat
  freelist           : List Nat
  slot               : SlotState
  slotBytes          : Nat
  deriving DecidableEq, Repr

/-- Outcome of `dropUnique`. -/
inductive UniqueDropResult where
  | ok (st : UniqueDropHeap)
  | err (e : UniqueDropErr) (st : UniqueDropHeap)
  deriving DecidableEq, Repr

/-- Faithful model of `RtHeap::drop_unique_inner` (`crates/zed-rt/src/heap_unique_drop.rs:95-136`):
    1. Rejects any block with `DEAD_SLAB_FLAG` set (double-free / UAF) fail-closed.
    2. When `assertUniquePoison = true` (`ZED_RT_ASSERT_UNIQUE=1`), audits `hdr.refcount == 1`
       and fails closed before freeing if `rc != 1` (shared, dead, immortal, or atomic).
    3. Otherwise marks dead (`rc := 0`, `DEAD_SLAB_FLAG`), pushes onto freelist, and decrements
       `liveObjects`/`liveBytes` (decrementing `liveRefs` by 1 for the dropped handle). -/
def dropUnique (st : UniqueDropHeap) (taggedLink : Nat) : UniqueDropResult :=
  if (st.slot.hdr.flags &&& DEAD_SLAB_FLAG) != 0 then
    .err .deadSlabUaf { st with uniquePoisonTrips := st.uniquePoisonTrips + 1 }
  else if st.assertUniquePoison && st.slot.hdr.refcount != 1 then
    .err .poisonedRcNotOne { st with uniquePoisonTrips := st.uniquePoisonTrips + 1 }
  else
    let deadHdr := markDeadInSlab { st.slot.hdr with refcount := 0 } taggedLink
    let deadSlot : SlotState :=
      { st.slot with
        hdr := deadHdr
        liveRefs := st.slot.liveRefs - 1
        inFreelist := true }
    .ok { st with
      liveObjects := st.liveObjects - 1
      liveBytes := st.liveBytes - st.slotBytes
      freelist := st.slot.slotId :: st.freelist
      slot := deadSlot }

/-- Theorem 20: With `ZED_RT_ASSERT_UNIQUE=1` (`assertUniquePoison = true`), ANY `rc != 1`
    unique-drop violation (shared `rc >= 2`, dead `rc = 0`, immortal, or atomic) is detected
    fail-closed before freeing: `uniquePoisonTrips` increments by 1, while `freelist`,
    `liveObjects`, `liveBytes`, and `slot` remain completely untouched. -/
theorem dropUnique_poison_detects_all_rc_ne_1 (st : UniqueDropHeap) (taggedLink : Nat)
    (hPoison : st.assertUniquePoison = true)
    (hNotDead : (st.slot.hdr.flags &&& DEAD_SLAB_FLAG) = 0)
    (hRcNe1 : st.slot.hdr.refcount ≠ 1) :
    ∃ st', dropUnique st taggedLink = .err .poisonedRcNotOne st' ∧
      st'.uniquePoisonTrips = st.uniquePoisonTrips + 1 ∧
      st'.freelist = st.freelist ∧
      st'.liveObjects = st.liveObjects ∧
      st'.liveBytes = st.liveBytes ∧
      st'.slot = st.slot := by
  unfold dropUnique
  have hNe : (st.slot.hdr.refcount != 1) = true := bne_iff_ne.mpr hRcNe1
  simp [hNotDead, hPoison, hNe]

/--
info: 'ZedVerify.FlatSlabFreelist.dropUnique_poison_detects_all_rc_ne_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.dropUnique_poison_detects_all_rc_ne_1

/-- Theorem 21: Any double-free / UAF on a block already carrying `DEAD_SLAB_FLAG` is
    detected fail-closed regardless of `assertUniquePoison`, incrementing `uniquePoisonTrips`
    without modifying `freelist`, `liveObjects`, or `liveBytes`. -/
theorem dropUnique_dead_slab_flag_fail_closed (st : UniqueDropHeap) (taggedLink : Nat)
    (hDead : (st.slot.hdr.flags &&& DEAD_SLAB_FLAG) ≠ 0) :
    ∃ st', dropUnique st taggedLink = .err .deadSlabUaf st' ∧
      st'.uniquePoisonTrips = st.uniquePoisonTrips + 1 ∧
      st'.freelist = st.freelist ∧
      st'.liveObjects = st.liveObjects ∧
      st'.liveBytes = st.liveBytes := by
  unfold dropUnique
  have hBne : ((st.slot.hdr.flags &&& DEAD_SLAB_FLAG) != 0) = true := bne_iff_ne.mpr hDead
  simp [hBne]

/--
info: 'ZedVerify.FlatSlabFreelist.dropUnique_dead_slab_flag_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.dropUnique_dead_slab_flag_fail_closed

/-- Theorem 22: A legitimately unique live object (`rc = 1`, `liveRefs = 1`, `DEAD_SLAB_FLAG` clear)
    succeeds cleanly under `ZED_RT_ASSERT_UNIQUE=1` with `0` poison trips, `0` remaining live refs,
    and `DEAD_SLAB_FLAG` set on the recycled block. -/
theorem dropUnique_valid_unique_succeeds (st : UniqueDropHeap) (taggedLink : Nat)
    (hNotDead : (st.slot.hdr.flags &&& DEAD_SLAB_FLAG) = 0)
    (hRc1 : st.slot.hdr.refcount = 1)
    (hRefs1 : st.slot.liveRefs = 1) :
    ∃ st', dropUnique st taggedLink = .ok st' ∧
      st'.uniquePoisonTrips = st.uniquePoisonTrips ∧
      st'.slot.liveRefs = 0 ∧
      st'.slot.inFreelist = true ∧
      (st'.slot.hdr.flags &&& DEAD_SLAB_FLAG) ≠ 0 ∧
      st'.liveObjects = st.liveObjects - 1 ∧
      st'.liveBytes = st.liveBytes - st.slotBytes := by
  unfold dropUnique
  simp only [hNotDead, hRc1, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, rfl, ?_, rfl, ?_, rfl, rfl⟩
  · dsimp only; omega
  · dsimp only [markDeadInSlab, DEAD_SLAB_FLAG]
    have hBit : ((st.slot.hdr.flags ||| 0x2000) &&& 0x2000) = 0x2000 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases Nat.testBit 0x2000 i <;> simp
    omega

/--
info: 'ZedVerify.FlatSlabFreelist.dropUnique_valid_unique_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.dropUnique_valid_unique_succeeds

/-- Theorem 23 (Negative Counterexample): Without `ZED_RT_ASSERT_UNIQUE=1` (`assertUniquePoison = false`),
    executing `dropUnique` on a shared object (`rc = 2`, `liveRefs = 2`) silently poisons the
    freelist: the slot is pushed onto `freelist` (`inFreelist = true`) while a dangling live
    reference (`liveRefs = 1 > 0`) still points to it (concrete UAF / freelist poisoning witness). -/
theorem neg_unchecked_drop_unique_poisons_freelist :
    let sharedSt : UniqueDropHeap :=
      { assertUniquePoison := false
        uniquePoisonTrips := 0
        liveObjects := 1
        liveBytes := 56
        freelist := []
        slot :=
          { slotId := 0x1000
            hdr := { refcount := 2, tag := .flatI64, aux := 0, flags := 0
                     len := 4, cap := 4, reserved := 0 }
            liveRefs := 2
            inFreelist := false }
        slotBytes := 56 }
    match dropUnique sharedSt 0x4000_0000_0000_0004 with
    | .ok poisoned =>
      poisoned.slot.inFreelist = true ∧
      poisoned.slot.slotId ∈ poisoned.freelist ∧
      poisoned.slot.liveRefs = 1 ∧
      poisoned.uniquePoisonTrips = 0
    | .err _ _ => False := by
  simp [dropUnique, markDeadInSlab, DEAD_SLAB_FLAG]

/--
info: 'ZedVerify.FlatSlabFreelist.neg_unchecked_drop_unique_poisons_freelist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabFreelist.neg_unchecked_drop_unique_poisons_freelist

end ZedVerify.FlatSlabFreelist
