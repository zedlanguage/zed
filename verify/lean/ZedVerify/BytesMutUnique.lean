/-
  ZedVerify.BytesMutUnique — Machine-checked zero-trust Lean 4 proofs (`--trust=0`):
  1. Unique-owner (`rc == 1`) in-place `BytesWithCap`, `BytesPush`, `BytesPushU32Le`,
     `BytesPushU64Le`, `BytesAppendSlice`, `BytesSetAt`, and `BytesShiftRange`
     equivalence to pure value-copying byte lists (`List UInt8`) with exact
     `#outOfBounds` preservation and `rc >= 2` copy-on-write snapshot isolation.
  2. `RevBytesWriter` reverse-order single-pass Protobuf `LEN`-delimited encoding
     (with `<= 14 B` inline `SmallBytes` coalescing and `O(1)` `rev_mark`/`rev_since`)
     bit-exact equivalence to forward two-pass encoding, including nested submessages.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 sorry, 0 custom axioms).
-/

namespace ZedVerify.BytesMutUnique

/-! ## Part 1: Pure Byte-List Specification vs. Unique-Owner (`rc == 1`) In-Place Buffer -/

inductive BytesRes (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving DecidableEq, Repr

def mapRes {α β : Type} (f : α → β) : BytesRes α → BytesRes β
  | .ok a => .ok (f a)
  | .outOfBounds => .outOfBounds

def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def u64ToLeBytes (v : UInt64) : List UInt8 :=
  [ v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
    (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

def pureBytesWithCap (_cap : Nat) : List UInt8 := []
def pureBytesPush (xs : List UInt8) (b : UInt8) : List UInt8 := xs ++ [b]
def pureBytesPushU32Le (xs : List UInt8) (v : UInt32) : List UInt8 := xs ++ u32ToLeBytes v
def pureBytesPushU64Le (xs : List UInt8) (v : UInt64) : List UInt8 := xs ++ u64ToLeBytes v

def pureBytesAppendSlice (xs src : List UInt8) (start endIdx : Nat) : BytesRes (List UInt8) :=
  if start ≤ endIdx ∧ endIdx ≤ src.length then
    .ok (xs ++ (src.drop start).take (endIdx - start))
  else
    .outOfBounds

def pureBytesSetAt (xs : List UInt8) (idx : Nat) (b : UInt8) : BytesRes (List UInt8) :=
  if idx < xs.length then .ok (xs.set idx b) else .outOfBounds

def pureBytesShiftRange (xs : List UInt8) (srcStart dstStart count : Nat) : BytesRes (List UInt8) :=
  if srcStart + count ≤ xs.length ∧ dstStart + count ≤ xs.length then
    let moved := (xs.drop srcStart).take count
    .ok (xs.take dstStart ++ moved ++ xs.drop (dstStart + count))
  else
    .outOfBounds

structure MutBytesBuf where
  rc      : Nat
  len     : Nat
  cap     : Nat
  storage : List UInt8
  deriving DecidableEq, Repr

def MutBytesBuf.wf (b : MutBytesBuf) : Prop :=
  b.len ≤ b.cap ∧ b.storage.length = b.cap

def MutBytesBuf.view (b : MutBytesBuf) : List UInt8 :=
  b.storage.take b.len

def nextCap (cap needed : Nat) : Nat :=
  if needed ≤ cap then cap else max needed (2 * cap)

def writeAt (storage : List UInt8) (pos : Nat) (extra : List UInt8) : List UInt8 :=
  storage.take pos ++ extra ++ storage.drop (pos + extra.length)

def rtBytesWithCap (cap : Nat) : MutBytesBuf :=
  { rc := 1, len := 0, cap := cap, storage := List.replicate cap 0 }

def rtPushBytes (b : MutBytesBuf) (extra : List UInt8) : MutBytesBuf :=
  let needed := b.len + extra.length
  if b.rc == 1 ∧ needed ≤ b.cap then
    { b with len := needed, storage := writeAt b.storage b.len extra }
  else
    let newCap := if b.rc == 1 then nextCap b.cap needed else nextCap 0 needed
    { rc := 1, len := needed, cap := newCap,
      storage := b.view ++ extra ++ List.replicate (newCap - needed) 0 }

def rtBytesPush (b : MutBytesBuf) (x : UInt8) : MutBytesBuf := rtPushBytes b [x]
def rtBytesPushU32Le (b : MutBytesBuf) (v : UInt32) : MutBytesBuf := rtPushBytes b (u32ToLeBytes v)
def rtBytesPushU64Le (b : MutBytesBuf) (v : UInt64) : MutBytesBuf := rtPushBytes b (u64ToLeBytes v)

def rtBytesAppendSlice (b src : MutBytesBuf) (start endIdx : Nat) : BytesRes MutBytesBuf :=
  if start ≤ endIdx ∧ endIdx ≤ src.len then
    .ok (rtPushBytes b ((src.view.drop start).take (endIdx - start)))
  else
    .outOfBounds

def rtBytesSetAt (b : MutBytesBuf) (idx : Nat) (x : UInt8) : BytesRes MutBytesBuf :=
  if idx < b.len then
    if b.rc == 1 then
      .ok { b with storage := b.storage.set idx x }
    else
      .ok { rc := 1, len := b.len, cap := b.len, storage := b.view.set idx x }
  else
    .outOfBounds

def rtBytesShiftRange (b : MutBytesBuf) (srcStart dstStart count : Nat) : BytesRes MutBytesBuf :=
  if srcStart + count ≤ b.len ∧ dstStart + count ≤ b.len then
    let moved := (b.storage.drop srcStart).take count
    if b.rc == 1 then
      .ok { b with storage := writeAt b.storage dstStart moved }
    else
      .ok { rc := 1, len := b.len, cap := b.len,
            storage := b.view.take dstStart ++ moved ++ b.view.drop (dstStart + count) }
  else
    .outOfBounds

private theorem view_length_eq (b : MutBytesBuf) (hwf : b.wf) : b.view.length = b.len := by
  unfold MutBytesBuf.view
  rw [List.length_take]
  rcases hwf with ⟨hle, hlen⟩
  omega

private theorem nextCap_ge (cap needed : Nat) : needed ≤ nextCap cap needed := by
  unfold nextCap
  split <;> omega

private theorem writeAt_length (s extra : List UInt8) (pos : Nat)
    (h : pos + extra.length ≤ s.length) :
    (writeAt s pos extra).length = s.length := by
  unfold writeAt
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem writeAt_take_end (s extra : List UInt8) (pos : Nat)
    (h : pos + extra.length ≤ s.length) :
    (writeAt s pos extra).take (pos + extra.length) = s.take pos ++ extra := by
  unfold writeAt
  rw [List.take_left']
  simp only [List.length_append, List.length_take]
  omega

private theorem writeAt_take_len (s extra : List UInt8) (dst len : Nat)
    (h1 : dst + extra.length ≤ len) (h2 : len ≤ s.length) :
    (writeAt s dst extra).take len =
      (s.take len).take dst ++ extra ++ (s.take len).drop (dst + extra.length) := by
  unfold writeAt
  have htake_dst : (s.take len).take dst = s.take dst := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hlen_prefix : (s.take dst ++ extra).length = dst + extra.length := by
    simp only [List.length_append, List.length_take]
    omega
  rw [htake_dst, List.take_append, hlen_prefix]
  have h1' : (s.take dst ++ extra).take len = s.take dst ++ extra := by
    rw [List.take_of_length_le (by omega)]
  rw [h1']
  congr 1
  rw [List.drop_take]

private theorem drop_take_of_take (s : List UInt8) (src count len : Nat)
    (h : src + count ≤ len) :
    ((s.take len).drop src).take count = (s.drop src).take count := by
  rw [List.drop_take, List.take_take]
  congr 1
  omega

private theorem take_set_lt (s : List UInt8) (n idx : Nat) (x : UInt8) (h : idx < n) :
    (s.set idx x).take n = (s.take n).set idx x := by
  induction s generalizing n idx with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases idx with
      | zero => simp
      | succ idx' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih n' idx' (by omega)

/-- Theorem 1: `rtBytesWithCap` produces a well-formed unique (`rc = 1`) empty buffer matching `pureBytesWithCap`. -/
theorem rt_bytes_with_cap_wf_and_equiv (cap : Nat) :
    (rtBytesWithCap cap).wf ∧
    (rtBytesWithCap cap).view = pureBytesWithCap cap ∧
    (rtBytesWithCap cap).rc = 1 :=
  ⟨⟨Nat.zero_le cap, List.length_replicate⟩, rfl, rfl⟩

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_with_cap_wf_and_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_with_cap_wf_and_equiv

/-- Theorem 2: Core `rtPushBytes` preserves well-formedness and matches pure append across in-place, grow, and COW paths. -/
theorem rt_push_bytes_wf_and_equiv (b : MutBytesBuf) (extra : List UInt8) (hwf : b.wf) :
    (rtPushBytes b extra).wf ∧ (rtPushBytes b extra).view = b.view ++ extra := by
  rcases hwf with ⟨hle, hlen⟩
  unfold rtPushBytes
  dsimp only
  split
  · rename_i hcond
    rcases hcond with ⟨_, hfit⟩
    constructor
    · refine ⟨hfit, (writeAt_length b.storage extra b.len (by omega)).trans hlen⟩
    · unfold MutBytesBuf.view
      exact writeAt_take_end b.storage extra b.len (by omega)
  · have hcap_ge : b.len + extra.length ≤
        (if b.rc == 1 then nextCap b.cap (b.len + extra.length) else nextCap 0 (b.len + extra.length)) := by
      split <;> exact nextCap_ge _ _
    have hview_len : b.view.length = b.len := view_length_eq b ⟨hle, hlen⟩
    constructor
    · refine ⟨hcap_ge, ?_⟩
      simp only [List.length_append, List.length_replicate]
      omega
    · unfold MutBytesBuf.view
      rw [List.take_left']
      simp only [List.length_append, MutBytesBuf.view] at hview_len ⊢
      omega

/--
info: 'ZedVerify.BytesMutUnique.rt_push_bytes_wf_and_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_push_bytes_wf_and_equiv

/-- Theorem 3: `rtBytesPush` preserves well-formedness and equals `pureBytesPush`. -/
theorem rt_bytes_push_equiv (b : MutBytesBuf) (x : UInt8) (hwf : b.wf) :
    (rtBytesPush b x).wf ∧ (rtBytesPush b x).view = pureBytesPush b.view x :=
  rt_push_bytes_wf_and_equiv b [x] hwf

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_push_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_push_equiv

/-- Theorem 4: Unique (`rc = 1`) `rtBytesPush` within capacity mutates in place with zero reallocation. -/
theorem rt_bytes_push_unique_in_place_cap (b : MutBytesBuf) (x : UInt8)
    (hrc : b.rc = 1) (hfit : b.len + 1 ≤ b.cap) :
    (rtBytesPush b x).cap = b.cap ∧ (rtBytesPush b x).rc = 1 := by
  unfold rtBytesPush rtPushBytes
  simp [hrc, hfit]

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_push_unique_in_place_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_push_unique_in_place_cap

/-- Theorem 5: `rtBytesPushU32Le` preserves well-formedness and equals `pureBytesPushU32Le`. -/
theorem rt_bytes_push_u32_le_equiv (b : MutBytesBuf) (v : UInt32) (hwf : b.wf) :
    (rtBytesPushU32Le b v).wf ∧ (rtBytesPushU32Le b v).view = pureBytesPushU32Le b.view v :=
  rt_push_bytes_wf_and_equiv b (u32ToLeBytes v) hwf

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_push_u32_le_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_push_u32_le_equiv

/-- Theorem 6: `rtBytesPushU64Le` preserves well-formedness and equals `pureBytesPushU64Le`. -/
theorem rt_bytes_push_u64_le_equiv (b : MutBytesBuf) (v : UInt64) (hwf : b.wf) :
    (rtBytesPushU64Le b v).wf ∧ (rtBytesPushU64Le b v).view = pureBytesPushU64Le b.view v :=
  rt_push_bytes_wf_and_equiv b (u64ToLeBytes v) hwf

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_push_u64_le_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_push_u64_le_equiv

/-- Theorem 7: `rtBytesAppendSlice` matches `pureBytesAppendSlice` on both `.ok` and `.outOfBounds`. -/
theorem rt_bytes_append_slice_equiv (b src : MutBytesBuf) (start endIdx : Nat)
    (hb : b.wf) (hsrc : src.wf) :
    mapRes MutBytesBuf.view (rtBytesAppendSlice b src start endIdx) =
      pureBytesAppendSlice b.view src.view start endIdx := by
  have hsrclen : src.view.length = src.len := view_length_eq src hsrc
  unfold rtBytesAppendSlice pureBytesAppendSlice
  rw [hsrclen]
  split
  · simp only [mapRes]
    congr 1
    exact (rt_push_bytes_wf_and_equiv b ((src.view.drop start).take (endIdx - start)) hb).2
  · rfl

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_append_slice_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_append_slice_equiv

/-- Theorem 8: `rtBytesAppendSlice` returns `.outOfBounds` iff the slice range violates bounds. -/
theorem rt_bytes_append_slice_oob_iff (b src : MutBytesBuf) (start endIdx : Nat) (hsrc : src.wf) :
    rtBytesAppendSlice b src start endIdx = .outOfBounds ↔
      ¬(start ≤ endIdx ∧ endIdx ≤ src.view.length) := by
  have hsrclen : src.view.length = src.len := view_length_eq src hsrc
  unfold rtBytesAppendSlice
  rw [hsrclen]
  split <;> simp_all

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_append_slice_oob_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_append_slice_oob_iff

/-- Theorem 9: `rtBytesSetAt` matches `pureBytesSetAt` across unique in-place, COW, and `#outOfBounds`. -/
theorem rt_bytes_set_at_equiv (b : MutBytesBuf) (idx : Nat) (x : UInt8) (hb : b.wf) :
    mapRes MutBytesBuf.view (rtBytesSetAt b idx x) = pureBytesSetAt b.view idx x := by
  have hlen : b.view.length = b.len := view_length_eq b hb
  unfold rtBytesSetAt pureBytesSetAt
  rw [hlen]
  split
  · rename_i hlt
    split
    · simp only [mapRes, MutBytesBuf.view]
      congr 1
      exact take_set_lt b.storage b.len idx x hlt
    · simp only [mapRes, MutBytesBuf.view]
      congr 1
      rw [List.take_of_length_le]
      rw [List.length_set]
      unfold MutBytesBuf.view at hlen
      omega
  · rfl

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_set_at_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_set_at_equiv

/-- Theorem 10: `rtBytesSetAt` preserves `wf` whenever it succeeds. -/
theorem rt_bytes_set_at_preserves_wf (b b' : MutBytesBuf) (idx : Nat) (x : UInt8)
    (hb : b.wf) (hok : rtBytesSetAt b idx x = .ok b') : b'.wf := by
  have hvlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hslen⟩
  unfold rtBytesSetAt at hok
  split at hok
  · split at hok
    · cases hok
      refine ⟨hle, ?_⟩
      simpa [List.length_set] using hslen
    · cases hok
      refine ⟨Nat.le_refl _, ?_⟩
      simpa [List.length_set] using hvlen
  · cases hok

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_set_at_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_set_at_preserves_wf

/-- Theorem 11: `rtBytesShiftRange` matches `pureBytesShiftRange` across overlap directions, `rc == 1`, COW, and `#outOfBounds`. -/
theorem rt_bytes_shift_range_equiv (b : MutBytesBuf) (srcStart dstStart count : Nat) (hb : b.wf) :
    mapRes MutBytesBuf.view (rtBytesShiftRange b srcStart dstStart count) =
      pureBytesShiftRange b.view srcStart dstStart count := by
  have hvlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hslen⟩
  unfold rtBytesShiftRange pureBytesShiftRange
  rw [hvlen]
  split
  · rename_i hbounds
    rcases hbounds with ⟨hsrc, hdst⟩
    have hmoved_eq : ((b.storage.take b.len).drop srcStart).take count =
        (b.storage.drop srcStart).take count :=
      drop_take_of_take b.storage srcStart count b.len hsrc
    have hmoved_len : ((b.storage.drop srcStart).take count).length = count := by
      simp only [List.length_take, List.length_drop]
      omega
    split
    · simp only [mapRes, MutBytesBuf.view]
      congr 1
      rw [hmoved_eq]
      have hwa := writeAt_take_len b.storage ((b.storage.drop srcStart).take count) dstStart b.len
        (by omega) (by omega)
      simpa [hmoved_len] using hwa
    · simp only [mapRes, MutBytesBuf.view]
      congr 1
      rw [hmoved_eq, List.take_of_length_le]
      simp only [List.length_append, List.length_take, List.length_drop, hmoved_len]
      omega
  · rfl

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_shift_range_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_shift_range_equiv

/-- Theorem 12: `rtBytesShiftRange` preserves `wf` and exact byte length whenever it succeeds. -/
theorem rt_bytes_shift_range_preserves_wf_and_len (b b' : MutBytesBuf)
    (srcStart dstStart count : Nat) (hb : b.wf)
    (hok : rtBytesShiftRange b srcStart dstStart count = .ok b') :
    b'.wf ∧ b'.len = b.len := by
  have hvlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hslen⟩
  unfold rtBytesShiftRange at hok
  split at hok
  · rename_i hbounds
    rcases hbounds with ⟨hsrc, hdst⟩
    have hmoved_len : ((b.storage.drop srcStart).take count).length = count := by
      simp only [List.length_take, List.length_drop]
      omega
    split at hok
    · cases hok
      refine ⟨⟨hle, (writeAt_length b.storage ((b.storage.drop srcStart).take count) dstStart (by omega)).trans hslen⟩, rfl⟩
    · cases hok
      refine ⟨⟨Nat.le_refl _, ?_⟩, rfl⟩
      simp only [List.length_append, List.length_take, List.length_drop, hvlen, hmoved_len]
      omega
  · cases hok

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_shift_range_preserves_wf_and_len' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_shift_range_preserves_wf_and_len

/-- Theorem 13: Zero-count `rtBytesShiftRange` is the identity on any valid in-bounds offsets. -/
theorem rt_bytes_shift_range_zero_is_id (b : MutBytesBuf) (srcStart dstStart : Nat)
    (hb : b.wf) (hs : srcStart ≤ b.len) (hd : dstStart ≤ b.len) :
    mapRes MutBytesBuf.view (rtBytesShiftRange b srcStart dstStart 0) = .ok b.view := by
  rw [rt_bytes_shift_range_equiv b srcStart dstStart 0 hb]
  have hvlen : b.view.length = b.len := view_length_eq b hb
  unfold pureBytesShiftRange
  simp [hvlen, hs, hd, List.take_append_drop]

/--
info: 'ZedVerify.BytesMutUnique.rt_bytes_shift_range_zero_is_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rt_bytes_shift_range_zero_is_id

/-! ## Part 2: `RevBytesWriter` Reverse-Order Single-Pass Protobuf `LEN` vs. Forward Two-Pass -/

def smallInlineCap : Nat := 14

structure RevBytesWriter where
  chunks : List (List UInt8)
  head   : List UInt8
  len    : Nat
  deriving DecidableEq, Repr

def revWriterNew : RevBytesWriter := { chunks := [], head := [], len := 0 }
def revMark (w : RevBytesWriter) : Nat := w.len
def revSince (w : RevBytesWriter) (mark : Nat) : Nat := w.len - mark
def RevBytesWriter.finish (w : RevBytesWriter) : List UInt8 := w.head ++ w.chunks.reverse.flatten
def RevBytesWriter.lenInv (w : RevBytesWriter) : Prop := w.len = w.finish.length

def revPutBytes (w : RevBytesWriter) (bs : List UInt8) : RevBytesWriter :=
  if bs.length == 0 then
    w
  else if w.head.length + bs.length ≤ smallInlineCap then
    { w with head := bs ++ w.head, len := w.len + bs.length }
  else if w.head.length == 0 then
    { chunks := w.chunks ++ [bs], head := [], len := w.len + bs.length }
  else
    { chunks := w.chunks ++ [w.head], head := bs, len := w.len + bs.length }

/-- Structurally recursive Protobuf base-128 unsigned varint encoder (up to 10 bytes for u64). -/
def encodePbVarintFuel : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat (n % 128)]
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat ((n % 128) + 128) :: encodePbVarintFuel fuel (n / 128)

def encodePbVarint (n : Nat) : List UInt8 := encodePbVarintFuel 10 n

def pbLenTag (fieldNum : Nat) : Nat := fieldNum * 8 + 2

def fwdPbLenField (fieldNum : Nat) (payload : List UInt8) : List UInt8 :=
  encodePbVarint (pbLenTag fieldNum) ++ encodePbVarint payload.length ++ payload

def revPutPbLenHead (w : RevBytesWriter) (fieldNum payloadLen : Nat) : RevBytesWriter :=
  revPutBytes (revPutBytes w (encodePbVarint payloadLen)) (encodePbVarint (pbLenTag fieldNum))

def revEmitPbLenField (w : RevBytesWriter) (fieldNum : Nat) (payload : List UInt8) : RevBytesWriter :=
  revPutPbLenHead (revPutBytes w payload) fieldNum (revSince (revPutBytes w payload) (revMark w))

/-- Theorem 14: `revPutBytes` always prepends `bs` to `w.finish` across all 4 coalescing/chunk branches. -/
theorem rev_put_bytes_finish (w : RevBytesWriter) (bs : List UInt8) :
    (revPutBytes w bs).finish = bs ++ w.finish := by
  unfold revPutBytes
  split
  · rename_i h0
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    simp [hnil]
  · split
    · unfold RevBytesWriter.finish
      simp [List.append_assoc]
    · split
      · rename_i hhead0
        have hh : w.head = [] := List.eq_nil_of_length_eq_zero (by simpa using hhead0)
        unfold RevBytesWriter.finish
        simp [hh, List.reverse_append]
      · unfold RevBytesWriter.finish
        simp [List.reverse_append]

/--
info: 'ZedVerify.BytesMutUnique.rev_put_bytes_finish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_put_bytes_finish

/-- Theorem 15: `revPutBytes` preserves `lenInv` and advances `w.len` by exactly `bs.length`. -/
theorem rev_put_bytes_len_inv (w : RevBytesWriter) (bs : List UInt8) (hinv : w.lenInv) :
    (revPutBytes w bs).lenInv ∧ (revPutBytes w bs).len = w.len + bs.length := by
  have hfin := rev_put_bytes_finish w bs
  have hlen_step : (revPutBytes w bs).len = w.len + bs.length := by
    unfold revPutBytes
    split
    · rename_i h0
      have hz : bs.length = 0 := by simpa using h0
      omega
    · split
      · rfl
      · split <;> rfl
  refine ⟨?_, hlen_step⟩
  unfold RevBytesWriter.lenInv at hinv ⊢
  rw [hlen_step, hfin, List.length_append]
  omega

/--
info: 'ZedVerify.BytesMutUnique.rev_put_bytes_len_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_put_bytes_len_inv

/-- Theorem 16: `O(1)` `revSince (revPutBytes w payload) (revMark w)` equals `payload.length` exactly. -/
theorem rev_since_exact (w : RevBytesWriter) (payload : List UInt8) (hinv : w.lenInv) :
    revSince (revPutBytes w payload) (revMark w) = payload.length := by
  have hlen := (rev_put_bytes_len_inv w payload hinv).2
  unfold revSince revMark
  omega

/--
info: 'ZedVerify.BytesMutUnique.rev_since_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_since_exact

/-- Theorem 17: Single-pass `revEmitPbLenField` is bit-exact with forward two-pass `fwdPbLenField` before any suffix `w`. -/
theorem rev_pb_len_field_eq_fwd_two_pass (w : RevBytesWriter) (fieldNum : Nat)
    (payload : List UInt8) (hinv : w.lenInv) :
    (revEmitPbLenField w fieldNum payload).finish = fwdPbLenField fieldNum payload ++ w.finish := by
  unfold revEmitPbLenField revPutPbLenHead fwdPbLenField
  rw [rev_since_exact w payload hinv]
  rw [rev_put_bytes_finish, rev_put_bytes_finish, rev_put_bytes_finish]
  simp [List.append_assoc]

/--
info: 'ZedVerify.BytesMutUnique.rev_pb_len_field_eq_fwd_two_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_pb_len_field_eq_fwd_two_pass

/-- Theorem 18: Starting from `revWriterNew`, single-pass reverse `LEN` emission equals forward two-pass verbatim. -/
theorem rev_pb_len_field_from_empty (fieldNum : Nat) (payload : List UInt8) :
    (revEmitPbLenField revWriterNew fieldNum payload).finish = fwdPbLenField fieldNum payload := by
  have h := rev_pb_len_field_eq_fwd_two_pass revWriterNew fieldNum payload rfl
  simpa [revWriterNew, RevBytesWriter.finish] using h

/--
info: 'ZedVerify.BytesMutUnique.rev_pb_len_field_from_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_pb_len_field_from_empty

/-- Theorem 19: Nested single-pass reverse Protobuf `LEN` submessage is bit-exact with forward two-pass encoding. -/
theorem rev_pb_nested_submessage_eq_fwd_two_pass
    (outerField innerField : Nat) (innerPayload tailBytes : List UInt8) :
    let w1 := revPutBytes revWriterNew tailBytes
    let w2 := revEmitPbLenField w1 innerField innerPayload
    let w3 := revPutPbLenHead w2 outerField (revSince w2 (revMark revWriterNew))
    w3.finish = fwdPbLenField outerField (fwdPbLenField innerField innerPayload ++ tailBytes) := by
  have h1 := rev_put_bytes_len_inv revWriterNew tailBytes rfl
  have h1_fin : (revPutBytes revWriterNew tailBytes).finish = tailBytes := by
    simpa [revWriterNew, RevBytesWriter.finish] using rev_put_bytes_finish revWriterNew tailBytes
  have h2_fin :
      (revEmitPbLenField (revPutBytes revWriterNew tailBytes) innerField innerPayload).finish =
        fwdPbLenField innerField innerPayload ++ tailBytes := by
    rw [rev_pb_len_field_eq_fwd_two_pass _ innerField innerPayload h1.1, h1_fin]
  have h2_inv : (revEmitPbLenField (revPutBytes revWriterNew tailBytes) innerField innerPayload).lenInv := by
    unfold revEmitPbLenField revPutPbLenHead
    have ha := (rev_put_bytes_len_inv (revPutBytes revWriterNew tailBytes) innerPayload h1.1).1
    have hb := (rev_put_bytes_len_inv _ (encodePbVarint (revSince (revPutBytes (revPutBytes revWriterNew tailBytes) innerPayload) (revMark (revPutBytes revWriterNew tailBytes)))) ha).1
    exact (rev_put_bytes_len_inv _ (encodePbVarint (pbLenTag innerField)) hb).1
  have hsince :
      revSince (revEmitPbLenField (revPutBytes revWriterNew tailBytes) innerField innerPayload)
        (revMark revWriterNew) =
      (fwdPbLenField innerField innerPayload ++ tailBytes).length := by
    unfold revSince revMark
    have h0 : revWriterNew.len = 0 := rfl
    rw [h0, Nat.sub_zero, h2_inv, h2_fin]
  dsimp only
  rw [hsince]
  unfold revPutPbLenHead
  rw [rev_put_bytes_finish, rev_put_bytes_finish, h2_fin]
  unfold fwdPbLenField
  simp [List.append_assoc]

/--
info: 'ZedVerify.BytesMutUnique.rev_pb_nested_submessage_eq_fwd_two_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.rev_pb_nested_submessage_eq_fwd_two_pass

/-- Theorem 20: Protobuf varint encoding is always non-empty and encodes values `< 128` in 1 byte. -/
theorem pb_varint_nonempty_and_single_byte (n : Nat) :
    encodePbVarint n ≠ [] ∧ (n < 128 → encodePbVarint n = [UInt8.ofNat n]) := by
  constructor
  · unfold encodePbVarint encodePbVarintFuel
    split <;> simp
  · intro h
    unfold encodePbVarint encodePbVarintFuel
    simp [h]

/--
info: 'ZedVerify.BytesMutUnique.pb_varint_nonempty_and_single_byte' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.pb_varint_nonempty_and_single_byte

/-! ## Part 3: Fail-Closed Negative Controls -/

/-- Theorem 21 (Negative Control 1): Out-of-bounds `BytesSetAt`, `BytesAppendSlice`, and `BytesShiftRange` fail closed. -/
theorem neg_oob_ops_fail_closed :
    let b : MutBytesBuf := { rc := 1, len := 3, cap := 4, storage := [1, 2, 3, 0] }
    rtBytesSetAt b 3 9 = .outOfBounds ∧
    rtBytesAppendSlice b b 2 4 = .outOfBounds ∧
    rtBytesShiftRange b 1 2 2 = .outOfBounds := by
  decide

/--
info: 'ZedVerify.BytesMutUnique.neg_oob_ops_fail_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.neg_oob_ops_fail_closed

/-- Theorem 22 (Negative Control 2): Shared `rc = 2` mutation copies on write and preserves the original snapshot. -/
theorem neg_shared_rc2_preserves_original_snapshot :
    let orig : MutBytesBuf := { rc := 2, len := 3, cap := 4, storage := [10, 20, 30, 0] }
    let mutated := rtBytesPush orig 40
    orig.view = [10, 20, 30] ∧ mutated.view = [10, 20, 30, 40] ∧ mutated.rc = 1 := by
  decide

/--
info: 'ZedVerify.BytesMutUnique.neg_shared_rc2_preserves_original_snapshot' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.neg_shared_rc2_preserves_original_snapshot

/-- Theorem 23 (Negative Control 3): Reversing tag/length emission order breaks Protobuf `LEN` bit-exactness. -/
theorem neg_wrong_rev_order_breaks_pb_len :
    let payload : List UInt8 := [0x41, 0x42, 0x43]
    let w1 := revPutBytes revWriterNew payload
    let wBad := revPutBytes (revPutBytes w1 (encodePbVarint (pbLenTag 1)))
                  (encodePbVarint payload.length)
    wBad.finish ≠ fwdPbLenField 1 payload := by
  decide

/--
info: 'ZedVerify.BytesMutUnique.neg_wrong_rev_order_breaks_pb_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesMutUnique.neg_wrong_rev_order_breaks_pb_len

end ZedVerify.BytesMutUnique
