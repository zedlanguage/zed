/-
  Wave 9 — MLIR C++ Runtime Bounds & Heap-Cap Safety (#106)
  Zero-trust Lean 4 formal soundness proofs (no sorry, no custom axioms).
-/

namespace ZedVerify.MlirRuntimeBoundsCap

/-- Heap-cap allocator state (`used <= cap` invariant). -/
structure HeapCapState where
  used : Nat
  cap  : Nat
  deriving DecidableEq, Repr

/-- `z_alloc` model: refuses negative sizes (`req < 0`) and requests exceeding `cap`. -/
def zAlloc (st : HeapCapState) (req : Int) : Option (Nat × HeapCapState) :=
  if req < 0 then
    none
  else
    let n := req.toNat
    if st.used + n ≤ st.cap then
      some (st.used, { used := st.used + n, cap := st.cap })
    else
      none

/-- Runtime string object (`host_str` / `host_str_ext`): SSO inline or heap-backed bytes. -/
structure HostStr where
  isHeap : Bool
  bytes  : List Nat
  deriving DecidableEq, Repr

/-- Heap bytes charged for `HostStr` (`0` for SSO inline, `bytes.length` for heap). -/
def hostStrHeapSize (s : HostStr) : Nat :=
  if s.isHeap then s.bytes.length else 0

/-- Bounds-checked `host_str_ext` slice: refuses negative `start`/`len` and `start + len > length`. -/
def hostStrExtSlice (s : HostStr) (start len : Int) : Option (List Nat) :=
  if start < 0 ∨ len < 0 then
    none
  else
    let st := start.toNat
    let ln := len.toNat
    if st + ln ≤ s.bytes.length then
      some ((s.bytes.drop st).take ln)
    else
      none

/-- Theorem 1: `zAlloc` always refuses negative allocation sizes (`req < 0`). -/
theorem z_alloc_rejects_negative (st : HeapCapState) (req : Int) (h : req < 0) :
    zAlloc st req = none := by
  simp [zAlloc, h]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.z_alloc_rejects_negative' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.z_alloc_rejects_negative

/-- Theorem 2: `zAlloc` refuses any non-negative request that would exceed `cap`. -/
theorem z_alloc_rejects_over_cap (st : HeapCapState) (req : Int)
    (hnn : 0 ≤ req) (hover : st.cap < st.used + req.toNat) :
    zAlloc st req = none := by
  have h1 : ¬ req < 0 := by omega
  have h2 : ¬ st.used + req.toNat ≤ st.cap := by omega
  simp [zAlloc, h1, h2]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.z_alloc_rejects_over_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.z_alloc_rejects_over_cap

/-- Theorem 3: Any successful `zAlloc` preserves the heap-cap invariant `used <= cap`. -/
theorem z_alloc_preserves_cap_invariant (st st' : HeapCapState) (req : Int) (ptr : Nat)
    (hok : zAlloc st req = some (ptr, st')) :
    st'.used ≤ st'.cap ∧ st'.cap = st.cap := by
  unfold zAlloc at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · cases hok
      exact ⟨‹_›, rfl⟩
    · cases hok

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.z_alloc_preserves_cap_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.z_alloc_preserves_cap_invariant

/-- Theorem 4: Zero-byte `zAlloc` succeeds when `used <= cap` and leaves `used` unchanged. -/
theorem z_alloc_zero_size_preserves_used (st : HeapCapState) (h : st.used ≤ st.cap) :
    zAlloc st 0 = some (st.used, st) := by
  cases st with
  | mk used cap =>
    simp [zAlloc, h]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.z_alloc_zero_size_preserves_used' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.z_alloc_zero_size_preserves_used

/-- Theorem 5: `hostStrHeapSize` returns `bytes.length` for heap strings and `0` for inline SSO. -/
theorem host_str_heap_size_exact (bytes : List Nat) :
    hostStrHeapSize { isHeap := true, bytes := bytes } = bytes.length ∧
    hostStrHeapSize { isHeap := false, bytes := bytes } = 0 :=
  ⟨rfl, rfl⟩

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_heap_size_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_heap_size_exact

/-- Theorem 6: `hostStrExtSlice` always rejects negative `start`. -/
theorem host_str_slice_rejects_neg_start (s : HostStr) (start len : Int) (h : start < 0) :
    hostStrExtSlice s start len = none := by
  simp [hostStrExtSlice, h]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_neg_start' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_neg_start

/-- Theorem 7: `hostStrExtSlice` always rejects negative `len`. -/
theorem host_str_slice_rejects_neg_len (s : HostStr) (start len : Int) (h : len < 0) :
    hostStrExtSlice s start len = none := by
  simp [hostStrExtSlice, h]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_neg_len' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_neg_len

/-- Theorem 8: `hostStrExtSlice` refuses any out-of-bounds window `start + len > bytes.length`. -/
theorem host_str_slice_rejects_oob (s : HostStr) (start len : Int)
    (hs : 0 ≤ start) (hl : 0 ≤ len) (hoob : s.bytes.length < start.toNat + len.toNat) :
    hostStrExtSlice s start len = none := by
  have h1 : ¬ (start < 0 ∨ len < 0) := by omega
  have h2 : ¬ (start.toNat + len.toNat ≤ s.bytes.length) := by omega
  simp [hostStrExtSlice, h1, h2]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_oob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_slice_rejects_oob

/-- Theorem 9: Any successful `hostStrExtSlice` returns exact length `len.toNat <= s.bytes.length`. -/
theorem host_str_slice_in_bounds (s : HostStr) (start len : Int) (out : List Nat)
    (hok : hostStrExtSlice s start len = some out) :
    out.length = len.toNat ∧ out.length ≤ s.bytes.length := by
  unfold hostStrExtSlice at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · rename_i hle
      cases hok
      have hlen : ((s.bytes.drop start.toNat).take len.toNat).length = len.toNat := by
        simp [List.length_take, List.length_drop]
        omega
      exact ⟨hlen, by omega⟩
    · cases hok

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_slice_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_slice_in_bounds

/-- Theorem 10: Valid `hostStrExtSlice` returns the exact `(bytes.drop start).take len` sublist. -/
theorem host_str_slice_valid_eq_sublist (s : HostStr) (st ln : Nat)
    (hle : st + ln ≤ s.bytes.length) :
    hostStrExtSlice s (Int.ofNat st) (Int.ofNat ln) = some ((s.bytes.drop st).take ln) := by
  simp [hostStrExtSlice, hle]

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.host_str_slice_valid_eq_sublist' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.host_str_slice_valid_eq_sublist

/-- Theorem 11 (Negative Control 1): `zAlloc` refuses `-1` even under a 1 GiB heap cap. -/
theorem neg_ctrl_negative_alloc_refused :
    zAlloc { used := 0, cap := 1073741824 } (-1) = none := by
  decide

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.neg_ctrl_negative_alloc_refused' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.neg_ctrl_negative_alloc_refused

/-- Theorem 12 (Negative Control 2): Out-of-bounds `hostStrExtSlice` `(2, 4)` on a 4-byte string is refused. -/
theorem neg_ctrl_oob_host_str_slice_refused :
    hostStrExtSlice { isHeap := true, bytes := [65, 66, 67, 68] } 2 4 = none := by
  decide

/-- info: 'ZedVerify.MlirRuntimeBoundsCap.neg_ctrl_oob_host_str_slice_refused' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MlirRuntimeBoundsCap.neg_ctrl_oob_host_str_slice_refused

end ZedVerify.MlirRuntimeBoundsCap
