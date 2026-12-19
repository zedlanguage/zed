/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  (1) `EventLoop` Multi-Stream Merge: lexicographic `(at, seq)` total chronological
      order uniqueness and invariance under arrival-thread scheduling.
  (2) `port_mock_cap` Capability-Grant Narrowing Monotonicity:
      `narrow(g1, g2) <= g1` and `narrow(g1, g2) <= g2` across FS paths, IPv4 CIDRs,
      TCP/UDP port ranges, process spawn + env grants, and scalar port flags.
  (3) `ZEDRLOG3` Recorded Port-Log Replay Determinism, Fail-Closed Latching,
      and Record/Replay Idempotence.
-/
namespace ZedVerify.PortReplayDeterminism

/-! ## 1. `EventLoop` Multi-Stream Chronological `(at, seq)` Merge -/

structure EventKey where
  atTime : Nat
  seq : Nat
  deriving DecidableEq, Repr

def keyLt (a b : EventKey) : Bool :=
  (a.atTime < b.atTime) || (a.atTime == b.atTime && a.seq < b.seq)

def keyLe (a b : EventKey) : Bool :=
  (a.atTime < b.atTime) || (a.atTime == b.atTime && a.seq <= b.seq)

structure LoopEvent where
  key : EventKey
  tag : Nat
  payload : Nat
  deriving DecidableEq, Repr

theorem keyLe_refl (k : EventKey) : keyLe k k = true := by simp [keyLe]

theorem keyLe_trans {a b c : EventKey}
    (hab : keyLe a b = true) (hbc : keyLe b c = true) : keyLe a c = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem keyLe_total (a b : EventKey) : keyLe a b = true ∨ keyLe b a = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem keyLe_antisymm {a b : EventKey}
    (hab : keyLe a b = true) (hba : keyLe b a = true) : a = b := by
  cases a; cases b
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hba
  congr <;> omega

theorem keyLt_asymm {a b : EventKey}
    (hab : keyLt a b = true) (hba : keyLt b a = true) : False := by
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hba
  omega

theorem keyLt_trans {a b c : EventKey}
    (hab : keyLt a b = true) (hbc : keyLt b c = true) : keyLt a c = true := by
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem keyLt_of_le_ne {a b : EventKey}
    (hle : keyLe a b = true) (hne : a ≠ b) : keyLt a b = true := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  simp only [keyLe, keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  rcases hle with h | ⟨rfl, hle'⟩
  · exact Or.inl h
  · rcases Nat.eq_or_lt_of_le hle' with rfl | hlt
    · exact False.elim (hne rfl)
    · exact Or.inr ⟨rfl, hlt⟩

def mergeTwo : List LoopEvent → List LoopEvent → List LoopEvent
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if keyLe x.key y.key then x :: mergeTwo xs (y :: ys) else y :: mergeTwo (x :: xs) ys

def mergeStreams (streams : List (List LoopEvent)) : List LoopEvent :=
  streams.foldl mergeTwo []

inductive Sorted : List LoopEvent → Prop where
  | nil : Sorted []
  | cons {x : LoopEvent} {xs : List LoopEvent}
      (hle : ∀ y ∈ xs, keyLe x.key y.key = true) (htail : Sorted xs) : Sorted (x :: xs)

inductive StrictlySorted : List LoopEvent → Prop where
  | nil : StrictlySorted []
  | cons {x : LoopEvent} {xs : List LoopEvent}
      (hlt : ∀ y ∈ xs, keyLt x.key y.key = true) (htail : StrictlySorted xs) :
      StrictlySorted (x :: xs)

theorem mergeTwo_mem (xs ys : List LoopEvent) (e : LoopEvent) :
    e ∈ mergeTwo xs ys ↔ e ∈ xs ∨ e ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeTwo]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [mergeTwo]
      | cons y ys ihy =>
          unfold mergeTwo
          split
          · simp only [List.mem_cons, ihx]; constructor
            · rintro (rfl | h | rfl | h)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr h)
            · rintro ((rfl | h) | (rfl | h))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr h))
          · simp only [List.mem_cons, ihy]; constructor
            · rintro (rfl | (rfl | h) | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
            · rintro ((rfl | h) | (rfl | h))
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)

theorem mergeTwo_sorted {xs ys : List LoopEvent}
    (hxs : Sorted xs) (hys : Sorted ys) : Sorted (mergeTwo xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [mergeTwo] using hys
  | cons x xs ihx =>
      induction ys with
      | nil => simpa [mergeTwo] using hxs
      | cons y ys ihy =>
          cases hxs with | cons hx_le hxs_tail =>
          cases hys with | cons hy_le hys_tail =>
          unfold mergeTwo
          split
          · rename_i hxy
            refine Sorted.cons ?_ (ihx hxs_tail (Sorted.cons hy_le hys_tail))
            intro z hz; rw [mergeTwo_mem] at hz
            rcases hz with hzx | hzy
            · exact hx_le z hzx
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact hxy
              · exact keyLe_trans hxy (hy_le z hzy')
          · rename_i hnot
            have hyx : keyLe y.key x.key = true :=
              (keyLe_total x.key y.key).resolve_left hnot
            refine Sorted.cons ?_ (ihy hys_tail)
            intro z hz; rw [mergeTwo_mem] at hz
            rcases hz with hzx | hzy
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact hyx
              · exact keyLe_trans hyx (hx_le z hzx')
            · exact hy_le z hzy

private theorem foldl_mergeTwo_sorted (acc : List LoopEvent) (ss : List (List LoopEvent))
    (hacc : Sorted acc) (hss : ∀ s ∈ ss, Sorted s) : Sorted (ss.foldl mergeTwo acc) := by
  induction ss generalizing acc with
  | nil => exact hacc
  | cons s ss ih =>
      simp only [List.foldl_cons]
      exact ih _ (mergeTwo_sorted hacc (hss s (List.mem_cons_self ..)))
        (fun t ht => hss t (List.mem_cons_of_mem _ ht))

theorem mergeStreams_sorted (ss : List (List LoopEvent)) (hss : ∀ s ∈ ss, Sorted s) :
    Sorted (mergeStreams ss) :=
  foldl_mergeTwo_sorted [] ss Sorted.nil hss

private theorem foldl_mergeTwo_mem (acc : List LoopEvent) (ss : List (List LoopEvent))
    (e : LoopEvent) : e ∈ ss.foldl mergeTwo acc ↔ e ∈ acc ∨ ∃ s ∈ ss, e ∈ s := by
  induction ss generalizing acc with
  | nil => simp
  | cons s ss ih =>
      simp only [List.foldl_cons, ih, mergeTwo_mem]
      constructor
      · rintro ((ha | hs) | ⟨t, ht, het⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨s, List.mem_cons_self .., hs⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, het⟩
      · rintro (ha | ⟨t, ht, het⟩)
        · exact Or.inl (Or.inl ha)
        · rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl (Or.inr het)
          · exact Or.inr ⟨t, ht', het⟩

theorem mergeStreams_mem (ss : List (List LoopEvent)) (e : LoopEvent) :
    e ∈ mergeStreams ss ↔ ∃ s ∈ ss, e ∈ s := by
  simpa [mergeStreams] using foldl_mergeTwo_mem [] ss e

theorem strictlySorted_of_sorted_distinct {xs : List LoopEvent}
    (hs : Sorted xs) (hdist : xs.Pairwise (fun a b => a.key ≠ b.key)) : StrictlySorted xs := by
  induction xs with
  | nil => exact StrictlySorted.nil
  | cons x xs ih =>
      cases hs with | cons hle htail =>
      cases hdist with | cons hne hptail =>
      exact StrictlySorted.cons (fun y hy => keyLt_of_le_ne (hle y hy) (hne y hy))
        (ih htail hptail)

theorem strictlySorted_unique {xs ys : List LoopEvent}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hmem : ∀ e, e ∈ xs ↔ e ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => exact False.elim (List.not_mem_nil ((hmem y).mpr (List.mem_cons_self ..)))
  | cons x xs ih =>
      cases ys with
      | nil => exact False.elim (List.not_mem_nil ((hmem x).mp (List.mem_cons_self ..)))
      | cons y ys =>
          cases hxs with | cons hx_lt hxs_tail =>
          cases hys with | cons hy_lt hys_tail =>
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_self ..)) with h | hx_tail
            · exact h
            · rcases List.mem_cons.mp ((hmem y).mpr (List.mem_cons_self ..)) with h | hy_tail
              · exact h.symm
              · exact False.elim (keyLt_asymm (hx_lt y hy_tail) (hy_lt x hx_tail))
          subst hxy; congr 1
          apply ih hxs_tail hys_tail
          intro e; constructor
          · intro he
            rcases List.mem_cons.mp ((hmem e).mp (List.mem_cons_of_mem _ he)) with rfl | hr
            · exact False.elim (keyLt_asymm (hx_lt e he) (hx_lt e he))
            · exact hr
          · intro he
            rcases List.mem_cons.mp ((hmem e).mpr (List.mem_cons_of_mem _ he)) with rfl | hr
            · exact False.elim (keyLt_asymm (hy_lt e he) (hy_lt e he))
            · exact hr

theorem mergeStreams_schedule_invariant {ss1 ss2 : List (List LoopEvent)}
    (hs1 : ∀ s ∈ ss1, Sorted s) (hs2 : ∀ s ∈ ss2, Sorted s)
    (hd1 : (mergeStreams ss1).Pairwise (fun a b => a.key ≠ b.key))
    (hd2 : (mergeStreams ss2).Pairwise (fun a b => a.key ≠ b.key))
    (hsame : ∀ e, (∃ s ∈ ss1, e ∈ s) ↔ (∃ s ∈ ss2, e ∈ s)) :
    mergeStreams ss1 = mergeStreams ss2 :=
  strictlySorted_unique
    (strictlySorted_of_sorted_distinct (mergeStreams_sorted ss1 hs1) hd1)
    (strictlySorted_of_sorted_distinct (mergeStreams_sorted ss2 hs2) hd2)
    (fun e => by rw [mergeStreams_mem, mergeStreams_mem]; exact hsame e)

/-! ## 2. `port_mock_cap` Capability-Grant Narrowing Monotonicity -/

def isPrefix : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

theorem isPrefix_trans {a b c : List Nat}
    (hab : isPrefix a b = true) (hbc : isPrefix b c = true) : isPrefix a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
      cases b with
      | nil => simp [isPrefix] at hab
      | cons y ys =>
          cases c with
          | nil => simp [isPrefix] at hbc
          | cons z zs =>
              simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
              exact ⟨hab.1.trans hbc.1, ih hab.2 hbc.2⟩

def fsAllows (grants : List (List Nat)) (target : List Nat) : Bool :=
  grants.any (fun g => isPrefix g target)

def narrowFs (a b : List (List Nat)) : List (List Nat) :=
  a.filter (fun p => fsAllows b p) ++ b.filter (fun q => fsAllows a q)

theorem narrowFs_monotone_left (a b : List (List Nat)) (t : List Nat)
    (h : fsAllows (narrowFs a b) t = true) : fsAllows a t = true := by
  simp only [fsAllows, narrowFs, List.any_eq_true, List.mem_append, List.mem_filter] at h ⊢
  rcases h with ⟨g, (⟨hga, _⟩ | ⟨_, hgb⟩), hgt⟩
  · exact ⟨g, hga, hgt⟩
  · rcases hgb with ⟨p, hpa, hpg⟩; exact ⟨p, hpa, isPrefix_trans hpg hgt⟩

theorem narrowFs_monotone_right (a b : List (List Nat)) (t : List Nat)
    (h : fsAllows (narrowFs a b) t = true) : fsAllows b t = true := by
  simp only [fsAllows, narrowFs, List.any_eq_true, List.mem_append, List.mem_filter] at h ⊢
  rcases h with ⟨g, (⟨_, hgb⟩ | ⟨hgb, _⟩), hgt⟩
  · rcases hgb with ⟨p, hpb, hpg⟩; exact ⟨p, hpb, isPrefix_trans hpg hgt⟩
  · exact ⟨g, hgb, hgt⟩

structure PortRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def PortRange.contains (r : PortRange) (p : Nat) : Bool := (r.lo <= p) && (p <= r.hi)

def PortRange.narrow (a b : PortRange) : Option PortRange :=
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  if lo <= hi then some ⟨lo, hi⟩ else none

theorem portRange_narrow_exact (a b : PortRange) (p : Nat) :
    (∃ r, PortRange.narrow a b = some r ∧ r.contains p = true) ↔
      (a.contains p = true ∧ b.contains p = true) := by
  simp only [PortRange.narrow, PortRange.contains, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, h, hp⟩; split at h
    · cases h; dsimp only at hp; omega
    · cases h
  · rintro ⟨ha, hb⟩
    refine ⟨⟨max a.lo b.lo, min a.hi b.hi⟩, ?_, ?_⟩
    · have hle : max a.lo b.lo <= min a.hi b.hi := by omega
      simp [hle]
    · dsimp only; omega

structure Cidr4 where
  net : Nat
  prefixLen : Nat
  deriving DecidableEq, Repr

def Cidr4.matches (c : Cidr4) (ip : Nat) : Bool :=
  (c.prefixLen <= 32) && (ip / (2 ^ (32 - c.prefixLen)) == c.net / (2 ^ (32 - c.prefixLen)))

def Cidr4.narrow (a b : Cidr4) : Option Cidr4 :=
  if a.prefixLen <= 32 && b.prefixLen <= 32 then
    if a.prefixLen <= b.prefixLen then (if a.matches b.net then some b else none)
    else (if b.matches a.net then some a else none)
  else none

private theorem div_pow2_coarsen {x y k1 k2 : Nat} (hk : k1 <= k2)
    (heq : x / (2 ^ k1) = y / (2 ^ k1)) : x / (2 ^ k2) = y / (2 ^ k2) := by
  have hsplit : 2 ^ k2 = 2 ^ k1 * 2 ^ (k2 - k1) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]

theorem cidr4_narrow_monotone {a b r : Cidr4} {ip : Nat}
    (hn : Cidr4.narrow a b = some r) (hm : r.matches ip = true) :
    a.matches ip = true ∧ b.matches ip = true := by
  unfold Cidr4.narrow at hn; split at hn
  · rename_i hvalid; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    split at hn
    · split at hn
      · rename_i ham; cases hn
        simp only [Cidr4.matches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ham hm ⊢
        exact ⟨⟨hvalid.1, (div_pow2_coarsen (by omega) hm.2).trans ham.2⟩, hm⟩
      · cases hn
    · split at hn
      · rename_i hbm; cases hn
        simp only [Cidr4.matches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbm hm ⊢
        exact ⟨hm, ⟨hvalid.2, (div_pow2_coarsen (by omega) hm.2).trans hbm.2⟩⟩
      · cases hn
  · cases hn

structure NetGrant where
  cidr : Cidr4
  ports : PortRange
  deriving DecidableEq, Repr

def NetGrant.allows (g : NetGrant) (ip port : Nat) : Bool :=
  g.cidr.matches ip && g.ports.contains port

def NetGrant.narrow (a b : NetGrant) : Option NetGrant :=
  match Cidr4.narrow a.cidr b.cidr, PortRange.narrow a.ports b.ports with
  | some c, some p => some ⟨c, p⟩
  | _, _ => none

def netAllows (gs : List NetGrant) (ip port : Nat) : Bool :=
  gs.any (fun g => g.allows ip port)

def narrowNet (a b : List NetGrant) : List NetGrant :=
  a.flatMap (fun ga => b.filterMap (fun gb => NetGrant.narrow ga gb))

theorem narrowNet_monotone (a b : List NetGrant) (ip port : Nat)
    (h : netAllows (narrowNet a b) ip port = true) :
    netAllows a ip port = true ∧ netAllows b ip port = true := by
  simp only [netAllows, narrowNet, List.any_eq_true, List.mem_flatMap, List.mem_filterMap] at h ⊢
  rcases h with ⟨g, ⟨ga, hga, gb, hgb, hng⟩, hall⟩
  unfold NetGrant.narrow at hng
  cases hc : Cidr4.narrow ga.cidr gb.cidr with
  | none => simp [hc] at hng
  | some c =>
      cases hp : PortRange.narrow ga.ports gb.ports with
      | none => simp [hc, hp] at hng
      | some p =>
          simp [hc, hp] at hng; subst hng
          simp only [NetGrant.allows, Bool.and_eq_true] at hall ⊢
          have hcm := cidr4_narrow_monotone hc hall.1
          have hpm := (portRange_narrow_exact ga.ports gb.ports port).mp ⟨p, hp, hall.2⟩
          exact ⟨⟨ga, hga, hcm.1, hpm.1⟩, ⟨gb, hgb, hcm.2, hpm.2⟩⟩

structure ProcGrant where
  exe : Nat
  envKeys : List Nat
  deriving DecidableEq, Repr

def ProcGrant.allows (g : ProcGrant) (exe : Nat) (reqEnv : List Nat) : Bool :=
  (g.exe == exe) && reqEnv.all (fun k => g.envKeys.contains k)

def ProcGrant.narrow (a b : ProcGrant) : Option ProcGrant :=
  if a.exe == b.exe then some ⟨a.exe, a.envKeys.filter (fun k => b.envKeys.contains k)⟩ else none

def procAllows (gs : List ProcGrant) (exe : Nat) (reqEnv : List Nat) : Bool :=
  gs.any (fun g => g.allows exe reqEnv)

def narrowProc (a b : List ProcGrant) : List ProcGrant :=
  a.flatMap (fun ga => b.filterMap (fun gb => ProcGrant.narrow ga gb))

theorem narrowProc_monotone (a b : List ProcGrant) (exe : Nat) (reqEnv : List Nat)
    (h : procAllows (narrowProc a b) exe reqEnv = true) :
    procAllows a exe reqEnv = true ∧ procAllows b exe reqEnv = true := by
  simp only [procAllows, narrowProc, List.any_eq_true, List.mem_flatMap, List.mem_filterMap] at h ⊢
  rcases h with ⟨g, ⟨ga, hga, gb, hgb, hng⟩, hall⟩
  unfold ProcGrant.narrow at hng
  split at hng
  · rename_i hexe; cases hng
    simp only [ProcGrant.allows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.contains_iff_mem, List.mem_filter] at hall hexe ⊢
    exact ⟨⟨ga, hga, hall.1, fun k hk => (hall.2 k hk).1⟩,
           ⟨gb, hgb, hexe.symm.trans hall.1, fun k hk => (hall.2 k hk).2⟩⟩
  · cases hng

structure PortCaps where
  stdin : Bool
  stdout : Bool
  stderr : Bool
  clock : Bool
  log : Bool
  pmu : Bool
  signal : Bool
  readPaths : List (List Nat)
  writePaths : List (List Nat)
  netConnect : List NetGrant
  netListen : List NetGrant
  procSpawn : List ProcGrant
  envVars : List Nat

def narrowCaps (a b : PortCaps) : PortCaps :=
  ⟨a.stdin && b.stdin, a.stdout && b.stdout, a.stderr && b.stderr,
   a.clock && b.clock, a.log && b.log, a.pmu && b.pmu, a.signal && b.signal,
   narrowFs a.readPaths b.readPaths, narrowFs a.writePaths b.writePaths,
   narrowNet a.netConnect b.netConnect, narrowNet a.netListen b.netListen,
   narrowProc a.procSpawn b.procSpawn, a.envVars.filter (fun k => b.envVars.contains k)⟩

structure CapsLe (a b : PortCaps) : Prop where
  stdin_le : a.stdin = true → b.stdin = true
  stdout_le : a.stdout = true → b.stdout = true
  stderr_le : a.stderr = true → b.stderr = true
  clock_le : a.clock = true → b.clock = true
  log_le : a.log = true → b.log = true
  pmu_le : a.pmu = true → b.pmu = true
  signal_le : a.signal = true → b.signal = true
  read_le : ∀ p, fsAllows a.readPaths p = true → fsAllows b.readPaths p = true
  write_le : ∀ p, fsAllows a.writePaths p = true → fsAllows b.writePaths p = true
  connect_le : ∀ ip port, netAllows a.netConnect ip port = true → netAllows b.netConnect ip port = true
  listen_le : ∀ ip port, netAllows a.netListen ip port = true → netAllows b.netListen ip port = true
  proc_le : ∀ exe env, procAllows a.procSpawn exe env = true → procAllows b.procSpawn exe env = true
  env_le : ∀ k, a.envVars.contains k = true → b.envVars.contains k = true

theorem capsLe_trans {a b c : PortCaps} (hab : CapsLe a b) (hbc : CapsLe b c) : CapsLe a c :=
  ⟨fun h => hbc.stdin_le (hab.stdin_le h), fun h => hbc.stdout_le (hab.stdout_le h),
   fun h => hbc.stderr_le (hab.stderr_le h), fun h => hbc.clock_le (hab.clock_le h),
   fun h => hbc.log_le (hab.log_le h), fun h => hbc.pmu_le (hab.pmu_le h),
   fun h => hbc.signal_le (hab.signal_le h), fun p h => hbc.read_le p (hab.read_le p h),
   fun p h => hbc.write_le p (hab.write_le p h),
   fun ip pt h => hbc.connect_le ip pt (hab.connect_le ip pt h),
   fun ip pt h => hbc.listen_le ip pt (hab.listen_le ip pt h),
   fun e env h => hbc.proc_le e env (hab.proc_le e env h),
   fun k h => hbc.env_le k (hab.env_le k h)⟩

theorem narrowCaps_le_left (g1 g2 : PortCaps) : CapsLe (narrowCaps g1 g2) g1 :=
  ⟨fun h => (Bool.and_eq_true _ _ |>.mp h).1, fun h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun h => (Bool.and_eq_true _ _ |>.mp h).1, fun h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun h => (Bool.and_eq_true _ _ |>.mp h).1, fun h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun p h => narrowFs_monotone_left g1.readPaths g2.readPaths p h,
   fun p h => narrowFs_monotone_left g1.writePaths g2.writePaths p h,
   fun ip pt h => (narrowNet_monotone g1.netConnect g2.netConnect ip pt h).1,
   fun ip pt h => (narrowNet_monotone g1.netListen g2.netListen ip pt h).1,
   fun e env h => (narrowProc_monotone g1.procSpawn g2.procSpawn e env h).1,
   fun k h => by simp only [narrowCaps, List.contains_iff_mem, List.mem_filter] at h ⊢; exact h.1⟩

theorem narrowCaps_le_right (g1 g2 : PortCaps) : CapsLe (narrowCaps g1 g2) g2 :=
  ⟨fun h => (Bool.and_eq_true _ _ |>.mp h).2, fun h => (Bool.and_eq_true _ _ |>.mp h).2,
   fun h => (Bool.and_eq_true _ _ |>.mp h).2, fun h => (Bool.and_eq_true _ _ |>.mp h).2,
   fun h => (Bool.and_eq_true _ _ |>.mp h).2, fun h => (Bool.and_eq_true _ _ |>.mp h).2,
   fun h => (Bool.and_eq_true _ _ |>.mp h).2,
   fun p h => narrowFs_monotone_right g1.readPaths g2.readPaths p h,
   fun p h => narrowFs_monotone_right g1.writePaths g2.writePaths p h,
   fun ip pt h => (narrowNet_monotone g1.netConnect g2.netConnect ip pt h).2,
   fun ip pt h => (narrowNet_monotone g1.netListen g2.netListen ip pt h).2,
   fun e env h => (narrowProc_monotone g1.procSpawn g2.procSpawn e env h).2,
   fun k h => by simp only [narrowCaps, List.contains_iff_mem, List.mem_filter] at h ⊢; exact h.2⟩

theorem neg_narrowCaps_blocks_escalation :
    let parent : PortCaps :=
      ⟨true, true, false, true, true, false, false, [[1, 2]], [],
       [⟨⟨0x7F000001, 32⟩, ⟨8080, 8090⟩⟩], [], [⟨10, [1]⟩], [1]⟩
    let broad : PortCaps :=
      ⟨true, true, true, true, true, true, true, [[]], [[]],
       [⟨⟨0, 0⟩, ⟨0, 65535⟩⟩], [⟨⟨0, 0⟩, ⟨0, 65535⟩⟩], [⟨10, [1, 2]⟩, ⟨99, [1]⟩], [1, 2]⟩
    let child := narrowCaps parent broad
    fsAllows child.readPaths [9] = false ∧ netAllows child.netConnect 0x7F000001 22 = false ∧
    procAllows child.procSpawn 99 [1] = false ∧ child.pmu = false := by decide

/-! ## 3. `ZEDRLOG3` Recorded Port-Log Replay Determinism & Idempotence -/

structure LogEntry where
  stamp : EventKey
  tag : Nat
  digest : Nat
  resultVal : Nat
  deriving DecidableEq, Repr

structure ReplayState where
  lastStamp : Option EventKey
  reRecordedRev : List LogEntry
  mismatched : Bool
  deriving DecidableEq, Repr

def ReplayState.init : ReplayState := ⟨none, [], false⟩

def stampMonotonic (prev : Option EventKey) (cur : EventKey) : Bool :=
  match prev with | none => true | some p => keyLt p cur

def replayStep (st : ReplayState) (entry : LogEntry) (qTag qDigest : Nat) : ReplayState :=
  if st.mismatched then st
  else if stampMonotonic st.lastStamp entry.stamp && entry.tag == qTag && entry.digest == qDigest then
    ⟨some entry.stamp, entry :: st.reRecordedRev, false⟩
  else ⟨st.lastStamp, st.reRecordedRev, true⟩

def replayRun (st : ReplayState) : List LogEntry → List (Nat × Nat) → ReplayState
  | [], [] => st
  | e :: es, (t, d) :: qs => replayRun (replayStep st e t d) es qs
  | _, _ => ⟨st.lastStamp, st.reRecordedRev, true⟩

def extractQueries (log : List LogEntry) : List (Nat × Nat) :=
  log.map (fun e => (e.tag, e.digest))

def reRecordLog (log : List LogEntry) : Option (List LogEntry) :=
  let st := replayRun ReplayState.init log (extractQueries log)
  if st.mismatched then none else some st.reRecordedRev.reverse

def logStampsStrict (prev : Option EventKey) : List LogEntry → Bool
  | [] => true
  | e :: es => stampMonotonic prev e.stamp && logStampsStrict (some e.stamp) es

theorem replay_latch_sticky (st : ReplayState) (es : List LogEntry) (qs : List (Nat × Nat))
    (hm : st.mismatched = true) : (replayRun st es qs).mismatched = true := by
  induction es generalizing st qs with
  | nil => cases qs <;> simp [replayRun, hm]
  | cons e es ih =>
      cases qs with
      | nil => simp [replayRun]
      | cons q qs => simp only [replayRun, replayStep, hm, ↓reduceIte]; exact ih st qs hm

private theorem replayRun_self_exact (prev : Option EventKey) (acc : List LogEntry)
    (log : List LogEntry) (hstrict : logStampsStrict prev log = true) :
    ∃ last, replayRun ⟨prev, acc, false⟩ log (extractQueries log) =
      ⟨last, log.reverse ++ acc, false⟩ := by
  induction log generalizing prev acc with
  | nil => exact ⟨prev, by simp [replayRun, extractQueries]⟩
  | cons e es ih =>
      simp only [logStampsStrict, Bool.and_eq_true] at hstrict
      have hq : extractQueries (e :: es) = (e.tag, e.digest) :: extractQueries es := rfl
      rw [hq]
      simp only [replayRun, replayStep, Bool.false_eq_true, ↓reduceIte, hstrict.1,
        beq_self_eq_true, Bool.and_self]
      rcases ih (some e.stamp) (e :: acc) hstrict.2 with ⟨last, hrec⟩
      exact ⟨last, by rw [hrec]; simp [List.reverse_cons, List.append_assoc]⟩

theorem zedrlog3_replay_reRecord_exact (log : List LogEntry)
    (hstrict : logStampsStrict none log = true) : reRecordLog log = some log := by
  unfold reRecordLog ReplayState.init
  rcases replayRun_self_exact none [] log hstrict with ⟨last, hrec⟩
  rw [hrec]; simp

theorem zedrlog3_replay_idempotent (log : List LogEntry)
    (hstrict : logStampsStrict none log = true) :
    (reRecordLog log).bind reRecordLog = reRecordLog log := by
  rw [zedrlog3_replay_reRecord_exact log hstrict]
  exact zedrlog3_replay_reRecord_exact log hstrict

theorem zedrlog3_replay_deterministic (log : List LogEntry)
    (hstrict : logStampsStrict none log = true) :
    ∀ log', reRecordLog log = some log' →
      replayRun ReplayState.init log' (extractQueries log') =
        replayRun ReplayState.init log (extractQueries log) := by
  intro log' hrec
  rw [zedrlog3_replay_reRecord_exact log hstrict] at hrec
  cases hrec; rfl

theorem neg_zedrlog3_tamper_and_regression_rejected :
    let e1 : LogEntry := ⟨⟨2, 1⟩, 12, 0xABCD, 42⟩
    let e2_reg : LogEntry := ⟨⟨2, 1⟩, 13, 0x1234, 7⟩
    let e2_ok : LogEntry := ⟨⟨2, 2⟩, 13, 0x1234, 7⟩
    reRecordLog [e1, e2_reg] = none ∧
    (replayRun ReplayState.init [e1, e2_ok] [(12, 0xABCD), (13, 0x1235)]).mismatched = true := by
  decide

/-! ## 4. Zero-Trust Axiom Guards (`#print axioms` on every theorem) -/

/-- info: 'ZedVerify.PortReplayDeterminism.keyLe_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLe_refl
/-- info: 'ZedVerify.PortReplayDeterminism.keyLe_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLe_trans
/-- info: 'ZedVerify.PortReplayDeterminism.keyLe_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLe_total
/-- info: 'ZedVerify.PortReplayDeterminism.keyLe_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLe_antisymm
/-- info: 'ZedVerify.PortReplayDeterminism.keyLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLt_asymm
/-- info: 'ZedVerify.PortReplayDeterminism.keyLt_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLt_trans
/-- info: 'ZedVerify.PortReplayDeterminism.keyLt_of_le_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.keyLt_of_le_ne
/-- info: 'ZedVerify.PortReplayDeterminism.mergeTwo_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.mergeTwo_mem
/-- info: 'ZedVerify.PortReplayDeterminism.mergeTwo_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.mergeTwo_sorted
/-- info: 'ZedVerify.PortReplayDeterminism.mergeStreams_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.mergeStreams_sorted
/-- info: 'ZedVerify.PortReplayDeterminism.mergeStreams_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.mergeStreams_mem
/--
info: 'ZedVerify.PortReplayDeterminism.strictlySorted_of_sorted_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.strictlySorted_of_sorted_distinct
/-- info: 'ZedVerify.PortReplayDeterminism.strictlySorted_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.strictlySorted_unique
/--
info: 'ZedVerify.PortReplayDeterminism.mergeStreams_schedule_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.mergeStreams_schedule_invariant
/-- info: 'ZedVerify.PortReplayDeterminism.isPrefix_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.isPrefix_trans
/-- info: 'ZedVerify.PortReplayDeterminism.narrowFs_monotone_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowFs_monotone_left
/-- info: 'ZedVerify.PortReplayDeterminism.narrowFs_monotone_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowFs_monotone_right
/-- info: 'ZedVerify.PortReplayDeterminism.portRange_narrow_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.portRange_narrow_exact
/-- info: 'ZedVerify.PortReplayDeterminism.cidr4_narrow_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.cidr4_narrow_monotone
/-- info: 'ZedVerify.PortReplayDeterminism.narrowNet_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowNet_monotone
/-- info: 'ZedVerify.PortReplayDeterminism.narrowProc_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowProc_monotone
/-- info: 'ZedVerify.PortReplayDeterminism.capsLe_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.capsLe_trans
/-- info: 'ZedVerify.PortReplayDeterminism.narrowCaps_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowCaps_le_left
/-- info: 'ZedVerify.PortReplayDeterminism.narrowCaps_le_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.narrowCaps_le_right
/-- info: 'ZedVerify.PortReplayDeterminism.neg_narrowCaps_blocks_escalation' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.neg_narrowCaps_blocks_escalation
/-- info: 'ZedVerify.PortReplayDeterminism.replay_latch_sticky' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.replay_latch_sticky
/--
info: 'ZedVerify.PortReplayDeterminism.zedrlog3_replay_reRecord_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.zedrlog3_replay_reRecord_exact
/-- info: 'ZedVerify.PortReplayDeterminism.zedrlog3_replay_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.zedrlog3_replay_idempotent
/--
info: 'ZedVerify.PortReplayDeterminism.zedrlog3_replay_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.zedrlog3_replay_deterministic
/-- info: 'ZedVerify.PortReplayDeterminism.neg_zedrlog3_tamper_and_regression_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PortReplayDeterminism.neg_zedrlog3_tamper_and_regression_rejected

end ZedVerify.PortReplayDeterminism
