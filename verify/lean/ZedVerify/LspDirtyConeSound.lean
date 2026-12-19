/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  Incremental Workspace Compilation & LSP Dirty-Cone Invalidation Soundness
  (`crates/zed-driver/src/incremental_session*.rs`, `crates/zed-driver/src/dirty_cone*`):
  (1) Reverse-reachability dirty cone `dirtyCone(G, S)` soundness, completeness,
      monotonicity, union distributivity, and rank-enforced DAG acyclicity.
  (2) Cache-key determinism and cold-rebuild equivalence: every module outside
      `dirtyCone(G, S)` has bit-identical transitive inputs, cache keys, and
      cached check/elaboration outputs to a full cold rebuild.
  (3) Early-cutoff soundness (full, partial/selective, and per-symbol query):
      when an edited module's canonical export signature digest (or queried
      symbol fingerprints) is unchanged, downstream dependents retain valid
      cache entries with bit-identical results.
  (4) Fail-closed negative controls: dependency cycles, self-edges,
      under-invalidation staleness, and unsafe cutoff rejection.
-/
namespace ZedVerify.LspDirtyConeSound

abbrev ModuleId := Nat

/-! ## 1. Dependency Graph, Topological `VersionRank`, and `dirtyCone(G, S)` -/

/-- Workspace module dependency graph with direct upstream dependencies `deps m`
    and topological `VersionRank` depth `rank m`. -/
structure DepGraph where
  deps : ModuleId → List ModuleId
  rank : ModuleId → Nat

/-- Strict topological rank precedence: every upstream dependency has strictly
    smaller rank (`VersionRank` invariant enforced by `DirtyConeGraph`). -/
def RankValid (G : DepGraph) : Prop :=
  ∀ m u, u ∈ G.deps m → G.rank u < G.rank m

/-- Reflexive-transitive dependency relation: `DependsOn G m s` holds when
    module `m` transitively depends on module `s` (reverse-reachability from `s`). -/
inductive DependsOn (G : DepGraph) : ModuleId → ModuleId → Prop where
  | refl (m : ModuleId) : DependsOn G m m
  | step {m u s : ModuleId} (hdep : u ∈ G.deps m) (hreach : DependsOn G u s) :
      DependsOn G m s

theorem dependsOn_trans {G : DepGraph} {a b c : ModuleId}
    (hab : DependsOn G a b) (hbc : DependsOn G b c) : DependsOn G a c := by
  induction hab with
  | refl _ => exact hbc
  | step hdep _ ih => exact DependsOn.step hdep (ih hbc)

theorem dependsOn_rank_le {G : DepGraph} (hval : RankValid G) {m s : ModuleId}
    (h : DependsOn G m s) : G.rank s ≤ G.rank m := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hdep _ ih =>
      have hlt := hval _ _ hdep
      exact Nat.le_trans ih (Nat.le_of_lt hlt)

theorem dependsOn_acyclic {G : DepGraph} (hval : RankValid G) {m u : ModuleId}
    (hdep : u ∈ G.deps m) (hback : DependsOn G u m) : False := by
  have hlt := hval m u hdep
  have hle := dependsOn_rank_le hval hback
  omega

theorem dependsOn_antisymm {G : DepGraph} (hval : RankValid G) {m u : ModuleId}
    (hmu : DependsOn G m u) (hum : DependsOn G u m) : m = u := by
  cases hmu with
  | refl _ => rfl
  | step hdep hreach =>
      exact False.elim (dependsOn_acyclic hval hdep (dependsOn_trans hreach hum))

/-- Specification of the reverse-reachability dirty cone of edited set `S`. -/
def dirtyConeSpec (G : DepGraph) (S : ModuleId → Bool) (m : ModuleId) : Prop :=
  ∃ s, S s = true ∧ DependsOn G m s

/-- Fuel-bounded executable reverse-reachability check. -/
def dirtyConeFuel (G : DepGraph) (S : ModuleId → Bool) : Nat → ModuleId → Bool
  | 0, m => S m
  | k + 1, m => S m || (G.deps m).any (dirtyConeFuel G S k)

/-- Executable dirty-cone membership `dirtyCone(G, S)` using `G.rank m` as exact fuel. -/
def dirtyCone (G : DepGraph) (S : ModuleId → Bool) (m : ModuleId) : Bool :=
  dirtyConeFuel G S (G.rank m) m

theorem dirtyConeFuel_mono (G : DepGraph) (S : ModuleId → Bool) :
    ∀ {k1 k2 : Nat}, k1 ≤ k2 → ∀ (m : ModuleId),
      dirtyConeFuel G S k1 m = true → dirtyConeFuel G S k2 m = true := by
  intro k1
  induction k1 with
  | zero =>
      intro k2 _ m h
      cases k2 with
      | zero => exact h
      | succ k2' =>
          simp only [dirtyConeFuel, Bool.or_eq_true] at h ⊢
          exact Or.inl h
  | succ k1' ih =>
      intro k2 hle m h
      cases k2 with
      | zero => omega
      | succ k2' =>
          have hle' : k1' ≤ k2' := Nat.le_of_succ_le_succ hle
          simp only [dirtyConeFuel, Bool.or_eq_true, List.any_eq_true] at h ⊢
          rcases h with hs | ⟨u, hu, hdu⟩
          · exact Or.inl hs
          · exact Or.inr ⟨u, hu, ih hle' u hdu⟩

theorem dirtyConeFuel_sound (G : DepGraph) (S : ModuleId → Bool) :
    ∀ (k : Nat) (m : ModuleId), dirtyConeFuel G S k m = true → dirtyConeSpec G S m := by
  intro k
  induction k with
  | zero =>
      intro m h
      exact ⟨m, h, DependsOn.refl m⟩
  | succ k' ih =>
      intro m h
      simp only [dirtyConeFuel, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with hs | ⟨u, hu, hdu⟩
      · exact ⟨m, hs, DependsOn.refl m⟩
      · rcases ih u hdu with ⟨s, hs, hreach⟩
        exact ⟨s, hs, DependsOn.step hu hreach⟩

theorem dirtyConeFuel_complete_of_rank {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {m s : ModuleId}
    (hreach : DependsOn G m s) (hs : S s = true) :
    ∀ k, G.rank m ≤ k → dirtyConeFuel G S k m = true := by
  induction hreach with
  | refl m =>
      intro k _
      cases k with
      | zero => exact hs
      | succ k' => simp [dirtyConeFuel, hs]
  | @step m' u' _ hdep _ ih =>
      intro k hk
      have hlt := hval m' u' hdep
      cases k with
      | zero => omega
      | succ k' =>
          have hle' : G.rank u' ≤ k' := by omega
          simp only [dirtyConeFuel, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨u', hdep, ih hs k' hle'⟩

theorem dirtyCone_iff_spec {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) (m : ModuleId) :
    dirtyCone G S m = true ↔ dirtyConeSpec G S m := by
  constructor
  · exact dirtyConeFuel_sound G S (G.rank m) m
  · rintro ⟨s, hs, hreach⟩
    exact dirtyConeFuel_complete_of_rank hval S hreach hs (G.rank m) (Nat.le_refl _)

theorem dirtyCone_contains_edited (G : DepGraph) (S : ModuleId → Bool) {s : ModuleId}
    (hs : S s = true) : dirtyCone G S s = true := by
  unfold dirtyCone
  cases G.rank s with
  | zero => exact hs
  | succ k => simp [dirtyConeFuel, hs]

theorem dirtyCone_closed_downstream {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {m u : ModuleId}
    (hdep : u ∈ G.deps m) (hu : dirtyCone G S u = true) :
    dirtyCone G S m = true := by
  rw [dirtyCone_iff_spec hval] at hu ⊢
  rcases hu with ⟨s, hs, hreach⟩
  exact ⟨s, hs, DependsOn.step hdep hreach⟩

theorem dirtyCone_monotone_edits {G : DepGraph} (hval : RankValid G)
    {S1 S2 : ModuleId → Bool} (hsub : ∀ x, S1 x = true → S2 x = true) (m : ModuleId)
    (h : dirtyCone G S1 m = true) : dirtyCone G S2 m = true := by
  rw [dirtyCone_iff_spec hval] at h ⊢
  rcases h with ⟨s, hs, hreach⟩
  exact ⟨s, hsub s hs, hreach⟩

theorem dirtyCone_union {G : DepGraph} (hval : RankValid G)
    (S1 S2 : ModuleId → Bool) (m : ModuleId) :
    dirtyCone G (fun x => S1 x || S2 x) m = (dirtyCone G S1 m || dirtyCone G S2 m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, dirtyCone_iff_spec hval, dirtyConeSpec]
  constructor
  · rintro ⟨s, hs, hreach⟩
    rcases hs with hs1 | hs2
    · exact Or.inl ⟨s, hs1, hreach⟩
    · exact Or.inr ⟨s, hs2, hreach⟩
  · rintro (⟨s, hs1, hreach⟩ | ⟨s, hs2, hreach⟩)
    · exact ⟨s, Or.inl hs1, hreach⟩
    · exact ⟨s, Or.inr hs2, hreach⟩

theorem dirtyCone_empty (G : DepGraph) (m : ModuleId) :
    dirtyCone G (fun _ => false) m = false := by
  cases h : dirtyCone G (fun _ => false) m with
  | false => rfl
  | true =>
      rcases dirtyConeFuel_sound G (fun _ => false) (G.rank m) m h with ⟨_, hs, _⟩
      cases hs

theorem outside_dirtyCone_deps_outside {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {m : ModuleId} (hout : dirtyCone G S m = false) :
    S m = false ∧ ∀ u ∈ G.deps m, dirtyCone G S u = false := by
  constructor
  · cases hsm : S m with
    | false => rfl
    | true =>
        have hd := dirtyCone_contains_edited G S hsm
        rw [hout] at hd
        cases hd
  · intro u hu
    cases hdu : dirtyCone G S u with
    | false => rfl
    | true =>
        have hd := dirtyCone_closed_downstream hval S hu hdu
        rw [hout] at hd
        cases hd

theorem outside_dirtyCone_no_edited_ancestor {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {m : ModuleId} (hout : dirtyCone G S m = false)
    {s : ModuleId} (hreach : DependsOn G m s) : S s = false := by
  cases hss : S s with
  | false => rfl
  | true =>
      have hd : dirtyCone G S m = true :=
        (dirtyCone_iff_spec hval S m).mpr ⟨s, hss, hreach⟩
      rw [hout] at hd
      cases hd

/-! ## 2. Cache-Key Determinism & Cold-Rebuild Equivalence Outside `dirtyCone(G, S)` -/

/-- Deterministic compiler semantics for a workspace:
    - `exportFn src depExports` produces the canonical export signature digest,
    - `elabFn src depExports` produces the canonical check/elaboration artifact,
    - `cacheKeyFn src depExports` produces the content-addressed cache key. -/
structure CompilerSem where
  exportFn : Nat → List Nat → Nat
  elabFn : Nat → List Nat → Nat
  cacheKeyFn : Nat → List Nat → Nat

/-- Fuel-bounded cold export digest evaluation. -/
def coldExportFuel (sem : CompilerSem) (G : DepGraph) (src : ModuleId → Nat) :
    Nat → ModuleId → Nat
  | 0, m => sem.exportFn (src m) []
  | k + 1, m => sem.exportFn (src m) ((G.deps m).map (coldExportFuel sem G src k))

/-- Cold canonical export digest of module `m` (evaluated with fuel `G.rank m`). -/
def coldExport (sem : CompilerSem) (G : DepGraph) (src : ModuleId → Nat) (m : ModuleId) : Nat :=
  coldExportFuel sem G src (G.rank m) m

/-- Cold canonical cache key of module `m`. -/
def coldCacheKey (sem : CompilerSem) (G : DepGraph) (src : ModuleId → Nat) (m : ModuleId) : Nat :=
  sem.cacheKeyFn (src m) ((G.deps m).map (coldExport sem G src))

/-- Cold check/elaboration output of module `m`. -/
def coldElab (sem : CompilerSem) (G : DepGraph) (src : ModuleId → Nat) (m : ModuleId) : Nat :=
  sem.elabFn (src m) ((G.deps m).map (coldExport sem G src))

private theorem list_map_congr {α β : Type} {f g : α → β} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons]
      congr 1
      · exact h x (List.mem_cons_self ..)
      · exact list_map_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem coldExportFuel_rank_invariant (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (src : ModuleId → Nat) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r →
      ∀ (k1 k2 : Nat), G.rank m ≤ k1 → G.rank m ≤ k2 →
        coldExportFuel sem G src k1 m = coldExportFuel sem G src k2 m := by
  intro r
  induction r with
  | zero =>
      intro m hrm k1 k2 _ _
      have hdeps : G.deps m = [] := by
        cases hd : G.deps m with
        | nil => rfl
        | cons u us =>
            have hlt := hval m u (by rw [hd]; exact List.mem_cons_self ..)
            omega
      cases k1 <;> cases k2 <;> simp [coldExportFuel, hdeps]
  | succ r' ih =>
      intro m hrm k1 k2 hk1 hk2
      cases k1 with
      | zero =>
          have hdeps : G.deps m = [] := by
            cases hd : G.deps m with
            | nil => rfl
            | cons u us =>
                have hlt := hval m u (by rw [hd]; exact List.mem_cons_self ..)
                omega
          cases k2 <;> simp [coldExportFuel, hdeps]
      | succ k1' =>
          cases k2 with
          | zero =>
              have hdeps : G.deps m = [] := by
                cases hd : G.deps m with
                | nil => rfl
                | cons u us =>
                    have hlt := hval m u (by rw [hd]; exact List.mem_cons_self ..)
                    omega
              simp [coldExportFuel, hdeps]
          | succ k2' =>
              simp only [coldExportFuel]
              congr 1
              apply list_map_congr
              intro u hu
              have hlt := hval m u hu
              exact ih u (by omega) k1' k2' (by omega) (by omega)

theorem coldExport_unfold (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (src : ModuleId → Nat) (m : ModuleId) :
    coldExport sem G src m = sem.exportFn (src m) ((G.deps m).map (coldExport sem G src)) := by
  unfold coldExport
  have hstep : coldExportFuel sem G src (G.rank m) m =
      coldExportFuel sem G src (G.rank m + 1) m :=
    coldExportFuel_rank_invariant sem hval src (G.rank m) m (Nat.le_refl _)
      (G.rank m) (G.rank m + 1) (Nat.le_refl _) (Nat.le_succ _)
  rw [hstep]
  simp only [coldExportFuel]
  congr 1
  apply list_map_congr
  intro u hu
  have hlt := hval m u hu
  exact coldExportFuel_rank_invariant sem hval src (G.rank u) u (Nat.le_refl _)
    (G.rank m) (G.rank u) (Nat.le_of_lt hlt) (Nat.le_refl _)

theorem cacheKey_deterministic (sem : CompilerSem)
    {s1 s2 : Nat} {d1 d2 : List Nat}
    (hs : s1 = s2) (hd : d1 = d2) :
    sem.cacheKeyFn s1 d1 = sem.cacheKeyFn s2 d2 := by
  subst hs; subst hd; rfl

theorem coldExport_eq_outside_dirtyCone (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r → dirtyCone G S m = false →
      coldExport sem G srcOld m = coldExport sem G srcNew m := by
  intro r
  induction r with
  | zero =>
      intro m hrm hout
      rw [coldExport_unfold sem hval srcOld m, coldExport_unfold sem hval srcNew m]
      have ⟨hsm, hdepsOut⟩ := outside_dirtyCone_deps_outside hval S hout
      rw [hagree m hsm]
      congr 1
      apply list_map_congr
      intro u hu
      have hlt := hval m u hu
      omega
  | succ r' ih =>
      intro m hrm hout
      rw [coldExport_unfold sem hval srcOld m, coldExport_unfold sem hval srcNew m]
      have ⟨hsm, hdepsOut⟩ := outside_dirtyCone_deps_outside hval S hout
      rw [hagree m hsm]
      congr 1
      apply list_map_congr
      intro u hu
      have hlt := hval m u hu
      exact ih u (by omega) (hdepsOut u hu)

theorem coldCacheKey_eq_outside_dirtyCone (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    {m : ModuleId} (hout : dirtyCone G S m = false) :
    coldCacheKey sem G srcOld m = coldCacheKey sem G srcNew m := by
  unfold coldCacheKey
  have ⟨hsm, hdepsOut⟩ := outside_dirtyCone_deps_outside hval S hout
  apply cacheKey_deterministic sem (hagree m hsm)
  apply list_map_congr
  intro u hu
  exact coldExport_eq_outside_dirtyCone sem hval S hagree (G.rank u) u (Nat.le_refl _) (hdepsOut u hu)

theorem coldElab_eq_outside_dirtyCone (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    {m : ModuleId} (hout : dirtyCone G S m = false) :
    coldElab sem G srcOld m = coldElab sem G srcNew m := by
  unfold coldElab
  have ⟨hsm, hdepsOut⟩ := outside_dirtyCone_deps_outside hval S hout
  rw [hagree m hsm]
  congr 1
  apply list_map_congr
  intro u hu
  exact coldExport_eq_outside_dirtyCone sem hval S hagree (G.rank u) u (Nat.le_refl _) (hdepsOut u hu)

/-- Incremental rebuild using dirty-cone invalidation: only modules inside
    `dirtyCone(G, S)` are re-elaborated; modules outside reuse `cachedElab`. -/
def incrElab (sem : CompilerSem) (G : DepGraph) (S : ModuleId → Bool)
    (cachedElab : ModuleId → Nat) (srcNew : ModuleId → Nat) (m : ModuleId) : Nat :=
  if dirtyCone G S m then coldElab sem G srcNew m else cachedElab m

theorem incrElab_sound_all (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    {cachedElab : ModuleId → Nat}
    (hcache : ∀ x, cachedElab x = coldElab sem G srcOld x)
    (m : ModuleId) :
    incrElab sem G S cachedElab srcNew m = coldElab sem G srcNew m := by
  unfold incrElab
  cases hd : dirtyCone G S m with
  | true => rfl
  | false =>
      rw [hcache m]
      exact coldElab_eq_outside_dirtyCone sem hval S hagree hd

/-! ## 3. Early-Cutoff Soundness (Full, Partial/Selective, and Per-Symbol Query) -/

/-- Full early-cutoff: if every edited module's canonical export signature digest
    is unchanged, then EVERY module's export digest across the entire workspace
    remains unchanged. -/
theorem earlyCutoff_all_exports_preserved (sem : CompilerSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    (hcut : ∀ s, S s = true → coldExport sem G srcNew s = coldExport sem G srcOld s) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r →
      coldExport sem G srcNew m = coldExport sem G srcOld m := by
  intro r
  induction r with
  | zero =>
      intro m hrm
      cases hsm : S m with
      | true => exact hcut m hsm
      | false =>
          rw [coldExport_unfold sem hval srcNew m, coldExport_unfold sem hval srcOld m,
              ← hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          omega
  | succ r' ih =>
      intro m hrm
      cases hsm : S m with
      | true => exact hcut m hsm
      | false =>
          rw [coldExport_unfold sem hval srcNew m, coldExport_unfold sem hval srcOld m,
              ← hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          exact ih u (by omega)

theorem earlyCutoff_downstream_cacheKey_identical (sem : CompilerSem) {G : DepGraph}
    (hval : RankValid G) (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    (hcut : ∀ s, S s = true → coldExport sem G srcNew s = coldExport sem G srcOld s)
    {m : ModuleId} (hunedit : S m = false) :
    coldCacheKey sem G srcNew m = coldCacheKey sem G srcOld m := by
  unfold coldCacheKey
  apply cacheKey_deterministic sem (hagree m hunedit).symm
  apply list_map_congr
  intro u _
  exact earlyCutoff_all_exports_preserved sem hval S hagree hcut (G.rank u) u (Nat.le_refl _)

theorem earlyCutoff_downstream_elab_identical (sem : CompilerSem) {G : DepGraph}
    (hval : RankValid G) (S : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    (hcut : ∀ s, S s = true → coldExport sem G srcNew s = coldExport sem G srcOld s)
    {m : ModuleId} (hunedit : S m = false) :
    coldElab sem G srcNew m = coldElab sem G srcOld m := by
  unfold coldElab
  rw [← hagree m hunedit]
  congr 1
  apply list_map_congr
  intro u _
  exact earlyCutoff_all_exports_preserved sem hval S hagree hcut (G.rank u) u (Nat.le_refl _)

/-- Selective early-cutoff rebuild: re-elaborate edited modules `S` and only
    downstream dependents of non-cutoff edits `Sprop` (whose export digest changed). -/
def earlyCutoffElab (sem : CompilerSem) (G : DepGraph) (S Sprop : ModuleId → Bool)
    (cachedElab : ModuleId → Nat) (srcNew : ModuleId → Nat) (m : ModuleId) : Nat :=
  if S m || dirtyCone G Sprop m then coldElab sem G srcNew m else cachedElab m

theorem partial_earlyCutoff_exports_outside_prop (sem : CompilerSem) {G : DepGraph}
    (hval : RankValid G) (S Sprop : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    (hcut : ∀ s, S s = true → Sprop s = false →
      coldExport sem G srcNew s = coldExport sem G srcOld s) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r → dirtyCone G Sprop m = false →
      coldExport sem G srcNew m = coldExport sem G srcOld m := by
  intro r
  induction r with
  | zero =>
      intro m hrm hout
      have ⟨hsp, hdepsOut⟩ := outside_dirtyCone_deps_outside hval Sprop hout
      cases hsm : S m with
      | true => exact hcut m hsm hsp
      | false =>
          rw [coldExport_unfold sem hval srcNew m, coldExport_unfold sem hval srcOld m,
              ← hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          omega
  | succ r' ih =>
      intro m hrm hout
      have ⟨hsp, hdepsOut⟩ := outside_dirtyCone_deps_outside hval Sprop hout
      cases hsm : S m with
      | true => exact hcut m hsm hsp
      | false =>
          rw [coldExport_unfold sem hval srcNew m, coldExport_unfold sem hval srcOld m,
              ← hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          exact ih u (by omega) (hdepsOut u hu)

theorem partial_earlyCutoff_sound_all (sem : CompilerSem) {G : DepGraph}
    (hval : RankValid G) (S Sprop : ModuleId → Bool) {srcOld srcNew : ModuleId → Nat}
    (hagree : ∀ x, S x = false → srcOld x = srcNew x)
    (hcut : ∀ s, S s = true → Sprop s = false →
      coldExport sem G srcNew s = coldExport sem G srcOld s)
    {cachedElab : ModuleId → Nat}
    (hcache : ∀ x, cachedElab x = coldElab sem G srcOld x)
    (m : ModuleId) :
    earlyCutoffElab sem G S Sprop cachedElab srcNew m = coldElab sem G srcNew m := by
  unfold earlyCutoffElab
  cases hsm : S m with
  | true => simp
  | false =>
      cases hdp : dirtyCone G Sprop m with
      | true => simp
      | false =>
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcache m]
          unfold coldElab
          rw [hagree m hsm]
          congr 1
          have ⟨_, hdepsOut⟩ := outside_dirtyCone_deps_outside hval Sprop hdp
          apply list_map_congr
          intro u hu
          exact (partial_earlyCutoff_exports_outside_prop sem hval S Sprop hagree hcut
            (G.rank u) u (Nat.le_refl _) (hdepsOut u hu)).symm

/-- Per-symbol query early-cutoff (`CutoffGranularity::PerSymbolQuery`):
    a downstream module depends only on the exact `(upstream_unit, sym_id)` pairs
    recorded in its `queries` table. -/
structure SymbolQuery where
  target : ModuleId
  symId : Nat
  deriving DecidableEq, Repr

def resolveQueryFingerprints (fp : ModuleId → Nat → Nat) (qs : List SymbolQuery) : List Nat :=
  qs.map (fun q => fp q.target q.symId)

theorem perSymbol_queryDigest_unchanged
    (fpOld fpNew : ModuleId → Nat → Nat) (qs : List SymbolQuery)
    (hmatch : ∀ q ∈ qs, fpNew q.target q.symId = fpOld q.target q.symId) :
    resolveQueryFingerprints fpNew qs = resolveQueryFingerprints fpOld qs := by
  unfold resolveQueryFingerprints
  exact list_map_congr qs hmatch

theorem perSymbol_cutoff_elab_identical (sem : CompilerSem)
    (fpOld fpNew : ModuleId → Nat → Nat) (qs : List SymbolQuery)
    {srcOld srcNew : Nat} (hsrc : srcNew = srcOld)
    (hmatch : ∀ q ∈ qs, fpNew q.target q.symId = fpOld q.target q.symId) :
    sem.elabFn srcNew (resolveQueryFingerprints fpNew qs) =
      sem.elabFn srcOld (resolveQueryFingerprints fpOld qs) ∧
    sem.cacheKeyFn srcNew (resolveQueryFingerprints fpNew qs) =
      sem.cacheKeyFn srcOld (resolveQueryFingerprints fpOld qs) := by
  rw [hsrc, perSymbol_queryDigest_unchanged fpOld fpNew qs hmatch]
  exact ⟨rfl, rfl⟩

/-! ## 4. Fail-Closed Negative Controls -/

theorem neg_cycle_violates_rankValid :
    ¬ ∃ r : ModuleId → Nat,
      RankValid { deps := fun m => if m == 0 then [1] else if m == 1 then [0] else [], rank := r } := by
  rintro ⟨r, hval⟩
  have h01 : 1 ∈ (if (0 : ModuleId) == 0 then [1] else if (0 : ModuleId) == 1 then [0] else []) := by
    simp
  have h10 : 0 ∈ (if (1 : ModuleId) == 0 then [1] else if (1 : ModuleId) == 1 then [0] else []) := by
    simp
  have hlt1 := hval 0 1 h01
  have hlt2 := hval 1 0 h10
  omega

theorem neg_self_edge_violates_rankValid (G : DepGraph) (m : ModuleId)
    (hself : m ∈ G.deps m) : ¬ RankValid G := by
  intro hval
  have hlt := hval m m hself
  omega

/-- Concrete 3-node chain `0 -> 1 -> 2` (`2` depends on `1`, `1` depends on `0`). -/
def chainGraph : DepGraph :=
  { deps := fun m => if m == 1 then [0] else if m == 2 then [1] else []
    rank := fun m => m }

def addSem : CompilerSem :=
  { exportFn := fun s ds => s + ds.foldl (· + ·) 0
    elabFn := fun s ds => s * 17 + ds.foldl (· + ·) 0
    cacheKeyFn := fun s ds => s * 31 + ds.foldl (· + ·) 0 }

theorem neg_under_invalidation_stale_cache :
    let srcOld : ModuleId → Nat := fun m => m + 1
    let srcNew : ModuleId → Nat := fun m => if m == 0 then 10 else m + 1
    let S : ModuleId → Bool := fun m => m == 0
    dirtyCone chainGraph S 2 = true ∧
    coldElab addSem chainGraph srcOld 2 ≠ coldElab addSem chainGraph srcNew 2 := by
  decide

theorem neg_export_change_blocks_cutoff :
    let srcOld : ModuleId → Nat := fun m => m + 1
    let srcNew : ModuleId → Nat := fun m => if m == 0 then 10 else m + 1
    coldExport addSem chainGraph srcOld 0 ≠ coldExport addSem chainGraph srcNew 0 ∧
    coldCacheKey addSem chainGraph srcOld 1 ≠ coldCacheKey addSem chainGraph srcNew 1 ∧
    coldElab addSem chainGraph srcOld 1 ≠ coldElab addSem chainGraph srcNew 1 := by
  decide

theorem pos_chain_early_cutoff_witness :
    let constExportSem : CompilerSem :=
      { exportFn := fun s ds => (s % 2) + ds.foldl (· + ·) 0
        elabFn := fun s ds => s * 17 + ds.foldl (· + ·) 0
        cacheKeyFn := fun s ds => s * 31 + ds.foldl (· + ·) 0 }
    let srcOld : ModuleId → Nat := fun _ => 1
    let srcNew : ModuleId → Nat := fun m => if m == 0 then 3 else 1
    coldExport constExportSem chainGraph srcOld 0 = coldExport constExportSem chainGraph srcNew 0 ∧
    coldCacheKey constExportSem chainGraph srcOld 1 = coldCacheKey constExportSem chainGraph srcNew 1 ∧
    coldElab constExportSem chainGraph srcOld 2 = coldElab constExportSem chainGraph srcNew 2 := by
  decide

/-! ## 5. Zero-Trust Axiom Guards (`#print axioms` on every public theorem) -/

/-- info: 'ZedVerify.LspDirtyConeSound.dependsOn_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dependsOn_trans
/-- info: 'ZedVerify.LspDirtyConeSound.dependsOn_rank_le' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dependsOn_rank_le
/-- info: 'ZedVerify.LspDirtyConeSound.dependsOn_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dependsOn_acyclic
/-- info: 'ZedVerify.LspDirtyConeSound.dependsOn_antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dependsOn_antisymm
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyConeFuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyConeFuel_mono
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyConeFuel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyConeFuel_sound
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyConeFuel_complete_of_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyConeFuel_complete_of_rank
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_iff_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_iff_spec
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_contains_edited' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_contains_edited
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_closed_downstream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_closed_downstream
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_monotone_edits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_monotone_edits
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_union
/-- info: 'ZedVerify.LspDirtyConeSound.dirtyCone_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.dirtyCone_empty
/-- info: 'ZedVerify.LspDirtyConeSound.outside_dirtyCone_deps_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.outside_dirtyCone_deps_outside
/-- info: 'ZedVerify.LspDirtyConeSound.outside_dirtyCone_no_edited_ancestor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.outside_dirtyCone_no_edited_ancestor
/-- info: 'ZedVerify.LspDirtyConeSound.coldExportFuel_rank_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.coldExportFuel_rank_invariant
/-- info: 'ZedVerify.LspDirtyConeSound.coldExport_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.coldExport_unfold
/-- info: 'ZedVerify.LspDirtyConeSound.cacheKey_deterministic' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.cacheKey_deterministic
/-- info: 'ZedVerify.LspDirtyConeSound.coldExport_eq_outside_dirtyCone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.coldExport_eq_outside_dirtyCone
/-- info: 'ZedVerify.LspDirtyConeSound.coldCacheKey_eq_outside_dirtyCone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.coldCacheKey_eq_outside_dirtyCone
/-- info: 'ZedVerify.LspDirtyConeSound.coldElab_eq_outside_dirtyCone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.coldElab_eq_outside_dirtyCone
/-- info: 'ZedVerify.LspDirtyConeSound.incrElab_sound_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.incrElab_sound_all
/-- info: 'ZedVerify.LspDirtyConeSound.earlyCutoff_all_exports_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.earlyCutoff_all_exports_preserved
/-- info: 'ZedVerify.LspDirtyConeSound.earlyCutoff_downstream_cacheKey_identical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.earlyCutoff_downstream_cacheKey_identical
/-- info: 'ZedVerify.LspDirtyConeSound.earlyCutoff_downstream_elab_identical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.earlyCutoff_downstream_elab_identical
/-- info: 'ZedVerify.LspDirtyConeSound.partial_earlyCutoff_exports_outside_prop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.partial_earlyCutoff_exports_outside_prop
/-- info: 'ZedVerify.LspDirtyConeSound.partial_earlyCutoff_sound_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.partial_earlyCutoff_sound_all
/-- info: 'ZedVerify.LspDirtyConeSound.perSymbol_queryDigest_unchanged' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.perSymbol_queryDigest_unchanged
/-- info: 'ZedVerify.LspDirtyConeSound.perSymbol_cutoff_elab_identical' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.perSymbol_cutoff_elab_identical
/-- info: 'ZedVerify.LspDirtyConeSound.neg_cycle_violates_rankValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.neg_cycle_violates_rankValid
/-- info: 'ZedVerify.LspDirtyConeSound.neg_self_edge_violates_rankValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.neg_self_edge_violates_rankValid
/-- info: 'ZedVerify.LspDirtyConeSound.neg_under_invalidation_stale_cache' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.neg_under_invalidation_stale_cache
/-- info: 'ZedVerify.LspDirtyConeSound.neg_export_change_blocks_cutoff' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.neg_export_change_blocks_cutoff
/-- info: 'ZedVerify.LspDirtyConeSound.pos_chain_early_cutoff_witness' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LspDirtyConeSound.pos_chain_early_cutoff_witness

end ZedVerify.LspDirtyConeSound
