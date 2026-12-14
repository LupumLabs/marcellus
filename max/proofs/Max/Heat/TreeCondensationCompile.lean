import Max.Heat.TreeCondensationBridge
import Max.Heat.TreeCondensationDual

/-! # Compiling composed dual certificates to balanced seam certificates

A subtree exports one reaction covector on its parent seam and one scalar bound; the work
covector `y` is global. `FlatDual` records the same data patch by patch on the parent array:
one reaction per seam and one bound per patch, with the local product test of every patch.
Composed certificates on the bridged tree and flat data are interconvertible
(`dualCert_root`, `extract_root`). Flat data compiles to a `Balanced` certificate by solving,
inside each patch, for the representer of its local functional (`flat_balanced`); conversely
every `Balanced` certificate, hence every `ReducedAdjoint`, gives flat data
(`balanced_flat`).

Ledger:
* B2 proved: `dualCert_treeDual` lays every root `DualCert` with bound `D` out as explicit seam
  covectors `ρc` and patch bounds (`TreeDual`) of total at most `D`; `compile_data` and
  `compile` return a `Balanced` certificate with the same `y`, reactions `r` with
  `toCoord r c = ρc c` for every seam, and reduced energy at most `D`. For `0 ≤ β` the strict
  test `β D < (y b)²` passes to it (`compile_strict`, `compile_excludes`). The bound can be
  strict (`Negative.energy_slack`).
* B2 refuted at negative budgets: `negative_budget`. One patch with zero energy and zero work
  has a composed certificate excluding `β = -1` at `b = 0`, and no balanced certificate, for
  any chart, does.
* B2 converse proved: `balanced_to_dualCert`, `reducedAdjoint_to_dualCert`.
* H12 refuted in lifted patch coordinates (hypothesis (a) of the bridge order):
  `compiled_height`. One patch with energy `8/7 t² + 2 t u + 7 u²` and work `t` has condensed
  value `b²` and a composed certificate `y = 1, D = 1`, all of height one, while for every
  chart every balanced certificate with `y ≠ 0` has a lifted adjoint field with an entry of
  height at least `7`. Compiled certificates can be taller than summaries in lifted patch
  coordinates; reduced coordinates can hide the height in the chart's lift
  (`reduced_height_one`: chart `t` with lift `(s, -s/7)`, reduced adjoint `1`).
-/

namespace Max.TreeCondensation.Bridge

open LinearMap (BilinForm)
open PartialQuad
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply)
open WhitneyPatchTreeSoundness (seam parentSeam childSeam Matched Reactions reaction trace port)
open WhitneyPatchTreeTopology (Rooted Admitted)
open PatchCurlChartSoundness (Chart)

set_option autoImplicit false

section Compile

variable {n : ℕ} {E : Type*} [Finite E] {F : Type} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] {active : Fin (n + 1) → Set E} {parent : Fin n → Fin (n + 1)}
  {W : Type} [AddCommGroup W] [Module F W]
  (A : (i : Fin (n + 1)) → BilinForm F (Local active F i)) (psd : ∀ i, (A i).IsPosSemidef)
  (work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W) (y : W →ₗ[F] F)

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
/-- The house reaction at patch `a`: outgoing child seams minus the parent seam. -/
theorem reaction_split (r : Reactions (F := F) active parent) (a : Fin (n + 1))
    (x : Fields active F) :
    reaction active parent r a (trace active parent a (x a)) =
      ∑ i, r (child parent a i) (parentSeam active parent (child parent a i)
        (x (parent (child parent a i)))) -
      ∑ j, if j.succ = a then r j (childSeam active parent j (x j.succ)) else 0 := by
  simp only [reaction, LinearMap.sum_apply, LinearMap.sub_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [← sum_kids parent a fun c => r c (parentSeam active parent c (x (parent c))), kids,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : a = parent j
    · subst h
      rw [dif_pos rfl, if_pos rfl]
      rfl
    · simp only [dif_neg h, if_neg (Ne.symm h), LinearMap.zero_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : a = j.succ
    · subst h
      rw [dif_pos rfl, if_pos rfl]
      rfl
    · simp only [dif_neg h, if_neg (Ne.symm h), LinearMap.zero_apply]

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem reaction_succ (r : Reactions (F := F) active parent) (c : Fin n) (x : Fields active F) :
    reaction active parent r c.succ (trace active parent c.succ (x c.succ)) =
      ∑ i, r (child parent c.succ i) (parentSeam active parent (child parent c.succ i)
        (x (parent (child parent c.succ i)))) - r c (childSeam active parent c (x c.succ)) := by
  rw [reaction_split]
  congr 1
  rw [Finset.sum_eq_single c (fun j _ hj => if_neg fun h => hj (Fin.succ_injective _ h))
    (by simp), if_pos rfl]

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem reaction_zero (r : Reactions (F := F) active parent) (x : Fields active F) :
    reaction active parent r 0 (trace active parent 0 (x 0)) =
      ∑ i, r (child parent 0 i) (parentSeam active parent (child parent 0 i)
        (x (parent (child parent 0 i)))) := by
  rw [reaction_split]
  simp [Fin.succ_ne_zero]

/-- The local product test of patch `i` against reactions `r` and bound `d`. It quantifies
over every local vector and is not a finite check; a checker replays a representer instead,
as in `Balanced.ofBasis`. -/
def BoundAt (r : Reactions (F := F) active parent) (d : F) (i : Fin (n + 1)) : Prop :=
  0 ≤ d ∧ ∀ v : Local active F i,
    (y (work i v) + reaction active parent r i (trace active parent i v)) ^ 2 ≤ d * A i v v

/-- One reaction per seam and one bound per patch, every patch passing its test. -/
def FlatDual (r : Reactions (F := F) active parent) (dv : Fin (n + 1) → F) : Prop :=
  ∀ i, BoundAt A work y r (dv i) i

/-- A seam reaction in seam coordinates, with the composed sign. -/
noncomputable def toCoord (r : Reactions (F := F) active parent) (c : Fin n) :
    (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F :=
  -((r c).comp (seamCoord active parent c).symm.toLinearMap)

/-- A composed seam covector as a house reaction. -/
noncomputable def ofCoord (c : Fin n)
    (ρ : (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F) :
    (seam active parent c → F) →ₗ[F] F :=
  -(ρ.comp (seamCoord active parent c).toLinearMap)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem toCoord_ofCoord (c : Fin n) (ρ : (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F)
    (r : Reactions (F := F) active parent) (h : r c = ofCoord c ρ) : toCoord r c = ρ :=
  LinearMap.ext fun v => by
    simp only [toCoord, h, ofCoord, LinearMap.neg_apply, LinearMap.comp_apply, neg_neg,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The composed local functional of a subtree node is the house functional. -/
theorem functional_succ (r : Reactions (F := F) active parent) (c : Fin n)
    (xc : Fin (Nat.card (active c.succ)) → F) :
    toCoord r c (upAt active parent c xc) -
        ∑ i, toCoord r (child parent c.succ i) (downAt active parent c.succ i xc) +
        y (workAt active work c.succ xc) =
      y (work c.succ ((coord active c.succ).symm xc)) +
        reaction active parent r c.succ (trace active parent c.succ ((coord active c.succ).symm xc)) := by
  let x : Fields active F := Pi.single c.succ ((coord active c.succ).symm xc)
  have hx : x c.succ = (coord active c.succ).symm xc := Pi.single_eq_same _ _
  rw [← hx, reaction_succ]
  simp only [toCoord, upAt, downAt, workAt, LinearMap.neg_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply, hx]
  simp only [← downLocal_eq active parent _ (parent_child parent c.succ _) x, hx]
  simp only [Finset.sum_neg_distrib]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem functional_zero (r : Reactions (F := F) active parent)
    (xc : Fin (Nat.card (active 0)) → F) :
    (0 : (Fin 0 → F) →ₗ[F] F) ((0 : (Fin (Nat.card (active 0)) → F) →ₗ[F] (Fin 0 → F)) xc) -
        ∑ i, toCoord r (child parent 0 i) (downAt active parent 0 i xc) +
        y (workAt active work 0 xc) =
      y (work 0 ((coord active 0).symm xc)) +
        reaction active parent r 0 (trace active parent 0 ((coord active 0).symm xc)) := by
  let x : Fields active F := Pi.single 0 ((coord active 0).symm xc)
  have hx : x 0 = (coord active 0).symm xc := Pi.single_eq_same _ _
  rw [← hx, reaction_zero]
  simp only [toCoord, downAt, workAt, LinearMap.neg_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply, hx,
    LinearMap.zero_apply]
  simp only [← downLocal_eq active parent _ (parent_child parent 0 _) x, hx]
  simp only [Finset.sum_neg_distrib]
  ring

omit [IsStrictOrderedRing F] in
theorem boundAt_coord {r : Reactions (F := F) active parent} {d : F} {i : Fin (n + 1)}
    {lhs : (Fin (Nat.card (active i)) → F) → F}
    (eq : ∀ xc, lhs xc = y (work i ((coord active i).symm xc)) +
      reaction active parent r i (trace active parent i ((coord active i).symm xc))) :
    BoundAt A work y r d i ↔ 0 ≤ d ∧ ∀ xc, (lhs xc) ^ 2 ≤ d * (energyAt active A psd i).form xc xc := by
  refine and_congr_right fun _ => ⟨fun h xc => ?_, fun h v => ?_⟩
  · rw [eq]
    exact h _
  · have := h (coord active i v)
    simp only [eq, energyAt, ofForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at this
    exact this

omit [IsStrictOrderedRing F] in
/-- B2 converse proved below seam `c`. Flat data gives a composed certificate whose bound is
the sum of the patch bounds of the subtree. -/
theorem dualCert_sub (rooted : Rooted parent) {r : Reactions (F := F) active parent}
    {dv : Fin (n + 1) → F} (flat : FlatDual A work y r dv) (c : Fin n) :
    DualCert y (sub active parent A psd work rooted c) (toCoord r c)
      (∑ i ∈ desc parent c.succ, dv i) := by
  rw [sub]
  simp only [DualCert]
  refine ⟨fun i => toCoord r (child parent c.succ i),
    fun i => ∑ j ∈ desc parent (child parent c.succ i).succ, dv j, dv c.succ, (flat c.succ).1,
    by rw [sum_desc rooted, sum_kids], fun xc _ => ?_, fun i => dualCert_sub rooted flat _⟩
  exact ((boundAt_coord A psd work y (functional_succ work y r c)).mp (flat c.succ)).2 xc
termination_by n - c.val
decreasing_by
  have h := rooted (child parent c.succ i)
  rw [parent_child parent] at h
  have := (child parent c.succ i).isLt
  simp only [Fin.lt_def, Fin.val_succ] at h
  omega

omit [IsStrictOrderedRing F] in
/-- B2 converse proved at the root. -/
theorem dualCert_root (rooted : Rooted parent) {r : Reactions (F := F) active parent}
    {dv : Fin (n + 1) → F} (flat : FlatDual A work y r dv) :
    DualCert y (rootTree active parent A psd work rooted) 0 (∑ i, dv i) := by
  rw [rootTree]
  simp only [DualCert]
  have hd : desc parent 0 = Finset.univ := by
    ext i
    simp only [mem_desc, Finset.mem_univ, iff_true]
    exact below_zero rooted i
  refine ⟨fun i => toCoord r (child parent 0 i),
    fun i => ∑ j ∈ desc parent (child parent 0 i).succ, dv j, dv 0, (flat 0).1,
    by rw [← hd, sum_desc rooted, sum_kids], fun xc _ => ?_,
    fun i => dualCert_sub A psd work y rooted flat _⟩
  exact ((boundAt_coord A psd work y (functional_zero work y r)).mp (flat 0)).2 xc

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem reaction_congr {r r' : Reactions (F := F) active parent} {i : Fin (n + 1)}
    (h : ∀ j, (i = parent j ∨ i = j.succ) → r j = r' j) :
    reaction active parent r i = reaction active parent r' i := by
  simp only [reaction]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : i = parent j
  · by_cases h₂ : i = j.succ
    · simp only [dif_pos h₁, dif_pos h₂, h j (Or.inl h₁)]
    · simp only [dif_pos h₁, dif_neg h₂, h j (Or.inl h₁)]
  · by_cases h₂ : i = j.succ
    · simp only [dif_neg h₁, dif_pos h₂, h j (Or.inr h₂)]
    · simp only [dif_neg h₁, dif_neg h₂]

open scoped Classical in
/-- Seam data glued at hub `a` from the children's subtrees, `base` elsewhere. -/
noncomputable def glueSeam {γ : Fin n → Type*} (a : Fin (n + 1)) (base : (j : Fin n) → γ j)
    (kid : Fin (kids parent a).card → (j : Fin n) → γ j) : (j : Fin n) → γ j :=
  fun j => if h : ∃ i, Below parent (child parent a i).succ j.succ then kid h.choose j else base j

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem glueSeam_below (rooted : Rooted parent) {γ : Fin n → Type*} {a : Fin (n + 1)}
    (base : (j : Fin n) → γ j) (kid : Fin (kids parent a).card → (j : Fin n) → γ j)
    {i : Fin (kids parent a).card} {j : Fin n}
    (hj : Below parent (child parent a i).succ j.succ) : glueSeam a base kid j = kid i j := by
  classical
  have ex : ∃ i, Below parent (child parent a i).succ j.succ := ⟨i, hj⟩
  have hc : ex.choose = i := child_injective parent a (child_unique rooted
    (by rw [parent_child parent, parent_child parent]) ex.choose_spec hj)
  simp only [glueSeam, dif_pos ex, hc]

omit [Finite E] [LinearOrder F] [IsStrictOrderedRing F] in
theorem glueSeam_not {γ : Fin n → Type*} {a : Fin (n + 1)} (base : (j : Fin n) → γ j)
    (kid : Fin (kids parent a).card → (j : Fin n) → γ j) {j : Fin n}
    (hj : ∀ i, ¬ Below parent (child parent a i).succ j.succ) : glueSeam a base kid j = base j := by
  classical
  simp only [glueSeam, dif_neg (not_exists.mpr hj)]

omit [Finite E] [IsStrictOrderedRing F] in
/-- The glued data passes at the hub and on each child's subtree. -/
private theorem glued_bounds (rooted : Rooted parent) {a : Fin (n + 1)}
    (base : Reactions (F := F) active parent)
    (rs : Fin (kids parent a).card → Reactions (F := F) active parent)
    (dvs : Fin (kids parent a).card → Fin (n + 1) → F) (Dv : F)
    (hk : ∀ i j, Below parent (child parent a i).succ j → BoundAt A work y (rs i) (dvs i j) j) :
    ∀ i j, Below parent (child parent a i).succ j →
      BoundAt A work y (glueSeam a base rs) (glue a Dv dvs j) j := by
  intro i j hj
  rw [glue_below rooted _ _ hj]
  have same : reaction active parent (glueSeam a base rs) j = reaction active parent (rs i) j := by
    refine reaction_congr fun s hs => glueSeam_below rooted base rs ?_
    rcases hs with rfl | rfl
    · exact Below.of_parent hj
    · exact hj
  obtain ⟨h0, hb⟩ := hk i j hj
  exact ⟨h0, fun v => by rw [same]; exact hb v⟩

/-- Extraction below seam `c`: a composed certificate yields flat data on the subtree whose
reaction on seam `c` is the exported covector. -/
theorem extract_sub (rooted : Rooted parent) (c : Fin n)
    (ρ : (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F) (D : F)
    (h : DualCert y (sub active parent A psd work rooted c) ρ D) :
    ∃ (r : Reactions (F := F) active parent) (dv : Fin (n + 1) → F), r c = ofCoord c ρ ∧
      (∀ j, Below parent c.succ j → BoundAt A work y r (dv j) j) ∧
      ∑ j ∈ desc parent c.succ, dv j ≤ D := by
  rw [sub] at h
  simp only [DualCert] at h
  obtain ⟨ρs, Ds, Dv, h0, hD, hloc, hch⟩ := h
  have kid (i : Fin (kids parent c.succ).card) := extract_sub rooted (child parent c.succ i)
    (ρs i) (Ds i) (hch i)
  choose rs dvs hrs hbs hsum using kid
  let base : Reactions (F := F) active parent := Function.update 0 c (ofCoord c ρ)
  let r := glueSeam c.succ base rs
  let dv := glue c.succ Dv dvs
  have notkid : ∀ i, ¬ Below parent (child parent c.succ i).succ c.succ := fun i hb => by
    have := not_below_parent rooted (child parent c.succ i)
    rw [parent_child parent] at this
    exact this hb
  have hrc : r c = ofCoord c ρ := by
    simp only [r, glueSeam_not base rs notkid, base, Function.update_self]
  have hri (i : Fin (kids parent c.succ).card) : r (child parent c.succ i) = ofCoord _ (ρs i) :=
    (glueSeam_below rooted base rs (below_refl _)).trans (hrs i)
  refine ⟨r, dv, hrc, fun j hj => ?_, ?_⟩
  · rcases (below_iff rooted _ j).mp hj with rfl | ⟨c', hc', hb⟩
    · rw [show dv c.succ = Dv from glue_self _ _ _]
      refine (boundAt_coord A psd work y (functional_succ work y r c)).mpr ⟨h0, fun xc => ?_⟩
      have htc (i : Fin (kids parent c.succ).card) : toCoord r (child parent c.succ i) = ρs i :=
        toCoord_ofCoord _ _ r (hri i)
      rw [toCoord_ofCoord c ρ r hrc]
      simp only [htc]
      exact hloc xc Submodule.mem_top
    · obtain ⟨i, rfl⟩ := exists_child parent hc'
      exact glued_bounds A work y rooted base rs dvs Dv hbs i j hb
  · rw [sum_desc rooted, sum_kids, show dv c.succ = Dv from glue_self _ _ _]
    refine le_trans ?_ hD
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hsum i))
    exact Finset.sum_congr rfl fun j hj => glue_below rooted _ _ ((mem_desc parent).mp hj)
termination_by n - c.val
decreasing_by
  have h := rooted (child parent c.succ i)
  rw [parent_child parent] at h
  have := (child parent c.succ i).isLt
  simp only [Fin.lt_def, Fin.val_succ] at h
  omega

/-- Extraction at the root: flat data on every patch with total bound at most `D`. -/
theorem extract_root (rooted : Rooted parent) (D : F)
    (h : DualCert y (rootTree active parent A psd work rooted) 0 D) :
    ∃ (r : Reactions (F := F) active parent) (dv : Fin (n + 1) → F),
      FlatDual A work y r dv ∧ ∑ j, dv j ≤ D := by
  rw [rootTree] at h
  simp only [DualCert] at h
  obtain ⟨ρs, Ds, Dv, h0, hD, hloc, hch⟩ := h
  have kid (i : Fin (kids parent 0).card) := extract_sub A psd work y rooted (child parent 0 i)
    (ρs i) (Ds i) (hch i)
  choose rs dvs hrs hbs hsum using kid
  let r := glueSeam 0 (0 : Reactions (F := F) active parent) rs
  let dv := glue 0 Dv dvs
  have hri (i : Fin (kids parent 0).card) : r (child parent 0 i) = ofCoord _ (ρs i) :=
    (glueSeam_below rooted 0 rs (below_refl _)).trans (hrs i)
  have hd : desc parent 0 = Finset.univ := by
    ext i
    simp only [mem_desc, Finset.mem_univ, iff_true]
    exact below_zero rooted i
  refine ⟨r, dv, fun j => ?_, ?_⟩
  · rcases (below_iff rooted 0 j).mp (below_zero rooted j) with rfl | ⟨c', hc', hb⟩
    · rw [show dv 0 = Dv from glue_self _ _ _]
      refine (boundAt_coord A psd work y (functional_zero work y r)).mpr ⟨h0, fun xc => ?_⟩
      have htc (i : Fin (kids parent 0).card) : toCoord r (child parent 0 i) = ρs i :=
        toCoord_ofCoord _ _ r (hri i)
      simp only [htc]
      exact hloc xc Submodule.mem_top
    · obtain ⟨i, rfl⟩ := exists_child parent hc'
      exact glued_bounds A work y rooted 0 rs dvs Dv hbs i j hb
  · rw [← hd, sum_desc rooted, sum_kids, show dv 0 = Dv from glue_self _ _ _]
    refine le_trans ?_ hD
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hsum i))
    exact Finset.sum_congr rfl fun j hj => glue_below rooted _ _ ((mem_desc parent).mp hj)

/-- The identity chart, which keeps every coordinate. -/
def idChart (i : Fin (n + 1)) :
    Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i)
      (LinearMap.id : Local active F i →ₗ[F] Local active F i) :=
  ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

omit [Finite E] in
/-- A functional dominated by a positive semidefinite form is represented by it, with energy at
most the bound. -/
theorem exists_representer {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : BilinForm F V) (hB : B.IsPosSemidef) (ℓ : V →ₗ[F] F) {d : F} (hd : 0 ≤ d)
    (h : ∀ v, (ℓ v) ^ 2 ≤ d * B v v) : ∃ z, (∀ v, B z v = ℓ v) ∧ B z z ≤ d := by
  obtain ⟨l, hl⟩ := exists_factor_on ⊤ B ℓ fun v _ hv => by
    have := h v
    rw [hv, LinearMap.zero_apply, mul_zero] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  let z := (Module.evalEquiv F V).symm l
  have hz : ∀ φ : Module.Dual F V, l φ = φ z := fun φ => by
    have := congrArg (fun f => f φ) ((Module.evalEquiv F V).apply_symm_apply l)
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at this
    exact this.symm
  have rep : ∀ v, B z v = ℓ v := fun v => by
    rw [hl v Submodule.mem_top, hz, hB.isSymm.eq]
  refine ⟨z, rep, ?_⟩
  have := h z
  rw [← rep z, pow_two] at this
  rcases (hB.isNonneg.nonneg z).lt_or_eq with pos | zero
  · exact le_of_mul_le_mul_right (by linarith) pos
  · rw [← zero]
    exact hd

include psd in
/-- Flat data compiles to a balanced certificate on the tree seams, solving for the local
representers patch by patch. -/
theorem flat_balanced {r : Reactions (F := F) active parent} {dv : Fin (n + 1) → F}
    (flat : FlatDual A work y r dv) :
    ∃ z : Fields active F, WhitneyPatchGraphSoundness.Balanced active parent Fin.succ
        (idChart A work) r z y ∧
      WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ (idChart A work) z ≤
        ∑ i, dv i := by
  have rep (i : Fin (n + 1)) := exists_representer (A i) (psd i)
    ((y.comp (work i)) + (reaction active parent r i).comp (trace active parent i)) (flat i).1
    (flat i).2
  choose z hz hzz using rep
  refine ⟨z, ⟨fun i q => ?_⟩, Finset.sum_le_sum fun i _ => hzz i⟩
  change A i (z i) q = _
  rw [hz i q]
  rfl

omit [Finite E] in
include psd in
/-- Every balanced certificate, with any charts, gives flat data with its reduced energies. -/
theorem balanced_flat {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
    {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
    {c : ∀ i, Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i) (P i)}
    {r : Reactions (F := F) active parent} {z : (i : Fin (n + 1)) → S i}
    (h : WhitneyPatchGraphSoundness.Balanced active parent Fin.succ c r z y) :
    FlatDual A work y r fun i => (c i).sectionOf.reducedForm (z i) (z i) := by
  intro i
  refine ⟨((c i).sectionOf.reducedForm_isPosSemidef (psd i)).isNonneg.nonneg _, fun v => ?_⟩
  have key : y (work i v) + reaction active parent r i (trace active parent i v) =
      A i ((c i).lift (z i)) v := (h.full_local active parent Fin.succ i v).symm
  rw [key]
  exact (A i).apply_sq_le_of_symm (psd i).isNonneg.nonneg
    (LinearMap.BilinForm.isSymm_iff.mp (psd i).isSymm) _ v

/-- B2 converse proved. A balanced certificate gives a composed certificate whose bound is
its reduced energy. -/
theorem balanced_to_dualCert (rooted : Rooted parent) {S : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
    {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
    {c : ∀ i, Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i) (P i)}
    {r : Reactions (F := F) active parent} {z : (i : Fin (n + 1)) → S i}
    (h : WhitneyPatchGraphSoundness.Balanced active parent Fin.succ c r z y) :
    DualCert y (rootTree active parent A psd work rooted) 0
      (WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ c z) :=
  dualCert_root A psd work y rooted (balanced_flat A psd work y h)

/-- B2 converse proved for the tree checker's certificate. -/
theorem reducedAdjoint_to_dualCert (rooted : Rooted parent) {S : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
    {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
    {c : ∀ i, Chart (A i) (trace active parent i) (work i) (P i)}
    {r : Reactions (F := F) active parent} {z : (i : Fin (n + 1)) → S i}
    (h : WhitneyPatchTreeSoundness.ReducedAdjoint active parent c r z y) :
    DualCert y (rootTree active parent A psd work rooted) 0
      (WhitneyPatchTreeSoundness.reducedEnergy active parent c z) :=
  balanced_to_dualCert A psd work y rooted (WhitneyPatchGraphSoundness.Tree.balanced active parent h)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem ofCoord_toCoord (r : Reactions (F := F) active parent) (c : Fin n) :
    ofCoord c (toCoord r c) = r c :=
  LinearMap.ext fun v => by
    simp only [toCoord, ofCoord, LinearMap.neg_apply, LinearMap.comp_apply, neg_neg,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- A composed certificate laid out on the parent array: the exported covector `ρc c` of every
seam in seam coordinates, and the bound `dv i` of every patch, each patch passing its test. -/
def TreeDual (ρc : (c : Fin n) → (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F)
    (dv : Fin (n + 1) → F) : Prop :=
  FlatDual A work y (fun c => ofCoord c (ρc c)) dv

omit [IsStrictOrderedRing F] in
/-- Laid-out data is a composed root certificate with bound `Σ dv`. -/
theorem treeDual_dualCert (rooted : Rooted parent)
    {ρc : (c : Fin n) → (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F}
    {dv : Fin (n + 1) → F} (h : TreeDual A work y ρc dv) :
    DualCert y (rootTree active parent A psd work rooted) 0 (∑ i, dv i) :=
  dualCert_root A psd work y rooted h

/-- Extraction exposes the seam covectors: every composed root certificate with bound `D` is
laid out by explicit seam covectors and patch bounds of total at most `D`. -/
theorem dualCert_treeDual (rooted : Rooted parent) {D : F}
    (h : DualCert y (rootTree active parent A psd work rooted) 0 D) :
    ∃ (ρc : (c : Fin n) → (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F)
      (dv : Fin (n + 1) → F), TreeDual A work y ρc dv ∧ ∑ i, dv i ≤ D := by
  obtain ⟨r, dv, flat, hsum⟩ := extract_root A psd work y rooted D h
  refine ⟨fun c => toCoord r c, dv, ?_, hsum⟩
  have back : (fun c => ofCoord c (toCoord r c)) = r := funext fun c => ofCoord_toCoord r c
  show FlatDual A work y (fun c => ofCoord c (toCoord r c)) dv
  rw [back]
  exact flat

include psd in
/-- B2 proved from laid-out data. The compiled reactions are the supplied seam covectors, up to
sign and seam coordinates, and the compiled reduced energy is at most the total bound. -/
theorem compile_data {ρc : (c : Fin n) → (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F}
    {dv : Fin (n + 1) → F} (h : TreeDual A work y ρc dv) :
    ∃ (r : Reactions (F := F) active parent) (z : Fields active F),
      (∀ c, toCoord r c = ρc c) ∧
      WhitneyPatchGraphSoundness.Balanced active parent Fin.succ (idChart A work) r z y ∧
      WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ (idChart A work) z ≤
        ∑ i, dv i := by
  obtain ⟨z, bal, hz⟩ := flat_balanced A psd work y h
  exact ⟨_, z, fun c => toCoord_ofCoord c (ρc c) _ rfl, bal, hz⟩

/-- B2 proved. A composed root certificate with bound `D` is laid out by seam covectors `ρc`
and compiles to a balanced certificate with the same `y` whose reactions are `ρc` in house
coordinates and whose reduced energy is at most `D`. -/
theorem compile (rooted : Rooted parent) {D : F}
    (h : DualCert y (rootTree active parent A psd work rooted) 0 D) :
    ∃ (ρc : (c : Fin n) → (Fin (Nat.card (seam active parent c)) → F) →ₗ[F] F)
      (dv : Fin (n + 1) → F) (r : Reactions (F := F) active parent) (z : Fields active F),
      TreeDual A work y ρc dv ∧ ∑ i, dv i ≤ D ∧ (∀ c, toCoord r c = ρc c) ∧
      WhitneyPatchGraphSoundness.Balanced active parent Fin.succ (idChart A work) r z y ∧
      WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ (idChart A work) z ≤ D := by
  obtain ⟨ρc, dv, ht, hsum⟩ := dualCert_treeDual A psd work y rooted h
  obtain ⟨r, z, hr, bal, hz⟩ := compile_data A psd work y ht
  exact ⟨ρc, dv, r, z, ht, hsum, hr, bal, hz.trans hsum⟩

/-- The compiled strict test, derived from the energy bound when `0 ≤ β`. -/
theorem compile_strict (rooted : Rooted parent) {D β : F} {b : W}
    (h : DualCert y (rootTree active parent A psd work rooted) 0 D) (hβ : 0 ≤ β)
    (strict : β * D < (y b) ^ 2) :
    ∃ (r : Reactions (F := F) active parent) (z : Fields active F),
      WhitneyPatchGraphSoundness.Balanced active parent Fin.succ (idChart A work) r z y ∧
      β * WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ (idChart A work) z <
        (y b) ^ 2 := by
  obtain ⟨-, -, r, z, -, -, -, bal, hz⟩ := compile A psd work y rooted h
  exact ⟨r, z, bal, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz hβ) strict⟩

/-- The compiled certificate excludes through `Balanced.excludes`. -/
theorem compile_excludes (rooted : Rooted parent) {D β : F} {b : W}
    (h : DualCert y (rootTree active parent A psd work rooted) 0 D) (hβ : 0 ≤ β)
    (strict : β * D < (y b) ^ 2) :
    ¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ β := by
  obtain ⟨r, z, bal, st⟩ := compile_strict A psd work y rooted h hβ strict
  exact bal.excludes active parent Fin.succ psd b β st

end Compile

namespace Negative

/-- One patch, one edge, zero energy, zero work. -/
abbrev active : Fin 1 → Set Unit := fun _ => Set.univ

def A : (i : Fin 1) → BilinForm ℚ (Local active ℚ i) := fun _ => 0
def work : (i : Fin 1) → Local active ℚ i →ₗ[ℚ] ℚ := fun _ => 0
def parent : Fin 0 → Fin 1 := Fin.elim0

theorem psd (i : Fin 1) : (A i).IsPosSemidef := LinearMap.BilinForm.isPosSemidef_zero

theorem rooted : Rooted parent := fun j => j.elim0

/-- B2 refuted at a negative budget. A composed certificate excludes `β = -1` at `b = 0`, and
no balanced certificate on the tree seams, for any chart, excludes it. -/
theorem negative_budget :
    DualCert (0 : ℚ →ₗ[ℚ] ℚ) (rootTree active parent A psd work rooted) 0 1 ∧
      (-1 : ℚ) * 1 < ((0 : ℚ →ₗ[ℚ] ℚ) 0) ^ 2 ∧
      ∀ {S : Fin 1 → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module ℚ (S i)]
        {P : (i : Fin 1) → Local active ℚ i →ₗ[ℚ] S i}
        (c : ∀ i, Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i)
          (work i) (P i))
        (r : Reactions (F := ℚ) active parent) (z : (i : Fin 1) → S i) (y : ℚ →ₗ[ℚ] ℚ),
        WhitneyPatchGraphSoundness.Balanced active parent Fin.succ c r z y →
        ¬ (-1 : ℚ) * WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ c z <
          (y 0) ^ 2 := by
  refine ⟨?_, by norm_num, fun c r z y _ => ?_⟩
  · have flat : FlatDual A work (0 : ℚ →ₗ[ℚ] ℚ) (0 : Reactions (F := ℚ) active parent)
        fun _ => 1 := fun i => ⟨zero_le_one, fun v => by
      simp [A, reaction]⟩
    exact (dualCert_root A psd work 0 rooted flat).mono (by simp)
  · simp [WhitneyPatchGraphSoundness.reducedEnergy, A, PatchCurlChartSoundness.Chart.sectionOf,
      WorkCurlCondensation.StationarySection.reducedForm]

/-- The compiled bound is not an equality: here `D = 1` while every balanced certificate, for
any chart, has reduced energy `0`. -/
theorem energy_slack {S : Fin 1 → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module ℚ (S i)]
    {P : (i : Fin 1) → Local active ℚ i →ₗ[ℚ] S i}
    (c : ∀ i, Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i)
      (P i)) (z : (i : Fin 1) → S i) :
    WhitneyPatchGraphSoundness.reducedEnergy active parent Fin.succ c z = 0 := by
  simp [WhitneyPatchGraphSoundness.reducedEnergy, A, PatchCurlChartSoundness.Chart.sectionOf,
    WorkCurlCondensation.StationarySection.reducedForm]

end Negative

namespace Height

/-- Height of a rational: the larger of its numerator size and denominator. -/
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

/-- A nonzero rational or its seventh has height at least `7`. -/
theorem seven_le_height (Y : ℚ) (hY : Y ≠ 0) : 7 ≤ max (height Y) (height (Y / 7)) := by
  by_cases h7 : 7 ∣ Y.num.natAbs
  · have hn : Y.num.natAbs ≠ 0 := by simpa using hY
    exact le_max_of_le_left (le_max_of_le_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h7))
  · have cop : Y.num.natAbs.Coprime (Y.den * 7) :=
      Nat.Coprime.mul_right Y.reduced ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7 |>.symm)
    have eq : Y / 7 = ((Y.num : ℤ) : ℚ) / ((((Y.den * 7 : ℕ) : ℤ)) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den Y]
      push_cast
      rw [div_div]
    have den : ((Y / 7).den : ℤ) = ((Y.den * 7 : ℕ) : ℤ) := by
      rw [eq]
      exact Rat.den_div_eq_of_coprime (by positivity) (by rw [Int.natAbs_natCast]; exact cop)
    have : (Y / 7).den = Y.den * 7 := by exact_mod_cast den
    refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [this]
    exact Nat.le_mul_of_pos_left 7 Y.den_pos

/-- Two edges `t, u` on one patch. -/
abbrev active : Fin 1 → Set (Fin 2) := fun _ => Set.univ

def tc : Local active ℚ 0 →ₗ[ℚ] ℚ := LinearMap.proj ⟨0, Set.mem_univ _⟩
def uc : Local active ℚ 0 →ₗ[ℚ] ℚ := LinearMap.proj ⟨1, Set.mem_univ _⟩

private def prodForm (f g : Local active ℚ 0 →ₗ[ℚ] ℚ) : BilinForm ℚ (Local active ℚ 0) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ f g

/-- The block `8/7 t² + 2 t u + 7 u²`, which is `t² + (t + 7u)²/7`. -/
def A : (i : Fin 1) → BilinForm ℚ (Local active ℚ i) := fun _ =>
  (8 / 7 : ℚ) • prodForm tc tc + prodForm tc uc + prodForm uc tc + (7 : ℚ) • prodForm uc uc

def work : (i : Fin 1) → Local active ℚ i →ₗ[ℚ] ℚ := fun _ => tc
def parent : Fin 0 → Fin 1 := Fin.elim0

theorem A_apply (v w : Local active ℚ 0) :
    A 0 v w = 8 / 7 * (tc v * tc w) + tc v * uc w + uc v * tc w + 7 * (uc v * uc w) := by
  simp [A, prodForm]

theorem psd (i : Fin 1) : (A i).IsPosSemidef := by
  fin_cases i
  refine ⟨⟨fun v w => ?_⟩, ⟨fun v => ?_⟩⟩
  · simp only [Fin.zero_eta]
    rw [A_apply, A_apply]
    ring
  · simp only [Fin.zero_eta]
    rw [A_apply]
    nlinarith [sq_nonneg (tc v), sq_nonneg (tc v + 7 * uc v)]

theorem rooted : Rooted parent := fun j => j.elim0

/-- The one-patch tree offers exactly the energies `A(t, u)` at `t = b`. -/
theorem realizes (b e : ℚ) :
    Realizes (rootTree active parent A psd work rooted) 0 b e ↔
      ∃ v : Local active ℚ 0, tc v = b ∧ A 0 v v = e := by
  rw [realizes_root]
  constructor
  · rintro ⟨x, -, hw, he⟩
    exact ⟨x 0, by simpa [work] using hw, by simpa using he⟩
  · rintro ⟨v, hw, he⟩
    exact ⟨fun _ => v, fun j => j.elim0, by simpa [work] using hw, by simpa using he⟩

/-- The condensed value is `b²`; its coefficient has height one. -/
theorem condensed_value (b : ℚ) :
    (summary (rootTree active parent A psd work rooted)).val (0, b) = ((b ^ 2 : ℚ) : WithTop ℚ) := by
  apply root_val_eq_of_isLeast
  have hv (t u : ℚ) : ∃ v : Local active ℚ 0, tc v = t ∧ uc v = u :=
    ⟨fun e => if e.1 = 0 then t else u, by simp [tc], by simp [uc]⟩
  refine ⟨?_, fun e he => ?_⟩
  · obtain ⟨v, ht, hu⟩ := hv b (-b / 7)
    refine (realizes b _).mpr ⟨v, ht, ?_⟩
    rw [A_apply, ht, hu]
    ring
  · obtain ⟨v, ht, rfl⟩ := (realizes b e).mp he
    rw [A_apply, ← ht]
    nlinarith [sq_nonneg (tc v + 7 * uc v)]

/-- The composed certificate `y = 1`, `D = 1` of height one. -/
theorem dualCert_one :
    DualCert (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (rootTree active parent A psd work rooted) 0 1 := by
  have flat : FlatDual A work LinearMap.id (0 : Reactions (F := ℚ) active parent) fun _ => 1 :=
    fun i => ⟨zero_le_one, fun v => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      have hr : reaction active parent (0 : Reactions (F := ℚ) active parent) 0
          (trace active parent 0 v) = 0 := by simp [reaction]
      rw [hr, add_zero, LinearMap.id_apply, one_mul]
      change (tc v) ^ 2 ≤ A 0 v v
      rw [A_apply]
      nlinarith [sq_nonneg (tc v + 7 * uc v)]⟩
  simpa using dualCert_root A psd work LinearMap.id rooted flat

/-- H12 refuted in lifted patch coordinates. For every chart, every balanced certificate with
`y ≠ 0` has a lifted adjoint field with an entry of height at least `7`, although the summary
and the composed certificate have height one. -/
theorem compiled_height {S : Fin 1 → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℚ (S i)]
    {P : (i : Fin 1) → Local active ℚ i →ₗ[ℚ] S i}
    (c : ∀ i, Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i)
      (P i))
    (r : Reactions (F := ℚ) active parent) (z : (i : Fin 1) → S i) (y : ℚ →ₗ[ℚ] ℚ)
    (hy : y 1 ≠ 0) (h : WhitneyPatchGraphSoundness.Balanced active parent Fin.succ c r z y) :
    7 ≤ max (height (tc ((c 0).lift (z 0)))) (height (uc ((c 0).lift (z 0)))) := by
  set Z := (c 0).lift (z 0)
  have st (q : Local active ℚ 0) : A 0 Z q = y (tc q) := by
    have := h.full_local active parent Fin.succ 0 q
    simpa [WhitneyPatchGraphSoundness.reaction, work] using this
  let et : Local active ℚ 0 := fun e => if e.1 = 0 then 1 else 0
  let eu : Local active ℚ 0 := fun e => if e.1 = 0 then 0 else 1
  have t1 := st et
  have t2 := st eu
  rw [A_apply] at t1 t2
  have h1 : tc et = 1 := by simp [tc, et]
  have h2 : uc et = 0 := by simp [uc, et]
  have h3 : tc eu = 0 := by simp [tc, eu]
  have h4 : uc eu = 1 := by simp [uc, eu]
  rw [h1, h2] at t1
  rw [h3, h4] at t2
  have y0 : y (0 : ℚ) = 0 := map_zero y
  rw [y0] at t2
  have hu : uc Z = -(tc Z) / 7 := by linarith
  have ht : tc Z = y 1 := by rw [hu] at t1; linarith
  have key := seven_le_height (y 1) hy
  rw [hu, ht]
  have neg : height (-(y 1) / 7) = height (y 1 / 7) := by
    simp [height, neg_div]
  rwa [neg]

/-- The lift `s ↦ (s, -s/7)` of the retained coordinate `t`. -/
def liftVec : Local active ℚ 0 := fun e => if e.1 = 0 then 1 else -1 / 7

theorem tc_liftVec : tc liftVec = 1 := by simp [tc, liftVec]
theorem uc_liftVec : uc liftVec = -1 / 7 := by simp [uc, liftVec]

/-- The reviewer's chart: retain `t` and lift along `liftVec`. -/
def keepT (i : Fin 1) :
    Chart (A i) (WhitneyPatchGraphSoundness.trace active parent Fin.succ i) (work i) tc where
  lift := LinearMap.smulRight LinearMap.id liftVec
  project s := by simp [tc_liftVec]
  traceFactor v := funext fun e => by
    obtain ⟨-, s, -⟩ := e.2
    exact s.elim0
  workFactor v := by simp [work, tc_liftVec]
  energyFactor s v := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [A_apply, A_apply]
    simp only [map_smul, smul_eq_mul, tc_liftVec, uc_liftVec]
    ring

/-- Regression for H12: in the reduced coordinates of `keepT` the balanced adjoint `z = 1` with
`y = 1` has height one; the height `7` sits in the chart's lift. -/
theorem reduced_height_one :
    WhitneyPatchGraphSoundness.Balanced active parent Fin.succ keepT 0 (fun _ => (1 : ℚ))
        LinearMap.id ∧ height 1 = 1 ∧
      max (height (tc ((keepT 0).lift 1))) (height (uc ((keepT 0).lift 1))) = 7 := by
  refine ⟨⟨fun i q => ?_⟩, by decide, ?_⟩
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change A 0 ((1 : ℚ) • liftVec) (q • liftVec) = tc (q • liftVec) + _
    simp only [WhitneyPatchGraphSoundness.reaction, Finset.univ_eq_empty, Finset.sum_empty,
      LinearMap.zero_apply, add_zero]
    rw [A_apply]
    simp only [map_smul, smul_eq_mul, tc_liftVec, uc_liftVec]
    ring
  · have hq : (-1 / 7 : ℚ) = ((-1 : ℤ) : ℚ) / ((7 : ℤ) : ℚ) := by norm_num
    have hden : (-1 / 7 : ℚ).den = 7 := by
      have := Rat.den_div_eq_of_coprime (a := -1) (b := 7) (by norm_num) (by norm_num)
      rw [← hq] at this
      exact_mod_cast this
    have hnum : (-1 / 7 : ℚ).num = -1 := by
      rw [hq]
      exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
    simp only [keepT, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, tc_liftVec,
      uc_liftVec, height, hden, hnum]
    decide

end Height

end Max.TreeCondensation.Bridge

/-- info: 'Max.TreeCondensation.Bridge.dualCert_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.dualCert_root

/-- info: 'Max.TreeCondensation.Bridge.extract_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.extract_root

/-- info: 'Max.TreeCondensation.Bridge.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.compile

/-- info: 'Max.TreeCondensation.Bridge.dualCert_treeDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.dualCert_treeDual

/-- info: 'Max.TreeCondensation.Bridge.Height.reduced_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.Height.reduced_height_one

/-- info: 'Max.TreeCondensation.Bridge.compile_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.compile_excludes

/-- info: 'Max.TreeCondensation.Bridge.reducedAdjoint_to_dualCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.reducedAdjoint_to_dualCert

/-- info: 'Max.TreeCondensation.Bridge.Negative.negative_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.Negative.negative_budget

/-- info: 'Max.TreeCondensation.Bridge.Height.compiled_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.Height.compiled_height
