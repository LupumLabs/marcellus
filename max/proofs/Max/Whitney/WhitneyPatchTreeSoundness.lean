import Max.Whitney.WhitneyPatchChainSoundness
import Max.Whitney.WhitneyPatchTreeTopology

/-! Assembly of stationary Whitney patch charts along seams joining patch `j.succ` to
`parent j`. An edge carries one globally oriented coefficient, and its copies may occupy any
connected set of patches. The sum of the local signed works is prescribed once, in the original
test space. Gluing and telescoping hold for any seam map. Primal certification demands `Admitted`:
rooted parents and running intersection. `ReducedAdjoint` certifies local balance on a rooted
parent array, which suffices for exclusion. Recovering one global adjoint field also needs
running intersection. -/

namespace Max.WhitneyPatchTreeSoundness

open LinearMap (BilinForm)
open PatchCurlChartSoundness WorkCurlCondensation
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply chainForm_isPosSemidef)
open WhitneyPatchTreeTopology (tree tree_adj RunningIntersection Rooted Admitted castSucc_rooted)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E F : Type*} [Field F] (active : Fin (n + 1) → Set E)
  (parent : Fin n → Fin (n + 1))

/-- Seam `j` holds the edges shared by patch `j.succ` and its parent. -/
def seam (j : Fin n) : Set E := active (parent j) ∩ active j.succ

def parentSeam (j : Fin n) : Local active F (parent j) →ₗ[F] (seam active parent j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

def childSeam (j : Fin n) : Local active F j.succ →ₗ[F] (seam active parent j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.2⟩

def Matched (x : Fields active F) : Prop :=
  ∀ j, parentSeam active parent j (x (parent j)) = childSeam active parent j (x j.succ)

def jump : Fields active F →ₗ[F] ((j : Fin n) → seam active parent j → F) :=
  LinearMap.pi fun j => (parentSeam active parent j).comp (LinearMap.proj (parent j)) -
    (childSeam active parent j).comp (LinearMap.proj j.succ)

theorem mem_ker_jump (x : Fields active F) :
    x ∈ LinearMap.ker (jump active parent) ↔ Matched active parent x := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem restrict_matched (g : E → F) : Matched active parent (restrict active g) := fun _ => rfl

/-- Equality propagates along every seam path inside the occurrence set of an edge.
Holds for any seam map whose edge occurrences are connected. -/
theorem equal_on_occurrences (running : RunningIntersection active parent)
    {x : Fields active F} (agree : Matched active parent x) {e : E} {i k : Fin (n + 1)}
    (hi : e ∈ active i) (hk : e ∈ active k) : x i ⟨e, hi⟩ = x k ⟨e, hk⟩ := by
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (running e ⟨i, hi⟩ ⟨k, hk⟩)
  suffices along : ∀ v : {i | e ∈ active i},
      Relation.ReflTransGen ((tree parent).induce {i | e ∈ active i}).Adj ⟨i, hi⟩ v →
        x i ⟨e, hi⟩ = x v ⟨e, v.2⟩ from along _ path
  intro v walk
  induction walk with
  | refl => rfl
  | @tail u w _ adj ih =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨w, hw⟩ := w
    refine ih.trans ?_
    have adj : (tree parent).Adj u w := adj
    rcases (tree_adj parent).mp adj with ⟨-, ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩⟩
    · exact (congrFun (agree j) (⟨e, hw, hu⟩ : seam active parent j)).symm
    · exact congrFun (agree j) (⟨e, hu, hw⟩ : seam active parent j)

/-- The restriction range equals the kernel of the seam jumps, even if the ambient edge type
includes unused IDs. Holds for any seam map whose edge occurrences are connected. -/
theorem range_restrict_eq_ker (running : RunningIntersection active parent) :
    LinearMap.range (restrict (F := F) active) = LinearMap.ker (jump active parent) := by
  classical
  ext x
  rw [mem_ker_jump]
  constructor
  · rintro ⟨g, rfl⟩
    exact restrict_matched active parent g
  · intro agree
    let g (e : E) : F := if occ : ∃ i, e ∈ active i then
      x occ.choose ⟨e, occ.choose_spec⟩ else 0
    refine ⟨g, ?_⟩
    funext i e
    change g e.val = x i e
    have occ : ∃ j, e.val ∈ active j := ⟨i, e.property⟩
    simpa only [g, dif_pos occ] using
      equal_on_occurrences active parent running agree occ.choose_spec e.property

/-- Seam equalities hold exactly for restrictions of one global field.
Holds for any seam map whose edge occurrences are connected. -/
theorem matched_iff_restrict (running : RunningIntersection active parent)
    (x : Fields active F) : Matched active parent x ↔ ∃ g, restrict active g = x := by
  rw [← mem_ker_jump, ← range_restrict_eq_ker active parent running, LinearMap.mem_range]

/-- If every global ID is used, a matched field has exactly one global preimage.
Holds for any seam map whose edge occurrences are connected. -/
theorem existsUnique_global (running : RunningIntersection active parent)
    (cover : ∀ e, ∃ i, e ∈ active i) {x : Fields active F} (agree : Matched active parent x) :
    ∃! g, restrict active g = x := by
  obtain ⟨g, rfl⟩ := (matched_iff_restrict active parent running x).mp agree
  refine ⟨g, rfl, ?_⟩
  intro f hf
  funext e
  obtain ⟨i, he⟩ := cover e
  exact congrFun (congrFun hf i) ⟨e, he⟩

/-- The chart keeps each edge of an incident seam once, however many seams share it. -/
def boundary (i : Fin (n + 1)) : Set E :=
  {e | e ∈ active i ∧ ∃ j : Fin n, (i = parent j ∨ i = j.succ) ∧ e ∈ seam active parent j}

def trace (i : Fin (n + 1)) : Local active F i →ₗ[F] (boundary active parent i → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

/-- Seam `j` reads its edges from the retained trace at either end. -/
def port (i : Fin (n + 1)) (j : Fin n) (side : i = parent j ∨ i = j.succ) :
    (boundary active parent i → F) →ₗ[F] (seam active parent j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, by
    rcases side with rfl | rfl
    exacts [e.property.1, e.property.2], j, side, e.property⟩

variable {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (trace active parent i) (work i) (P i))

def lifted (s : (i : Fin (n + 1)) → S i) : Fields active F := fun i => (c i).lift (s i)

def reducedEnergy (s : (i : Fin (n + 1)) → S i) : F :=
  ∑ i, (c i).sectionOf.reducedForm (s i) (s i)

theorem energy_lifted (s : (i : Fin (n + 1)) → S i) :
    chainForm active A (lifted active parent c s) (lifted active parent c s) =
      reducedEnergy active parent c s := by
  rw [chainForm_apply]
  rfl

/-- Chart projection preserves every seam trace, including at a patch with several children.
Holds for any seam map. -/
theorem matched_project {x : Fields active F} (agree : Matched active parent x) :
    Matched active parent (lifted active parent c fun i => P i (x i)) := by
  intro j
  let t := fun i => trace active parent i (x i)
  calc
    _ = port active parent (parent j) j (Or.inl rfl) (t (parent j)) :=
      congrArg (port active parent (parent j) j (Or.inl rfl)) ((c (parent j)).traceFactor _).symm
    _ = port active parent j.succ j (Or.inr rfl) (t j.succ) := agree j
    _ = _ := congrArg (port active parent j.succ j (Or.inr rfl)) ((c j.succ).traceFactor _)

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- On the admitted rooted tree, one global coefficient vector realizes the prescribed total
work within budget exactly when compatible reduced chart vectors do. -/
theorem global_primal_iff (admitted : Admitted active parent)
    (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F) :
    (∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ s, Matched active parent (lifted active parent c s) ∧
      chainWork active work (lifted active parent c s) = b ∧
      reducedEnergy active parent c s ≤ budget := by
  constructor
  · rintro ⟨g, hw, he⟩
    let x := restrict active g
    refine ⟨fun i => P i (x i),
      matched_project active parent c (restrict_matched active parent g), ?_, ?_⟩
    · rw [← hw, chainWork_apply, chainWork_apply]
      exact Finset.sum_congr rfl fun i _ => ((c i).workFactor (x i)).symm
    · exact (Finset.sum_le_sum fun i _ => (c i).sectionOf.minimal (psd i) (x i)).trans
        ((chainForm_apply active A x x) ▸ he)
  · rintro ⟨s, hm, hw, he⟩
    obtain ⟨g, hg⟩ := (matched_iff_restrict active parent admitted.running _).mp hm
    exact ⟨g, by simpa only [hg] using hw, by simpa only [hg, energy_lifted] using he⟩

end Ordered

/-- Each seam has its own covector on the common, globally oriented trace. -/
abbrev Reactions := (j : Fin n) → (seam active parent j → F) →ₗ[F] F

variable (ρ : Reactions (F := F) active parent)

/-- Seam `j` acts positively on `parent j` and negatively on `j.succ`. A patch sums the
reactions of all incident seams on its single retained boundary trace. -/
def reaction (i : Fin (n + 1)) : (boundary active parent i → F) →ₗ[F] F :=
  ∑ j, ((if h : i = parent j then (ρ j).comp (port active parent i j (Or.inl h)) else 0) -
    if h : i = j.succ then (ρ j).comp (port active parent i j (Or.inr h)) else 0)

private theorem dite_zero_apply {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N]
    [Module F N] {p : Prop} [Decidable p] (f : p → M →ₗ[F] N) (v : M) :
    (if h : p then f h else 0) v = if h : p then f h v else 0 := by
  split_ifs <;> rfl

/-- In the patch sum, each seam meets its parent once and its child once. Cancellation uses
trace agreement separately on each seam, including when a global edge supports several
reactions. Holds for any seam map. -/
theorem reactions_telescope {x : Fields active F} (agree : Matched active parent x) :
    ∑ i, reaction active parent ρ i (trace active parent i (x i)) = 0 := by
  simp only [reaction, LinearMap.sum_apply, LinearMap.sub_apply, dite_zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_dite_eq', Finset.sum_dite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), sub_eq_zero]
  exact congrArg (ρ j) (agree j)

/-- A single covector acts on the original work space at every patch of a rooted parent array.
The retained adjoint fields agree on the seam edges and satisfy the signed local balance. This
certifies local balance only. One global adjoint field also needs running intersection, as in
`exists_global_adjoint`. -/
structure ReducedAdjoint (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F) : Prop where
  rooted : Rooted parent
  matched : Matched active parent (lifted active parent c z)
  station : ∀ i q, (c i).sectionOf.reducedForm (z i) q =
    y (work i ((c i).lift q)) + reaction active parent ρ i (trace active parent i ((c i).lift q))

namespace ReducedAdjoint

variable {c ρ} {z : (i : Fin (n + 1)) → S i} {y : W →ₗ[F] F}
  (h : ReducedAdjoint active parent c ρ z y)

/-- A checker may test the adjoint covector equation on each retained basis row.
Symmetry converts its row-times-vector product to the stationary variation. -/
theorem ofBasis (rooted : Rooted parent) {I : Fin (n + 1) → Type*}
    (basis : ∀ i, Module.Basis (I i) F (S i)) (symm : ∀ i, (A i).IsSymm)
    (agree : Matched active parent (lifted active parent c z))
    (rows : ∀ i a, (c i).sectionOf.reducedForm (basis i a) (z i) =
      y (work i ((c i).lift (basis i a))) +
        reaction active parent ρ i (trace active parent i ((c i).lift (basis i a)))) :
    ReducedAdjoint active parent c ρ z y := by
  refine ⟨rooted, agree, ?_⟩
  intro i
  have eq : (c i).sectionOf.reducedForm (z i) =
      (y.comp (work i) + (reaction active parent ρ i).comp (trace active parent i)).comp
        (c i).lift := by
    apply (basis i).ext
    intro a
    exact ((symm i).eq _ _).trans (rows i a)
  exact LinearMap.congr_fun eq

include h

/-- Reduced stationarity implies local balance on every full-patch variation. -/
theorem full_local (i : Fin (n + 1)) (v : Local active F i) :
    A i ((c i).lift (z i)) v =
      y (work i v) + reaction active parent ρ i (trace active parent i v) :=
  ((c i).adjoint_iff (z i) y (reaction active parent ρ i)).mp (h.station i) v

/-- The same adjoint identity holds on every global variation. -/
theorem equilibrated : WorkCurlBudget.Equilibrated (chainForm active A) (restrict active)
    ((chainWork active work).comp (restrict active)) (lifted active parent c z) y := by
  intro g
  rw [chainForm_apply, LinearMap.comp_apply, chainWork_apply, map_sum]
  simp only [lifted, h.full_local active parent, Finset.sum_add_distrib,
    reactions_telescope active parent ρ (restrict_matched active parent g), add_zero]

/-- The locally certified adjoint itself is a single globally oriented field. -/
theorem exists_global_adjoint (running : RunningIntersection active parent) :
    ∃ g : E → F, restrict active g = lifted active parent c z ∧
      WorkCurlBudget.Equilibrated (chainForm active A) (restrict active)
        ((chainWork active work).comp (restrict active)) (restrict active g) y := by
  obtain ⟨g, hg⟩ := (matched_iff_restrict active parent running _).mp h.matched
  exact ⟨g, hg, hg ▸ h.equilibrated active parent⟩

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F] (psd : ∀ i, (A i).IsPosSemidef)

include psd

/-- Every work-feasible global field satisfies the dual product bound. -/
theorem lower_product {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b) :
    (y b)^2 ≤ reducedEnergy active parent c z *
      chainForm active A (restrict active g) (restrict active g) := by
  exact (energy_lifted active parent c z) ▸
    WorkCurlBudget.lower_product (chainForm_isPosSemidef active psd)
      (h.equilibrated active parent) hw

/-- A strict denominator-free product excludes the closed budget, including for a
zero-energy witness. -/
theorem excludes (b : W) (budget : F)
    (strict : budget * reducedEnergy active parent c z < (y b)^2) :
    ¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget := by
  rintro ⟨g, hw, he⟩
  have nonneg : 0 ≤ reducedEnergy active parent c z := (energy_lifted active parent c z) ▸
    (chainForm_isPosSemidef active psd).isNonneg.nonneg (lifted active parent c z)
  exact strict.not_ge ((h.lower_product active parent psd hw).trans
    ((mul_le_mul_of_nonneg_left he nonneg).trans_eq (mul_comm _ _)))

/-- At zero dual energy, a nonzero signed pairing excludes this work at every budget. -/
theorem zero_energy_work_infeasible {b : W} (zero : reducedEnergy active parent c z = 0)
    (pairing : y b ≠ 0) : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b :=
  WorkCurlBudget.work_infeasible_of_zero_energy (chainForm_isPosSemidef active psd)
    (h.equilibrated active parent) ((energy_lifted active parent c z).trans zero) pairing

/-- Matching positive-energy bounds certify the attained global minimum on the full work fiber. -/
theorem least_energy {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b)
    (pos : 0 < reducedEnergy active parent c z)
    (matched : (y b)^2 = reducedEnergy active parent c z *
      chainForm active A (restrict active g) (restrict active g)) :
    IsLeast {e : F | ∃ f : E → F, chainWork active work (restrict active f) = b ∧
        chainForm active A (restrict active f) (restrict active f) = e}
      ((y b)^2 / reducedEnergy active parent c z) := by
  rw [← energy_lifted active parent c z] at pos matched ⊢
  exact WorkCurlBudget.least_energy_of_matching_bounds (chainForm_isPosSemidef active psd)
    (h.equilibrated active parent) hw pos matched

end Ordered
end ReducedAdjoint
end

/-! The chain checker is the tree whose parent map steps back by one patch. -/

namespace Path

open WhitneyPatchTreeTopology (IsTop subtree_iff_unique_top)

variable {n : ℕ} {E F : Type*} [Field F] (active : Fin (n + 1) → Set E)

private theorem adj_val {a b : Fin (n + 1)} (adj : (tree (Fin.castSucc (n := n))).Adj a b) :
    a.val = b.val + 1 ∨ b.val = a.val + 1 := by
  rcases (tree_adj _).mp adj with ⟨-, ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩⟩ <;> simp

/-- On a path, connected occurrence sets are exactly the intervals of the chain checker. -/
theorem runningIntersection_iff : RunningIntersection active Fin.castSucc ↔
    WhitneyPatchChainSoundness.RunningIntersection active := by
  constructor
  · intro running e i j k ij jk hi hk
    by_contra hj
    have lower (v : {i | e ∈ active i}) (walk : Relation.ReflTransGen
        ((tree Fin.castSucc).induce {i | e ∈ active i}).Adj ⟨i, hi⟩ v) : v.1 < j := by
      induction walk with
      | refl => exact lt_of_le_of_ne ij fun same => hj (same ▸ hi)
      | @tail u w _ adj ih =>
        have ne : w.1.val ≠ j.val := fun same => hj (Fin.ext same ▸ w.2)
        rw [Fin.lt_def] at ih ⊢
        rcases adj_val (a := u.1) (b := w.1) adj with step | step <;> omega
    exact absurd jk (not_le.mpr (lower ⟨k, hk⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (running e ⟨i, hi⟩ ⟨k, hk⟩))))
  · intro interval e
    refine (subtree_iff_unique_top (fun _ => Fin.castSucc_lt_succ) _).mpr ?_
    have order (t t' : Fin (n + 1)) (ht : IsTop Fin.castSucc {i | e ∈ active i} t)
        (ht' : IsTop Fin.castSucc {i | e ∈ active i} t') : ¬ t < t' := by
      intro lt
      rcases Fin.eq_zero_or_eq_succ t' with rfl | ⟨j, rfl⟩
      · exact Fin.not_lt_zero t lt
      · exact ht'.2 j rfl
          (interval (Fin.le_castSucc_iff.mpr lt) (Fin.castSucc_le_succ j) ht.1 ht'.1)
    intro t t' ht ht'
    rcases lt_trichotomy t t' with lt | same | gt
    · exact (order t t' ht ht' lt).elim
    · exact same
    · exact (order t' t ht' ht gt).elim

/-- A path fixture is admitted exactly when its chain intervals hold. -/
theorem admitted_iff : Admitted active Fin.castSucc ↔
    WhitneyPatchChainSoundness.RunningIntersection active :=
  ⟨fun admitted => (runningIntersection_iff active).mp admitted.running,
    fun interval => ⟨castSucc_rooted, (runningIntersection_iff active).mpr interval⟩⟩

theorem matched_iff (x : Fields active F) :
    Matched active Fin.castSucc x ↔ WhitneyPatchChainSoundness.Matched active x := Iff.rfl

theorem boundary_eq (i : Fin (n + 1)) :
    boundary active Fin.castSucc i = WhitneyPatchChainSoundness.boundary active i := rfl

/-- On a path, the tree reaction is the chain's outgoing minus incoming reaction. -/
theorem reaction_eq (ρ : Reactions (F := F) active Fin.castSucc) (i : Fin (n + 1)) :
    reaction active Fin.castSucc ρ i = WhitneyPatchChainSoundness.reaction active ρ i := by
  rw [reaction, WhitneyPatchChainSoundness.reaction, Finset.sum_sub_distrib]
  congr 1
  · induction i using Fin.lastCases with
    | last =>
      rw [WhitneyPatchChainSoundness.outgoing, Fin.snoc_last]
      exact Finset.sum_eq_zero fun j _ => dif_neg (Fin.castSucc_lt_last j).ne'
    | cast k =>
      rw [WhitneyPatchChainSoundness.outgoing, Fin.snoc_castSucc,
        Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · exact dif_pos rfl
      · exact fun j _ ne => dif_neg fun same => ne (Fin.castSucc_injective _ same).symm
  · cases i using Fin.cases with
    | zero =>
      rw [WhitneyPatchChainSoundness.incoming, Fin.cons_zero]
      exact Finset.sum_eq_zero fun j _ => dif_neg (Fin.succ_ne_zero j).symm
    | succ k =>
      rw [WhitneyPatchChainSoundness.incoming, Fin.cons_succ,
        Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · exact dif_pos rfl
      · exact fun j _ ne => dif_neg fun same => ne (Fin.succ_injective _ same).symm

variable {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (WhitneyPatchChainSoundness.trace active i) (work i) (P i))

/-- A chain adjoint certificate is the path instance of a tree certificate. -/
theorem reducedAdjoint_iff (ρ : Reactions (F := F) active Fin.castSucc)
    (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F) :
    ReducedAdjoint active Fin.castSucc c ρ z y ↔
      WhitneyPatchChainSoundness.ReducedAdjoint active c ρ z y :=
  ⟨fun h => ⟨h.matched, fun i q => (h.station i q).trans (by rw [reaction_eq]; rfl)⟩,
    fun h => ⟨castSucc_rooted, h.matched,
      fun i q => (h.station i q).trans (by rw [reaction_eq]; rfl)⟩⟩

end Path

namespace Physical

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness
open WhitneyPatchChainSoundness.Physical (active curl work)

noncomputable section

variable {n : ℕ} {C E W : Type*} [Fintype C] [Fintype E] {cells : C → Tet}
  (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Fin (n + 1))
  (parent : Fin n → Fin (n + 1)) (h : ℝ)
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℝ (S i)]

abbrev PatchChart (P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i) (i : Fin (n + 1)) :=
  Chart (curl frame owner h i) (trace (active frame owner) parent i)
    (work frame tests owner h i) (P i)

variable {P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i}
  (c : ∀ i, PatchChart frame tests owner parent h P i)

def ReducedFeasible (b : W → ℝ) (budget : ℝ) : Prop :=
  ∃ s, Matched (active frame owner) parent (lifted (active frame owner) parent c s) ∧
    chainWork (active frame owner) (work frame tests owner h)
      (lifted (active frame owner) parent c s) = b ∧
    reducedEnergy (active frame owner) parent c s ≤ budget

/-- The trace-compatible reduced tree charts are equivalent to physical weak-curl feasibility
in the registered target span, for every signed work vector and every budget. -/
theorem budget_iff (mesh : CertifiedMesh frame h)
    (admitted : Admitted (active frame owner) parent) (b : W → ℝ) (budget : ℝ) :
    Feasible frame tests h b budget ↔ ReducedFeasible frame tests owner parent h c b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl, ReducedFeasible] using
    global_primal_iff (active frame owner) parent c admitted
      (fun i => localCurl_isPosSemidef frame _ h mesh.facets.positive) b budget

variable {c} {ρ : Reactions (F := ℝ) (active frame owner) parent} {z : ∀ i, S i}
  {y : (W → ℝ) →ₗ[ℝ] ℝ} (adj : ReducedAdjoint (active frame owner) parent c ρ z y)

include adj in
/-- Strict exclusion for the physical target field and its distributional curl. -/
theorem excludes (mesh : CertifiedMesh frame h) (b : W → ℝ) (budget : ℝ)
    (strict : budget * reducedEnergy (active frame owner) parent c z < (y b)^2) :
    ¬ Feasible frame tests h b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl] using
    adj.excludes (active frame owner) parent
      (fun i => localCurl_isPosSemidef frame _ h mesh.facets.positive) b budget strict

section Original

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq C]
  {sources : I → Tet} {child : K → Tet} {row : K → I} {col : K → C}
  (cert : Certificate sources cells child row col) (source : Frame sources J)
  (coefficients : J → ℝ) (mesh : CertifiedMesh frame h)

include cert mesh

/-- Both budgets use the source integral fixed by the same certified common refinement. -/
theorem original_budget_iff (admitted : Admitted (active frame owner) parent)
    (b : W → ℝ) (budget : ℝ)
    (receipt : b = originalWork source frame tests child row col h coefficients) :
    Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget ↔
      ReducedFeasible frame tests owner parent h c b budget := by
  rw [receipt, certified_source_work frame tests h cert source coefficients mesh.facets.positive]
  exact budget_iff frame tests owner parent h c mesh admitted _ budget

include adj in
theorem excludes_original (b : W → ℝ) (budget : ℝ)
    (receipt : b = originalWork source frame tests child row col h coefficients)
    (strict : budget * reducedEnergy (active frame owner) parent c z < (y b)^2) :
    ¬ Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget := by
  rw [← certified_source_work frame tests h cert source coefficients mesh.facets.positive,
    ← receipt]
  exact excludes frame tests owner parent h adj mesh b budget strict

end Original
end
end Physical
end Max.WhitneyPatchTreeSoundness

/-- info: 'Max.WhitneyPatchTreeSoundness.range_restrict_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.range_restrict_eq_ker

/-- info: 'Max.WhitneyPatchTreeSoundness.matched_iff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.matched_iff_restrict

/-- info: 'Max.WhitneyPatchTreeSoundness.existsUnique_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.existsUnique_global

/-- info: 'Max.WhitneyPatchTreeSoundness.global_primal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.global_primal_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.reactions_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.reactions_telescope

/-- info: 'Max.WhitneyPatchTreeSoundness.ReducedAdjoint.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.ReducedAdjoint.ofBasis

/-- info: 'Max.WhitneyPatchTreeSoundness.ReducedAdjoint.exists_global_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.ReducedAdjoint.exists_global_adjoint

/-- info: 'Max.WhitneyPatchTreeSoundness.ReducedAdjoint.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.ReducedAdjoint.excludes

/-- info: 'Max.WhitneyPatchTreeSoundness.ReducedAdjoint.zero_energy_work_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.ReducedAdjoint.zero_energy_work_infeasible

/-- info: 'Max.WhitneyPatchTreeSoundness.ReducedAdjoint.least_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.ReducedAdjoint.least_energy

/-- info: 'Max.WhitneyPatchTreeSoundness.Path.runningIntersection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Path.runningIntersection_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.Path.admitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Path.admitted_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.Path.reaction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Path.reaction_eq

/-- info: 'Max.WhitneyPatchTreeSoundness.Path.reducedAdjoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Path.reducedAdjoint_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.Physical.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Physical.budget_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.Physical.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Physical.excludes

/-- info: 'Max.WhitneyPatchTreeSoundness.Physical.original_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Physical.original_budget_iff

/-- info: 'Max.WhitneyPatchTreeSoundness.Physical.excludes_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeSoundness.Physical.excludes_original
