import Max.Whitney.WhitneyPatchPhysicalSoundness

/-! Assembly of a finite chain of stationary Whitney patch charts. An edge carries one
globally oriented coefficient. Its copies may traverse arbitrarily many consecutive seams.
The sum of the local signed works is prescribed once, in the original test space. -/

namespace Max.WhitneyPatchChainSoundness

open LinearMap (BilinForm)
open PatchCurlChartSoundness WorkCurlCondensation

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E F : Type*} [Field F] (active : Fin (n + 1) → Set E)

/-- Local and shared edges use the same oriented global IDs. -/
abbrev Local (F : Type*) (i : Fin (n + 1)) := active i → F
abbrev Fields (F : Type*) := (i : Fin (n + 1)) → Local active F i
def seam (j : Fin n) : Set E := active j.castSucc ∩ active j.succ

/-- Every intermediate patch contains an edge that occurs at both ends. -/
def RunningIntersection : Prop :=
  ∀ {e : E} {i j k : Fin (n + 1)}, i ≤ j → j ≤ k →
    e ∈ active i → e ∈ active k → e ∈ active j

def restrict : (E → F) →ₗ[F] Fields active F :=
  LinearMap.pi fun _ => LinearMap.funLeft F F Subtype.val

def leftSeam (j : Fin n) : Local active F j.castSucc →ₗ[F] (seam active j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

def rightSeam (j : Fin n) : Local active F j.succ →ₗ[F] (seam active j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.2⟩

def Matched (x : Fields active F) : Prop :=
  ∀ j, leftSeam active j (x j.castSucc) = rightSeam active j (x j.succ)

def jump : Fields active F →ₗ[F] ((j : Fin n) → seam active j → F) :=
  LinearMap.pi fun j => (leftSeam active j).comp (LinearMap.proj j.castSucc) -
    (rightSeam active j).comp (LinearMap.proj j.succ)

theorem mem_ker_jump (x : Fields active F) :
    x ∈ LinearMap.ker (jump active) ↔ Matched active x := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem restrict_matched (g : E → F) : Matched active (restrict active g) := fun _ => rfl

/-- Equality propagates along the interval of copies of each edge. -/
theorem equal_on_occurrences (interval : RunningIntersection active) {x : Fields active F}
    (agree : Matched active x) {e : E} {i k : Fin (n + 1)}
    (hi : e ∈ active i) (hk : e ∈ active k) : x i ⟨e, hi⟩ = x k ⟨e, hk⟩ := by
  have forward (b : Fin (n+1)) : ∀ (a : Fin (n+1)) (_ : a ≤ b)
      (ha : e ∈ active a) (hb : e ∈ active b), x a ⟨e, ha⟩ = x b ⟨e, hb⟩ := by
    induction b using Fin.induction with
    | zero =>
      intro a h ha hb
      obtain rfl : a = 0 := le_antisymm h (Fin.zero_le a)
      rfl
    | succ j ih =>
      intro a h ha hb
      by_cases same : a = j.succ
      · subst a
        rfl
      have before : a ≤ j.castSucc := by
        have strict : a < j.succ := lt_of_le_of_ne h same
        exact Nat.le_of_lt_succ strict
      have middle := interval before (by exact Fin.castSucc_le_succ j) ha hb
      exact (ih a before ha middle).trans
        (congrFun (agree j) (⟨e, middle, hb⟩ : seam active j))
  rcases le_total i k with h | h
  · exact forward k i h hi hk
  · exact (forward i k h hk hi).symm

/-- The restriction range equals the kernel of *adjacent* jumps, even if the ambient
edge type includes unused IDs. -/
theorem range_restrict_eq_ker (interval : RunningIntersection active) :
    LinearMap.range (restrict (F := F) active) = LinearMap.ker (jump active) := by
  classical
  ext x
  rw [mem_ker_jump]
  constructor
  · rintro ⟨g, rfl⟩
    exact restrict_matched active g
  · intro agree
    let g (e : E) : F := if occ : ∃ i, e ∈ active i then
      x occ.choose ⟨e, occ.choose_spec⟩ else 0
    refine ⟨g, ?_⟩
    funext i e
    change g e.val = x i e
    have occ : ∃ j, e.val ∈ active j := ⟨i, e.property⟩
    simpa only [g, dif_pos occ] using
      equal_on_occurrences active interval agree occ.choose_spec e.property

/-- If every global ID is used, a matched field has exactly one global preimage. -/
theorem existsUnique_global (interval : RunningIntersection active)
    (cover : ∀ e, ∃ i, e ∈ active i) {x : Fields active F} (agree : Matched active x) :
    ∃! g, restrict active g = x := by
  have hr := (mem_ker_jump active x).mpr agree
  rw [← range_restrict_eq_ker active interval] at hr
  obtain ⟨g, rfl⟩ := hr
  refine ⟨g, rfl, ?_⟩
  intro f hf
  funext e
  obtain ⟨i, he⟩ := cover e
  exact congrFun (congrFun hf i) ⟨e, he⟩


/-- The chart keeps each incident seam edge once, even when it belongs to both seams. -/
def boundary (i : Fin (n+1)) : Set E :=
  {e | e ∈ active i ∧ ∃ j : Fin n, (i = j.castSucc ∨ i = j.succ) ∧ e ∈ seam active j}

def trace (i : Fin (n+1)) : Local active F i →ₗ[F] (boundary active i → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

def leftPort (j : Fin n) : (boundary active j.castSucc → F) →ₗ[F] (seam active j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1, j, Or.inl rfl, e.property⟩

def rightPort (j : Fin n) : (boundary active j.succ → F) →ₗ[F] (seam active j → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.2, j, Or.inr rfl, e.property⟩

variable {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n+1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  (A : (i : Fin (n+1)) → BilinForm F (Local active F i))
  (work : (i : Fin (n+1)) → Local active F i →ₗ[F] W)
  {P : (i : Fin (n+1)) → Local active F i →ₗ[F] S i}

/-- The product-space Gram and work form are assembled from individual patches. -/
def chainForm : BilinForm F (Fields active F) :=
  ∑ i, (A i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

@[simp] theorem chainForm_apply (x v : Fields active F) :
    chainForm active A x v = ∑ i, A i (x i) (v i) := by
  simp [chainForm, LinearMap.sum_apply]

def chainWork : Fields active F →ₗ[F] W :=
  ∑ i, (work i).comp (LinearMap.proj i)

@[simp] theorem chainWork_apply (x : Fields active F) :
    chainWork active work x = ∑ i, work i (x i) := by
  simp [chainWork, LinearMap.sum_apply]

variable {A work} (c : ∀ i, Chart (A i) (trace active i) (work i) (P i))

def lifted (s : (i : Fin (n+1)) → S i) : Fields active F := fun i => (c i).lift (s i)

def reducedEnergy (s : (i : Fin (n+1)) → S i) : F :=
  ∑ i, (c i).sectionOf.reducedForm (s i) (s i)

theorem energy_lifted (s : (i : Fin (n+1)) → S i) :
    chainForm active A (lifted active c s) (lifted active c s) = reducedEnergy active c s := by
  rw [chainForm_apply]
  rfl

/-- Chart projection preserves the individual seam traces, including both sides of
an interior patch. -/
theorem matched_project {x : Fields active F} (agree : Matched active x) :
    Matched active (lifted active c fun i => P i (x i)) := by
  intro j
  let t := fun i => trace active i (x i)
  calc
    _ = leftPort active j (t j.castSucc) :=
      congrArg (leftPort active j) ((c j.castSucc).traceFactor _).symm
    _ = rightPort active j (t j.succ) := agree j
    _ = _ := congrArg (rightPort active j) ((c j.succ).traceFactor _)

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem chainForm_isPosSemidef (psd : ∀ i, (A i).IsPosSemidef) :
    (chainForm active A).IsPosSemidef where
  eq x v := by simp only [chainForm_apply]; exact Finset.sum_congr rfl fun i _ => (psd i).isSymm.eq _ _
  nonneg x := by
    rw [chainForm_apply]
    exact Finset.sum_nonneg fun i _ => (psd i).isNonneg.nonneg _

/-- One global coefficient vector realizes the prescribed total work within budget
exactly when compatible reduced chart vectors do. -/
theorem global_primal_iff (interval : RunningIntersection active)
    (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F) :
    (∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ s, Matched active (lifted active c s) ∧ chainWork active work (lifted active c s) = b ∧
      reducedEnergy active c s ≤ budget := by
  constructor
  · rintro ⟨g, hw, he⟩
    let x := restrict active g
    refine ⟨fun i => P i (x i), matched_project active c (restrict_matched active g), ?_, ?_⟩
    · rw [← hw, chainWork_apply, chainWork_apply]
      exact Finset.sum_congr rfl fun i _ => ((c i).workFactor (x i)).symm
    · exact (Finset.sum_le_sum fun i _ => (c i).sectionOf.minimal (psd i) (x i)).trans
        ((chainForm_apply active A x x) ▸ he)
  · rintro ⟨s, hm, hw, he⟩
    have hr := (mem_ker_jump active _).mpr hm
    rw [← range_restrict_eq_ker active interval] at hr
    obtain ⟨g, hg⟩ := hr
    exact ⟨g, by simpa only [hg] using hw, by simpa only [hg, energy_lifted] using he⟩

end Ordered

/-- Each seam has its own covector on the common, globally oriented trace. -/
abbrev Reactions := (j : Fin n) → (seam active j → F) →ₗ[F] F

variable (ρ : Reactions (F := F) active)

/-- Exterior ends carry zero force. Each interior patch receives the outgoing reaction
minus the incoming reaction, both on its single retained boundary trace. -/
def outgoing : (i : Fin (n+1)) → (boundary active i → F) →ₗ[F] F :=
  Fin.snoc (α := fun i => (boundary active i → F) →ₗ[F] F)
    (fun j => (ρ j).comp (leftPort active j)) 0

def incoming : (i : Fin (n+1)) → (boundary active i → F) →ₗ[F] F :=
  Fin.cons (α := fun i => (boundary active i → F) →ₗ[F] F)
    0 (fun j => (ρ j).comp (rightPort active j))

def reaction (i : Fin (n+1)) : (boundary active i → F) →ₗ[F] F :=
  outgoing active ρ i - incoming active ρ i

/-- In the patch sum, reindex the outgoing and incoming terms over the same seams.
Cancellation uses trace agreement separately on each seam, including when a global
edge supports several reactions. -/
theorem reactions_telescope {x : Fields active F} (agree : Matched active x) :
    ∑ i, reaction active ρ i (trace active i (x i)) = 0 := by
  simp only [reaction, LinearMap.sub_apply, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun i => outgoing active ρ i (trace active i (x i))),
    Fin.sum_univ_succ (fun i => incoming active ρ i (trace active i (x i)))]
  simp only [outgoing, incoming, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ,
    LinearMap.comp_apply, LinearMap.zero_apply, add_zero, zero_add, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => congrArg (ρ j) (agree j)

/-- A single covector acts on the original work space at every patch. The retained adjoint
fields agree on the common edges and satisfy the signed local balance. -/
structure ReducedAdjoint (z : (i : Fin (n+1)) → S i) (y : W →ₗ[F] F) : Prop where
  matched : Matched active (lifted active c z)
  station : ∀ i q, (c i).sectionOf.reducedForm (z i) q =
    y (work i ((c i).lift q)) + reaction active ρ i (trace active i ((c i).lift q))

namespace ReducedAdjoint

variable {c ρ} {z : (i : Fin (n+1)) → S i} {y : W →ₗ[F] F}
  (h : ReducedAdjoint active c ρ z y)

/-- A checker may test the adjoint covector equation on each retained basis row.
Symmetry converts its row-times-vector product to the stationary variation. -/
theorem ofBasis {I : Fin (n+1) → Type*} (basis : ∀ i, Module.Basis (I i) F (S i))
    (symm : ∀ i, (A i).IsSymm) (agree : Matched active (lifted active c z))
    (rows : ∀ i a, (c i).sectionOf.reducedForm (basis i a) (z i) =
      y (work i ((c i).lift (basis i a))) +
        reaction active ρ i (trace active i ((c i).lift (basis i a)))) :
    ReducedAdjoint active c ρ z y := by
  refine ⟨agree, ?_⟩
  intro i
  have eq : (c i).sectionOf.reducedForm (z i) =
      (y.comp (work i) + (reaction active ρ i).comp (trace active i)).comp (c i).lift := by
    apply (basis i).ext
    intro a
    exact ((symm i).eq _ _).trans (rows i a)
  exact LinearMap.congr_fun eq

include h

/-- Reduced stationarity implies local balance on every full-patch variation. -/
theorem full_local (i : Fin (n+1)) (v : Local active F i) :
    A i ((c i).lift (z i)) v = y (work i v) + reaction active ρ i (trace active i v) :=
  ((c i).adjoint_iff (z i) y (reaction active ρ i)).mp (h.station i) v

/-- The same adjoint identity holds on every global variation. -/
theorem equilibrated : WorkCurlBudget.Equilibrated (chainForm active A) (restrict active)
    ((chainWork active work).comp (restrict active)) (lifted active c z) y := by
  intro g
  rw [chainForm_apply, LinearMap.comp_apply, chainWork_apply, map_sum]
  simp only [lifted, h.full_local active, Finset.sum_add_distrib,
    reactions_telescope active ρ (restrict_matched active g), add_zero]

/-- The locally certified adjoint itself is a single globally oriented field. -/
theorem exists_global_adjoint (interval : RunningIntersection active) :
    ∃ g : E → F, restrict active g = lifted active c z ∧
      WorkCurlBudget.Equilibrated (chainForm active A) (restrict active)
        ((chainWork active work).comp (restrict active)) (restrict active g) y := by
  have hr := (mem_ker_jump active _).mpr h.matched
  rw [← range_restrict_eq_ker active interval] at hr
  obtain ⟨g, hg⟩ := hr
  exact ⟨g, hg, hg ▸ h.equilibrated active⟩

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F] (psd : ∀ i, (A i).IsPosSemidef)

include psd

/-- Every work-feasible global field satisfies the dual product bound. -/
theorem lower_product {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b) :
    (y b)^2 ≤ reducedEnergy active c z *
      chainForm active A (restrict active g) (restrict active g) := by
  exact (energy_lifted active c z) ▸
    WorkCurlBudget.lower_product (chainForm_isPosSemidef active psd) (h.equilibrated active) hw

/-- A strict denominator-free product excludes the closed budget, including for a
zero-energy witness. -/
theorem excludes (b : W) (budget : F) (strict : budget * reducedEnergy active c z < (y b)^2) :
    ¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget := by
  rintro ⟨g, hw, he⟩
  have nonneg : 0 ≤ reducedEnergy active c z := (energy_lifted active c z) ▸
    (chainForm_isPosSemidef active psd).isNonneg.nonneg (lifted active c z)
  exact strict.not_ge ((h.lower_product active psd hw).trans
    ((mul_le_mul_of_nonneg_left he nonneg).trans_eq (mul_comm _ _)))

/-- At zero dual energy, a nonzero signed pairing excludes this work at every budget. -/
theorem zero_energy_work_infeasible {b : W} (zero : reducedEnergy active c z = 0)
    (pairing : y b ≠ 0) : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b :=
  WorkCurlBudget.work_infeasible_of_zero_energy (chainForm_isPosSemidef active psd)
    (h.equilibrated active) ((energy_lifted active c z).trans zero) pairing

/-- Matching positive-energy bounds certify the attained global minimum on the full work fiber. -/
theorem least_energy {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b)
    (pos : 0 < reducedEnergy active c z)
    (matched : (y b)^2 = reducedEnergy active c z *
      chainForm active A (restrict active g) (restrict active g)) :
    IsLeast {e : F | ∃ f : E → F, chainWork active work (restrict active f) = b ∧
        chainForm active A (restrict active f) (restrict active f) = e}
      ((y b)^2 / reducedEnergy active c z) := by
  rw [← energy_lifted active c z] at pos matched ⊢
  exact WorkCurlBudget.least_energy_of_matching_bounds (chainForm_isPosSemidef active psd)
    (h.equilibrated active) hw pos matched

end Ordered
end ReducedAdjoint
end

namespace Disconnected

/-- The middle patch omits the one edge used at both ends. -/
def active (i : Fin 3) : Set Unit := fun _ => i ≠ 1

private def first : active 0 := ⟨(), by change (_ : Fin 3) ≠ 1; decide⟩
private def last : active 2 := ⟨(), by change (_ : Fin 3) ≠ 1; decide⟩

/-- Both seams are empty. Independent endpoint copies can report unit signed work,
whereas every global coefficient has endpoint difference zero. -/
theorem false_admissibility :
    (∃ x : Fields active ℚ, Matched active x ∧ x 2 last - x 0 first = 1) ∧
      ¬ ∃ g : Unit → ℚ, restrict active g 2 last - restrict active g 0 first = 1 := by
  constructor
  · refine ⟨fun i _ => if i = 2 then 1 else 0, ?_, by norm_num [show (0 : Fin 3) ≠ 2 by decide]⟩
    intro j
    funext e
    have hs := e.property
    fin_cases j
    · exact (hs.2 rfl).elim
    · exact (hs.1 rfl).elim
  · rintro ⟨g, hg⟩
    change g () - g () = 1 at hg
    simp at hg

end Disconnected

namespace Physical

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness

noncomputable section

variable {n : ℕ} {C E W : Type*} [Fintype C] [Fintype E] {cells : C → Tet}
  (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Fin (n+1)) (h : ℝ)

/-- The fibers of a single ownership map partition all target cells. -/
def ownedCells (i : Fin (n+1)) : Finset C := Finset.univ.filter fun c => owner c = i

abbrev active (i : Fin (n+1)) := frame.active (ownedCells owner i)
abbrev curl (i : Fin (n+1)) := localCurl frame (ownedCells owner i) h
abbrev work (i : Fin (n+1)) := localWork frame tests (ownedCells owner i) h

theorem partition_work (g : E → ℝ) :
    chainWork (active frame owner) (work frame tests owner h) (restrict (active frame owner) g) =
      targetWork frame tests Finset.univ h g := by
  rw [chainWork_apply]
  calc
    _ = ∑ i, targetWork frame tests (ownedCells owner i) h g :=
      Finset.sum_congr rfl fun i _ => targetWork_extend_restrict frame tests (ownedCells owner i) h g
    _ = _ := by
      funext w
      rw [Finset.sum_apply]
      simp only [targetWork_apply, ownedCells, ← Finset.mul_sum, Finset.sum_fiberwise]

theorem partition_curl (g f : E → ℝ) :
    chainForm (active frame owner) (curl frame owner h)
      (restrict (active frame owner) g) (restrict (active frame owner) f) =
      patchCurlForm cells frame.incident Finset.univ h g f := by
  rw [chainForm_apply]
  calc
    _ = ∑ i, patchCurlForm cells frame.incident (ownedCells owner i) h g f :=
      Finset.sum_congr rfl fun i _ => localCurl_restrict frame (ownedCells owner i) h g f
    _ = _ := by simp only [patchCurlForm_apply, ownedCells, Finset.sum_fiberwise]

variable {S : Fin (n+1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℝ (S i)]

abbrev PatchChart (P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i) (i : Fin (n+1)) :=
  Chart (curl frame owner h i) (trace (active frame owner) i) (work frame tests owner h i) (P i)

variable {P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i}
  (c : ∀ i, PatchChart frame tests owner h P i)

def ReducedFeasible (b : W → ℝ) (budget : ℝ) : Prop :=
  ∃ s, Matched (active frame owner) (lifted (active frame owner) c s) ∧
    chainWork (active frame owner) (work frame tests owner h) (lifted (active frame owner) c s) = b ∧
    reducedEnergy (active frame owner) c s ≤ budget

/-- The trace-compatible reduced charts are equivalent to physical weak-curl feasibility
in the registered target span, for every signed work vector and every budget. -/
theorem budget_iff (mesh : CertifiedMesh frame h) (interval : RunningIntersection (active frame owner))
    (b : W → ℝ) (budget : ℝ) :
    Feasible frame tests h b budget ↔ ReducedFeasible frame tests owner h c b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [partition_work, partition_curl, ReducedFeasible] using
    global_primal_iff (active frame owner) c interval
      (fun i => localCurl_isPosSemidef frame (ownedCells owner i) h mesh.facets.positive) b budget

variable {c} {ρ : Reactions (F := ℝ) (active frame owner)} {z : ∀ i, S i}
  {y : (W → ℝ) →ₗ[ℝ] ℝ} (adj : ReducedAdjoint (active frame owner) c ρ z y)

include adj in
/-- Strict exclusion for the physical target field and its distributional curl. -/
theorem excludes (mesh : CertifiedMesh frame h) (b : W → ℝ) (budget : ℝ)
    (strict : budget * reducedEnergy (active frame owner) c z < (y b)^2) :
    ¬ Feasible frame tests h b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [partition_work, partition_curl] using adj.excludes (active frame owner)
    (fun i => localCurl_isPosSemidef frame (ownedCells owner i) h mesh.facets.positive) b budget strict

section Original

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq C]
  {sources : I → Tet} {child : K → Tet} {row : K → I} {col : K → C}
  (cert : Certificate sources cells child row col) (source : Frame sources J)
  (coefficients : J → ℝ) (mesh : CertifiedMesh frame h)

include cert mesh

/-- Both budgets use the source integral fixed by the same certified common refinement. -/
theorem original_budget_iff (interval : RunningIntersection (active frame owner))
    (b : W → ℝ) (budget : ℝ)
    (receipt : b = originalWork source frame tests child row col h coefficients) :
    Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget ↔
      ReducedFeasible frame tests owner h c b budget := by
  rw [receipt, certified_source_work frame tests h cert source coefficients mesh.facets.positive]
  exact budget_iff frame tests owner h c mesh interval _ budget

include adj in
theorem excludes_original (b : W → ℝ) (budget : ℝ)
    (receipt : b = originalWork source frame tests child row col h coefficients)
    (strict : budget * reducedEnergy (active frame owner) c z < (y b)^2) :
    ¬ Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget := by
  rw [← certified_source_work frame tests h cert source coefficients mesh.facets.positive, ← receipt]
  exact excludes frame tests owner h adj mesh b budget strict

end Original
end
end Physical
end Max.WhitneyPatchChainSoundness

/-- info: 'Max.WhitneyPatchChainSoundness.range_restrict_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.range_restrict_eq_ker

/-- info: 'Max.WhitneyPatchChainSoundness.existsUnique_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.existsUnique_global

/-- info: 'Max.WhitneyPatchChainSoundness.global_primal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.global_primal_iff

/-- info: 'Max.WhitneyPatchChainSoundness.reactions_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.reactions_telescope

/-- info: 'Max.WhitneyPatchChainSoundness.ReducedAdjoint.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.ReducedAdjoint.ofBasis

/-- info: 'Max.WhitneyPatchChainSoundness.ReducedAdjoint.exists_global_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.ReducedAdjoint.exists_global_adjoint

/-- info: 'Max.WhitneyPatchChainSoundness.ReducedAdjoint.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.ReducedAdjoint.excludes

/-- info: 'Max.WhitneyPatchChainSoundness.ReducedAdjoint.zero_energy_work_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.ReducedAdjoint.zero_energy_work_infeasible

/-- info: 'Max.WhitneyPatchChainSoundness.ReducedAdjoint.least_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.ReducedAdjoint.least_energy

/-- info: 'Max.WhitneyPatchChainSoundness.Disconnected.false_admissibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.Disconnected.false_admissibility

/-- info: 'Max.WhitneyPatchChainSoundness.Physical.original_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.Physical.original_budget_iff

/-- info: 'Max.WhitneyPatchChainSoundness.Physical.excludes_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainSoundness.Physical.excludes_original
