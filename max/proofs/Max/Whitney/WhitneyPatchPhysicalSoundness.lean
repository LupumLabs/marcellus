import Max.Heat.PatchCurlChartSoundness
import Max.Whitney.WhitneyPatchPhysicalWork
import Max.Whitney.WhitneyPatchMeshAssembly

/-! The same oriented frame and cell partition determine the work and curl forms
on which stationary replay operates. -/

namespace Max.WhitneyPatchPhysicalSoundness

open Matrix MeasureTheory
open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchWeakCurl
open PatchCurlChartSoundness PatchCurlChartSoundness.ActiveEdges WorkCurlCondensation
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {C E W : Type*} [Fintype C] [Fintype E] {cells : C → Tet}

/-- Physical work of an original field in the fixed target test frame. -/
def sourceIntegral {I J : Type*} [Fintype I] [Fintype J] {sources : I → Tet}
    (source : Frame sources J) (frame : Frame cells E) (tests : W → E → ℝ)
    (coefficients : J → ℝ) (h : ℝ) : W → ℝ := fun r =>
  ∑ i, ∑ c, ∫ x in (fun p : Point => h • p) '' (carrier (sources i) ∩ carrier (cells c)),
    scaledForm h (source.field i coefficients) x ⬝ᵥ scaledForm h (frame.field c (tests r)) x

variable (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Bool) (h : ℝ)

/-- The registered work form evaluates on one assembled field. -/
theorem targetWork_physical (mesh : CertifiedMesh frame h) (x : E → ℝ) (r : W) :
    targetWork frame tests Finset.univ h x r = ∫ p in meshDomain cells h,
      field frame h (tests r) p ⬝ᵥ field frame h x p := by
  rw [targetWork_eq_integral frame tests Finset.univ h mesh.facets.positive]
  exact (assembled_pairing _ (fun c => cell_compact (cells c) h) mesh.disjoint _ _
    (continuous_cellField frame h (tests r)) (continuous_cellField frame h x)).symm

/-- The registered curl form pairs the weak curls of two assembled fields. -/
theorem curlForm_physical (mesh : CertifiedMesh frame h) (x y : E → ℝ) :
    patchCurlForm cells frame.incident Finset.univ h x y = ∫ p in meshDomain cells h,
      fieldCurl frame h x p ⬝ᵥ fieldCurl frame h y p := by
  rw [global_curl_physical frame h mesh.facets.positive]
  exact (assembled_pairing _ (fun c => cell_compact (cells c) h) mesh.disjoint _ _
    (continuous_cellCurl frame h x) (continuous_cellCurl frame h y)).symm

/-- A target field in the span of the registered edge basis realizes the work
and has weak curl within budget. Unregistered edge coefficients are zero. -/
def Feasible (b : W → ℝ) (budget : ℝ) : Prop :=
  ∃ g : E → ℝ,
    HasWeakCurl (meshDomain cells h) (field frame h g) (fieldCurl frame h g) ∧
    (∀ r, (∫ p in meshDomain cells h, field frame h (tests r) p ⬝ᵥ field frame h g p) = b r) ∧
    (∫ p in meshDomain cells h, fieldCurl frame h g p ⬝ᵥ fieldCurl frame h g p) ≤ budget

theorem feasible_iff_assembled (mesh : CertifiedMesh frame h) (b : W → ℝ) (budget : ℝ) :
    Feasible frame tests h b budget ↔
      ∃ g, targetWork frame tests Finset.univ h g = b ∧
        patchCurlForm cells frame.incident Finset.univ h g g ≤ budget := by
  simp only [Feasible, targetWork_physical frame tests h mesh, curlForm_physical frame h mesh,
    funext_iff, mesh.hasWeakCurl, true_and]

/-- Active edge supports of the two owners in the common target frame. -/
abbrev support (patch : Bool) := frame.active (owned owner patch)

variable {S₁ S₂ : Type*} [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₂] [Module ℝ S₂]

abbrev LeftChart (P : (support frame owner false → ℝ) →ₗ[ℝ] S₁) :=
  Chart (localCurl frame (owned owner false) h) (leftTrace (support frame owner false) (support frame owner true))
    (localWork frame tests (owned owner false) h) P

abbrev RightChart (P : (support frame owner true → ℝ) →ₗ[ℝ] S₂) :=
  Chart (localCurl frame (owned owner true) h) (rightTrace (support frame owner false) (support frame owner true))
    (localWork frame tests (owned owner true) h) P

variable {P₁ : (support frame owner false → ℝ) →ₗ[ℝ] S₁} {P₂ : (support frame owner true → ℝ) →ₗ[ℝ] S₂}

/-- The reduced witnesses agree on shared traces, realize the total signed work,
and obey the sum of the squared curl energies of the two stationary lifts. -/
def ReducedFeasible (left : LeftChart frame tests owner h P₁) (right : RightChart frame tests owner h P₂)
    (b : W → ℝ) (budget : ℝ) : Prop :=
  ∃ s q, leftTrace (support frame owner false) (support frame owner true) (left.lift s) =
      rightTrace (support frame owner false) (support frame owner true) (right.lift q) ∧
    localWork frame tests (owned owner false) h (left.lift s) +
      localWork frame tests (owned owner true) h (right.lift q) = b ∧
    left.sectionOf.reducedForm s s + right.sectionOf.reducedForm q q ≤ budget

/-- A reduced primal verdict is equivalent to global feasibility in physical integral units. -/
theorem budget_iff (mesh : CertifiedMesh frame h)
    (left : LeftChart frame tests owner h P₁) (right : RightChart frame tests owner h P₂)
    (b : W → ℝ) (budget : ℝ) :
    Feasible frame tests h b budget ↔ ReducedFeasible frame tests owner h left right b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  have eq := global_primal_iff (support frame owner false) (support frame owner true) left right
    (localCurl_isPosSemidef frame (owned owner false) h mesh.facets.positive)
    (localCurl_isPosSemidef frame (owned owner true) h mesh.facets.positive) b budget
  constructor
  · rintro ⟨g, hw, he⟩
    exact eq.mp ⟨g, (partition_work frame tests owner h g).trans hw,
      (partition_curl frame owner h g g).trans_le he⟩
  · intro reduced
    obtain ⟨g, hw, he⟩ := eq.mpr reduced
    exact ⟨g, (partition_work frame tests owner h g).symm.trans hw,
      (partition_curl frame owner h g g).symm.trans_le he⟩

/-- A reduced adjoint excludes fields in the registered target span at this work and budget. -/
theorem excludes (mesh : CertifiedMesh frame h)
    {left : LeftChart frame tests owner h P₁} {right : RightChart frame tests owner h P₂}
    {z : S₁} {u : S₂} {y : (W → ℝ) →ₗ[ℝ] ℝ}
    {reaction : ((support frame owner false ∩ support frame owner true : Set E) → ℝ) →ₗ[ℝ] ℝ}
    (witness : ReducedAdjoint left right z u y reaction) (b : W → ℝ) (budget : ℝ)
    (strict : budget * (left.sectionOf.reducedForm z z + right.sectionOf.reducedForm u u) < (y b)^2) :
    ¬ Feasible frame tests h b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  rintro ⟨g, hw, he⟩
  have lower := witness.excludes (localCurl_isPosSemidef frame (owned owner false) h mesh.facets.positive)
    (localCurl_isPosSemidef frame (owned owner true) h mesh.facets.positive) b budget strict
  let p := restrictPair (support frame owner false) (support frame owner true) g
  exact lower ⟨p.1, p.2, rfl, (partition_work frame tests owner h g).trans hw,
    (partition_curl frame owner h g g).trans_le he⟩

section Original

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq C]
  {sources : I → Tet} {child : K → Tet} {row : K → I} {col : K → C}

/-- The original receipt computed from the rational cross Gram equals the physical source integral. -/
theorem certified_source_work (cert : Certificate sources cells child row col)
    (source : Frame sources J) (coefficients : J → ℝ) (hh : 0 < h) :
    originalWork source frame tests child row col h coefficients = sourceIntegral source frame tests coefficients h :=
  funext fun r => originalWork_eq_integral cert source frame tests h hh coefficients r

/-- The original source moments are fixed by the registered common refinement. The same receipt
is used when the chart is queried at a new budget. -/
theorem original_budget_iff (cert : Certificate sources cells child row col)
    (source : Frame sources J) (coefficients : J → ℝ) (mesh : CertifiedMesh frame h)
    (left : LeftChart frame tests owner h P₁) (right : RightChart frame tests owner h P₂)
    (budget : ℝ) (b : W → ℝ) (receipt : b = originalWork source frame tests child row col h coefficients) :
    Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget ↔
      ReducedFeasible frame tests owner h left right b budget := by
  rw [receipt, certified_source_work frame tests h cert source coefficients mesh.facets.positive]
  exact budget_iff frame tests owner h mesh left right _ budget

theorem excludes_original (cert : Certificate sources cells child row col)
    (source : Frame sources J) (coefficients : J → ℝ) (mesh : CertifiedMesh frame h)
    {left : LeftChart frame tests owner h P₁} {right : RightChart frame tests owner h P₂}
    {z : S₁} {u : S₂} {y : (W → ℝ) →ₗ[ℝ] ℝ}
    {reaction : ((support frame owner false ∩ support frame owner true : Set E) → ℝ) →ₗ[ℝ] ℝ}
    (witness : ReducedAdjoint left right z u y reaction) (b : W → ℝ) (budget : ℝ)
    (receipt : b = originalWork source frame tests child row col h coefficients)
    (strict : budget * (left.sectionOf.reducedForm z z + right.sectionOf.reducedForm u u) < (y b)^2) :
    ¬ Feasible frame tests h (sourceIntegral source frame tests coefficients h) budget := by
  rw [← certified_source_work frame tests h cert source coefficients mesh.facets.positive, ← receipt]
  exact excludes frame tests owner h mesh witness b budget strict

end Original

end

end Max.WhitneyPatchPhysicalSoundness

/-- info: 'Max.WhitneyPatchPhysicalSoundness.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalSoundness.budget_iff

/-- info: 'Max.WhitneyPatchPhysicalSoundness.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalSoundness.excludes

/-- info: 'Max.WhitneyPatchPhysicalSoundness.certified_source_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalSoundness.certified_source_work

/-- info: 'Max.WhitneyPatchPhysicalSoundness.original_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalSoundness.original_budget_iff

/-- info: 'Max.WhitneyPatchPhysicalSoundness.excludes_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalSoundness.excludes_original
