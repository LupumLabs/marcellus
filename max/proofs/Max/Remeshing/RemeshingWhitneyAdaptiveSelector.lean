import Max.Remeshing.RemeshingAdaptiveHaloContinuity
import Max.Remeshing.RemeshingAdaptiveHaloStrip
import Max.Remeshing.RemeshingIncrementalContraction

/-! Exact circulation first, then all unchanged Whitney coefficients if their fiber fits. -/

namespace Max.RemeshingWhitneyAdaptiveSelector

open LinearMap (BilinForm)
open RemeshingAdaptiveHalo
open RemeshingWhitneyWriteHaloStrip
open scoped BigOperators

noncomputable section
set_option autoImplicit false

variable {n : ℕ}

private def circulationRows (n : ℕ) : Coarse n →ₗ[ℝ] (Cell n → ℝ) :=
  LinearMap.pi fun c => ∑ k : Fin 3,
    let e := coarseIncidence c k
    if e.2 then LinearMap.proj e.1 else -LinearMap.proj e.1

private theorem circulationRows_apply (y : Coarse n) (c : Cell n) :
    circulationRows n y c = curl y c := by
  simp only [circulationRows, LinearMap.pi_apply, LinearMap.sum_apply, curl, coarseLocal, signed]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

private def copyRows (n : ℕ) : Coarse n →ₗ[ℝ] (Common n → ℝ) :=
  LinearMap.pi fun e => LinearMap.proj (.inl e)

private def groups (n : ℕ) : List (Submodule ℝ (Coarse n)) :=
  [(circulationRows n).ker, (copyRows n).ker]

private theorem fine_nonneg (x : Fine n) : 0 ≤ fineMass n x x := by
  by_cases zero : x = 0
  · simp [zero]
  · exact ((fine_metric n).pos x zero).le

/-- Keep every base-cell circulation. Copy the common electric rows whenever their joint fiber fits. -/
def remap (n : ℕ) (x : Fine n) : Coarse n :=
  selectKernels (coarse_metric n) (fineMass n x x) (groups n) (agglomerate n x) (project n x)

theorem energy_nonincreasing (x : Fine n) :
    coarseMass n (remap n x) (remap n x) ≤ fineMass n x x :=
  selectKernels_energy_le (coarse_metric n) (fine_nonneg x) _ _ _

theorem reproduces (y : Coarse n) : remap n (inject n y) = y := by
  rw [remap, inject_isometry, agglomerate_inject, project_inject]
  exact selectKernels_of_fits (coarse_metric n) (groups n) y le_rfl

private theorem circulation_equations (x : Fine n) (y : Coarse n) :
    y - agglomerate n x ∈ (circulationRows n).ker ↔
      ∀ c, curl y c = fluxSum n (fineCurl x) c := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, funext_iff]
  simp only [circulationRows_apply, curl_agglomerate]

private theorem copy_equations (x : Fine n) (y : Coarse n) :
    y - agglomerate n x ∈ (copyRows n).ker ↔ ∀ e : Common n, y (.inl e) = x (.inl e) := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, funext_iff]
  rfl

theorem curl_remap (x : Fine n) (c : Cell n) :
    curl (remap n x) c = fluxSum n (fineCurl x) c := by
  let first := [(circulationRows n).ker]
  let rest := [(copyRows n).ker]
  have feasible : ∃ y, y - agglomerate n x ∈ remainingKernel ⊤ first ∧
      coarseMass n y y ≤ fineMass n x x := by
    refine ⟨project n x, ?_, electric_contractive n x⟩
    simpa only [first, remainingKernel, List.foldl_cons, List.foldl_nil, top_inf_eq] using
      (circulation_equations x _).mpr (curl_project x)
  have fits := (representative_fits_iff (coarse_metric n) (remainingKernel ⊤ first) _ _).mpr feasible
  have selected := (selectKernels_prefix_iff (coarse_metric n) (fine_nonneg x)
    first rest (agglomerate n x) (project n x)).mpr fits
  apply (circulation_equations x _).mp ?_ c
  simpa [remap, groups, first, rest, remainingKernel] using selected

/-- The copy verdict compares with every output satisfying the protected circulation. -/
theorem copies_iff_feasible (x : Fine n) :
    (∀ e : Common n, remap n x (.inl e) = x (.inl e)) ↔
      ∃ y : Coarse n, coarseMass n y y ≤ fineMass n x x ∧
        (∀ c, curl y c = fluxSum n (fineCurl x) c) ∧ (∀ e : Common n, y (.inl e) = x (.inl e)) := by
  constructor
  · intro copies
    exact ⟨remap n x, energy_nonincreasing x, curl_remap x, copies⟩
  · rintro ⟨y, energy, circulates, copies⟩
    have rows : y - agglomerate n x ∈ remainingKernel ⊤ (groups n) := by
      simpa only [groups, remainingKernel, List.foldl_cons, List.foldl_nil, top_inf_eq,
        Submodule.mem_inf] using And.intro ((circulation_equations x y).mpr circulates)
          ((copy_equations x y).mpr copies)
    have fits := (representative_fits_iff (coarse_metric n) (remainingKernel ⊤ (groups n)) _ _).mpr
      ⟨y, rows, energy⟩
    have selected := (selectKernels_prefix_iff (coarse_metric n) (fine_nonneg x)
      (groups n) [] (agglomerate n x) (project n x)).mpr fits
    have both : remap n x - agglomerate n x ∈ (circulationRows n).ker ∧
        remap n x - agglomerate n x ∈ (copyRows n).ker := by
      simpa [remap, groups, remainingKernel] using selected
    exact (copy_equations x _).mp both.2

theorem physical_energy (x : Fine n) (b : FineCell n → ℝ) :
    coarseMass n (remap n x) (remap n x) + coarseFluxEnergy (fluxSum n b) ≤
      fineMass n x x + fineFluxEnergy b := by
  linarith only [energy_nonincreasing x, magnetic_defect b,
    sq_nonneg (b (.inr true) - b (.inr false))]

theorem continuous_remap (n : ℕ) : Continuous (remap n) := by
  apply continuous_selectKernels (coarse_metric n) (groups n)
  · exact (agglomerate n).continuous_of_finiteDimensional
  · exact (project n).continuous_of_finiteDimensional
  · exact (fineMass n).toContinuousBilinearMap.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  · exact fine_nonneg

/-- The continuous selector copies the same controlled field as the five-coefficient test. -/
theorem copy_control (n : ℕ) : ∀ e : Common n,
    remap n (RemeshingAdaptiveHaloStrip.copyInput n 1) (.inl e) =
      RemeshingAdaptiveHaloStrip.copyInput n 1 (.inl e) := by
  let x := RemeshingAdaptiveHaloStrip.copyInput n 1
  exact (copies_iff_feasible x).mpr ⟨RemeshingAdaptiveHaloStrip.remap n x,
    RemeshingAdaptiveHaloStrip.energy_nonincreasing n x, RemeshingAdaptiveHaloStrip.curl_remap x,
    (RemeshingAdaptiveHaloStrip.copy_control n).2.2.1⟩

/-- Continuous state-dependent copying on this native strip still changes gain on differences. -/
theorem not_difference_contractive (n : ℕ) : ¬ ∀ x y : Fine n,
    coarseMass n (remap n x - remap n y) (remap n x - remap n y) ≤ fineMass n (x-y) (x-y) := by
  let x := RemeshingAdaptiveHaloStrip.copyInput n 1
  have h := RemeshingAdaptiveHaloStrip.copy_control n
  have copies := copy_control n (far n)
  intro contracts
  have same := RemeshingIncrementalContraction.eq_massAdjoint_of_difference_contraction
    (nested n) mass_adjoint reproduces contracts
  exact h.2.2.2.2 ((h.2.2.1 (far n)).trans (copies.symm.trans
    (congrArg (fun R : Fine n → Coarse n => R x (.inl (far n))) same)))

end
end Max.RemeshingWhitneyAdaptiveSelector

/-- info: 'Max.RemeshingWhitneyAdaptiveSelector.copies_iff_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAdaptiveSelector.copies_iff_feasible

/-- info: 'Max.RemeshingWhitneyAdaptiveSelector.continuous_remap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAdaptiveSelector.continuous_remap

/-- info: 'Max.RemeshingWhitneyAdaptiveSelector.not_difference_contractive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAdaptiveSelector.not_difference_contractive
