import Navier.Semantics.FreeSurfaceWeightedCandidateComparison
import Navier.Semantics.FreeSurfaceWeightedEnergy

/-! Actual receipt prefixes assembled in the countable weighted state space. -/

namespace Navier.Semantics.FreeSurfaceWeightedCandidateHistory

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateComparison FreeSurfaceModalCandidatePrefix
  FreeSurfaceSourcePrefix FreeSurfaceWeightedCandidateComparison FreeSurfaceModeIndex
  FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeTractionContinuous
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

noncomputable section

def formTransport {p q : Point} (same : p = q) (k : Frequency) : W p k ≃ₗᵢ[ℝ] W q k := by
  subst q
  exact LinearIsometryEquiv.refl ℝ _

def loadTransport {p q : Point} (same : p = q) (k : Frequency) :
    StrongDual ℝ (V p k) ≃ₗᵢ[ℝ] StrongDual ℝ (V q k) := by
  subst q
  exact LinearIsometryEquiv.refl ℝ _

theorem stateTransport_inclusion {p q : Point} (same : p = q) (k : Frequency) (z : W p k) :
    stateTransport same k (stateInclusion p k z) = stateInclusion q k (formTransport same k z) := by
  subst q
  rfl

theorem transported_inclusion_cancel {p q : Point} (a : p = q) (b : q = p)
    (k : Frequency) (z : W p k) :
    stateTransport b k (stateInclusion q k (formTransport a k z)) = stateInclusion p k z := by
  subst q
  rfl

theorem weak_localize (p : Point) (k : Frequency) {A a b B : ℝ}
    (left : A ≤ a) (right : b ≤ B) {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (weak : HasWeakTimeDerivative p k A B u g) : HasWeakTimeDerivative p k a b u g := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have outer : tsupport θ ⊆ Ioo A B := fun t ht =>
    ⟨left.trans_lt (support ht).1, (support ht).2.trans_le right⟩
  have zero {t : ℝ} (outside : t ∉ Icc a b) : θ t = 0 ∧ deriv θ t = 0 := by
    have absent : t ∉ tsupport θ := fun h => outside (Ioo_subset_Icc_self (support h))
    exact ⟨image_eq_zero_of_notMem_tsupport absent, deriv_of_notMem_tsupport absent⟩
  have first : (∫ t, deriv θ t • FreeSurfaceModeWeakEnergy.formPivot p k (u t) ∂timeMeasure A B) =
      ∫ t, deriv θ t • FreeSurfaceModeWeakEnergy.formPivot p k (u t) ∂timeMeasure a b :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc left right) (fun t ht => by rw [(zero ht.2).2, zero_smul])
  have second : (∫ t, θ t • g t ∂timeMeasure A B) = ∫ t, θ t • g t ∂timeMeasure a b :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc left right) (fun t ht => by rw [(zero ht.2).1, zero_smul])
  rw [← first, ← second]
  exact (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k A B _ _).mp weak θ smooth compact outer

theorem solution_localized {p q : Point} (same : p = q) {a b c d : ℝ}
    (left : a ≤ c) (right : d ≤ b) {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) :
    MemLp (fun t => formTransport same (frequency i) (raw solution i t)) 2 (timeMeasure c d) ∧
    MemLp (fun t => loadTransport same (frequency i)
      (physicalLoad p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) t)) 2 (timeMeasure c d) ∧
    HasWeakTimeDerivative q (frequency i) c d
      (fun t => formTransport same (frequency i) (raw solution i t))
      (FreeSurfaceModeWeakEnergy.evolutionRhs q (frequency i)
        (fun t => loadTransport same (frequency i)
          (physicalLoad p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) t))
        (fun t => formTransport same (frequency i) (raw solution i t))) := by
  subst q
  have measure : timeMeasure c d ≤ timeMeasure a b :=
    Measure.restrict_mono_set volume (Icc_subset_Icc left right)
  exact ⟨((erasedSolution solution).raw_memL2 i).mono_measure measure,
    (physicalLoad_memL2 p (frequency i) (f.normal_memL2 i) (f.longitudinal_memL2 i)
      (f.transverse_memL2 i)).mono_measure measure,
    weak_localize p (frequency i) left right (physical_equation solution i)⟩

section Prefix
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

variable (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)

abbrev basePoint : Point := view.positivePoint ⟨0, nonempty⟩

def sourceReference {f : Input (basePoint view nonempty) start (cellStart start receipts.length)}
    {initial : State (basePoint view nonempty)} (solution : Solution f initial) (mode : Index)
    (j : Fin receipts.length) (t : ℝ) : W (view.positivePoint j) (frequency mode) :=
  formTransport (view.positivePoint_eq ⟨0, nonempty⟩ j) (frequency mode) (raw solution mode t)

def sourceExternal {f : Input (basePoint view nonempty) start (cellStart start receipts.length)}
    (mode : Index) (j : Fin receipts.length) (t : ℝ) : StrongDual ℝ (V (view.positivePoint j) (frequency mode)) :=
  loadTransport (view.positivePoint_eq ⟨0, nonempty⟩ j) (frequency mode)
    (physicalLoad _ (frequency mode) (f.normal mode) (f.longitudinal mode) (f.transverse mode) t)

theorem solution_compatible {f : Input (basePoint view nonempty) start (cellStart start receipts.length)}
    {initial : State (basePoint view nonempty)} (solution : Solution f initial) (mode : Index) :
    CompatiblePrefix view nonempty (frequency mode) start
      (sourceExternal view nonempty start (f := f) mode) (sourceReference view nonempty start solution mode)
      (fun t => physicalCoordinate _ (trace solution t) mode) := by
  have continuous := (coordinate _ mode).continuous.comp_continuousOn
    ((scaling _).symm.continuous.comp_continuousOn solution.scaled.continuous)
  have bounds (j : Fin receipts.length) := cell_subset start j
  have localized (j : Fin receipts.length) := solution_localized
    (view.positivePoint_eq ⟨0, nonempty⟩ j)
    ((bounds j) ⟨le_rfl, by norm_num [step]⟩).1
    ((bounds j) ⟨by norm_num [step], le_rfl⟩).2 solution mode
  refine ⟨continuous, fun j => (localized j).2.1, fun j => (localized j).1,
    fun j => (localized j).2.2, ?_⟩
  intro j
  have ae := ae_restrict_of_ae_restrict_of_subset (cell_subset start j) (physical_trace_ae solution mode)
  filter_upwards [ae] with t ht
  rw [ht]
  change stateInclusion _ _ (raw solution mode t) =
    stateTransport (view.positivePoint_eq j ⟨0, nonempty⟩) _
      (stateInclusion _ _ (formTransport (view.positivePoint_eq ⟨0, nonempty⟩ j) _ (raw solution mode t)))
  exact (transported_inclusion_cancel _ _ _ _).symm

def momentumCost (k : Frequency) (j : Fin receipts.length) : ℝ :=
  residualEnergy (view.receipt j).reconstruction (view.parameters j) k (cellStart start j.val)

def mismatchCost (k : Frequency)
    (external : (j : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint j) k))
    (j : Fin receipts.length) : ℝ :=
  loadCharge (view.receipt j).reconstruction (view.parameters j) k (cellStart start j.val) (external j)

def integralKinematicCost (k : Frequency) (j : Fin receipts.length) : ℝ :=
  kinematicEnergy (view.receipt j).reconstruction (view.parameters j) k (cellStart start j.val)

def combinedCost (k : Frequency)
    (external : (j : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint j) k))
    (mix : Mixing) (j : Fin receipts.length) : ℝ :=
  combinedEnergy mix (momentumCost view start k j) (mismatchCost view start k external j)

def additiveCost (k : Frequency) (j : Fin receipts.length) : ℝ :=
  integralKinematicCost view start k j + if j.val = 0 then 0 else jumpCost view k j

theorem momentumCost_nonneg (k : Frequency) (j : Fin receipts.length) :
    0 ≤ momentumCost view start k j := integral_nonneg (fun _ => sq_nonneg _)

theorem mismatchCost_nonneg (k : Frequency)
    (external : (j : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint j) k))
    (j : Fin receipts.length) : 0 ≤ mismatchCost view start k external j := loadCharge_nonneg _ _ _ _ _

theorem integralKinematicCost_nonneg (k : Frequency) (j : Fin receipts.length) :
    0 ≤ integralKinematicCost view start k j := integral_nonneg (fun _ => norm_nonneg _)

theorem combinedCost_nonneg (k : Frequency)
    (external : (j : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint j) k))
    (mix : Mixing) (j : Fin receipts.length) : 0 ≤ combinedCost view start k external mix j :=
  combinedEnergy_nonneg mix (momentumCost_nonneg view start k j) (mismatchCost_nonneg view start k external j)

theorem additiveCost_nonneg (k : Frequency) (j : Fin receipts.length) :
    0 ≤ additiveCost view start k j := by
  exact add_nonneg (integralKinematicCost_nonneg view start k j) (by
    split_ifs
    · exact le_rfl
    · exact jumpCap_nonneg _ _ _)

theorem integral_cell_post (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) (mix : Mixing)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixCandidate view nonempty k start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixCandidate view nonempty k start i (cellStart start i.val)‖ ^ 2 +
        combinedCost view start k external mix i) + integralKinematicCost view start k i := by
  let T := transport view nonempty k i
  have continuous := T.symm.continuous.comp_continuousOn (evidence.continuous.mono (cell_subset start i))
  have ae : (fun t => T.symm (U t)) =ᵐ[timeMeasure (cellStart start i.val) (cellStart start i.val + step)]
      fun t => stateInclusion (view.positivePoint i) k (reference i t) := by
    filter_upwards [evidence.represents i] with x hx
    rw [hx]
    exact T.symm_apply_apply _
  have result := cell_integral_comparison (view.receipt i).reconstruction (view.parameters i) k
    (cellStart start i.val) (external i) (reference i) (fun t => T.symm (U t))
    (evidence.load_memLp i) (evidence.reference_memLp i) (evidence.weak i) continuous ae mix t inside
  have changeNorm (x : ℝ) (source : X (view.positivePoint i) k) :
      ‖T.symm (U x) - source‖ = ‖U x - T source‖ := by
    calc
      _ = ‖T (T.symm (U x) - source)‖ := (T.norm_map _).symm
      _ = _ := by rw [map_sub, T.apply_symm_apply]
  rw [changeNorm, changeNorm] at result
  simpa only [combinedCost, momentumCost, mismatchCost, integralKinematicCost, prefixCandidate, T, add_assoc] using result

theorem integral_cell_pre (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) (mix : Mixing)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixCandidate view nonempty k start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixBefore view nonempty k i‖ ^ 2 +
        combinedCost view start k external mix i) + (integralKinematicCost view start k i + jumpCost view k i) := by
  have jump := prefix_jump_bound view nonempty k start i
  have initial := (same_reference_jump (U (cellStart start i.val))
    (prefixBefore view nonempty k i) (prefixCandidate view nonempty k start i (cellStart start i.val))).trans
      (add_le_add le_rfl jump)
  have nonnegative := jumpCap_nonneg (view.receipt i).reconstruction (view.parameters i) k
  change 0 ≤ jumpCost view k i at nonnegative
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) nonnegative)).2 initial
  have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
    (FreeSurfaceSourceStateCertificate.radius_add_bound nonnegative (combinedCost_nonneg view start k external mix i))
  have result := (integral_cell_post view nonempty k start external reference U evidence mix i t inside).trans
    (add_le_add radius le_rfl)
  linarith only [result]

theorem prefix_integral_post_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) (mix : Mixing) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixCandidate view nonempty k start i t‖ ≤
        Real.sqrt (‖U start - prefixCandidate view nonempty k start ⟨0, nonempty⟩ start‖ ^ 2 +
          accumulated (combinedCost view start k external mix) (i.val + 1)) +
            accumulated (additiveCost view start k) (i.val + 1) := by
  have inductionBound : ∀ index, ∀ inside : index < receipts.length,
      ∀ t ∈ Icc (cellStart start index) (cellStart start index + step),
      ‖U t - prefixCandidate view nonempty k start ⟨index, inside⟩ t‖ ≤
        Real.sqrt (‖U start - prefixCandidate view nonempty k start ⟨0, nonempty⟩ start‖ ^ 2 +
          accumulated (combinedCost view start k external mix) (index + 1)) +
            accumulated (additiveCost view start k) (index + 1) := by
    intro index
    induction index with
    | zero =>
      intro inside t ht
      have single := integral_cell_post view nonempty k start external reference U evidence mix ⟨0, inside⟩ t ht
      simpa only [accumulated_succ _ 0 inside, accumulated_zero, cellStart_zero, zero_add,
        additiveCost, Fin.val_zero, if_pos rfl, add_zero, ↓reduceIte] using single
    | succ index ih =>
      intro inside t ht
      have previous := ih (by omega) (cellStart start index + step) ⟨by norm_num [step], le_rfl⟩
      have joined := adjacent_join view nonempty k start index inside
      rw [cellStart_succ] at joined
      have current := integral_cell_pre view nonempty k start external reference U evidence mix ⟨index + 1, inside⟩ t ht
      rw [← joined, cellStart_succ] at current
      have additiveNonnegative := accumulated_nonneg (additiveCost view start k) (additiveCost_nonneg view start k) (index + 1)
      have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) additiveNonnegative)).2 previous
      have radius := (Real.sqrt_le_sqrt (add_le_add square
          (le_refl (combinedCost view start k external mix ⟨index + 1, inside⟩)))).trans
        (radius_step _ _ _ _ (accumulated_nonneg _ (combinedCost_nonneg view start k external mix) _)
          (combinedCost_nonneg view start k external mix ⟨index + 1, inside⟩) additiveNonnegative)
      have combined := current.trans (add_le_add radius le_rfl)
      rw [accumulated_succ _ (index + 1) inside, accumulated_succ _ (index + 1) inside]
      simpa only [additiveCost, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, add_assoc] using combined
  intro i t ht
  exact inductionBound i.val i.isLt t ht

theorem prefix_integral_pre_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) (mix : Mixing) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixCandidate view nonempty k start i t‖ ≤
        Real.sqrt (‖U start - prefixBefore view nonempty k ⟨0, nonempty⟩‖ ^ 2 +
          accumulated (combinedCost view start k external mix) (i.val + 1)) +
            accumulated (additiveCost view start k) (i.val + 1) + jumpCost view k ⟨0, nonempty⟩ := by
  intro i t ht
  have jump := prefix_jump_bound view nonempty k start ⟨0, nonempty⟩
  rw [cellStart_zero] at jump
  have initial := (same_reference_jump (U start)
    (prefixBefore view nonempty k ⟨0, nonempty⟩) (prefixCandidate view nonempty k start ⟨0, nonempty⟩ start)).trans
      (add_le_add le_rfl jump)
  have nonnegative := jumpCap_nonneg (view.receipt ⟨0, nonempty⟩).reconstruction (view.parameters ⟨0, nonempty⟩) k
  change 0 ≤ jumpCost view k ⟨0, nonempty⟩ at nonnegative
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) nonnegative)).2 initial
  have radius := (Real.sqrt_le_sqrt (add_le_add square
      (le_refl (accumulated (combinedCost view start k external mix) (i.val + 1))))).trans
    (FreeSurfaceSourceStateCertificate.radius_add_bound nonnegative
      (accumulated_nonneg _ (combinedCost_nonneg view start k external mix) (i.val + 1)))
  have combined := (prefix_integral_post_bound view nonempty k start external reference U evidence mix i t ht).trans
    (add_le_add radius le_rfl)
  linarith only [combined]

end Prefix


theorem combinedEnergy_le_young (mix : Mixing) {R L : ℝ} (hR : 0 ≤ R) (_hL : 0 ≤ L) :
    combinedEnergy mix R L ≤ ((1 + mix.1) * R + (1 + mix.1⁻¹) * L) / 2 := by
  have positive := mix.2
  unfold combinedEnergy
  split_ifs with matched
  · rw [matched, mul_zero, add_zero]
    nlinarith [mul_nonneg mix.2.le hR]
  · exact le_rfl

theorem accumulated_le_total {n : ℕ} (cost : Fin n → ℝ) (positive : ∀ j, 0 ≤ cost j)
    (count : ℕ) (inside : count ≤ n) : accumulated cost count ≤ ∑ j, cost j := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono inside)
  intro j _ _
  split_ifs
  · exact positive _
  · exact le_rfl

theorem combinedEnergy_finite_sum (mix : Mixing) {n : ℕ} (R L : Fin n → ℝ)
    (hR : ∀ j, 0 ≤ R j) (hL : ∀ j, 0 ≤ L j) :
    (∑ j, combinedEnergy mix (R j) (L j)) ≤ combinedEnergy mix (∑ j, R j) (∑ j, L j) := by
  by_cases matched : (∑ j, L j) = 0
  · have each : ∀ j, L j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hL j)).mp matched j (Finset.mem_univ j)
    simp_rw [each, combinedEnergy_matched]
    simp only [Finset.sum_const_zero, combinedEnergy_matched, ← Finset.sum_div, le_refl]
  · have pointwise := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => combinedEnergy_le_young mix (hR j) (hL j))
    rw [combinedEnergy, if_neg matched]
    simpa only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] using pointwise

/-- Every mode has a real nonempty executed prefix at the same physical point and time interval. -/
structure ReceiptHistory (p : Point) (start stop : ℝ) where
  owner : free_surface.Producer
  final : free_surface.Producer
  budget : free_surface.UpdateBudget
  remaining : free_surface.UpdateBudget
  packets : List (Slice Std.U8)
  receipts : List free_surface.CellReceipt
  executed : Success.Executed owner budget packets receipts final remaining
  view : ExecutionView executed
  nonempty : 0 < receipts.length
  point : basePoint view nonempty = p
  coverage : cellStart start receipts.length = stop

namespace ReceiptHistory
variable {p : Point} {a b : ℝ} (history : ReceiptHistory p a b)

def cellPoint (j : Fin history.receipts.length) : history.view.positivePoint j = p :=
  (history.view.positivePoint_eq j ⟨0, history.nonempty⟩).trans history.point

def candidate (mode : Index) (j : Fin history.receipts.length) (t : ℝ) : X p (frequency mode) :=
  stateTransport history.point (frequency mode)
    (prefixCandidate history.view history.nonempty (frequency mode) a j t)

def before (mode : Index) : X p (frequency mode) :=
  stateTransport history.point (frequency mode)
    (prefixBefore history.view history.nonempty (frequency mode) ⟨0, history.nonempty⟩)

def external (f : Input p a b) (mode : Index) (j : Fin history.receipts.length) (t : ℝ) :
    StrongDual ℝ (V (history.view.positivePoint j) (frequency mode)) :=
  loadTransport (history.cellPoint j).symm (frequency mode)
    (physicalLoad p (frequency mode) (f.normal mode) (f.longitudinal mode) (f.transverse mode) t)

def momentum (mode : Index) : ℝ := ∑ j, momentumCost history.view a (frequency mode) j

def mismatch (f : Input p a b) (mode : Index) : ℝ :=
  ∑ j, mismatchCost history.view a (frequency mode) (history.external f mode) j

def kinematic (mode : Index) : ℝ := ∑ j, integralKinematicCost history.view a (frequency mode) j

def jumps (mode : Index) : ℝ :=
  (∑ j, if j.val = 0 then 0 else jumpCost history.view (frequency mode) j) +
    jumpCost history.view (frequency mode) ⟨0, history.nonempty⟩

theorem momentum_nonneg (mode : Index) : 0 ≤ history.momentum mode :=
  Finset.sum_nonneg (fun j _ => momentumCost_nonneg _ _ _ j)

theorem mismatch_nonneg (f : Input p a b) (mode : Index) : 0 ≤ history.mismatch f mode :=
  Finset.sum_nonneg (fun j _ => mismatchCost_nonneg _ _ _ _ j)

theorem kinematic_nonneg (mode : Index) : 0 ≤ history.kinematic mode :=
  Finset.sum_nonneg (fun j _ => integralKinematicCost_nonneg _ _ _ j)

theorem jumps_nonneg (mode : Index) : 0 ≤ history.jumps mode :=
  by
    unfold jumps
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact le_rfl
      · exact jumpCap_nonneg _ _ _
    · exact jumpCap_nonneg _ _ _

end ReceiptHistory
/-- Each physical error channel has its own countable obligation. -/
structure Accounting where
  initial : Index → ℝ
  momentum : Index → ℝ
  mismatch : Index → ℝ
  kinematic : Index → ℝ
  jump : Index → ℝ
  momentum_nonneg : ∀ i, 0 ≤ momentum i
  mismatch_nonneg : ∀ i, 0 ≤ mismatch i
  kinematic_nonneg : ∀ i, 0 ≤ kinematic i
  jump_nonneg : ∀ i, 0 ≤ jump i
  initial_summable : Summable (fun i => weight i ^ 2 * initial i ^ 2)
  momentum_summable : Summable (fun i => weight i ^ 2 * momentum i)
  mismatch_summable : Summable (fun i => weight i ^ 2 * mismatch i)
  kinematic_summable : Summable (fun i => weight i ^ 2 * kinematic i ^ 2)
  jump_summable : Summable (fun i => weight i ^ 2 * jump i ^ 2)

def Accounting.envelope (data : Accounting) (mix : Mixing) (i : Index) : ℝ :=
  Real.sqrt (data.initial i ^ 2 + combinedEnergy mix (data.momentum i) (data.mismatch i)) +
    data.kinematic i + data.jump i

def Accounting.squaredBound (data : Accounting) (mix : Mixing) (i : Index) : ℝ :=
  weight i ^ 2 * data.envelope mix i ^ 2

theorem Accounting.envelope_nonneg (data : Accounting) (mix : Mixing) (i : Index) :
    0 ≤ data.envelope mix i :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (data.kinematic_nonneg i)) (data.jump_nonneg i)

theorem Accounting.squaredBound_summable (data : Accounting) (mix : Mixing) :
    Summable (data.squaredBound mix) := by
  have major := ((data.initial_summable.add
    ((data.momentum_summable.mul_left ((1 + mix.1) / 2)).add
      (data.mismatch_summable.mul_left ((1 + mix.1⁻¹) / 2)))).add
    (data.kinematic_summable.add data.jump_summable)).mul_left 4
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ major
  intro i
  have combined := combinedEnergy_nonneg mix (data.momentum_nonneg i) (data.mismatch_nonneg i)
  have square := Real.sq_sqrt (add_nonneg (sq_nonneg (data.initial i)) combined)
  have upper := combinedEnergy_le_young mix (data.momentum_nonneg i) (data.mismatch_nonneg i)
  have scalar : data.envelope mix i ^ 2 ≤
      4 * (data.initial i ^ 2 + ((1 + mix.1) / 2) * data.momentum i +
        ((1 + mix.1⁻¹) / 2) * data.mismatch i + (data.kinematic i ^ 2 + data.jump i ^ 2)) := by
    unfold Accounting.envelope
    nlinarith [sq_nonneg (Real.sqrt (data.initial i ^ 2 + combinedEnergy mix (data.momentum i) (data.mismatch i)) - data.kinematic i),
      sq_nonneg (Real.sqrt (data.initial i ^ 2 + combinedEnergy mix (data.momentum i) (data.mismatch i)) - data.jump i),
      sq_nonneg (data.kinematic i - data.jump i)]
  have bound := mul_le_mul_of_nonneg_left scalar (sq_nonneg (weight i))
  change weight i ^ 2 * data.envelope mix i ^ 2 ≤
    4 * ((weight i ^ 2 * data.initial i ^ 2 +
      (((1 + mix.1) / 2) * (weight i ^ 2 * data.momentum i) +
        ((1 + mix.1⁻¹) / 2) * (weight i ^ 2 * data.mismatch i))) +
      (weight i ^ 2 * data.kinematic i ^ 2 + weight i ^ 2 * data.jump i ^ 2))
  nlinarith only [bound]

/-- The state is constructed only after the countable error estimate is proved. -/
theorem candidate_summable {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) :
    Summable (fun i => ‖weight i • candidate i‖ ^ 2) := by
  have errorSummable : Summable (fun i => ‖weight i • (physicalCoordinate p reference i - candidate i)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (data.squaredBound_summable mix)
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos i), mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (modal i) 2) (sq_nonneg _)
  have major := ((FreeSurfaceGlobalStateSpace.lp2_summable reference.scaled).add errorSummable).mul_left 2
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ major
  intro i
  have identity : weight i • candidate i = reference.scaled i -
      weight i • (physicalCoordinate p reference i - candidate i) := by
    rw [smul_sub, scale_physicalCoordinate]
    abel
  rw [identity]
  simpa only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, sub_eq_add_neg, norm_neg, mul_add] using
    norm_add_sq_le (reference.scaled i) (-(weight i • (physicalCoordinate p reference i - candidate i)))

def assemble {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) : State p :=
  ⟨FreeSurfaceGlobalStateSpace.ofFamily (fun i => weight i • candidate i)
    (candidate_summable reference candidate data mix modal)⟩

theorem assemble_coordinate {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) (i : Index) :
    physicalCoordinate p (assemble reference candidate data mix modal) i = candidate i := by
  change (weight i)⁻¹ • (weight i • candidate i) = candidate i
  rw [smul_smul, inv_mul_cancel₀ (weight_ne_zero i), one_smul]

theorem assembled_error_coordinate_bound {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) (i : Index) :
    ‖(reference - assemble reference candidate data mix modal).scaled i‖ ^ 2 ≤ data.squaredBound mix i := by
  rw [← weighted_coordinate_norm_sq]
  change weight i ^ 2 * ‖coordinate p i (reference - assemble reference candidate data mix modal)‖ ^ 2 ≤ _
  rw [map_sub, coordinate_apply, coordinate_apply, assemble_coordinate]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (modal i) 2) (sq_nonneg _)

theorem assembled_error_sq {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) :
    ‖reference - assemble reference candidate data mix modal‖ ^ 2 ≤ ∑' i, data.squaredBound mix i := by
  rw [← scaled_norm, FreeSurfaceGlobalStateSpace.lp2_norm_sq]
  exact Summable.tsum_le_tsum (assembled_error_coordinate_bound reference candidate data mix modal)
    (FreeSurfaceGlobalStateSpace.lp2_summable _) (data.squaredBound_summable mix)

theorem assembled_error_tail {p : Point} (reference : State p)
    (candidate : (i : Index) → X p (frequency i)) (data : Accounting) (mix : Mixing)
    (modal : ∀ i, ‖physicalCoordinate p reference i - candidate i‖ ≤ data.envelope mix i) (head : Finset Index) :
    let error := reference - assemble reference candidate data mix modal
    ‖error - truncate head error‖ ^ 2 ≤
      (∑' i, data.squaredBound mix i) - ∑ i ∈ head, data.squaredBound mix i := by
  exact FreeSurfaceGlobalStateSpace.norm_tail_sq_le _ head (data.squaredBound_summable mix)
    (assembled_error_coordinate_bound reference candidate data mix modal)

/-- A retained head never removes the independently supplied initial-error tail. -/
theorem initial_error_tail {p : Point} (exactInitial candidateInitial : State p) (head : Finset Index) :
    ‖(exactInitial - candidateInitial) - truncate head (exactInitial - candidateInitial)‖ ^ 2 =
      ∑' i : {i // i ∉ head}, weight i.1 ^ 2 *
        ‖physicalCoordinate p (exactInitial - candidateInitial) i.1‖ ^ 2 :=
  weighted_tail p head _

theorem assembled_error_truncation {T : Type*} {p : Point} (covered : Set T)
    (reference : T → State p) (candidate : T → (i : Index) → X p (frequency i))
    (data : Accounting) (mix : Mixing)
    (modal : ∀ t i, ‖physicalCoordinate p (reference t) i - candidate t i‖ ≤ data.envelope mix i) :
    TendstoUniformlyOn
      (fun head t => truncate head (reference t - assemble (reference t) (candidate t) data mix (modal t)))
      (fun t => reference t - assemble (reference t) (candidate t) data mix (modal t)) atTop covered := by
  have convergence := FreeSurfaceGlobalStateSpace.uniform_truncation covered _ (data.squaredBound_summable mix)
    (fun t _ i => assembled_error_coordinate_bound (reference t) (candidate t) data mix (modal t) i)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp convergence ε positive] with head close
  intro t ht
  change dist (State.mk ((reference t - assemble (reference t) (candidate t) data mix (modal t)).scaled))
    (State.mk (FreeSurfaceGlobalStateSpace.truncate head
      ((reference t - assemble (reference t) (candidate t) data mix (modal t)).scaled))) < ε
  simpa only [dist_mk] using close t ht

/-- Source derivation uses the actual solution, not a supplied modal error premise. -/
theorem receipt_modal_bound {p : Point} {a b : ℝ} (history : ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) (mix : Mixing)
    (mode : Index) (j : Fin history.receipts.length) {t : ℝ}
    (inside : t ∈ Icc (cellStart a j.val) (cellStart a j.val + step)) :
    ‖physicalCoordinate p (trace solution t) mode - history.candidate mode j t‖ ≤
      Real.sqrt (‖physicalCoordinate p initial mode - history.before mode‖ ^ 2 +
        combinedEnergy mix (history.momentum mode) (history.mismatch f mode)) +
      history.kinematic mode + history.jumps mode := by
  rcases history with ⟨owner, final, budget, remaining, packets, receipts, executed, view, nonempty, point, coverage⟩
  subst p
  subst b
  let external := sourceExternal view nonempty a (f := f) mode
  have evidence := solution_compatible view nonempty a solution mode
  have bound := prefix_integral_pre_bound view nonempty (frequency mode) a external
    (sourceReference view nonempty a solution mode) (fun t => physicalCoordinate _ (trace solution t) mode)
    evidence mix j t inside
  have initialEq : trace solution a = initial := congrArg State.mk solution.scaled.initial_eq
  rw [initialEq] at bound
  have total := (accumulated_le_total (combinedCost view a (frequency mode) external mix)
    (combinedCost_nonneg view a (frequency mode) external mix) (j.val + 1) j.isLt).trans
      (combinedEnergy_finite_sum mix (momentumCost view a (frequency mode))
        (mismatchCost view a (frequency mode) external) (momentumCost_nonneg _ _ _)
        (mismatchCost_nonneg _ _ _ _))
  have additive := accumulated_le_total (additiveCost view a (frequency mode))
    (additiveCost_nonneg view a (frequency mode)) (j.val + 1) j.isLt
  have radius := Real.sqrt_le_sqrt (add_le_add
    (le_refl (‖physicalCoordinate _ initial mode - prefixBefore view nonempty (frequency mode) ⟨0, nonempty⟩‖ ^ 2)) total)
  have finalBound := bound.trans (add_le_add (add_le_add radius additive) le_rfl)
  change ‖physicalCoordinate _ (trace solution t) mode - prefixCandidate view nonempty (frequency mode) a j t‖ ≤
    Real.sqrt (‖physicalCoordinate _ initial mode - prefixBefore view nonempty (frequency mode) ⟨0, nonempty⟩‖ ^ 2 +
      combinedEnergy mix (∑ j, momentumCost view a (frequency mode) j)
        (∑ j, mismatchCost view a (frequency mode) external j)) +
      (∑ j, integralKinematicCost view a (frequency mode) j) +
        ((∑ j, if j.val = 0 then 0 else jumpCost view (frequency mode) j) +
          jumpCost view (frequency mode) ⟨0, nonempty⟩)
  simpa only [additiveCost, Finset.sum_add_distrib, add_assoc] using finalBound

/-- These obligations concern all modes, including every mode omitted by a retained head. -/
structure ReceiptSummability {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (f : Input p a b) (initial : State p) : Prop where
  initial : Summable (fun i => weight i ^ 2 *
    ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)
  momentum : Summable (fun i => weight i ^ 2 * (histories i).momentum i)
  mismatch : Summable (fun i => weight i ^ 2 * (histories i).mismatch f i)
  kinematic : Summable (fun i => weight i ^ 2 * (histories i).kinematic i ^ 2)
  jump : Summable (fun i => weight i ^ 2 * (histories i).jumps i ^ 2)

def receiptAccounting {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (f : Input p a b) (initial : State p) (summability : ReceiptSummability histories f initial) : Accounting where
  initial := fun i => ‖physicalCoordinate p initial i - (histories i).before i‖
  momentum := fun i => (histories i).momentum i
  mismatch := fun i => (histories i).mismatch f i
  kinematic := fun i => (histories i).kinematic i
  jump := fun i => (histories i).jumps i
  momentum_nonneg := fun i => (histories i).momentum_nonneg i
  mismatch_nonneg := fun i => (histories i).mismatch_nonneg f i
  kinematic_nonneg := fun i => (histories i).kinematic_nonneg i
  jump_nonneg := fun i => (histories i).jumps_nonneg i
  initial_summable := summability.initial
  momentum_summable := summability.momentum
  mismatch_summable := summability.mismatch
  kinematic_summable := summability.kinematic
  jump_summable := summability.jump

structure CoveredSelection {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b) (t : ℝ) where
  cell : (i : Index) → Fin (histories i).receipts.length
  inside : ∀ i, t ∈ Icc (cellStart a (cell i).val) (cellStart a (cell i).val + step)

def selectedFamily {p : Point} {a b t : ℝ} {histories : Index → ReceiptHistory p a b}
    (selection : CoveredSelection histories t) (i : Index) : X p (frequency i) :=
  (histories i).candidate i (selection.cell i) t

theorem selected_modal_bound {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ∀ i, ‖physicalCoordinate p (trace solution t) i - selectedFamily selection i‖ ≤
      (receiptAccounting histories f initial summability).envelope mix i := by
  intro i
  exact receipt_modal_bound (histories i) solution mix i (selection.cell i) (selection.inside i)

def receiptState {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) : State p :=
  assemble (trace solution t) (selectedFamily selection) (receiptAccounting histories f initial summability)
    mix (selected_modal_bound histories solution summability mix selection)

theorem receiptState_coordinate {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) (i : Index) :
    physicalCoordinate p (receiptState histories solution summability mix selection) i =
      (histories i).candidate i (selection.cell i) t :=
  assemble_coordinate _ _ _ _ _ i

theorem receiptState_error_sq {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ‖trace solution t - receiptState histories solution summability mix selection‖ ^ 2 ≤
      ∑' i, (receiptAccounting histories f initial summability).squaredBound mix i :=
  assembled_error_sq _ _ _ _ _

theorem receiptState_error_tail {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) (head : Finset Index) :
    let error := trace solution t - receiptState histories solution summability mix selection
    ‖error - truncate head error‖ ^ 2 ≤
      (∑' i, (receiptAccounting histories f initial summability).squaredBound mix i) -
        ∑ i ∈ head, (receiptAccounting histories f initial summability).squaredBound mix i :=
  assembled_error_tail _ _ _ _ _ head

namespace ReceiptHistory
variable {p : Point} {a b : ℝ} (history : ReceiptHistory p a b)

def completionMomentum (mode : Index)
    (poly0 poly1 : Fin history.receipts.length → Fin 2 → Polynomial ℝ) : ℝ :=
  ∑ j, completionUpper (history.view.receipt j) (history.view.parameters j) (frequency mode)
    (cellStart a j.val) (poly0 j) (poly1 j)

theorem momentum_le_completion (mode : Index)
    (poly0 poly1 : Fin history.receipts.length → Fin 2 → Polynomial ℝ) :
    history.momentum mode ≤ history.completionMomentum mode poly0 poly1 :=
  Finset.sum_le_sum (fun j _ => residualEnergy_le_completion (history.view.receipt j)
    (history.view.parameters j) (frequency mode) (cellStart a j.val) (poly0 j) (poly1 j))

theorem completionMomentum_nonneg (mode : Index)
    (poly0 poly1 : Fin history.receipts.length → Fin 2 → Polynomial ℝ) :
    0 ≤ history.completionMomentum mode poly0 poly1 :=
  (history.momentum_nonneg mode).trans (history.momentum_le_completion mode poly0 poly1)


def completionKinematic (mode : Index) : ℝ :=
  ∑ j, kinematicSquareUpper (history.view.receipt j) (history.view.parameters j) (frequency mode) (cellStart a j.val)

theorem kinematic_le_square (mode : Index) : history.kinematic mode ≤ history.completionKinematic mode :=
  Finset.sum_le_sum (fun j _ => kinematicEnergy_le_square (history.view.receipt j)
    (history.view.parameters j) (frequency mode) (cellStart a j.val))

theorem completionKinematic_nonneg (mode : Index) : 0 ≤ history.completionKinematic mode :=
  (history.kinematic_nonneg mode).trans (history.kinematic_le_square mode)

end ReceiptHistory

structure CompletionSummability {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (f : Input p a b) (initial : State p)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ) : Prop where
  initial : Summable (fun i => weight i ^ 2 *
    ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)
  momentum : Summable (fun i => weight i ^ 2 * (histories i).completionMomentum i (poly0 i) (poly1 i))
  mismatch : Summable (fun i => weight i ^ 2 * (histories i).mismatch f i)
  kinematic : Summable (fun i => weight i ^ 2 * (histories i).completionKinematic i ^ 2)
  jump : Summable (fun i => weight i ^ 2 * (histories i).jumps i ^ 2)

def CompletionSummability.toReceipt {p : Point} {a b : ℝ} {histories : Index → ReceiptHistory p a b}
    {f : Input p a b} {initial : State p}
    {poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ}
    (summability : CompletionSummability histories f initial poly0 poly1) : ReceiptSummability histories f initial where
  initial := summability.initial
  momentum := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) ((histories i).momentum_nonneg i))
    (fun i => mul_le_mul_of_nonneg_left ((histories i).momentum_le_completion i (poly0 i) (poly1 i)) (sq_nonneg _))
    summability.momentum
  mismatch := summability.mismatch
  kinematic := Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((histories i).kinematic_nonneg i) ((histories i).kinematic_le_square i) 2) (sq_nonneg _))
    summability.kinematic
  jump := summability.jump

def completionAccounting {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (f : Input p a b) (initial : State p)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) : Accounting where
  initial := fun i => ‖physicalCoordinate p initial i - (histories i).before i‖
  momentum := fun i => (histories i).completionMomentum i (poly0 i) (poly1 i)
  mismatch := fun i => (histories i).mismatch f i
  kinematic := fun i => (histories i).completionKinematic i
  jump := fun i => (histories i).jumps i
  momentum_nonneg := fun i => (histories i).completionMomentum_nonneg i (poly0 i) (poly1 i)
  mismatch_nonneg := fun i => (histories i).mismatch_nonneg f i
  kinematic_nonneg := fun i => (histories i).completionKinematic_nonneg i
  jump_nonneg := fun i => (histories i).jumps_nonneg i
  initial_summable := summability.initial
  momentum_summable := summability.momentum
  mismatch_summable := summability.mismatch
  kinematic_summable := summability.kinematic
  jump_summable := summability.jump

theorem selected_completion_modal_bound {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ∀ i, ‖physicalCoordinate p (trace solution t) i - selectedFamily selection i‖ ≤
      (completionAccounting histories f initial poly0 poly1 summability).envelope mix i := by
  intro i
  have bound := selected_modal_bound histories solution summability.toReceipt mix selection i
  have charge := combinedEnergy_mono mix (L := (histories i).mismatch f i)
    ((histories i).momentum_le_completion i (poly0 i) (poly1 i))
  exact bound.trans (add_le_add (add_le_add (Real.sqrt_le_sqrt
    (add_le_add le_rfl charge)) ((histories i).kinematic_le_square i)) le_rfl)

def completionState {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) : State p :=
  assemble (trace solution t) (selectedFamily selection)
    (completionAccounting histories f initial poly0 poly1 summability) mix
    (selected_completion_modal_bound histories solution poly0 poly1 summability mix selection)

theorem completionState_coordinate {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) (i : Index) :
    physicalCoordinate p (completionState histories solution poly0 poly1 summability mix selection) i =
      (histories i).candidate i (selection.cell i) t := assemble_coordinate _ _ _ _ _ i

theorem completionState_error_sq {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ‖trace solution t - completionState histories solution poly0 poly1 summability mix selection‖ ^ 2 ≤
      ∑' i, (completionAccounting histories f initial poly0 poly1 summability).squaredBound mix i :=
  assembled_error_sq _ _ _ _ _

theorem completionState_eq_receiptState {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    completionState histories solution poly0 poly1 summability mix selection =
      receiptState histories solution summability.toReceipt mix selection := by
  apply erase_injective p
  apply lp.ext
  funext i
  rw [erase_apply, erase_apply, completionState_coordinate, receiptState_coordinate]

/-- The initial error has its own weighted carrier before any residual budget is used. -/
def receiptInitialError {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (initial : State p) (summability : Summable (fun i => weight i ^ 2 *
      ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)) : State p :=
  ⟨FreeSurfaceGlobalStateSpace.ofFamily
    (fun i => weight i • (physicalCoordinate p initial i - (histories i).before i)) (by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _), mul_pow] using summability)⟩

def receiptInitialState {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (initial : State p) (summability : Summable (fun i => weight i ^ 2 *
      ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)) : State p :=
  initial - receiptInitialError histories initial summability

theorem receiptInitialError_coordinate {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (initial : State p) (summability : Summable (fun i => weight i ^ 2 *
      ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)) (i : Index) :
    physicalCoordinate p (receiptInitialError histories initial summability) i =
      physicalCoordinate p initial i - (histories i).before i := by
  change (weight i)⁻¹ • (weight i • _) = _
  rw [smul_smul, inv_mul_cancel₀ (weight_ne_zero i), one_smul]

theorem receiptInitialState_coordinate {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (initial : State p) (summability : Summable (fun i => weight i ^ 2 *
      ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)) (i : Index) :
    physicalCoordinate p (receiptInitialState histories initial summability) i = (histories i).before i := by
  change coordinate p i (initial - receiptInitialError histories initial summability) = _
  rw [map_sub, coordinate_apply, coordinate_apply, receiptInitialError_coordinate]
  abel

theorem receipt_initial_error_tail {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    (initial : State p) (summability : Summable (fun i => weight i ^ 2 *
      ‖physicalCoordinate p initial i - (histories i).before i‖ ^ 2)) (head : Finset Index) :
    let error := initial - receiptInitialState histories initial summability
    ‖error - truncate head error‖ ^ 2 =
      ∑' i : {i // i ∉ head}, weight i.1 ^ 2 *
        ‖physicalCoordinate p initial i.1 - (histories i.1).before i.1‖ ^ 2 := by
  dsimp only
  rw [receiptInitialState, sub_sub_cancel]
  rw [weighted_tail]
  simp_rw [receiptInitialError_coordinate]

/-- A selection is a cell witness for the declared physical interval. -/
theorem CoveredSelection.time_inside {p : Point} {a b t : ℝ} {histories : Index → ReceiptHistory p a b}
    (selection : CoveredSelection histories t) : t ∈ Icc a b := by
  let i := xAxis 0
  have inside := cell_subset a (selection.cell i) (selection.inside i)
  rwa [(histories i).coverage] at inside

/-- Uniform countable convergence holds for the actual receipt-derived error on the covered interval. -/
theorem receipt_error_truncation {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selections : (t : Icc a b) → CoveredSelection histories t.1) :
    TendstoUniformlyOn
      (fun head (t : Icc a b) => truncate head (trace solution t.1 -
        receiptState histories solution summability mix (selections t)))
      (fun t : Icc a b => trace solution t.1 - receiptState histories solution summability mix (selections t))
      atTop univ :=
  assembled_error_truncation univ (fun t : Icc a b => trace solution t.1)
    (fun t : Icc a b => selectedFamily (selections t)) (receiptAccounting histories f initial summability) mix
    (fun t => selected_modal_bound histories solution summability mix (selections t))

/-- The completion specialization has the same uniform countable limit. -/
theorem completion_error_truncation {p : Point} {a b : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selections : (t : Icc a b) → CoveredSelection histories t.1) :
    TendstoUniformlyOn
      (fun head (t : Icc a b) => truncate head (trace solution t.1 -
        completionState histories solution poly0 poly1 summability mix (selections t)))
      (fun t : Icc a b => trace solution t.1 -
        completionState histories solution poly0 poly1 summability mix (selections t)) atTop univ :=
  assembled_error_truncation univ (fun t : Icc a b => trace solution t.1)
    (fun t : Icc a b => selectedFamily (selections t))
    (completionAccounting histories f initial poly0 poly1 summability) mix
    (fun t => selected_completion_modal_bound histories solution poly0 poly1 summability mix (selections t))

end
end Navier.Semantics.FreeSurfaceWeightedCandidateHistory
