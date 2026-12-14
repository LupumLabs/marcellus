import Navier.HangingFaceFlux.FrozenTrace.Bubble
import Navier.HangingFaceFlux.FrozenTrace.Patch

/-! An interior split with exact inherited trace and no finite competitive factor
against fresh equilibration. The old constant field is an admissible input.
The exterior of the patch may change in the lower bound. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.FrozenTrace

noncomputable section

/-- Squared global mismatch on the disjoint refined leaves for unit diffusivity. -/
def globalEnergy (ε : ℝ) (t : Leaf → ℂ → ℂ) : ℝ :=
  ∑ c : Leaf, ∫ z in (square c).cell, ‖t c z + gradient (potential ε c) z‖ ^ 2

def globalNorm (ε : ℝ) (t : Leaf → ℂ → ℂ) : ℝ := Real.sqrt (globalEnergy ε t)

private theorem gradient_cont (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have h : ContinuousOn (physicalFlux 1 u) univ := continuousOn_physicalFlux isOpen_univ hu.contDiffOn
  simpa only [funext (gradient_eq_neg_physicalFlux u)] using (continuousOn_univ.mp h).neg

/-- The physical mismatch field on the disjoint half-open integration cells. -/
def mismatchField (ε : ℝ) (t : Leaf → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ c : Leaf, (square c).cell.indicator (fun w => t c w + gradient (potential ε c) w) z

theorem mismatchField_on_cell (ε : ℝ) (t : Leaf → ℂ → ℂ) {c : Leaf} {z : ℂ}
    (hz : z ∈ (square c).cell) :
    mismatchField ε t z = t c z + gradient (potential ε c) z := by
  classical
  unfold mismatchField
  rw [Finset.sum_eq_single c]
  · exact indicator_of_mem hz _
  · intro d _ hd
    exact indicator_of_notMem (fun h => Set.disjoint_left.1 (refined_disjoint hd) h hz) _
  · simp

/-- The sum used in both optimization problems integrates the physical squared
mismatch over the open root. Cell integrability follows from the C¹ hypotheses. -/
theorem global_energy_eq_integral (ε : ℝ) {t} (ht : Admitted square t) :
    globalEnergy ε t = ∫ z in root.interior, ‖mismatchField ε t z‖ ^ 2 := by
  have measurable (c : Leaf) : MeasurableSet (square c).cell :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  have same (c : Leaf) : EqOn (fun z => ‖mismatchField ε t z‖ ^ 2)
      (fun z => ‖t c z + gradient (potential ε c) z‖ ^ 2) (square c).cell := by
    intro z hz
    exact congrArg (fun w : ℂ => ‖w‖ ^ 2) (mismatchField_on_cell ε t hz)
  have integrable (c : Leaf) : IntegrableOn (fun z => ‖mismatchField ε t z‖ ^ 2)
      (square c).cell := (integrableOn_congr_fun (same c) (measurable c)).mpr
    ((square c).integrable_cell (((ht.continuousOn c).add
      (gradient_cont _ (potential_smooth ε c)).continuousOn).norm.pow 2))
  rw [setIntegral_congr_set root.cell_ae_interior.symm, ← refined_partition,
    integral_iUnion_fintype measurable refined_disjoint integrable]
  exact Finset.sum_congr rfl fun c _ => (setIntegral_congr_fun (measurable c) (same c)).symm

/-- On the split children the actual constitutive mismatch reduces to the flux norm. -/
theorem patch_energy_eq_mismatch (ε : ℝ) (t : Leaf → ℂ → ℂ) :
    patchEnergy t = ∑ c : Child, ∫ z in (square (.inr c)).cell,
      ‖t (.inr c) z + gradient (potential ε (.inr c)) z‖ ^ 2 := by
  simp [patchEnergy, square, potential, bubbleLeaf, gradient, show (⟨0, 0⟩ : ℂ) = 0 from rfl]

private theorem bubble_cell_energy (ε : ℝ) {t} (ht : Admitted square t) :
    (∫ z in (square bubbleLeaf).cell, ‖t bubbleLeaf z + gradient (bubble ε) z‖ ^ 2) =
      (∫ z in (square bubbleLeaf).cell, ‖t bubbleLeaf z‖ ^ 2) + ε^2/45 := by
  let s := square bubbleLeaf
  let F := t bubbleLeaf
  let G := gradient (bubble ε)
  have hF : ContinuousOn F s.closed := ht.continuousOn bubbleLeaf
  have hG : ContinuousOn G s.closed := (gradient_cont _ (bubble_smooth ε)).continuousOn
  have hd : ContinuousOn (fun z => dot (G z) (F z)) s.closed :=
    ((Complex.continuous_re.comp_continuousOn hG).mul
      (Complex.continuous_re.comp_continuousOn hF)).add
    ((Complex.continuous_im.comp_continuousOn hG).mul
      (Complex.continuous_im.comp_continuousOn hF))
  have expand (z : ℂ) : ‖F z + G z‖ ^ 2 = (‖F z‖ ^ 2 + ‖G z‖ ^ 2) + 2 * dot (G z) (F z) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, dot]
    ring
  change (∫ z in s.cell, ‖F z + G z‖ ^ 2) = (∫ z in s.cell, ‖F z‖ ^ 2) + _
  simp_rw [expand]
  have hab : IntegrableOn (fun z => ‖F z‖ ^ 2 + ‖G z‖ ^ 2) s.cell :=
    s.integrable_cell ((hF.norm.pow 2).add (hG.norm.pow 2))
  have hcross : IntegrableOn (fun z => 2 * dot (G z) (F z)) s.cell :=
    s.integrable_cell (continuousOn_const.mul hd)
  rw [integral_add hab hcross,
    integral_add (s.integrable_cell (hF.norm.pow 2)) (s.integrable_cell (hG.norm.pow 2)),
    integral_const_mul]
  change _ + (∫ z in (square bubbleLeaf).cell, ‖gradient (bubble ε) z‖^2) +
      2 * (∫ z in (square bubbleLeaf).cell, dot (gradient (bubble ε) z) (t bubbleLeaf z)) = _
  rw [bubble_orthogonal ht, bubble_energy]
  ring

/-- Orthogonality leaves precisely the squared norm of the trial flux in excess
of the bubble energy, for every globally admitted competitor. -/
theorem global_energy_identity (ε : ℝ) {t} (ht : Admitted square t) :
    globalEnergy ε t = (∑ c, ∫ z in (square c).cell, ‖t c z‖ ^ 2) + ε^2/45 := by
  classical
  have cellwise (c : Leaf) :
      (∫ z in (square c).cell, ‖t c z + gradient (potential ε c) z‖ ^ 2) =
        (∫ z in (square c).cell, ‖t c z‖ ^ 2) + if c = bubbleLeaf then ε^2/45 else 0 := by
    by_cases h : c = bubbleLeaf
    · subst c
      simpa [potential] using bubble_cell_energy ε ht
    · simp [potential, h, gradient, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  simp only [globalEnergy, cellwise, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem fresh_zero_energy (ε : ℝ) : globalEnergy ε (constantFlux 0) = ε^2/45 := by
  rw [global_energy_identity ε (constantFlux_admitted _ _)]
  simp [constantFlux]

/-- The fresh global infimum on this same mesh and potential is an attained minimum. -/
theorem fresh_minimum (ε : ℝ) :
    IsLeast {r : ℝ | ∃ t, Admitted square t ∧ globalEnergy ε t = r} (ε^2/45) := by
  refine ⟨⟨constantFlux 0, constantFlux_admitted _ _, fresh_zero_energy ε⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [global_energy_identity ε ht]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- The patch minimum is exactly one in squared norm at every amplitude. -/
theorem frozen_patch_minimum :
    IsLeast {r : ℝ | ∃ t, Admitted square t ∧ Frozen t ∧ patchEnergy t = r} 1 := by
  refine ⟨⟨constantFlux 1, constantFlux_admitted _ _, inherited_frozen, inherited_patch_energy⟩, ?_⟩
  rintro _ ⟨_, ht, hf, rfl⟩
  exact frozen_patch_lower ht hf

/-- Even when all retained fields may change, the patch trace alone costs at
least one unit of squared mismatch above the fresh global minimum. -/
theorem frozen_global_lower (ε : ℝ) {t} (ht : Admitted square t) (hf : Frozen t) :
    1 + ε^2/45 ≤ globalEnergy ε t := by
  rw [global_energy_identity ε ht, Fintype.sum_sum_type]
  have outside : 0 ≤ ∑ c : {c : OldLeaf // c ≠ parent},
      ∫ z in (square (.inl c)).cell, ‖t (.inl c) z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact add_le_add (le_trans (frozen_patch_lower ht hf) (le_add_of_nonneg_left outside)) le_rfl

/-- At zero amplitude the fresh discrepancy vanishes and every frozen
competitor retains at least one unit of discrepancy. -/
theorem zero_control : globalNorm 0 (constantFlux 0) = 0 ∧
    ∀ t, Admitted square t → Frozen t → 1 ≤ globalNorm 0 t := by
  constructor
  · simp [globalNorm, fresh_zero_energy]
  · intro t ht hf
    have lower : 1 ≤ globalEnergy 0 t := by simpa using frozen_global_lower 0 ht hf
    simpa [globalNorm] using Real.sqrt_le_sqrt lower

/-- For every finite nonnegative norm factor, a positive amplitude gives a
positive attained fresh optimum. Every frozen norm exceeds the factor times that optimum. -/
theorem no_finite_frozen_factor (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < globalNorm ε (constantFlux 0) ∧
      ∀ t, Admitted square t → Frozen t →
        C * globalNorm ε (constantFlux 0) < globalNorm ε t := by
  let ε := 1/(C+1)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hCε : C * ε < 1 := by
    dsimp [ε]
    rw [← mul_div_assoc, mul_one, div_lt_one (by linarith)]
    linarith
  have fresh : globalNorm ε (constantFlux 0) = Real.sqrt (ε^2/45) := by
    rw [globalNorm, fresh_zero_energy]
  have small : Real.sqrt (ε^2/45) ≤ ε := by
    calc
      _ ≤ Real.sqrt (ε^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      _ = ε := Real.sqrt_sq hε.le
  refine ⟨ε, hε, fresh ▸ Real.sqrt_pos.2 (by positivity), ?_⟩
  intro t ht hf
  have lower : 1 ≤ globalEnergy ε t :=
    le_trans (by nlinarith [sq_nonneg ε]) (frozen_global_lower ε ht hf)
  have hn : 1 ≤ globalNorm ε t := by simpa [globalNorm] using Real.sqrt_le_sqrt lower
  rw [fresh]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left small hC) (hCε.trans_le hn)

end

end Navier.HangingFaceFlux.FrozenTrace
