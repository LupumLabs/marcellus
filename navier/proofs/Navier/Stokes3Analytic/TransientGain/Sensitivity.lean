import Navier.Stokes3Analytic.TransientGain.SparseForm
import Mathlib.Analysis.Real.Pi.Bounds

/-! Sensitivity of the physical form to the equilibrium rows it samples. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

private abbrev WitnessPair := Fin 7 × Fin 7

private def witnessDifference (p : WitnessPair) : Mode :=
  witnessModes p.1 - witnessModes p.2

private def pairConvectionRowQ (p : WitnessPair) : RationalRow :=
  let d := rationalNormal (witnessModes p.1)
  let u := witnessRows p.1
  let v := witnessRows p.2
  fun j => -(u j * rowDot d v + d j * rowDot u v) / 960

/-- Coefficient of `π` for the equilibrium row at a single difference. -/
def convectionRowQ (l : Mode) : RationalRow := fun j =>
  ∑ p ∈ Finset.univ.filter (fun p => witnessDifference p = l), pairConvectionRowQ p j

private theorem pairTerm_eq_sum (d u v z : RealRow) :
    pairTerm d u v z = ∑ j, (u j * rowDot d v + d j * rowDot u v) * z j := by
  have hu : rowDot u z = ∑ j, u j * z j := rfl
  have hd : rowDot d z = ∑ j, d j * z j := rfl
  rw [pairTerm, hu, hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pairConvectionRow_dot (p : WitnessPair) (z : RealRow) :
    rowDot (rowReal (pairConvectionRowQ p)) z =
      -pairTerm (rowReal (rationalNormal (witnessModes p.1)))
        (rowReal (witnessRows p.1)) (rowReal (witnessRows p.2)) z / 960 := by
  rw [pairTerm_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  unfold rowDot
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pairConvectionRowQ, rowReal, rowDot, Rat.cast_div, Rat.cast_neg, Rat.cast_add,
    Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat]
  ring

private theorem convectionRow_dot (l : Mode) (z : RealRow) :
    rowDot (rowReal (convectionRowQ l)) z =
      ∑ p ∈ Finset.univ.filter (fun p => witnessDifference p = l),
        rowDot (rowReal (pairConvectionRowQ p)) z := by
  simp only [rowDot, rowReal, convectionRowQ, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Group the 49 signed ordered pairs by their equilibrium mode. -/
theorem convectionCoeff_eq_grouped (a : Mode → RealRow) :
    convectionCoeff a = ∑ l ∈ witnessDifferences, rowDot (rowReal (convectionRowQ l)) (a l) := by
  have hmaps : Set.MapsTo witnessDifference (Finset.univ : Finset WitnessPair) witnessDifferences :=
    fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  calc
    convectionCoeff a = ∑ p : WitnessPair,
        rowDot (rowReal (pairConvectionRowQ p)) (a (witnessDifference p)) := by
      rw [Fintype.sum_prod_type]
      simp only [convectionCoeff, pairConvectionRow_dot, witnessDifference, ← Finset.sum_div,
        ← Finset.sum_neg_distrib]
    _ = ∑ l ∈ witnessDifferences, ∑ p ∈ Finset.univ.filter (fun p => witnessDifference p = l),
        rowDot (rowReal (pairConvectionRowQ p)) (a (witnessDifference p)) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [convectionRow_dot]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Check the rational row norms at zero and the 24 archived difference keys. -/
theorem convectionRowQ_bound (l : Mode) (hl : l ∈ witnessDifferences) :
    (63 / 20 : ℚ) * ∑ j, |convectionRowQ l j| ≤ 1 / 4 := by
  rw [trialDifferenceWords_keys] at hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · decide +kernel
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    have h : ∀ i : Fin 24, (63 / 20 : ℚ) *
        ∑ j, |convectionRowQ (trialDifferenceWords i).1 j| ≤ 1 / 4 := by
      fin_cases i <;> decide +kernel
    exact h i

/-- Each grouped row, including the physical factor `π`, has ℓ¹ norm at most `1/4`. -/
theorem convectionRow_bound (l : Mode) (hl : l ∈ witnessDifferences) :
    Real.pi * ∑ j, |rowReal (convectionRowQ l) j| ≤ 1 / 4 := by
  have hpi : Real.pi ≤ (63 / 20 : ℝ) := Real.pi_lt_d2.le.trans (by norm_num)
  calc
    _ ≤ (63 / 20 : ℝ) * ∑ j, |rowReal (convectionRowQ l) j| :=
      mul_le_mul_of_nonneg_right hpi (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      simpa only [rowReal, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (convectionRowQ_bound l hl)

private theorem sparseForm_sub_eq (a b : Mode → RealRow) :
    sparseForm a - sparseForm b = ∑ l ∈ witnessDifferences, ∑ j,
      (Real.pi * rowReal (convectionRowQ l) j) * (a l j - b l j) := by
  rw [sparseForm_eq_convectionCoeff a, sparseForm_eq_convectionCoeff b, sub_sub_sub_cancel_right,
    ← mul_sub, convectionCoeff_eq_grouped a, convectionCoeff_eq_grouped b,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rowDot, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem convectionRow_error (l : Mode) (hl : l ∈ witnessDifferences) (a b : RealRow) (r : ℝ)
    (h : ∀ j, |a j - b j| ≤ r) :
    |∑ j, (Real.pi * rowReal (convectionRowQ l) j) * (a j - b j)| ≤ (1 / 4 : ℝ) * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ j, |(Real.pi * rowReal (convectionRowQ l) j) * (a j - b j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (Real.pi * |rowReal (convectionRowQ l) j|) * r := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (h j) (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    _ = (Real.pi * ∑ j, |rowReal (convectionRowQ l) j|) * r := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (convectionRow_bound l hl) hr

/-- Only the sampled equilibrium modes enter the physical form error. -/
theorem sparseForm_error_on_witnessDifferences (a b : Mode → RealRow) (bound : Mode → ℝ)
    (hcomponent : ∀ l ∈ witnessDifferences, ∀ j, |a l j - b l j| ≤ bound l) :
    |sparseForm a - sparseForm b| ≤ (1 / 4 : ℝ) * ∑ l ∈ witnessDifferences, bound l := by
  rw [sparseForm_sub_eq, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l hl => convectionRow_error l hl (a l) (b l) (bound l) (hcomponent l hl))

/-- A summable bound on the coefficient errors gives the physical form error. -/
theorem sparseForm_error_of_component (a b : Mode → RealRow) (bound : Mode → ℝ)
    (hsum : Summable bound) (hnonneg : ∀ l, 0 ≤ bound l)
    (hcomponent : ∀ l j, |a l j - b l j| ≤ bound l) :
    |sparseForm a - sparseForm b| ≤ (1 / 4 : ℝ) * ∑' l, bound l := by
  exact (sparseForm_error_on_witnessDifferences a b bound (fun l _ j => hcomponent l j)).trans
    (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum witnessDifferences fun l _ => hnonneg l) (by norm_num))

end Navier.Stokes3Analytic.TransientGain
