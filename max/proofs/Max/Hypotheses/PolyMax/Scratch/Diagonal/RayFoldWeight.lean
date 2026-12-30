import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLines

/-! # Integrable planar weights for both tails of a radial estimate

A dyadic list of arbitrary square radii has a common budget when each
unit-area normalization is multiplied by 2⁻ʲ. A zero radius contributes
zero. The radii used below depend on the minimum field and the linear
scale of a single critical patch.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldWeight

open RaySurface RayRadial Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

def square (r : ℝ) : Set Plane := Icc (-r) r ×ˢ Icc (-r) r

def box (r : ℝ) (j : ℕ) : Plane → ℝ≥0∞ :=
  (square r).indicator fun _ => ENNReal.ofReal (1 / (2^j*r^2))

def series (R : ℕ → ℝ) (y : Plane) := ∑' j, box (R j) j y

def out (h : ℝ) (j : ℕ) := 2^(j+1)*h

def inward (s : ℝ) (j : ℕ) := s/2^j

def weight (h s : ℝ) (y : Plane) : ℝ≥0∞ :=
  1024 * (series (out h) y + series (out s) y + series (inward s) y)

theorem mem {r : ℝ} {v : Space} (h : ‖v‖ ≤ r) (k : Fin 3) : drop k v ∈ square r := by
  have a (j) : |v j| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v j).trans h
  exact ⟨abs_le.mp (a _),abs_le.mp (a _)⟩

theorem measurable (r : ℝ) (j : ℕ) : Measurable (box r j) :=
  measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)

theorem measurable_series (R : ℕ → ℝ) : Measurable (series R) :=
  Measurable.tsum fun _ => measurable ..

theorem measurable_weight (h s : ℝ) : Measurable (weight h s) :=
  measurable_const.mul (((measurable_series _).add (measurable_series _)).add
    (measurable_series _))

theorem volume_box (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y, box r j y ≤ (2:ℝ≥0∞)⁻¹ ^ j * 4 := by
  rcases hr.eq_or_lt with z|rp
  · simp [← z,box]
  rw [box,square,lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc),
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  have eq : (1 / ((2:ℝ)^j*r^2)) * ((r- -r)*(r- -r)) = (2:ℝ)⁻¹ ^ j * 4 := by
    rw [inv_pow]
    field_simp
    ring
  rw [← ENNReal.ofReal_mul (by linarith),← ENNReal.ofReal_mul (by positivity),eq,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem volume_series (R : ℕ → ℝ) (pos : ∀ j, 0 ≤ R j) :
    ∫⁻ y, series R y ≤ 8 := by
  rw [show series R = fun y => ∑' j, box (R j) j y from rfl,
    lintegral_tsum (fun j => (measurable (R j) j).aemeasurable)]
  apply (ENNReal.tsum_le_tsum fun j => volume_box j (pos j)).trans
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  norm_num

theorem integral {h s : ℝ} (hp : 0 ≤ h) (sp : 0 ≤ s) :
    ∫⁻ y, weight h s y ≤ 24576 := by
  unfold weight
  rw [lintegral_const_mul _ ((measurable_series _).add (measurable_series _)
    |>.add (measurable_series _)),lintegral_add_right _ (measurable_series _),
    lintegral_add_left (measurable_series _)]
  apply (mul_le_mul_right (add_le_add (add_le_add
    (volume_series (out h) (by intro; unfold out; positivity))
    (volume_series (out s) (by intro; unfold out; positivity)))
    (volume_series (inward s) (by intro; unfold inward; positivity))) 1024).trans
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldWeight
