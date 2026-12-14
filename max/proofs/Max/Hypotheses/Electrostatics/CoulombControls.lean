import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Four-site tests for two distinct failures of nondegeneracy -/

namespace Max.Hypotheses.Electrostatics.Controls

set_option autoImplicit false
noncomputable section
open scoped Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)
def X : Space := EuclideanSpace.single 0 1
def Z : Space := EuclideanSpace.single 2 1
def sites : Fin 4 → Space := ![X, -X, Z, -Z]
def charges (a b : ℝ) : Fin 4 → ℝ := ![a, a, b, b]

theorem distinct_sites : Function.Injective sites := by
  intro i j h
  have hx := congrArg (fun v : Space => v 0) h
  have hz := congrArg (fun v : Space => v 2) h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [sites, X, Z, h02] at hx <;> norm_num [sites, X, Z] at hz

theorem positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 4) : 0 < charges a b i := by
  fin_cases i <;> simp [charges, ha, hb]

theorem planar (i : Fin 4) : sites i 1 = 0 := by
  fin_cases i <;> simp [sites, X, Z]

theorem unit (i : Fin 4) : ‖sites i‖ = 1 := by
  fin_cases i <;> simp [sites, X, Z]

theorem center (a b : ℝ) : Equilibrium sites (charges a b) 0 := by
  constructor
  · intro i
    rw [← dist_pos, dist_zero_left, unit]
    exact zero_lt_one
  · simp [field, weight, Fin.sum_univ_four, sites, charges, X, Z]

def diagonal (a b : ℝ) : Fin 3 → ℝ := ![2 * b - 4 * a, 2 * (a + b), 2 * a - 4 * b]

theorem center_derivative (a b : ℝ) (v : Space) (j : Fin 3) :
    fderiv ℝ (field sites (charges a b)) 0 v j = diagonal a b j * v j := by
  rw [fderiv_field (center a b).1, jacobian_apply]
  simp only [dist_zero_left, unit, Fin.sum_univ_four]
  fin_cases j <;> simp [diagonal, sites, charges, X, Z, EuclideanSpace.inner_single_left,
    inner_neg_left] <;> ring

theorem center_axial (a b : ℝ) :
    HasDerivAt (axialField sites (charges a b) Z) (2 * a - 4 * b) 0 := by
  have h := hasDerivAt_axialField (q := charges a b) (z := 0) (e := Z)
    (p := sites) (by rw [zero_smul]; exact (center a b).1)
  have he (v : Space) : inner ℝ Z v = v 2 := by simp [Z, EuclideanSpace.inner_single_left]
  rw [zero_smul, he, ← fderiv_field (center a b).1, center_derivative,
    show Z 2 = 1 by simp [Z], mul_one] at h
  exact h

theorem singular_iff (a b : ℝ) :
    ¬ Nondegenerate sites (charges a b) 0 ↔ b = 2 * a ∨ a + b = 0 ∨ a = 2 * b := by
  rw [Nondegenerate, and_iff_right (center a b), bijective_iff_diagonal (center_derivative a b)]
  simp [Fin.forall_fin_succ, diagonal]
  grind

theorem singular_axial :
    HasDerivAt (axialField sites (charges 2 1) Z) 0 0 ∧
    fderiv ℝ (field sites (charges 2 1)) 0 Z = 0 ∧ Z ≠ 0 ∧
    ¬ Nondegenerate sites (charges 2 1) 0 := by
  refine ⟨by convert center_axial 2 1 using 1; norm_num, ?_, by simp [Z], by norm_num [singular_iff]⟩
  ext j
  rw [center_derivative]
  fin_cases j <;> norm_num [diagonal, Z] <;> decide

theorem singular_transverse :
    HasDerivAt (axialField sites (charges 1 2) Z) (-6) 0 ∧
    fderiv ℝ (field sites (charges 1 2)) 0 X = 0 ∧ X ≠ 0 ∧
    ¬ Nondegenerate sites (charges 1 2) 0 := by
  refine ⟨by convert center_axial 1 2 using 1; norm_num, ?_, by simp [X],
    by norm_num [singular_iff]⟩
  ext j
  rw [center_derivative]
  fin_cases j <;> norm_num [diagonal, X]

private theorem dist_x (z : ℝ) (p : Space) (hp : ‖p‖ = 1) (ho : inner ℝ Z p = 0) :
    dist (z • Z) p = √(z ^ 2 + 1) := by
  rw [dist_eq_norm, norm_sub_eq_sqrt_iff_real_inner_eq_zero.mpr
    (by rw [real_inner_smul_left, ho, mul_zero]), norm_smul, hp]
  simp [Z, Real.norm_eq_abs, ← sq]

private theorem dist_z (z t : ℝ) : dist (z • Z) (t • Z) = |z - t| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul]
  simp [Z]

theorem axial_eq (a b : ℝ) {z : ℝ} (hz : |z| < 1) :
    axialField sites (charges a b) Z z =
      2 * a * z / √(z ^ 2 + 1) ^ 3 - 4 * b * z / (1 - z ^ 2) ^ 2 := by
  have hx := dist_x z X (by simp [X]) (by simp [X, Z, EuclideanSpace.inner_single_left])
  have hx' := dist_x z (-X) (by simp [X]) (by simp [X, Z, EuclideanSpace.inner_single_left])
  have hm := sub_neg.mpr (abs_lt.mp hz).2
  have hp : 0 < z + 1 := by linarith [(abs_lt.mp hz).1]
  have h1 : dist (z • Z) Z = 1 - z := by
    simpa [abs_of_neg hm] using dist_z z 1
  have h2 : dist (z • Z) (-Z) = z + 1 := by
    simpa [abs_of_pos hp] using dist_z z (-1)
  simp [axialField, field, weight, Fin.sum_univ_four, sites, charges, hx, hx', h1, h2]
  simp [inner_add_right, X, Z, EuclideanSpace.inner_single_left]
  rw [show 1 - z ^ 2 = (1 - z) * (z + 1) by ring]
  have hm' : 0 < 1 - z := by linarith
  field_simp
  ring

def coefficient (z : ℝ) : ℝ :=
  let s := √(z ^ 2 + 1)
  4 * ((s ^ 2 + s + 1) / (s + 1) + (2 - z ^ 2)) / (s ^ 3 * (1 - z ^ 2) ^ 2)

theorem coefficient_zero : coefficient 0 = 14 := by norm_num [coefficient]

theorem coefficient_analytic : AnalyticAt ℝ coefficient 0 := by
  have h (x : ℝ) : 0 < x ^ 2 + 1 := by positivity
  have hs : AnalyticAt ℝ (fun x : ℝ => √(x ^ 2 + 1)) 0 := by
    simp_rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (h _)]
    fun_prop (disch := exact h _)
  unfold coefficient
  dsimp only
  fun_prop (disch := norm_num)

theorem coefficient_cont : ContinuousAt coefficient 0 := coefficient_analytic.continuousAt

theorem coefficient_pos {z : ℝ} (hz : |z| < 1) : 0 < coefficient z := by
  have hp : z ^ 2 < 1 := by nlinarith [sq_abs z, abs_nonneg z]
  have h1 : 0 < 1 - z ^ 2 := by linarith
  have h2 : 0 < 2 - z ^ 2 := by linarith
  unfold coefficient
  positivity

theorem cubic {z : ℝ} (hz : |z| < 1) :
    axialField sites (charges 2 1) Z z = -z ^ 3 * coefficient z := by
  rw [axial_eq 2 1 hz]
  let s := √(z ^ 2 + 1)
  have hs : 0 < s := by unfold s; positivity
  have h1 : 0 < 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have he : (1 - z ^ 2) ^ 2 - s ^ 3 =
      -z ^ 2 * ((s ^ 2 + s + 1) / (s + 1) + (2 - z ^ 2)) := by
    have hs' : s ^ 2 = z ^ 2 + 1 := Real.sq_sqrt (by positivity)
    field_simp
    linear_combination -(s ^ 2 + s + 1) * hs'
  calc
    _ = 4 * z * ((1 - z ^ 2) ^ 2 - s ^ 3) / (s ^ 3 * (1 - z ^ 2) ^ 2) := by
      change 2 * 2 * z / s ^ 3 - _ = _
      field_simp
      ring
    _ = _ := by rw [he]; unfold coefficient s; ring

theorem opposite_signs {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < axialField sites (charges 2 1) Z (-z) ∧ axialField sites (charges 2 1) Z z < 0 := by
  have hp : |z| < 1 := by rwa [abs_of_pos hz]
  have hm : |-z| < 1 := by rwa [abs_neg]
  rw [cubic hm, cubic hp, show -(-z) ^ 3 = z ^ 3 by ring]
  exact ⟨mul_pos (pow_pos hz _) (coefficient_pos hm),
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hz _)) (coefficient_pos hp)⟩

/-- The axial projection of the physical field has exact multiplicity three. -/
theorem order_three :
    analyticOrderAt (axialField sites (charges 2 1) Z) 0 = 3 := by
  have h : ∀ᶠ z : ℝ in 𝓝 0, axialField sites (charges 2 1) Z z =
      (z - 0) ^ 3 • (-coefficient z) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with z hz
    simp [cubic (abs_lt.mpr hz)]
  have hc := coefficient_analytic
  have ha : AnalyticAt ℝ (axialField sites (charges 2 1) Z) 0 :=
    (show AnalyticAt ℝ (fun z => (z - 0) ^ 3 • (-coefficient z)) 0 by fun_prop).congr
      (Filter.EventuallyEq.symm h)
  exact (ha.analyticOrderAt_eq_natCast (n := 3)).mpr
    ⟨fun z => -coefficient z, by fun_prop, by norm_num [coefficient_zero], h⟩

end
end Max.Hypotheses.Electrostatics.Controls
