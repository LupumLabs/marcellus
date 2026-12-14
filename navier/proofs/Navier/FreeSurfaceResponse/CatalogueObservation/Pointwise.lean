import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Pointwise scalar geometry for the vertical graph-normal component.
The supporting line gives the finite-acquisition Jensen bound without a
regularity assumption on a physical surface or an optical response. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def invRoot (t : ℝ) : ℝ := (Real.sqrt (1 + t))⁻¹
def normalZ (x y : ℝ) : ℝ := invRoot (x ^ 2 + y ^ 2)

theorem invRoot_range (t : ℝ) (nonnegative : 0 ≤ t) : 0 < invRoot t ∧ invRoot t ≤ 1 := by
  have positive : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have square := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
  have lower : 1 ≤ Real.sqrt (1 + t) := by nlinarith [Real.sqrt_nonneg (1 + t)]
  refine ⟨inv_pos.mpr positive, ?_⟩
  unfold invRoot
  rw [← one_div]
  change 1 / Real.sqrt (1 + t) ≤ 1
  exact (div_le_iff₀ positive).2 (by simpa using lower)

private theorem reciprocal_support (a b : ℝ) (aPositive : 0 < a) (bPositive : 0 < b) :
    b⁻¹ - (a ^ 2 - b ^ 2) / (2 * b ^ 3) ≤ a⁻¹ := by
  have positive : 0 < 2 * b ^ 3 * a := by positivity
  apply (mul_le_mul_iff_left₀ positive).mp
  have left : (b⁻¹ - (a ^ 2 - b ^ 2) / (2 * b ^ 3)) * (2 * b ^ 3 * a) =
      3 * b ^ 2 * a - a ^ 3 := by field_simp; ring
  have right : a⁻¹ * (2 * b ^ 3 * a) = 2 * b ^ 3 := by field_simp
  rw [left, right]
  have factor : 0 ≤ (a - b) ^ 2 * (a + 2 * b) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem invRoot_support (t v : ℝ) (tNonnegative : 0 ≤ t) (vNonnegative : 0 ≤ v) :
    invRoot v - (t - v) / (2 * Real.sqrt (1 + v) ^ 3) ≤ invRoot t := by
  have tPositive : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have vPositive : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have tSquare := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
  have vSquare := Real.sq_sqrt (show 0 ≤ 1 + v by linarith)
  have difference : t - v = Real.sqrt (1 + t) ^ 2 - Real.sqrt (1 + v) ^ 2 := by linarith
  rw [difference]
  exact reciprocal_support _ _ tPositive vPositive

theorem normalZ_range (x y : ℝ) : 0 < normalZ x y ∧ normalZ x y ≤ 1 :=
  invRoot_range _ (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem root_difference_square (x y u v : ℝ) :
    (Real.sqrt (1 + (x ^ 2 + y ^ 2)) - Real.sqrt (1 + (u ^ 2 + v ^ 2))) ^ 2 ≤
      (x - u) ^ 2 + (y - v) ^ 2 := by
  let a := Real.sqrt (1 + (x ^ 2 + y ^ 2))
  let b := Real.sqrt (1 + (u ^ 2 + v ^ 2))
  have aNonnegative : 0 ≤ a := Real.sqrt_nonneg _
  have bNonnegative : 0 ≤ b := Real.sqrt_nonneg _
  have aSquare : a ^ 2 = 1 + (x ^ 2 + y ^ 2) := Real.sq_sqrt (by positivity)
  have bSquare : b ^ 2 = 1 + (u ^ 2 + v ^ 2) := Real.sq_sqrt (by positivity)
  have cauchy : (1 + x * u + y * v) ^ 2 ≤
      (1 + (x ^ 2 + y ^ 2)) * (1 + (u ^ 2 + v ^ 2)) := by
    nlinarith [sq_nonneg (x - u), sq_nonneg (y - v), sq_nonneg (x * v - y * u)]
  have dotBound : 1 + x * u + y * v ≤ a * b := by
    apply (le_abs_self _).trans
    apply abs_le_of_sq_le_sq
    · rw [mul_pow, aSquare, bSquare]
      exact cauchy
    · exact mul_nonneg aNonnegative bNonnegative
  change (a - b) ^ 2 ≤ _
  nlinarith

private theorem reciprocal_difference_square (a b : ℝ) (aLower : 1 ≤ a) (bLower : 1 ≤ b) :
    (a⁻¹ - b⁻¹) ^ 2 ≤ (a - b) ^ 2 := by
  have aPositive : 0 < a := by linarith
  have bPositive : 0 < b := by linarith
  have denominatorPositive : 0 < (a * b) ^ 2 := by positivity
  have productLower : 1 ≤ a * b := by nlinarith
  have denominatorLower : 1 ≤ (a * b) ^ 2 := by nlinarith
  have identity : (a⁻¹ - b⁻¹) ^ 2 = (a - b) ^ 2 / (a * b) ^ 2 := by field_simp; ring
  rw [identity]
  apply (div_le_iff₀ denominatorPositive).2
  calc
    (a - b) ^ 2 = (a - b) ^ 2 * 1 := by ring
    _ ≤ (a - b) ^ 2 * (a * b) ^ 2 := mul_le_mul_of_nonneg_left denominatorLower (sq_nonneg _)

/-- The scalar vertical normal component is globally one-Lipschitz in the
Euclidean slope norm. No small-slope or derivative premise is used. -/
theorem normalZ_difference_square (x y u v : ℝ) :
    (normalZ x y - normalZ u v) ^ 2 ≤ (x - u) ^ 2 + (y - v) ^ 2 := by
  have first (a b : ℝ) : 1 ≤ Real.sqrt (1 + (a ^ 2 + b ^ 2)) := by
    have square := Real.sq_sqrt (show 0 ≤ 1 + (a ^ 2 + b ^ 2) by positivity)
    nlinarith [Real.sqrt_nonneg (1 + (a ^ 2 + b ^ 2)), sq_nonneg a, sq_nonneg b]
  exact (reciprocal_difference_square _ _ (first x y) (first u v)).trans
    (root_difference_square x y u v)

theorem continuous_normalZ_comp {α : Type*} [TopologicalSpace α]
    {x y : α → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => normalZ (x a) (y a)) := by
  unfold normalZ invRoot
  apply Continuous.inv₀
  · exact Real.continuous_sqrt.comp (continuous_const.add ((hx.pow 2).add (hy.pow 2)))
  · intro a
    exact (Real.sqrt_pos.2 (by positivity : 0 < 1 + ((x a) ^ 2 + (y a) ^ 2))).ne'

end
end Navier.FreeSurfaceResponse.CatalogueObservation
