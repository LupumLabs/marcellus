import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExchange
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExteriorCap

/-! # A common linearization on all chords of an exterior annulus

Take the minimum endpoint radius for the inner labels and the maximum
for the exterior labels. There is no upper bound on the ratio of these
radii. The same physical reference derivative applies to every chord.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpan

open Electrostatics Conditioned RaySplit RayPruneSectionJet RayPruneSectionWide
open RayPruneSectionExchange Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c y z : Space} {R : ℝ}

theorem inner_sum (h : Wide p q c s M R) (hy : R ≤ dist y c) (hz : R ≤ dist z c) :
    depth M * ‖∑ i ∈ s, q i • (atom (p i) z - atom (p i) y)‖ ≤
      64 * grade p q c s * ‖z-y‖ := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pos M).le).trans
  have sum := sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left
      (RayPruneSectionExchange.inner h.rp (h.inn i hi) hy hz) (abs_nonneg (q i))
  simp only [norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left sum (pos M).le).trans
  rw [← sum_mul]
  have loss := mul_le_mul_of_nonneg_right h.light (show 0 ≤ 64*‖z-y‖ by positivity)
  unfold load at loss
  exact (show _ = depth M * ((∑ i ∈ s, |q i|)/R^3) * (64*‖z-y‖) by ring).trans_le
    (loss.trans_eq (by ring))

theorem outer_sum (h : Wide p q c s M R) (hy : dist y c ≤ R) (hz : dist z c ≤ R) :
    depth M * ‖∑ i ∈ sᶜ, q i • (atom (p i) z - atom (p i) y - jet c (p i) c (z-y))‖ ≤
      grade p q c s * ‖z-y‖ := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pos M).le).trans
  rw [grade,sum_mul,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_smul,Real.norm_eq_abs,RayEuler.mass]
  have le := RayPruneSectionWide.outer h i hi
  have dp := (mul_pos (by norm_num) h.rp).trans_le le
  have err := exterior h.rp le hy hz
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left err
    (abs_nonneg (q i))) (pos M).le).trans
  have small : 384 * (depth M * R) ≤ 8192 * dist c (p i) := by
    linarith only [h.ext i hi,dp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right small
    (show 0 ≤ |q i| * ‖z-y‖ by positivity)]

theorem reference (hy : Wide p q c s M (dist y c)) (hz : Wide p q c s M (dist z c)) :
    depth M * ‖field p q z - field p q y - base p q c s (z-y)‖ ≤
      65 * grade p q c s * ‖z-y‖ := by
  have inn : Wide p q c s M (min (dist y c) (dist z c)) := by
    rcases min_choice (dist y c) (dist z c) with eq|eq <;> rw [eq] <;> assumption
  have out : Wide p q c s M (max (dist y c) (dist z c)) := by
    rcases max_choice (dist y c) (dist z c) with eq|eq <;> rw [eq] <;> assumption
  have a := inner_sum inn (min_le_left ..) (min_le_right ..)
  have b := outer_sum out (le_max_left ..) (le_max_right ..)
  have eq : field p q z - field p q y - base p q c s (z-y) =
      (∑ i ∈ s, q i • (atom (p i) z - atom (p i) y)) +
      ∑ i ∈ sᶜ, q i • (atom (p i) z - atom (p i) y - jet c (p i) c (z-y)) := by
    simp only [RayPruneSectionModel.field_eq,base,_root_.sum_apply,smul_apply,smul_sub,
      sum_sub_distrib]
    rw [← sum_add_sum_compl s (fun i => q i • atom (p i) z),
      ← sum_add_sum_compl s (fun i => q i • atom (p i) y)]
    abel
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (pos M).le).trans
  rw [mul_add]
  exact (add_le_add a b).trans_eq (by ring)

theorem chord (lay : Layout p x c s) (hx : Wide p q c s M (dist x c))
    (hy : Wide p q c s M (dist y c)) (hz : Wide p q c s M (dist z c)) :
    (2:ℝ)^M * ‖field p q z - field p q y - fderiv ℝ (field p q) x (z-y)‖ ≤
      slope p q x * ‖z-y‖ / 8 := by
  have tri := norm_sub_le_norm_sub_add_norm_sub (field p q z - field p q y)
    (base p q c s (z-y)) (fderiv ℝ (field p q) x (z-y))
  rw [norm_sub_rev (base p q c s (z-y))] at tri
  have err := mul_le_mul_of_nonneg_left tri (pos M).le
  rw [mul_add] at err
  have high := err.trans (add_le_add (reference hy hz)
    (RayPruneSectionDerivative.outer hx (Metric.mem_sphere.mpr rfl) (z-y)))
  rw [depth,pow_add] at high
  have bound := mul_le_mul_of_nonneg_right
    (RayPruneSectionExteriorCap.graded lay q) (norm_nonneg (z-y))
  linarith only [high,bound,mul_nonneg (grade_nonneg p q c s) (norm_nonneg (z-y))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpan
