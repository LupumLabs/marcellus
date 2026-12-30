import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatField

/-! # Uniform first-order signed-moment estimates

Subtract the constant and linear part of the field. Multiplication by
each coordinate of the residual has cost at most 65536 R² S/g on
arbitrary finite samples, with S the centre slope and g the pole gap.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatLinear

open Electrostatics Conditioned NormedSpace Finset SplitScale
open BranchFlatMoment BranchFlatCost BranchFlatKernel BranchFlatField

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n : ℕ} [NeZero n]
variable {x u : Space} {p : Fin n → Space} {R : ℝ}

theorem quad_cost (v : ι → Space) (unit : ‖u‖ = 1) (j : Fin 3) :
    Cost v (fun i => quad u (v i) j) 81 := by
  have a := inner_cost v unit.le
  have b := (((a.pow 2).scale (15/2)).sub ((norm_cost v).scale (3/2))).scale (u j)
  have c := (a.scale 3).mul (coord v j)
  refine ((b.sub c).mono ?_).congr ?_
  · norm_num
    linarith only [coordinate unit.le j]
  intro i
  simp only [quad,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem term_cost (v : ι → Space) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (j : Fin 3) :
    Cost v (fun i => term p q x (v i) j) (81 / gap p x * slope p q x) := by
  have h (k : Fin n) := (quad_cost v (norm_normalize (sub_ne_zero.mpr (off k))) j).scale
    (q k / dist x (p k)^4)
  have price (k : Fin n) : |q k / dist x (p k)^4| * 81 ≤
      81 / gap p x * (|q k| / dist x (p k)^3) := by
    have pos := dist_pos.mpr (off k)
    rw [abs_div,abs_of_pos (by positivity : 0 < dist x (p k)^4)]
    calc
      _ = 81 / dist x (p k) * (|q k| / dist x (p k)^3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (gap_pos off) (nearest p x k)) (by positivity)
  simpa only [term,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    Conditioned.slope,mul_sum] using total fun k => (h k).mono (price k)

/-- Uniform bound valid even when all charges are zero. -/
theorem expansion (box : UnitBox v) (off : ∀ i, x ≠ p i) (hR : 0 < R)
    (tiny : 32*R ≤ gap p x) (q : Fin n → ℝ) (j : Fin 3) :
    Cost v (fun i => field p q (x + R • v i) j - field p q x j -
      R * fderiv ℝ (field p q) x (v i) j)
      (65536 * R^2/gap p x * slope p q x) := by
  have e := BranchFlatField.expansion box off hR tiny q j
  have t := (term_cost v off q j).scale (R^2)
  refine ((e.add t).mono ?_).congr fun i => sub_add_cancel _ _
  have gp := gap_pos off
  have sp : 0 ≤ slope p q x :=
    sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (pow_nonneg dist_nonneg _)
  rw [abs_of_nonneg (sq_nonneg R),← mul_assoc (R^2),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ sp
  field_simp
  linarith only [gp,tiny]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatLinear
