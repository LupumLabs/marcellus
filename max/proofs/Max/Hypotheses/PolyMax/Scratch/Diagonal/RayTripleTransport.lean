import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField

/-! # A lower bound valid against every signed transport

Isolate one unit of total strength at i. Each nontrivial edge
touching i pays at least the separation δ per unit transported.
Loops cost nothing and have zero contribution. The estimate places
no sign or sparsity restrictions on the residual or the plan.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleTransport

open Conditioned RaySignedPlan RaySignedPair RayMomentField Finset

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {x : Space} {δ : ℝ} {i : Fin n}

theorem entry (sep : ∀ j, j ≠ i → δ ≤ dist (p i) (p j)) (a b : Fin n) (s : ℝ) :
    δ * |(if i = a then s else 0) - (if i = b then s else 0)| ≤
      |s| * dist (p a) (p b) := by
  by_cases ea : i = a
  · by_cases eb : i = b
    · simp [← ea,← eb]
    rw [if_pos ea,if_neg eb,sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (ea ▸ sep b (Ne.symm eb)) (abs_nonneg _)
  by_cases eb : i = b
  · rw [if_neg ea,if_pos eb,zero_sub,abs_neg,mul_comm,dist_comm]
    exact mul_le_mul_of_nonneg_left (eb ▸ sep a (Ne.symm ea)) (abs_nonneg _)
  rw [if_neg ea,if_neg eb,sub_zero,abs_zero,mul_zero]
  positivity

theorem transmission (sep : ∀ j, j ≠ i → δ ≤ dist (p i) (p j)) (nn : 0 ≤ δ)
    (q : Fin n → ℝ) (T : Plan n l) :
    δ * |add q T i| ≤ δ * |q i| + moment p T := by
  unfold add moment
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) nn).trans ?_
  rw [mul_add]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) nn).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun _ _ => entry sep _ _ _

theorem remaining (low : ∀ j, 0 < dist x (p j)) (high : ∀ j, dist x (p j) ≤ 3)
    (q : Fin n → ℝ) (i : Fin n) : |q i| ≤ 27 * slope p q x := by
  have hi : dist x (p i)^3 ≤ 27 := by
    exact (pow_le_pow_left₀ (low i).le (high i) 3).trans_eq (by norm_num)
  have hf : |q i| / dist x (p i)^3 ≤ slope p q x :=
    single_le_sum (f := fun j => |q j| / dist x (p j)^3)
      (fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg (low j).le _)) (mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 27))
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (low _) _),mul_comm (27:ℝ)]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

theorem moved (low : ∀ j, 0 < dist x (p j)) (high : ∀ j, dist x (p j) ≤ 3)
    (T : Plan n l) : moment p T ≤ 81 * edges p T x 3 := by
  rw [moment,edges,mul_sum]
  apply sum_le_sum
  intro j _
  have pos : 0 < radius x (p (T.left j)) (p (T.right j)) :=
    lt_min (low (T.left j)) (low (T.right j))
  have cap : radius x (p (T.left j)) (p (T.right j)) ^ 4 ≤ 81 := by
    have hi : radius x (p (T.left j)) (p (T.right j)) ≤ 3 :=
      (min_le_left ..).trans (high (T.left j))
    exact (pow_le_pow_left₀ pos.le hi 4).trans_eq (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos pos _),mul_comm (81:ℝ)]
  exact mul_le_mul_of_nonneg_left cap (by positivity)

theorem lower (sep : ∀ j, j ≠ i → δ ≤ dist (p i) (p j)) (nn : 0 ≤ δ)
    (low : ∀ j, 0 < dist x (p j)) (high : ∀ j, dist x (p j) ≤ 3)
    (q : Fin n → ℝ) (T : Plan n l) (unit : add q T i = 1) :
    δ ≤ 27 * δ * slope p q x + 81 * edges p T x 3 := by
  have hit := transmission sep nn q T
  rw [unit,abs_one,mul_one] at hit
  exact hit.trans (add_le_add
    ((mul_le_mul_of_nonneg_left (remaining low high q i) nn).trans_eq (by ring)) (moved low high T))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleTransport
