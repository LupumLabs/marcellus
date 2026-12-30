import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySplit

/-! # The actual radial derivative after a common scalar subtraction

A bound e on the two-sided distance ratios and three crossover
ratios controls the Euler defect by 2^19 e times the same amplitude
which controls both the field and the gap-scaled slope.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrift

open Electrostatics RayEuler RaySplit RayCrossover Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}
  {s : Finset (Fin n)} {e M : ℝ}

theorem aggregate (h : Layout p x c s) (q : Fin n → ℝ)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    ‖fderiv ℝ (field p q) x (x-c) -
      ((-2:ℝ) • inside p q x s + outside p q x c s)‖ ≤
      1024 * e * (dist x c * Conditioned.slope p q x) := by
  have off (j) := dist_pos.mp (h.pos.trans_le (h.least j))
  let D (j) := jac (q j) x (p j) (x-c)
  let A (j) := D j - (-2:ℝ) • force (q j) x (p j)
  let B (j) := D j - (force (q j) x (p j) - force (q j) c (p j))
  let C (j) := 1024 * e * (dist x c * mass (q j) x (p j))
  have first : ‖∑ j ∈ s, A j‖ ≤ ∑ j ∈ s, C j :=
    (norm_sum_le ..).trans (sum_le_sum fun j hj =>
      RayEuler.inner (q j) (off j) h.pos (h.near j hj) (all j))
  have second : ‖∑ j ∈ sᶜ, B j‖ ≤ ∑ j ∈ sᶜ, C j :=
    (norm_sum_le ..).trans (sum_le_sum fun j hj =>
      RayEuler.far (q j) (off j) h.pos (h.far j hj) (all j))
  have g := (norm_add_le _ _).trans (add_le_add first second)
  have total : ∑ j, D j = fderiv ℝ (field p q) x (x-c) := by
    rw [fderiv_field off,jacobian_apply]
    simp only [D,jac,Conditioned.WeakSite.derivative_apply,dist_eq_norm]
  have fee : ∑ j, C j = 1024 * e * (dist x c * Conditioned.slope p q x) := by
    rw [Conditioned.slope,mul_sum,mul_sum]
    rfl
  unfold A B at g
  rw [sum_sub_distrib,sum_sub_distrib,← smul_sum,
    show ∀ a b c d : Space, a-b+(c-d) = (a+c)-(b+d) by intros; abel,
    sum_add_sum_compl,sum_add_sum_compl,total,fee] at g
  exact g

theorem pay (h : Layout p x c s) (pos : 0 ≤ e)
    (slope : dist x c * Conditioned.slope p q x ≤ M) (hf : ‖field p q x‖ ≤ M)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e)
    (io : tail (dist x c) (cut 3 (load q s) (grade p q c s)) ≤ e)
    (ib : tail (dist x c) (cut 2 (load q s) ‖bias p q c s‖) ≤ e)
    (bo : tail (dist x c) (cut 1 ‖bias p q c s‖ (grade p q c s)) ≤ e) :
    ∃ k : ℝ, ‖fderiv ℝ (field p q) x (x-c) - k • field p q x‖ ≤ 524288 * e * M := by
  obtain ⟨i,u⟩ := RaySplit.inner h q
  obtain ⟨o,v⟩ := RaySplit.outer h q
  have a := load_nonneg q s
  have b := grade_nonneg p q c s
  have scale := mul_le_mul_of_nonneg_left slope (by norm_num : (0:ℝ) ≤ 65536)
  exact RayOrders.residual (field_sum p q x c s) i o ((norm_nonneg _).trans hf)
    (u.trans scale) (v.trans scale) hf pos (cubic h.pos a b io)
    (square h.pos a (norm_nonneg _) ib) (linear h.pos (norm_nonneg _) b bo)
    ((aggregate h q all).trans (mul_le_mul_of_nonneg_left slope (by positivity)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrift
