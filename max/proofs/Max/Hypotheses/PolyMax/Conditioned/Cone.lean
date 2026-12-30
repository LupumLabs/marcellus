import Max.Hypotheses.PolyMax.Conditioned.Cone.Gain
import Max.Hypotheses.PolyMax.Conditioned

/-! # A linear count with an angular mass budget

The narrow-cone question is R2.H2.R3.H1 in the open-math-agents
reductions of the polynomial Maxwell conjecture. A weighted angular
criterion also allows a controlled fraction of arbitrary outliers.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Cone

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {sg : ℝ}

/-- An angular budget as a fraction of the total inverse-cube scale. -/
def Coherent (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  ∃ (e : Space) (sg : ℝ), ‖e‖ = 1 ∧ |sg| = 1 ∧
    slope p q x ≤ (2 : ℝ)^L * (slope p q x - 3 * defect p q x e sg)

theorem Coherent.resolved (h : Coherent p q L x) (eq : Equilibrium p q x) :
    SlopeResolved p q L x := by
  obtain ⟨u,s,unit,sign,le⟩ := h
  refine ⟨eq,fun v => (mul_le_mul_of_nonneg_right le (norm_nonneg v)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (gain eq.1 q unit sign v) (by positivity)

/-- For fixed angular budget, the number of equilibria grows at most
linearly with the number of sites, even allowing repeated positions. -/
theorem encard (active : ∃ j, q j ≠ 0) (p : Fin n → Space) (L : ℕ) :
    {x | Equilibrium p q x ∧ Coherent p q L x}.encard ≤ budget n L :=
  (Set.encard_mono (fun _ hx => hx.2.resolved hx.1)).trans (Conditioned.encard active p L)

/-- Every site carrying at least an h share of the reference weight,
divided by n, agrees in sign and has squared sine at most a. The total
defect is at most the sum of a and h times the total weight. -/
theorem significant {a h : ℝ} (nonneg : 0 ≤ a) (h0 : 0 ≤ h)
    (off : ∀ i, x ≠ p i) (j : Fin n)
    (cone : ∀ i, h / n * (|q j| / dist x (p j)^3) ≤ |q i| / dist x (p i)^3 →
      0 ≤ sg * q i ∧ 1 - ⟪e,NormedSpace.normalize (x - p i)⟫^2 ≤ a) :
    defect p q x e sg ≤ (a+h) * slope p q x := by
  let m (i : Fin n) := |q i| / dist x (p i)^3
  have nn (i : Fin n) : 0 ≤ m i :=
    div_nonneg (abs_nonneg _) (pow_nonneg (dist_pos.mpr (off i)).le _)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have cut : 0 ≤ h / n * m j := mul_nonneg (by positivity) (nn j)
  calc
    _ ≤ ∑ i, (a*m i + h / n * m j) := by
      unfold defect
      refine sum_le_sum fun i _ => ?_
      by_cases large : h / n * m j ≤ m i
      · obtain ⟨sign,ang⟩ := cone i large
        rw [loss,if_pos sign]
        exact (mul_le_mul_of_nonneg_left ang (nn i)).trans
          ((mul_comm (m i) a).trans_le (le_add_of_nonneg_right cut))
      · have cheap : loss e (NormedSpace.normalize (x - p i)) sg (q i) ≤ 1 := by
          unfold loss
          split
          · exact sub_le_self _ (sq_nonneg _)
          norm_num
        exact (mul_le_of_le_one_right (nn i) cheap).trans ((le_of_not_ge large).trans
          (le_add_of_nonneg_left (mul_nonneg nonneg (nn i))))
    _ = a * slope p q x + h * m j := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have eq : (n : ℝ) * (h / n * m j) = h * m j := by field_simp
      rw [eq]
      rfl
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => nn i)
        (mem_univ j)) h0)

/-- The threshold in R2.H2.R3.H1 gives one bit. No maximality or
separate significance condition on the reference site is needed. -/
theorem narrow (off : ∀ i, x ≠ p i) (j : Fin n) (unit : ‖e‖ = 1) (sign : |sg| = 1)
    (cone : ∀ i, ((1/1024 : ℝ)/n) * (|q j| / ‖x - p j‖^3) ≤ |q i| / ‖x - p i‖^3 →
      0 ≤ sg * q i ∧ (15/16 : ℝ) * ‖x - p i‖ ≤ |⟪e,x-p i⟫|) :
    Coherent p q 1 x := by
  have le : defect p q x e sg ≤ (31/256 + 1/1024) * slope p q x := by
    apply significant (by norm_num) (by norm_num) off j
    intro i large
    rw [dist_eq_norm, dist_eq_norm] at large
    obtain ⟨same,angle⟩ := cone i large
    refine ⟨same,?_⟩
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
    have low : (15/16 : ℝ) ≤ |⟪e,NormedSpace.normalize (x - p i)⟫| := by
      rw [NormedSpace.normalize, real_inner_smul_right, ← div_eq_inv_mul, abs_div, abs_of_pos pos]
      exact (le_div_iff₀ pos).mpr angle
    have strong := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15/16) low 2
    rw [sq_abs] at strong
    linarith
  have nn : 0 ≤ slope p q x := sum_nonneg fun i _ => by positivity
  exact ⟨e,sg,unit,sign,by linarith⟩

end
end Max.Hypotheses.PolyMax.Conditioned.Cone
