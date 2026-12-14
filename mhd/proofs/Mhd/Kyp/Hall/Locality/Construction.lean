import Mhd.Kyp.Hall.Locality.Realization
import Mhd.Kyp.Hall.Locality.ResponseBounds
import Mhd.Kyp.Hall.Locality.Poincare
import Mhd.Kyp.Hall.Locality.Poisson
import Mhd.Kyp.Hall.Locality.RateLimit

/-!
# Physical storage at the asymptotically optimal rate

The gain approaches 7/10 while leaving a positive margin in the last two
channels. Weight the differentiated solves with the singular-value gap
so that their cost fits this shrinking margin.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Real

variable {m : ℕ} [NeZero (2*m)] {Z : Field m →ₗ[ℝ] Field m} {r l : ℝ}

private def gain (r : ℝ) := (7-r)/10

private theorem slack {X Y P : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hl : 0 < l) (ht : (l*r^2)^2 = 147/32 * (1+3*r))
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hn : 0 < X+Y)
    (hp : r^4 * P ≤ (1+r)*X + (1+r)*r/4*Y) :
    0 < -X + 7/5*Y + gain r * (2*(X-Y)) - 15/4 * (gain r / l)^2 * P := by
  have hs : 0 < (1+r)*X + (1+r)*r/4*Y := by
    rcases hx.eq_or_lt with h|h
    · subst X
      have : 0 < Y := by linarith
      positivity
    · positivity
  have hg : 15/4 * (gain r)^2 < 147/80 := by
    unfold gain
    nlinarith only [hr,hu,mul_le_mul_of_nonneg_left hu hr.le]
  have hx' := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hu)) hx
  have hy' := mul_nonneg (mul_nonneg hr.le (show 0 ≤ 1+5*r by positivity)) hy
  rw [sub_pos,div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ r^4 by positivity)
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 15/4 * (gain r)^2 by positivity)
  have ht' := congrArg (fun t => t * (-X + 7/5*Y + gain r * (2*(X-Y)))) ht
  unfold gain at h ht' hg ⊢
  linarith only [h,ht',mul_lt_mul_of_pos_right hg hs,hx',hy']

omit [NeZero (2*m)] in
theorem supply_energy (x : State m) : supply x = -(energy x 0 + energy x 1) + 7/5*(energy x 2 + energy x 3) := by
  simp only [supply,energy,channel,dotProduct,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem Green.strict (g : Green Z r) (hr : 0 < r) (hu : r ≤ 1)
    (hl : 0 < l) (ht : (l*r^2)^2 = 147/32 * (1+3*r)) :
    Strict 0 l (realization Z (gain r / l)) := by
  intro x hx hn
  unfold performance
  let X := energy x 0 + energy x 1
  let Y := energy x 2 + energy x 3
  let P := energy (response Z x) 2 + energy (response Z x) 3
  have e (k : Fin 4) : 0 ≤ energy x k := by
    unfold energy dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (channel x k i)
  have hxy : 0 < X+Y := by
    have h : 0 < x ⬝ᵥ x := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    rwa [dot_channels, add_assoc _ _ (channel x 3 ⬝ᵥ channel x 3)] at h
  have s : supply x = -X + 7/5*Y := supply_energy x
  have h := slack hr hu hl ht (add_nonneg (e 0) (e 1)) (add_nonneg (e 2) (e 3)) hxy
    (g.penalty_bound hr hx)
  have act : 4*l*((realization Z (gain r/l) *ᵥ x) ⬝ᵥ G 0 x) = gain r * (2*(X-Y)) := by
    rw [realization_apply,add_dotProduct,smul_dotProduct,smul_dotProduct,
      generator_orthogonal,smul_eq_mul,smul_eq_mul,mul_zero,zero_add]
    change _ = gain r * (2 * (energy x 0 + energy x 1 - (energy x 2 + energy x 3)))
    rw [← g.exchange hx]
    field_simp
  rw [s,act,realization_apply]
  have penalty : (∑ i : Fin (2*m), ((((6/5:ℝ) • x + (gain r/l) • response Z x) (2,i) - 6/5*x (2,i))^2 +
      (((6/5:ℝ) • x + (gain r/l) • response Z x) (3,i) - 6/5*x (3,i))^2)) =
      (gain r/l)^2 * P := by
    simp only [P,energy,channel,dotProduct,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  rw [penalty,← mul_assoc (15/4 : ℝ)]
  exact h

/-- The open storage window is required only on nonzero live inputs. -/
structure Admissible (B : Storage m) : Prop where
  preserves : Preserves B
  symmetric : LiveSymm B
  bounds : ∀ x, Live x → x ≠ 0 →
    (1/2:ℝ) * (x ⬝ᵥ x) < x ⬝ᵥ (B *ᵥ x) ∧ x ⬝ᵥ (B *ᵥ x) < 2 * (x ⬝ᵥ x)

/-- A concrete feasible rate for every homogeneous cycle, with strict
performance and the open storage window in physical coordinates. -/
theorem homogeneous_trial (hm : 3 ≤ m) :
    ∃ B : Storage m, Admissible B ∧ Strict 0 (trialRate m) B := by
  let r := sin (π/(m:ℝ))
  have hm' : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  have hr : 0 < r := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hm')
  have hu : r ≤ 1 := sin_le_one _
  have hl := trialRate_pos m hm
  have ht : (trialRate m * r^2)^2 = 147/32 * (1+3*r) := by
    change (Real.sqrt (147/32 * (1+3*r)) / r^2 * r^2)^2 = _
    rw [div_mul_cancel₀ _ (by positivity),Real.sq_sqrt (by positivity)]
  have hs : 2 ≤ trialRate m * r^2 := by nlinarith [mul_pos hl (sq_pos_of_pos hr)]
  obtain ⟨Z,g⟩ := green_exists hr (fun _ => poincare hm)
  refine ⟨_,⟨g.preserves_live _,g.liveSymm _,?_⟩,g.strict hr hu hl ht⟩
  intro x hx hn
  obtain ⟨lo,hi⟩ := g.storage_bounds hr hu hx hn
    (show 0 ≤ gain r by unfold gain; linarith)
    (show gain r ≤ 7/10 by unfold gain; linarith) hl hs
  rw [realization_apply,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  constructor <;> linarith only [lo,hi]

end
end Mhd.Kyp.Hall.Model.Cycle
