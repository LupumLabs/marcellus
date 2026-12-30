import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentAxis

/-! # One level pays all nearby critical jets

Only two derivative errors, a positive clearance and an upper bound
on a single grouped slope are tested. The level can be chosen before
the new number of sites, the number of edges or their strengths.
The hypothesis controls spatial jets and imposes no field floor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRadius

open Resolution.SplitScale Resolution.BranchCuspImplicit RayFoldSignal RayMomentAxis
open RaySignedPlan RayMomentSignal RayMomentMiss RaySplit Filter

set_option autoImplicit false
noncomputable section

variable {n m l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x e y : Space} {r : ℝ}

theorem threshold (h : Ordinary p q x e) (rp : 0 < r) (B : ℝ) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ (m l : ℕ) [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ) (a : Plan m l)
        (y : Space), Discriminant.critical P (add Q a) y →
        ‖J P (add Q a) y - J p q x‖ < δ → ‖H P (add Q a) y - H p q x‖ < δ →
        (∀ i, r ≤ dist y (P i)) → RayMomentFull.total Q / r^3 + moment P a / r^4 ≤ B →
          eligible P Q a L y := by
  obtain ⟨δ,dp,jet⟩ := stable h
  have div := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have left := div.atTop_mul_const (mul_pos (half_pos h.simple) (half_pos h.live))
  have right := div.atTop_mul_const (mul_pos rp (half_pos h.simple))
  refine ⟨δ,dp,?_⟩
  filter_upwards [left.eventually (eventually_ge_atTop (8*(‖H p q x‖+1)*B)),
    right.eventually (eventually_ge_atTop B)] with L wid rise
  intro m l inst P Q a y crit j k away low
  obtain ⟨jp,kp,v,axis,cub⟩ := jet m P (add Q a) y crit j k
  obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ (fun i => dist y (P i))
    Finset.univ_nonempty
  obtain ⟨u,lay⟩ := RayLengths.layout (crit.1 i) (fun t => small t (Finset.mem_univ _))
  have up := (RayMomentFull.bound lay rp (away i) a Q).trans low
  refine detected (e := v) lay ⟨axis,(half_pos h.simple).trans_le cub,?_,?_⟩
  · have pos := RayMomentBase.gauge_nn P Q a y (P i) (RayLengths.group P i u)
    apply le_trans _ (wid.trans ?_)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left kp (by norm_num)) up pos (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul cub jp (half_pos h.live).le (abs_nonneg _)) (by positivity)
  have gp : r ≤ gap P y := (away i).trans_eq (distance lay).symm
  exact up.trans (rise.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul gp cub (half_pos h.simple).le (rp.le.trans gp)) (by positivity)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRadius
