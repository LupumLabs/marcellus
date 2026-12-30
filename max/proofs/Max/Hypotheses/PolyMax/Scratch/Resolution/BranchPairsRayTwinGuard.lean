import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSmooth

/-! # No unaccounted intermediate scale near the weak root

The old field at a fixed regular zero is comparable to distance.
After division by the insertion scale the exact inverse-square
force therefore bounds the scaled observation and keeps it away
from the new pole. No uniformity in the old array is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinGuard

open Electrostatics Cascade Cascade.Scale Filter Topology Metric Set

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}

theorem estimates (reg : Nondegenerate p q s) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 s,
      ‖x-s‖ ≤ K*‖field p q x‖ ∧ ‖field p q x‖ ≤ K*‖x-s‖ := by
  let F := fderiv ℝ (field p q) s
  let E : Space ≃L[ℝ] Space := ContinuousLinearEquiv.ofBijective F
    (LinearMap.ker_eq_bot.mpr reg.2.1) (LinearMap.range_eq_top.mpr reg.2.2)
  have ind : Topology.IsInducing F := E.toHomeomorph.isInducing
  have e := (analyticAt_field reg.1.1 q).differentiableAt.hasFDerivAt.isTheta_sub ind
  obtain ⟨C,cp,lo⟩ := e.isBigO_symm.exists_pos
  obtain ⟨D,dp,hi⟩ := e.isBigO.exists_pos
  refine ⟨max C D,lt_max_of_lt_left cp,?_⟩
  filter_upwards [lo.bound,hi.bound] with x hx hy
  simp only [reg.1.2,sub_zero] at hx hy
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
    hy.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

theorem balance (tp : 0 < t) (cp : 0 < c)
    (hit : Equilibrium (Scale.insert p s a t) (load q c t) (point s t z)) :
    z ≠ a ∧ ‖field p q (point s t z)‖ = t * (c/dist z a^2) := by
  have ne : z ≠ a := by
    intro eq
    subst z
    exact hit.1 0 rfl
  have dp := dist_pos.mpr ne
  have eq := scaled_eq tp p q s a c z
  rw [hit.2,smul_zero,scaled,force_apply] at eq
  have e := congrArg norm (eq_neg_of_add_eq_zero_left eq)
  rw [norm_smul,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),← dist_eq_norm] at e
  refine ⟨ne,?_⟩
  field_simp at e ⊢
  exact e

theorem guard (reg : Nondegenerate p q s) (a : Space) (cp : 0 < c) :
    ∃ K : Set Space, IsCompact K ∧ K ⊆ {a}ᶜ ∧
      ∀ᶠ x in 𝓝 s, ∀ t > (0:ℝ), Equilibrium (Scale.insert p s a t) (load q c t) x →
        ∃ z ∈ K, x = point s t z := by
  obtain ⟨L,lp,est⟩ := estimates reg
  let R := max (1+‖a‖) (L*c)
  have one : 1 ≤ R := le_max_of_le_left (by simp)
  have rp : 0 < R := zero_lt_one.trans_le one
  let r := min 1 (c/(L*R))
  have sp : 0 < r := by unfold r; positivity
  let K := closedBall (0:Space) R \ ball a r
  refine ⟨K,(isCompact_closedBall ..).diff isOpen_ball,fun z hz same => ?_,?_⟩
  · change z = a at same
    exact hz.2 (same ▸ mem_ball_self sp)
  filter_upwards [est] with x ex t tp h
  let z := t⁻¹ • (x-s)
  have e : x = point s t z := by rw [point,show t • z = _ from smul_inv_smul₀ tp.ne' (x-s)]; abel
  refine ⟨z,⟨?_,?_⟩,e⟩
  all_goals
    rw [e] at h ex
    obtain ⟨nz,b⟩ := balance tp cp h
    have dp := dist_pos.mpr nz
    rw [b,point,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg tp.le] at ex
    have lo : ‖z‖ ≤ L*(c/dist z a^2) :=
      le_of_mul_le_mul_left (ex.1.trans_eq (by ring)) tp
    have hi : c/dist z a^2 ≤ L*‖z‖ :=
      le_of_mul_le_mul_left (ex.2.trans_eq (by ring)) tp
    have bound : ‖z‖ ≤ R := by
      rcases le_total (dist z a) 1 with near|far
      · exact le_max_of_le_left ((norm_le_norm_sub_add z a).trans
          (add_le_add_left (by rwa [← dist_eq_norm]) _))
      exact le_max_of_le_right (lo.trans (mul_le_mul_of_nonneg_left
        (div_le_self cp.le (one_le_pow₀ far)) lp.le))
  · simpa [mem_closedBall] using bound
  rw [mem_ball,not_lt]
  rcases le_total 1 (dist z a) with far|near
  · exact min_le_of_left_le far
  apply min_le_of_right_le
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hi
  exact hi.trans ((mul_le_mul (mul_le_mul_of_nonneg_left bound lp.le)
    (show dist z a^2 ≤ dist z a by nlinarith) (by positivity) (by positivity)).trans_eq
      (mul_comm ..))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinGuard
