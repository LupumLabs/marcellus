import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceGain

/-! # A unique section through an exact observation, with a free boundary

Here the true zero may be a spatial fold. We only need regularity
with respect to the two free spatial variables and the time variable.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceBarrier

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain JointWeakDeleteSpine
open JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x u : Space} {t s h : ℝ} {k : Axis}

omit [NeZero n] in
theorem advance (q Q : Fin n → ℝ) (t s : ℝ) (k : Axis) (x u : Space) :
    load q Q (atPoint k ((t,x),s) u).1 = load q Q t + (s*u k) • (Q-q) := by
  simp only [atPoint,load,add_smul,add_assoc]

theorem quadratic (safe : Safe p (load q Q t) (Q-q) x h s)
    (close : ‖u‖ ≤ limit p x m) (k : Axis) :
    ‖model p q Q k ((t,x),s) u - field p (load q Q t) x -
      sectionAt p (load q Q t) (Q-q) x k s u‖ ≤
        4096 * fraction m * (slope p (load q Q t) x * ‖u‖) := by
  let g := gap p x
  let ρ := 2*‖u‖ / g
  let σ := slope p (load q Q t) x
  have gp : 0 < g := gap_pos safe.off
  have sp : 0 < σ := slope_pos safe.live safe.off
  have le : ρ ≤ 2*fraction m := by
    apply (div_le_iff₀ gp).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left close (by norm_num)
  have mv : ρ*g = 2*‖u‖ := div_mul_cancel₀ _ gp.ne'
  have st := JointMixedSliceStep.step safe (show 0 ≤ ρ by unfold ρ; positivity)
    (le.trans (JointMixedSliceGain.half m)) mv.symm.le k
  have err := JointMixedImpulse.quadratic st
  rw [add_sub_cancel_left,JointMixedImpulse.linear,
    mul_smul s (u k) (field p (Q-q) x),smul_comm s (u k) (field p (Q-q) x)] at err
  rw [model,advance]
  refine err.trans ?_
  calc
    1024*(g*σ)*ρ^2 = 1024 * ρ * (σ * (ρ*g)) := by ring
    _ = 1024 * ρ * (σ * (2*‖u‖)) := by rw [mv]
    _ ≤ 1024 * (2*fraction m) * (σ * (2*‖u‖)) := by gcongr
    _ = _ := by change _ = 4096 * fraction m * (σ * ‖u‖); ring

theorem contract (safe : Safe p (load q Q t) (Q-q) x h s)
    (g : Strong p (load q Q t) (Q-q) x k s m)
    (close : ‖u‖ ≤ limit p x m) (zero : model p q Q k ((t,x),s) u = 0) :
    slope p (load q Q t) x * ‖u‖ ≤ 2 * (2^(m+23) * ‖field p (load q Q t) x‖) := by
  have err := quadratic safe close k
  rw [zero,zero_sub,norm_sub_rev] at err
  have low := lower safe g u
  have bound := (norm_sub_norm_le (sectionAt p (load q Q t) (Q-q) x k s u)
    (-field p (load q Q t) x)).trans err
  rw [norm_neg] at bound
  have up := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℝ)^(m+23) by positivity)
  linarith only [low,up,mul_le_mul_of_nonneg_right (small m)
    (mul_nonneg (slope_pos safe.live safe.off).le (norm_nonneg u))]

theorem unique (safe : Safe p (load q Q t) (Q-q) x h s)
    (g : Strong p (load q Q t) (Q-q) x k s m) (root : field p (load q Q t) x = 0)
    (close : ‖u‖ ≤ limit p x m) (zero : model p q Q k ((t,x),s) u = 0) : u = 0 := by
  have h := contract safe g close zero
  rw [root,norm_zero,mul_zero,mul_zero] at h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (slope_pos safe.live safe.off))

theorem strict (safe : Safe p (load q Q t) (Q-q) x h s)
    (g : Strong p (load q Q t) (Q-q) x k s m)
    (low : x ∈ smallField p (load q Q t) (tol (precision m)))
    (close : ‖u‖ ≤ limit p x m) (zero : model p q Q k ((t,x),s) u = 0) :
    ‖u‖ < limit p x m := by
  have sp := slope_pos safe.live safe.off
  have gp := gap_pos safe.off
  apply lt_of_mul_lt_mul_left _ sp.le
  apply (contract safe g close zero).trans_lt
  have le : ‖field p (load q Q t) x‖ < tol (precision m) * (gap p x * slope p (load q Q t) x) :=
    by simpa only [scale_eq,gap] using low.2
  unfold limit
  linarith only [mul_lt_mul_of_pos_left le (show 0 < (2:ℝ)^(m+23) by positivity),
    mul_lt_mul_of_pos_right (JointMixedSliceGain.fine m) (mul_pos gp sp)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceBarrier
