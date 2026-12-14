import Mhd.Frontiers.RankOneKypMomentContinuation
import Mhd.Frontiers.RankOneKypMomentThaw

/-! A direct estimate for the remote cutoff near the collision. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation

open RankOneKypCollisionBase RankOneKypCostSaturation RankOneKypMovingInverse
open RankOneKypCompetitor RankOneKypRotation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {c : Root} {β ρ t : ℝ}

/-- Below the original pivot one may transport to the pivot itself.
Above it the extra trace must be charged against the price budget. -/
theorem trace_budget (h : s.Nine β ρ t) (hb : 0 < β)
    (hl : 1 ≤ ρ) (hu : ρ ≤ 1 + 1/20000000000)
    (hc : 120*ρ*(7-5*ρ)*β ≤ ceiling) (ht : |t-c.w/c.z| ≤ 1/1000)
    (hr : -(1/10^10) ≤ s.residual (SplitSeed.thaw c t) (4*c.W^2/15) 1 t) :
    s.tau β t < cutoff := by
  have hd := Moments.price_denominator hl hu
  have hβ := (mul_le_mul_of_nonneg_right hd hb.le).trans hc
  unfold ceiling at hβ
  unfold cutoff
  rcases lt_or_ge β (4*c.W^2/15) with hlt|hge
  · have hw := c.cost_bounds.2
    change 32*c.W^2*1*(7-5*1) < _ at hw
    have raised := h.raise_pivot hb hlt.le
    have hh := raised.thaw_bound c ht le_rfl (by linarith only [hw])
    exact (h.trace_strict hb hlt).trans (by linarith only [hh, hr])
  · have hw := c.cost_bounds.1
    change _ < 32*c.W^2*1*(7-5*1) at hw
    have hh := h.thaw_bound c ht hge (by linarith only [hβ])
    linarith only [hh, hr, hw, hβ]

theorem cost_at_pivot {C : ℝ} (hl : 1 ≤ ρ) (hu : ρ < 7/5) :
    120*ρ*(7-5*ρ)*pivot C ρ = C := by
  have hk := (coefficient_pos hl hu).ne'
  rw [show 120*ρ*(7-5*ρ) = 15/4*coefficient ρ by unfold coefficient; ring, pivot]
  field_simp

/-- Both widths are closed. The transverse width is independent of the trace cutoff. -/
def Near (c : Root) (ρ t : ℝ) : Prop :=
  1 ≤ ρ ∧ ρ ≤ 1 + 1/20000000000 ∧ |t-c.w/c.z| ≤ 1/50000000

/-- No interval oracle or assumption about the scalar minimum. -/
theorem near_trace (hn : Near c ρ t) (h : s.Nine β ρ t) (hb : 0 < β)
    (hc : 120*ρ*(7-5*ρ)*β ≤ ceiling) : s.tau β t < cutoff :=
  trace_budget h hb hn.1 hn.2.1 hc (hn.2.2.trans (by norm_num)) (s.thaw_lower c hn.2.2)

theorem near_exclusion {f : Fiber} {C : ℝ} (hf : f.Valid) (hn : Near c ρ (f.V/f.Z))
    (hC : 0 < C) (hc : C ≤ ceiling) (hp : f.passes ρ (C / coefficient ρ)) :
    ¬ Remote f (C / coefficient ρ) := by
  have hu : ρ < 7/5 := by linarith only [hn.2.1]
  have hq := div_pos hC (coefficient_pos hn.1 hu)
  obtain ⟨_,_,_,h₁,h₂⟩ := window_nine hf (zero_lt_one.trans_le hn.1) hq rfl hp
  have hb : 0 < pivot C ρ := by unfold pivot; positivity
  have hτ := near_trace hn h₁ hb ((cost_at_pivot hn.1 hu).trans_le hc)
  exact fun hr => hτ.not_ge (h₂.mp hr)

end
end Mhd.RankOneKypMomentRigidity.Continuation
