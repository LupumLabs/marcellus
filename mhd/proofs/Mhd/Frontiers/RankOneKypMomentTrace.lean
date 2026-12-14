import Mhd.Frontiers.RankOneKypMomentSurvivors

/-! Cross-endpoint trace and strict price transport without a measure. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {β γ ρ t : ℝ}

private theorem Nine.top (h : s.Nine β ρ t) :
    (1 + t^2)*⟪s.Z,s.Z⟫ ≤ β*(4*s.mean s.Z-2) := by
  simpa only [mul_one] using (budgets_of_minors
    (minors_of_psd h.lower.left 0) (minors_of_psd h.lower.right 0)).1

/-- Use the low-speed top diagonals and the high-speed bottom diagonals. -/
theorem Nine.trace_gap (h : s.Nine β ρ t) (hb : 0 < β) :
    4*(ρ-1)*s.mean s.Z ≤ s.tau β t := by
  have hu := (budgets_of_minors
    (minors_of_psd h.upper14 0) (minors_of_psd h.upper23 0)).2
  rw [tau, le_sub_comm, div_le_iff₀ hb]
  linarith only [h.top, hu]

private theorem Nine.z_lower (h : s.Nine β ρ t) (hb : 0 < β) : 1/2 ≤ s.mean s.Z := by
  have hn := mul_nonneg (show 0 ≤ 1 + t^2 by positivity) (real_inner_self_nonneg (x := s.Z))
  linarith only [nonneg_of_mul_nonneg_right (hn.trans h.top) hb]

theorem Nine.ratio_gap (h : s.Nine β ρ t) (hb : 0 < β) (hl : 1 ≤ ρ) :
    2*(ρ-1) ≤ s.tau β t := by
  apply le_trans _ (h.trace_gap hb)
  linarith only [mul_le_mul_of_nonneg_left (h.z_lower hb) (sub_nonneg.mpr hl)]

/-- Increasing price strictly increases expected trace even for singular moments. -/
theorem Nine.trace_strict (h : s.Nine β ρ t) (hb : 0 < β) (hγ : β < γ) :
    s.tau β t < s.tau γ t := by
  have hz : s.Z ≠ 0 := by
    intro he
    have h₀ := h.z_lower hb
    norm_num [mean, he] at h₀
  have hn := mul_pos (show 0 < 1 + t^2 by positivity) (real_inner_self_pos.mpr hz)
  exact sub_lt_sub_left (div_lt_div_of_pos_left
    (add_pos_of_pos_of_nonneg hn (mul_nonneg (by norm_num) real_inner_self_nonneg)) hb hγ) _

open RankOneKypCollisionBase

/-- Even when the speed ratio varies, attaining the minimum lower-speed
pivot at the transverse collision ratio forces both speeds to coincide. -/
theorem Nine.collision_scale (c : Root) (h : s.Nine β ρ (c.w/c.z)) (hb : 0 < β)
    (hl : 1 ≤ ρ) :
    4*c.W^2/15 < β ∨ (β = 4*c.W^2/15 ∧ ρ = 1 ∧ s.Evaluates (collision c)) := by
  rcases (collision_pivot c hb h.lower h.first h.second h.y14 h.y23).lt_or_eq with hβ|hβ
  · exact Or.inl hβ
  subst β
  have he := collision_rigidity c h.lower h.first h.second h.y14 h.y23
  have hz : ⟪s.Z,s.Z⟫ = (collision c).Z^2 := by
    rw [sq]
    exact congrArg (fun S => S 3 3) he.matrix
  have hy : ⟪s.Y,s.Y⟫ = (collision c).Y^2 := by
    rw [sq]
    exact congrArg (fun S => S 2 2) he.matrix
  have hg := h.ratio_gap hb hl
  rw [tau, hz, hy, (collision_zero c).budgets.1, (collision_zero c).budgets.2,
    ← mul_add, mul_div_cancel_left₀ _ hb.ne'] at hg
  exact Or.inr ⟨rfl, by linarith only [hl,hg], he⟩

end
end Mhd.RankOneKypMomentRigidity.Moments
