import Mhd.Frontiers.HallRateLimit
import Mhd.Frontiers.HallContactSupport
import Mhd.Frontiers.HallContrastAttainment

/-! The optimal common Hall rate has a sharp inverse-square-root asymptote.
Feasibility at the critical contrast itself is only affine. -/

namespace Mhd.HallContrast
noncomputable section

open Filter Topology

/-- Minimum weak rate on the nonnegative subcritical interval. -/
def minimumRate (c : ℝ) := sInf {l | Common false c l}

theorem minimumRate_spec {c : ℝ} (hc : 0 ≤ c) (hlt : c < critical) :
    2 < minimumRate c ∧ Common false c (minimumRate c) ∧
      ∀ l, Common true c l ↔ minimumRate c < l := by
  obtain ⟨L,hL,hw,hs⟩ := rate_threshold_all hc hlt
  have hmin : IsLeast {l | Common false c l} L :=
    ⟨(hw L).mpr le_rfl,fun l h => (hw l).mp h⟩
  rw [minimumRate, hmin.csInf_eq]
  exact ⟨hL,hmin.1,hs⟩

/-- Freezing the affine optimizer fails even if the contrast is reduced.
The slow mode alone prevents every positive penalty. -/
theorem frozen_excluded {p : Design} (hp : Weak p critical 0) {ε : ℝ} (he : 0 < ε) :
    ¬ (left p 1 ε).Weak := by
  intro h
  have hs := left_strict_of_penalty h hp.2.2.1 he
    (by unfold ratio; linarith only [critical_pos]) (by linarith only [hp.bounds.2.2.2.1])
  exact hs.2.ne (critical_determinants hp).1.symm

namespace Contact

variable (A : Contact)

/-- An intrinsic expression, independent of the normalization of the normal. -/
def coefficientSq := A.cost A.design / A.gain A.design

theorem cost_pos : 0 < A.cost A.design := by
  by_contra! h
  have hm : (10^12+1)*A.cost A.design < A.gain A.design :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) A.gain_pos
  obtain ⟨q,hq⟩ := A.corrector hm
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hc : 0 < critical-1/2 := by
    have := critical_bracket.1
    unfold lo at this
    linarith
  obtain ⟨t,ht,hs,ht'⟩ :=
    (ht.and (hq.and ((eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds))).exists
  have hg := penalty_gap (by linarith only [ht']) (by positivity) hs.weak
  linarith only [ht,hg]

theorem coefficientSq_pos : 0 < A.coefficientSq := div_pos A.cost_pos A.gain_pos

private theorem eventual_margin {a : ℝ} (h : a < A.coefficientSq) :
    ∀ᶠ c in 𝓝[<] critical, ∀ p, Weak p c 0 → 0 < A.cost p - a*A.gain p := by
  apply eventually_positive_of_contact
  · simp only [cost,gain,tests,Block.support,blocks,Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      left,right,Block.penalize]
    fun_prop
  intro q hq
  rw [critical_eq hq A.feasible]
  exact sub_pos.mpr ((lt_div_iff₀ A.gain_pos).mp h)

private theorem eventual_gain :
    ∀ᶠ c in 𝓝[<] critical, ∀ p, Weak p c 0 → 0 < A.gain p := by
  apply eventually_positive_of_contact
  · simp only [gain,tests,Block.support,blocks,Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      left,right,Block.penalize]
    fun_prop
  intro q hq
  rw [critical_eq hq A.feasible]
  exact A.gain_pos

/-- The obstruction allows arbitrary movement, even for dense storage. -/
theorem eventually_above {a : ℝ} (ha : a < A.coefficientSq) :
    ∀ᶠ c in 𝓝[<] critical, ∀ l, Common false c l → a < l^2*(critical-c) := by
  filter_upwards [A.eventual_margin ha,A.eventual_gain] with c hm hg
  intro l h
  obtain ⟨q,hq⟩ := necessary h
  have hw := hq.relax (inv_nonneg.mpr (sq_nonneg l))
  apply lt_of_mul_lt_mul_right _ (hg q hw).le
  have hb := A.budget hq
  rw [inv_mul_le_iff₀ (sq_pos_of_pos h.1), ← mul_assoc] at hb
  exact (sub_pos.mp (hm q hw)).trans_le hb

theorem eventually_below {b : ℝ} (hb : A.coefficientSq < b) :
    ∀ᶠ c in 𝓝[<] critical, minimumRate c ^ 2 * (critical-c) < b := by
  have hb' := A.coefficientSq_pos.trans hb
  have h : b⁻¹*A.cost A.design < A.gain A.design := by
    rw [inv_mul_lt_iff₀ hb']
    exact (div_lt_iff₀ A.gain_pos).mp hb
  obtain ⟨q,hq⟩ := A.corrector h
  apply below_of_trial (S := fun c ε => ∃ p, Strict p c ε) critical_pos hb'
  · intro c hc hu
    obtain ⟨hm,_,hr⟩ := minimumRate_spec hc hu
    exact ⟨by linarith only [hm],fun l hl h => (hr l).mp ((strict_iff hl).mpr h)⟩
  filter_upwards [hq] with t ht
  exact ⟨_,ht⟩

theorem scaled_square_limit :
    Tendsto (fun c => minimumRate c ^ 2 * (critical-c)) (𝓝[<] critical)
      (𝓝 A.coefficientSq) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun _ hb => A.eventually_below hb⟩
  filter_upwards [A.eventually_above ha,self_mem_nhdsWithin,
    (eventually_gt_nhds critical_pos).filter_mono nhdsWithin_le_nhds] with c h hc hc₀
  exact h _ (minimumRate_spec hc₀.le hc).2.1

theorem rate_limit :
    Tendsto (fun c => minimumRate c * Real.sqrt (critical-c)) (𝓝[<] critical)
      (𝓝 (Real.sqrt A.coefficientSq)) := by
  apply rate_limit_of_square critical_pos _ A.scaled_square_limit
  intro c hc hu
  linarith only [(minimumRate_spec hc hu).1]

theorem coefficient_unique (B : Contact) : A.coefficientSq = B.coefficientSq :=
  tendsto_nhds_unique A.scaled_square_limit B.scaled_square_limit

end Contact
end
end Mhd.HallContrast
