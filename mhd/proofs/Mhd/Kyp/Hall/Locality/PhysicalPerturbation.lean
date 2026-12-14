import Mhd.Kyp.Hall.Locality.ModeRecovery
import Mhd.Kyp.Hall.Locality.AutomaticWindow

/-!
# A common perturbation for all weak Hall modes

The two magnetic and velocity cross entries are positive and the last
mixed entry is negative. Decrease the velocity cross entry uniformly
before halving the offset. Each saved square and the new exchange
then control a positive definite pair.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical
noncomputable section

open Matrix Recovery Filter Topology
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {s l u p w v : ℝ}

theorem signs (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (h : ∀ x, 0 ≤ modePerformance s l (block u p w v) x) :
    0 < p ∧ 0 < w ∧ 0 < -v := by
  have h₀ := h ![1,0,0,0]
  have h₁ := h ![0,1,0,0]
  have h₂ := h ![0,0,1,0]
  have h₃ := h ![0,0,0,1]
  have h₄ := h ![0,1,-1,0]
  norm_num [modePerformance,block,modeG,mulVec,dotProduct,Fin.sum_univ_four] at h₀ h₁ h₂ h₃ h₄
  have hp : 0 < p := pos_of_mul_pos_right
    (show 0 < l*s^2*p by linarith only [h₀,h₁,sq_nonneg p,sq_nonneg w]) (by positivity)
  have hpos : 0 < u := pos_of_mul_pos_right
    (show 0 < l*s*u by linarith only [h₁,sq_nonneg w]) (by positivity)
  have hv : 0 < -v := pos_of_mul_pos_right
    (show 0 < l*s*(-v) by linarith only [h₀,h₁,h₂,sq_nonneg p,sq_nonneg w,sq_nonneg v])
    (by positivity)
  refine ⟨hp,pos_of_mul_pos_right (a := l*s) ?_ (by positivity),hv⟩
  have hm := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ l*s*(p+u) by positivity)
  linarith only [h₀,h₃,h₄,hm,sq_nonneg p,sq_nonneg v,sq_nonneg (w-v)]

private def gain (a b g d x y : ℝ) :=
  15/8*(a*x-b*y)^2 + 4*g*d*x*y - 15/8*d^2*x^2

private theorem gain_pos {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x y, (x = 0 ∧ y = 0 ∧ gain a b g d x y = 0) ∨
      0 < gain a b g d x y := by
  have h₁ : ∀ᶠ d in 𝓝 (0:ℝ), 2*g*d < 15/8*a*b :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show 2*g*0 < 15/8*a*b by simpa using (show 0 < 15/8*a*b by positivity)))
  have h₂ : ∀ᶠ d in 𝓝 (0:ℝ), 15/8*b*d < 2*g*a :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show 15/8*b*0 < 2*g*a by simpa using (show 0 < 2*g*a by positivity)))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d h₁ h₂ hd
  change 0 < d at hd
  intro x y
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact .inl ⟨hx,hy,by simp [gain,hx,hy]⟩
    right
    simp only [gain,hx,mul_zero,zero_sub,neg_sq,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_mul,add_zero,sub_zero]
    positivity
  right
  apply pos_of_mul_pos_right _ (mul_pos ha hb).le
  unfold gain
  linarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (sq_nonneg (a*x-b*y)),
    mul_pos (sub_pos.mpr h₂) (show 0 < d*a*x^2 by positivity),
    show 0 ≤ 2*g*d*b^2*y^2 by positivity]

private theorem change_bound (s l u p w v d : ℝ) (x : Fin 4 → ℝ) :
    modePerformance s l (block u p w v) x +
      gain p (-v) (l*s) d (x 0) (x 3) + gain w (-v) (l*s) d (x 1) (x 2) ≤
      modePerformance s (2*l) (block (u/2) (p/2) ((w-d)/2) (v/2)) x := by
  simp [modePerformance,block,modeG,mulVec,dotProduct,Fin.sum_univ_four,gain]
  linarith only [sq_nonneg (p*x 0+v*x 3),sq_nonneg (w*x 1+v*x 2+d*x 1),sq_nonneg (d*x 0)]

/-- The perturbation is independent of the frequency once it is small enough. -/
theorem perturb (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (h : ∀ x, 0 ≤ modePerformance s l (block u p w v) x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ModeTrial s (2*l) (block (u/2) (p/2) ((w-d)/2) (v/2)) := by
  obtain ⟨hp,hw,hv⟩ := signs hs hu hl h
  filter_upwards [gain_pos hp hv (mul_pos hl hs),gain_pos hw hv (mul_pos hl hs)] with d a b
  have strict (x : Fin 4 → ℝ) (hx : x ≠ 0) :
      0 < modePerformance s (2*l) (block (u/2) (p/2) ((w-d)/2) (v/2)) x := by
    apply lt_of_lt_of_le _ (change_bound _ _ _ _ _ _ _ x)
    rcases a (x 0) (x 3) with ⟨h₀,h₃,ha⟩|ha <;>
      rcases b (x 1) (x 2) with ⟨h₁,h₂,hb⟩|hb
    · exact (hx (by funext i; fin_cases i <;> simp [h₀,h₁,h₂,h₃])).elim
    all_goals linarith only [h x,ha,hb]
  refine ⟨block_symmetric _ _ _ _,Window.mode (s := s) (l := 2*l) (block_symmetric _ _ _ _) ?_,strict⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,modePerformance]
  exact (strict x hx).le

end
end Mhd.Kyp.Hall.Model.Cycle.Physical
