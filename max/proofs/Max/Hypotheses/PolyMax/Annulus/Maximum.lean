import Max.Hypotheses.PolyMax.Annulus.Contact

/-! # A maximum principle with finitely many exceptional parameters

Multiply an exponential by a polynomial vanishing at the punctures.
Its modulus extends continuously there. A rightmost maximizer does
not lie in the interior unless the maximum vanishes. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {u : ℂ → ℝ} {s : Set ℂ} {p : ℂ → ℂ} {w : ℂ} {t C : ℝ}

private def damp (p : ℂ → ℂ) (u : ℂ → ℝ) (t : ℝ) (z : ℂ) :=
  ‖p z‖ * Real.exp (t * u z)

private theorem damp_continuous (hp : ∀ z, AnalyticAt ℂ p z) (ht : 0 ≤ t)
    (bound : ∀ z ∈ s, p z ≠ 0 → u z ≤ C)
    (good : ∀ z ∈ s, p z ≠ 0 → SupportedAt u z) :
    ContinuousOn (damp p u t) s := by
  intro z hz
  by_cases zero : p z = 0
  · have hi : Tendsto (fun x => ‖p x‖ * Real.exp (t*C)) (𝓝[s] z) (𝓝 0) := by
      simpa only [ContinuousWithinAt,zero,norm_zero,zero_mul] using
        ((hp z).continuousAt.norm.mul_const (Real.exp (t*C))).continuousWithinAt (s := s)
    rw [ContinuousWithinAt,show damp p u t z = 0 by simp [damp,zero]]
    refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _)
      (Real.exp_pos _).le) ?_ hi
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_cases e : p x = 0
    · simp [damp,e]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bound x hx e) ht)) (norm_nonneg _)
  exact ((hp z).continuousAt.norm.mul
    (continuousAt_const.mul (good z hz zero).continuous).rexp).continuousWithinAt

private theorem plateau (hp : AnalyticAt ℂ p w) (h : SupportedAt u w) (ht : 0 ≤ t)
    (best : IsLocalMax (damp p u t) w) :
    ∀ᶠ z in 𝓝 w, damp p u t z = damp p u t w := by
  obtain ⟨g,hg,eq,le⟩ := h.touch
  let f (z : ℂ) := p z * Complex.exp (t * g z)
  have diff : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ f z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at hp hg
    filter_upwards [hp,hg] with z a b using a.mul (b.const_mul _).cexp
  have val (z : ℂ) : ‖f z‖ = ‖p z‖ * Real.exp (t * (g z).re) := by
    simp [f,Complex.norm_exp]
  have atPoint : ‖f w‖ = damp p u t w := by rw [val,eq]; rfl
  have below : ∀ᶠ z in 𝓝 w, ‖f z‖ ≤ damp p u t z := by
    filter_upwards [le] with z hz
    rw [val]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz ht)) (norm_nonneg _)
  have hm : IsLocalMax (norm ∘ f) w :=
    (below.and best).mono fun _ hz => hz.1.trans (hz.2.trans_eq atPoint.symm)
  filter_upwards [best,below,Complex.norm_eventually_eq_of_isLocalMax diff hm]
    with z a b c using a.antisymm (by rw [← atPoint,← c]; exact b)

private theorem boundary (compact : IsCompact s) (mem : w ∈ s)
    (hp : ∀ z, AnalyticAt ℂ p z) (ht : 0 ≤ t)
    (bound : ∀ z ∈ s, p z ≠ 0 → u z ≤ C)
    (good : ∀ z ∈ s, p z ≠ 0 → SupportedAt u z)
    (outer : ∀ z ∈ s, p z ≠ 0 → z ∉ interior s → u z ≤ 0)
    (nz : p w ≠ 0) : ∃ y ∈ s, damp p u t w ≤ ‖p y‖ := by
  have cont := damp_continuous hp ht bound good
  obtain ⟨a,ha,top⟩ := compact.exists_isMaxOn ⟨_,mem⟩ cont
  let T := {z | z ∈ s ∧ damp p u t z = damp p u t a}
  have fin : IsCompact T := compact.of_isClosed_subset
    (compact.isClosed.isClosed_eq cont continuousOn_const) fun _ h => h.1
  obtain ⟨y,⟨hy,eq⟩,last⟩ := fin.exists_isMaxOn ⟨a,ha,rfl⟩ Complex.continuous_re.continuousOn
  have small (z) (hz : z ∈ s) : damp p u t z ≤ damp p u t y := (top hz).trans_eq eq.symm
  have ne : p y ≠ 0 := by
    intro zero
    have pos := (mul_pos (norm_pos_iff.mpr nz) (Real.exp_pos (t*u w))).trans_le (small w mem)
    simp [damp,zero] at pos
  have edge : y ∉ interior s := by
    intro inner
    have near := mem_interior_iff_mem_nhds.mp inner
    have best : IsLocalMax (damp p u t) y := eventually_mem_set.mpr near |>.mono small
    have maximal := plateau (hp y) (good y hy ne) ht best
    obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem near maximal)
    have inball : y + ((r/2 : ℝ) : ℂ) ∈ Metric.ball y r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have v := ball inball
    have contra := last (show y + ((r/2 : ℝ) : ℂ) ∈ T from ⟨v.1,v.2.trans eq⟩)
    simp only [Set.mem_setOf_eq,Complex.add_re,Complex.ofReal_re] at contra
    linarith
  refine ⟨y,hy,(small w mem).trans ?_⟩
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ht (outer y hy ne edge)))

/-- No continuity at a puncture is needed. A common upper bound on
the regular part rules out positive poles. -/
theorem maximum (compact : IsCompact s) (bad : Finset ℂ)
    (bound : ∀ z ∈ s, z ∉ bad → u z ≤ C)
    (good : ∀ z ∈ s, z ∉ bad → SupportedAt u z)
    (outer : ∀ z ∈ s, z ∉ bad → z ∉ interior s → u z ≤ 0)
    (mem : w ∈ s) (reg : w ∉ bad) : u w ≤ 0 := by
  classical
  let p := ∏ b ∈ bad, fun z : ℂ => z-b
  have hp (z) : AnalyticAt ℂ p z :=
    bad.analyticAt_prod fun _ _ => analyticAt_id.sub analyticAt_const
  have ne (z) : p z ≠ 0 ↔ z ∉ bad := by
    simp [p,Finset.prod_apply,Finset.prod_eq_zero_iff,sub_eq_zero]
  obtain ⟨a,_,top⟩ := compact.exists_isMaxOn ⟨_,mem⟩
    (show Continuous (fun z => ‖p z‖) from
      (continuous_iff_continuousAt.mpr fun z => (hp z).continuousAt).norm).continuousOn
  by_contra! pos
  have live := norm_pos_iff.mpr ((ne w).mpr reg)
  let t := ‖p a‖ / (‖p w‖ * u w)
  obtain ⟨y,hy,small⟩ := boundary compact mem hp (by unfold t; positivity : 0 ≤ t)
    (fun z hz h => bound z hz ((ne z).mp h))
    (fun z hz h => good z hz ((ne z).mp h))
    (fun z hz h => outer z hz ((ne z).mp h)) ((ne w).mpr reg)
  have big := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*u w)) live.le).trans
    (small.trans (top hy))
  have eq : t * (‖p w‖ * u w) = ‖p a‖ := div_mul_cancel₀ _ (mul_pos live pos).ne'
  linarith only [big,eq,live]

end
end Max.Hypotheses.PolyMax.Annulus
