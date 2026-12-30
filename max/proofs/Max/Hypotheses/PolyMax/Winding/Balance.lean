import Max.Hypotheses.PolyMax.Winding.Fill

/-! # Balance of integer winding orders

Divide by the product of the model powers. The quotient admits a
logarithm around every puncture, hence also at infinity. Comparing
exterior logarithms forces the power discrepancy to vanish.
-/

namespace Max.Hypotheses.PolyMax.Winding

open Finset Filter Topology Metric

set_option autoImplicit false
noncomputable section

private theorem positive_power {m : ℤ} (pos : 0 < m)
    (h : HasLog (cocompact ℂ) (fun z => z ^ m)) : False := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨K, ck, sub⟩ := mem_cocompact.mp hf
  obtain ⟨C, le⟩ := ck.isBounded.exists_norm_le
  have good (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (|C|+1)) :
      ContinuousAt f z ∧ Complex.exp (f z) = z ^ m := by
    apply sub
    intro hK
    linarith [le z hK, mem_sphere_zero_iff_norm.mp hz, le_abs_self C]
  apply no_log_power (g := f) (r := |C|+1) (n := m.toNat) (by positivity) (by omega)
    (fun z hz => (good z hz).1.continuousWithinAt)
  intro z hz
  rw [(good z hz).2, ← zpow_natCast, Int.toNat_of_nonneg pos.le]

theorem power_zero {m : ℤ} (h : HasLog (cocompact ℂ) (fun z => z ^ m)) : m = 0 := by
  rcases lt_trichotomy 0 m with a|a|a
  · exact (positive_power a h).elim
  · exact a.symm
  · apply False.elim
    apply positive_power (neg_pos.mpr a)
    obtain ⟨f,hf⟩ := h
    refine ⟨-f, ?_⟩
    filter_upwards [hf] with z hz
    exact ⟨hz.1.neg, by rw [Pi.neg_apply, Complex.exp_neg, hz.2, zpow_neg]⟩

private def model (s : Finset ℂ) (w : ℂ → ℤ) (z : ℂ) := ∏ x ∈ s, (z-x) ^ w x

private theorem model_good {s : Finset ℂ} (w : ℂ → ℤ) {z : ℂ} (hz : z ∉ s) :
    ContinuousAt (model s w) z ∧ model s w z ≠ 0 := by
  have ne (x) (hx : x ∈ s) : z - x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  exact ⟨tendsto_finsetProd (f := fun x z : ℂ => (z-x) ^ w x) s fun x hx =>
    (continuousAt_id.sub continuousAt_const).zpow₀ _ (.inl (ne x hx)),
    prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (ne x hx)⟩

private theorem model_at {s : Finset ℂ} (w : ℂ → ℤ) {x : ℂ} (hx : x ∉ s) :
    HasLog (𝓝[≠] x) (model s w) := by
  have good := model_good w hx
  apply HasLog.of_continuousAt good.1 good.2
  filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with z hz
  exact (model_good w (show z ∉ s from hz)).1

private theorem offset (x : ℂ) (m : ℤ) :
    HasLog (cocompact ℂ) (fun z : ℂ => ((z-x) / z) ^ m) := by
  have inv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have lim : Tendsto (fun z : ℂ => (z-x) / z) (cocompact ℂ) (𝓝 1) := by
    have t := (tendsto_const_nhds (x := (1:ℂ))).sub (inv.const_mul x)
    rw [mul_zero,sub_zero] at t
    refine t.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z nz
    rw [sub_div, div_self (show z ≠ 0 from nz), div_eq_mul_inv]
  refine HasLog.of_limit (zpow_ne_zero _ one_ne_zero) ?_
    (lim.zpow₀ m (Or.inl one_ne_zero))
  filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact,
    lim.eventually_ne one_ne_zero] with z hz nz
  exact ((continuousAt_id.sub continuousAt_const).div continuousAt_id
    (show z ≠ 0 from hz)).zpow₀ _ (.inl nz)

private theorem model_far (s : Finset ℂ) (w : ℂ → ℤ) :
    HasLog (cocompact ℂ) (fun z : ℂ => model s w z / z ^ (∑ x ∈ s, w x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, Eventually.of_forall fun z => ⟨continuousAt_const,?_⟩⟩
    simp [model]
  | @insert x s hx ih =>
    refine ((offset x (w x)).mul ih).congr ?_
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz
    simp only [model, prod_insert hx, sum_insert hx, zpow_add₀ (show z ≠ 0 from hz),
      div_zpow, div_mul_div_comm]

/-- The order at infinity is the sum of the signed local orders.
Positive degrees have the orientation of z, negative ones of its conjugate. -/
theorem balance {f : ℂ → ℂ} (s : Finset ℂ) (w : ℂ → ℤ) (m : ℤ)
    (good : ∀ z ∉ s, ContinuousAt f z ∧ f z ≠ 0)
    (branch : ∀ x ∈ s, HasLog (𝓝[≠] x) (fun z => f z / (z-x) ^ w x))
    (outer : HasLog (cocompact ℂ) (fun z : ℂ => f z / z ^ m)) :
    ∑ x ∈ s, w x = m := by
  classical
  have quotient : HasLog (cocompact ℂ) (fun z => f z / model s w z) := by
    apply hasLog_exterior s
    · intro z hz
      obtain ⟨c,nz⟩ := good z hz
      obtain ⟨d,ne⟩ := model_good w hz
      exact ⟨c.div d ne,div_ne_zero nz ne⟩
    · intro x hx
      refine ((branch x hx).div (model_at w (notMem_erase x s))).congr ?_
      filter_upwards with z
      rw [div_div, model, model, ← mul_prod_erase s _ hx]
  apply sub_eq_zero.mp
  apply power_zero
  refine ((outer.div quotient).div (model_far s w)).congr ?_
  filter_upwards [s.finite_toSet.isCompact.compl_mem_cocompact,
    (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz ne
  have h0 : z ≠ 0 := ne
  have hs : z ∉ s := hz
  rw [zpow_sub₀ h0]
  field_simp [(good _ hs).2,(model_good w hs).2]

end
end Max.Hypotheses.PolyMax.Winding
