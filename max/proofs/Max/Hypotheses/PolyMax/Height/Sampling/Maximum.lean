import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Max.Hypotheses.PolyMax.Height.Sampling.Basic

/-! # Interior critical values approaching a fixed signed extremum -/

namespace Max.Hypotheses.PolyMax.Height.Sampling

open Filter Set Topology

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {U : (ι → ℝ) → Prop}

/-- Compare the signed objectives at an old and a new optimizer. The multiplier
`v` selects maximization or minimization from the sign of the old value. -/
private theorem value_error {v w d e B ε : ℝ} (live : v ≠ 0)
    (old : |w| ≤ |v|) (new : v * (v + ε * d) ≤ v * (w + ε * e))
    (hd : |d| ≤ B) (he : |e| ≤ B) (pos : 0 < ε) : |w - v| ≤ 2 * ε * B := by
  obtain ⟨d₁, d₂⟩ := abs_le.mp hd
  obtain ⟨e₁, e₂⟩ := abs_le.mp he
  have d₃ := mul_le_mul_of_nonneg_left d₁ pos.le
  have d₄ := mul_le_mul_of_nonneg_left d₂ pos.le
  have e₃ := mul_le_mul_of_nonneg_left e₁ pos.le
  have e₄ := mul_le_mul_of_nonneg_left e₂ pos.le
  rcases live.lt_or_gt with hv | hv
  · rw [abs_of_neg hv] at old
    have cmp := (mul_le_mul_iff_right₀ (neg_pos.mpr hv)).mp
      (show -v * (w + ε * e) ≤ -v * (v + ε * d) by simpa only [neg_mul, neg_le_neg_iff] using new)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp old).1]
  · rw [abs_of_pos hv] at old
    have cmp := (mul_le_mul_iff_right₀ hv).mp new
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp old).2]

private theorem small_error (B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε * B < r := by
  have h : Continuous (fun ε : ℝ => 2 * ε * B) := by fun_prop
  exact (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (by simpa using hr))

/-- For each linear perturbation and every sufficiently small positive scale
there is an interior critical point in the desired region. Its *signed* value
for the unperturbed objective approaches the same value for every direction. -/
theorem maximum (smooth : Differentiable ℝ F) (boundary : ∀ z, ‖z‖ = 1 → F z = 0)
    (stable : ∀ z, F z ≠ 0 → ∀ᶠ y in 𝓝 z, U y ↔ U z)
    {x₀ : ι → ℝ} (inside : ‖x₀‖ ≤ 1) (live : F x₀ ≠ 0) (good : U x₀) :
    ∃ x, ‖x‖ < 1 ∧ F x ≠ 0 ∧ U x ∧ (∀ y, ‖y‖ ≤ 1 → U y → |F y| ≤ |F x|) ∧
      ∀ a : ι → ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y, ‖y‖ < 1 ∧ F y ≠ 0 ∧ U y ∧
        |F y - F x| ≤ 2 * ε * ∑ i, |a i| ∧ fderiv ℝ F y = (-ε) • dot a := by
  -- Allow the entire zero set in order to have a closed region.
  let S := Metric.closedBall (0 : ι → ℝ) 1 ∩ {z | F z ≠ 0 ∧ ¬ U z}ᶜ
  have compact : IsCompact S := (isCompact_closedBall _ _).inter_right
    (open_live_not smooth.continuous stable).isClosed_compl
  have mem {z} (hz : ‖z‖ ≤ 1) (uz : U z) : z ∈ S :=
    ⟨by simpa [Metric.mem_closedBall] using hz, fun h => h.2 uz⟩
  have norm {z} (hz : z ∈ S) : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz.1
  have side {z} (hz : z ∈ S) (lz : F z ≠ 0) : U z := by
    by_contra bad
    exact hz.2 ⟨lz, bad⟩
  have ne : S.Nonempty := ⟨x₀, mem inside good⟩
  obtain ⟨x, hx, best⟩ := compact.exists_isMaxOn ne smooth.continuous.abs.continuousOn
  have lx : F x ≠ 0 := abs_pos.mp ((abs_pos.mpr live).trans_le (best (mem inside good)))
  refine ⟨x, interior_of_live boundary (norm hx) lx, lx, side hx lx,
    fun _ h u => best (mem h u), ?_⟩
  intro a
  let B := ∑ i, |a i|
  have small := small_error B (abs_pos.mpr lx)
  filter_upwards [small, self_mem_nhdsWithin] with ε hε pos
  let D (z : ι → ℝ) := F x * (F z + ε * dot a z)
  have cont : Continuous D := continuous_const.mul
    (smooth.continuous.add (continuous_const.mul (dot a).continuous))
  obtain ⟨y, hy, opt⟩ := compact.exists_isMaxOn ne cont.continuousOn
  have err : |F y - F x| ≤ 2 * ε * B := value_error lx (best hy) (opt hx)
    (dot_abs_le a (norm hx)) (dot_abs_le a (norm hy)) pos
  have ly : F y ≠ 0 := by
    intro zero
    have lt := err.trans_lt hε
    rw [zero, zero_sub, abs_neg] at lt
    exact lt_irrefl _ lt
  have iy := interior_of_live boundary (norm hy) ly
  have uy := side hy ly
  refine ⟨y, iy, ly, uy, err, ?_⟩
  have nb : S ∈ 𝓝 y := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds iy), stable y ly]
      with z hz u
    exact mem hz.le (u.mpr uy)
  have crit := (opt.isLocalMax nb).hasFDerivAt_eq_zero
    (((smooth y).hasFDerivAt.add ((dot a).hasFDerivAt.const_smul ε)).const_smul (F x))
  have zero := (smul_eq_zero.mp crit).resolve_left lx
  exact (eq_neg_of_add_eq_zero_left zero).trans (neg_smul ε (dot a)).symm

/-- Select critical points in a fixed direction. Their values converge even
when the critical points themselves need not converge. -/
theorem critical_limit {x a : ι → ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y, ‖y‖ < 1 ∧ F y ≠ 0 ∧ U y ∧
      |F y - F x| ≤ 2 * ε * ∑ i, |a i| ∧ fderiv ℝ F y = (-ε) • dot a) :
    ∃ y : ℝ → ι → ℝ, Tendsto (fun ε => F (y ε)) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖y ε‖ < 1 ∧ F (y ε) ≠ 0 ∧ U (y ε) ∧
        fderiv ℝ F (y ε) = (-ε) • dot a := by
  let P (ε : ℝ) (z : ι → ℝ) := ‖z‖ < 1 ∧ F z ≠ 0 ∧ U z ∧
    |F z - F x| ≤ 2 * ε * ∑ i, |a i| ∧ fderiv ℝ F z = (-ε) • dot a
  let y (ε : ℝ) := Classical.epsilon (P ε)
  have valid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε (y ε) :=
    h.mono fun _ hε => Classical.epsilon_spec hε
  refine ⟨y, Metric.tendsto_nhds.mpr ?_, valid.mono fun _ hz =>
    ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.2⟩⟩
  intro r hr
  have small := small_error (∑ i, |a i|) hr
  filter_upwards [valid, small] with ε hz hs
  rw [Real.dist_eq]
  exact hz.2.2.2.1.trans_lt hs

end Max.Hypotheses.PolyMax.Height.Sampling
