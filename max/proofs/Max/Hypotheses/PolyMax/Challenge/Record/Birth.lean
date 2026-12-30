import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Balance
import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Equation

/-! # The extra regular equilibrium born at a split pole

Write c² = t / (t − qᵢ), c > 0. On the signed scale r = s / (1 − c),
the unique bounded branch tends to e. This works on either side of
s = 0 and for either sign of qᵢ. In units of the actual separation |s|,
the branch distance tends to 1 / |1 − c|, unbounded as t increases.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Birth

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}
    {δ : ℝ}

private theorem lift_unique {i : Fin n} {t c r : ℝ} (hc : 0 < c)
    (rel : t / c^2 = t - q i) (hr : r ≠ 0) {R : ℝ} {u : Space}
    (unique : ∀ z : Space, ‖z‖ ≤ R * |1-c| → profile p q i e t c (param r) z = 0 →
      z = u) {x : Space}
    (root : Equilibrium (shift p i e (r * (1-c))) (split q i t) x)
    (bound : ‖x - p i‖ ≤ R * |r * (1-c)|) : x = p i + r • u := by
  let z := r⁻¹ • (x - p i)
  have hx : p i + r • z = x := by rw [show r • z = _ from smul_inv_smul₀ hr (x - p i),
    add_sub_cancel]
  have hz : ‖z‖ ≤ R * |1-c| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hr)
    rw [← Real.norm_eq_abs, ← norm_smul, show r • z = _ from smul_inv_smul₀ hr (x - p i),
      Real.norm_eq_abs, mul_left_comm, ← abs_mul]
    exact bound
  have eq : profile p q i e t c (param r) z = 0 := by
    rw [equation p e hc rel hr, hx, root.2, smul_zero]
  rw [← unique z hz eq, hx]

/-- A branch with an explicit first-order displacement and uniqueness
in every fixed multiple of the separation between the two poles. -/
theorem birth_asymptotic (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0)
    (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∃ y : ℝ → Space, Tendsto y (𝓝[≠] 0) (𝓝 (p i)) ∧
      (∀ᶠ s in 𝓝[≠] 0, Nondegenerate (shift p i e s) (split q i t) (y s) ∧
        Pair δ (shift p i e s) (split q i t) (y s) 0 i.succ) ∧
      (∀ R : ℝ, ∀ᶠ s in 𝓝[≠] 0, ∀ x, Equilibrium (shift p i e s) (split q i t) x →
        ‖x - p i‖ ≤ R * |s| → x = y s) ∧
      Tendsto (fun s => s⁻¹ • (y s - p i)) (𝓝[≠] 0) (𝓝 ((1-ratio (q i) t)⁻¹ • e)) := by
  have ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ratio_spec hi, balanced_branch hp i hi ne hδ]
    with t ht hc paired
  set c := ratio (q i) t
  obtain ⟨pos, hne, rel⟩ := hc
  obtain ⟨g, hg, reg, unique⟩ := branch hp q i ht.ne' pos.ne' hne ne
  let z (r : ℝ) := g (param r)
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 e) := (hg.comp param_zero).mono_left nhdsWithin_le_nhds
  let r (s : ℝ) := s / (1-c)
  have hr : Tendsto r (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous r := by unfold r; fun_prop
      simpa [r] using! (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs using div_ne_zero hs hne
  have h0 := tendsto_nhdsWithin_iff.mp hr |>.1
  have scale (s : ℝ) : r s * (1-c) = s := div_mul_cancel₀ _ hne
  have hpz : Tendsto (fun s => param (r s)) (𝓝[≠] 0) (𝓝 0) := param_zero.comp h0
  let y (s : ℝ) := p i + r s • z (r s)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · simpa [y] using! (tendsto_const_nhds (x := p i)).add (h0.smul (hz.comp hr))
  · filter_upwards [hr.eventually (paired z hz), hpz.eventually reg,
      hr.eventually self_mem_nhdsWithin] with s pair good nz
    have h := lift_regular pos rel (show r s ≠ 0 from nz) pair.1 good
    rw [scale] at h pair
    exact ⟨h, pair.2⟩
  · intro R
    filter_upwards [hpz.eventually (unique (R * |1-c|)),
      hr.eventually self_mem_nhdsWithin] with s u nz x root bound
    exact lift_unique pos rel (show r s ≠ 0 from nz) u (by rwa [scale]) (by rwa [scale])
  · apply ((tendsto_const_nhds (x := (1-c)⁻¹)).smul (hz.comp hr)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    change (1-c)⁻¹ • z (r s) = s⁻¹ • (p i + r s • z (r s) - p i)
    rw [add_sub_cancel_left, smul_smul, show s⁻¹ * r s = (1-c)⁻¹ by unfold r; field_simp]

theorem birth (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0)
    (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∃ y : ℝ → Space, Tendsto y (𝓝[≠] 0) (𝓝 (p i)) ∧
      (∀ᶠ s in 𝓝[≠] 0, Nondegenerate (shift p i e s) (split q i t) (y s) ∧
        Pair δ (shift p i e s) (split q i t) (y s) 0 i.succ) ∧
      ∀ R : ℝ, ∀ᶠ s in 𝓝[≠] 0, ∀ x, Equilibrium (shift p i e s) (split q i t) x →
        ‖x - p i‖ ≤ R * |s| → x = y s := by
  filter_upwards [birth_asymptotic hp i hi he hδ] with t h
  obtain ⟨y,lim,reg,unique,_⟩ := h
  exact ⟨y,lim,reg,unique⟩

/-- An arbitrarily large empty ball in units of the split separation.
The allowed separation may depend on the charge t. -/
theorem birth_far (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0)
    (he : ‖e‖ = 1) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝[≠] 0, ∀ x, Equilibrium (shift p i e s) (split q i t) x →
      R * |s| ≤ ‖x - p i‖ := by
  have lim : Tendsto (fun t => R * |1-ratio (q i) t|) atTop (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := R)).mul
      ((tendsto_const_nhds (x := 1)).sub (ratio_limit (q i))).abs
  filter_upwards [birth_asymptotic hp i hi he one_pos, ratio_spec hi,
    lim.eventually (gt_mem_nhds zero_lt_one)] with t h hc ht
  obtain ⟨y,_,_,unique,travel⟩ := h
  have far : R < ‖(1-ratio (q i) t)⁻¹ • e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, he, mul_one, ← one_div,
      lt_div_iff₀ (abs_pos.mpr hc.2.1)]
    exact ht
  filter_upwards [unique R, travel.norm.eventually (lt_mem_nhds far), self_mem_nhdsWithin]
    with s u large hs x root
  by_contra! small
  rw [u x root small.le] at small
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div,
    lt_div_iff₀ (abs_pos.mpr (show s ≠ 0 from hs))] at large
  exact small.not_ge large.le

end
end Max.Hypotheses.PolyMax.Challenge.Record
