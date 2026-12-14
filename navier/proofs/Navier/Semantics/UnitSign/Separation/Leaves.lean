import Navier.Semantics.UnitSign.LeafCount

/-! Leaf counts from a lower bound on the product of conjugate root gaps.

For `p > 0` on `[0, 1]` every charged root `z` (`Charge.roots p`: `Im z > 0`, open disc on
`[0, 1]`) has gap `g z = |z - conj z| = 2 Im z` in `(0, 1)`, so
`level z = ⌈log₂ (1 / g z)⌉₊ < log₂ (1 / g z) + 1`. Summing, a lower bound `δ` on `∏ g z` gives
`∑ level z ≤ #roots + log₂ (1 / δ)`, and with `leafCount_charges` at most
`1 + #roots + log₂ (1 / δ)` leaves. Roots are counted by location, as the charge count does. -/

namespace Navier.Semantics.UnitSign

open Polynomial Greedy Charge

set_option autoImplicit false

noncomputable section

namespace Separation

/-- A charged root has gap `2 Im z` in `(0, 1)`. -/
theorem gap_mem {p : ℝ[X]} {z : ℂ} (hz : z ∈ Charge.roots p) : 0 < 2 * z.im ∧ 2 * z.im < 1 := by
  obtain ⟨-, him, hd⟩ := Finset.mem_filter.mp hz
  have h := lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
  simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero] at h
  exact ⟨by linarith, by linarith [(abs_lt.mp h).2]⟩

/-- One level against its logarithm: `level z < log₂ (1 / (2 Im z)) + 1`. -/
theorem level_lt_logb {p : ℝ[X]} {z : ℂ} (hz : z ∈ Charge.roots p) :
    (Charge.level z : ℝ) < Real.logb 2 (1 / (2 * z.im)) + 1 := by
  obtain ⟨h0, h1⟩ := gap_mem hz
  rw [level_eq_ceil_logb (by linarith)]
  refine Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) ?_)
  rw [le_div_iff₀ h0, one_mul]
  exact h1.le

/-- The charge sum against a gap product bound: `∑ level z ≤ #roots + log₂ (1 / δ)`. -/
theorem sum_level_le {p : ℝ[X]} {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ ∏ z ∈ Charge.roots p, 2 * z.im) :
    ((∑ z ∈ Charge.roots p, Charge.level z : ℕ) : ℝ) ≤
      (Charge.roots p).card + Real.logb 2 (1 / δ) := by
  have hpos : ∀ z ∈ Charge.roots p, 0 < 2 * z.im := fun z hz => (gap_mem hz).1
  have hprod : 0 < ∏ z ∈ Charge.roots p, 2 * z.im := Finset.prod_pos hpos
  have hlog : ∑ z ∈ Charge.roots p, Real.logb 2 (1 / (2 * z.im)) =
      Real.logb 2 (1 / ∏ z ∈ Charge.roots p, 2 * z.im) := by
    have e : 1 / ∏ z ∈ Charge.roots p, 2 * z.im = ∏ z ∈ Charge.roots p, 1 / (2 * z.im) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [e, Real.logb, Real.log_prod fun z hz => (one_div_pos.mpr (hpos z hz)).ne',
      Finset.sum_div]
    rfl
  have hmono : Real.logb 2 (1 / ∏ z ∈ Charge.roots p, 2 * z.im) ≤ Real.logb 2 (1 / δ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (one_div_le_one_div_of_le hδ hgap)
  push_cast
  calc ∑ z ∈ Charge.roots p, (Charge.level z : ℝ)
      ≤ ∑ z ∈ Charge.roots p, (Real.logb 2 (1 / (2 * z.im)) + 1) :=
        Finset.sum_le_sum fun z hz => (level_lt_logb hz).le
    _ = (Charge.roots p).card + Real.logb 2 (1 / ∏ z ∈ Charge.roots p, 2 * z.im) := by
        rw [Finset.sum_add_distrib, hlog, Finset.sum_const, nsmul_eq_mul, mul_one, add_comm]
    _ ≤ (Charge.roots p).card + Real.logb 2 (1 / δ) := by linarith

end Separation

open Separation

/-- Leaf count from conjugate root gaps, for `p > 0` on `[0, 1]` at an admissible degree: if
`δ > 0` bounds `∏ 2 Im z` over the charged roots from below, the greedy tiling (an accepting
dyadic tiling of least length) has at most `1 + #roots + log₂ (1 / δ)` leaves. -/
theorem leafCount_gaps {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ ∏ z ∈ Charge.roots p, 2 * z.im) :
    ((Greedy.tiling N p).length : ℝ) ≤ 1 + (Charge.roots p).card + Real.logb 2 (1 / δ) := by
  obtain ⟨-, hle, -, -, hlen, -⟩ := leafCount_charges hN hpos
  have hsum := sum_level_le hδ hgap
  have h : ((Greedy.tiling N p).length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots p, Charge.level z : ℕ) : ℝ) := by
    exact_mod_cast hlen ▸ hle
  linarith

/-- Certificate form: every `p : ℚ[X]` positive on `[0, 1]` whose charged roots have
`∏ 2 Im z ≥ δ > 0` has a valid `Positive`-shape certificate at its native degree with at most
`1 + #roots + log₂ (1 / δ)` leaves. -/
theorem certificate_gaps (p : ℚ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) {δ : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ ∏ z ∈ Charge.roots (p.map (algebraMap ℚ ℝ)), 2 * z.im) :
    ∃ c : Certificate, c.Valid p ∧ c.PositiveShape ∧ c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤
        1 + (Charge.roots (p.map (algebraMap ℚ ℝ))).card + Real.logb 2 (1 / δ) := by
  obtain ⟨c, hc, hshape, hdeg, hlen, -⟩ := certificate_charges p hpos
  refine ⟨c, hc, hshape, hdeg, ?_⟩
  have hsum := sum_level_le hδ hgap
  have h : (c.leaves.length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots (p.map (algebraMap ℚ ℝ)), Charge.level z : ℕ) : ℝ) := by
    exact_mod_cast hlen
  linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Separation.sum_level_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.sum_level_le

/-- info: 'Navier.Semantics.UnitSign.leafCount_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafCount_gaps

/-- info: 'Navier.Semantics.UnitSign.certificate_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_gaps
