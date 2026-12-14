import Navier.Semantics.UnitSign.ElevationBound.Descent
import Navier.Semantics.UnitSign.Elevation

/-! L7 at degree two: relative depth `⌈log₂ (2 R / d)⌉ = ⌈log₂ R⌉` suffices for `d = 2`, and
not only for dyadic pieces: if `natDegree p ≤ 2 ≤ R` and `[l, l + w]` passes at formal degree
`R`, every subinterval of relative width `μ ≤ 1 / R` passes at degree `2`.

Proof, in the frame of `q = p (l + w X)` on `[0, 1]`. A subinterval of width `≤ 1 / R` lies in a
window `[(k - 1) / R, (k + 1) / R]` with `1 ≤ k ≤ R - 1`; heredity reduces to the window. Its
ends are values of `q` in `[0, 1]`, positive. Write `q = c₂ X^2 + c₁ X + c₀`. Its middle
degree-`2` coefficient on the window is `m = c₀ + c₁ k / R + c₂ (k^2 - 1) / R^2`, while the
degree-`R` coefficient `k` on `[0, 1]` is `b = c₀ + c₁ k / R + c₂ k (k - 1) / (R (R - 1))`, so
`m - b = c₂ (k - 1) (R - k - 1) / (R^2 (R - 1))`. For `c₂ ≥ 0`, `m ≥ b ≥ 0`; for `c₂ < 0`,
`m = q (k / R) - c₂ / R^2 > 0`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Greedy

set_option autoImplicit false

noncomputable section

namespace ElevationBound

theorem natDegree_affine_comp_le {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) (l w : ℝ) :
    (p.comp (C l + C w * X)).natDegree ≤ N := by
  have h1 : (C l + C w * X).natDegree ≤ 1 := by compute_degree
  calc (p.comp (C l + C w * X)).natDegree ≤ p.natDegree * (C l + C w * X).natDegree :=
        natDegree_comp_le
    _ ≤ N * 1 := Nat.mul_le_mul hp h1
    _ = N := mul_one N

/-- Change of frame: the test on `[l + w s, l + w (s + μ)]` is the test of `p (l + w X)` on
`[s, s + μ]`. -/
theorem passes_comp_iff {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) (l w s μ : ℝ) :
    Passes N p (l + w * s) (w * μ) ↔ Passes N (p.comp (C l + C w * X)) s μ := by
  have hq := natDegree_affine_comp_le hp l w
  have hcomp : p.comp (C (l + w * s) + C (w * μ) * X) =
      (p.comp (C l + C w * X)).comp (C s + C μ * X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X]
    ring_nf
  have h : restricted N p (l + w * s) (w * μ) = restricted N (p.comp (C l + C w * X)) s μ := by
    rw [DepthLower.restricted_eq_comp hp, DepthLower.restricted_eq_comp hq, hcomp]
  unfold Passes
  rw [h]

theorem eval_quadratic {q : ℝ[X]} (hq : q.natDegree ≤ 2) (x : ℝ) :
    q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 := by
  rw [eval_eq_sum_range' (by omega : q.natDegree < 3)]
  simp [Finset.sum_range_succ]

/-- `natDegree q ≤ 2 ≤ R`, `[0, 1]` passing at degree `R`, `1 ≤ k ≤ R - 1`: the window
`[(k - 1) / R, (k + 1) / R]` passes at degree `2`. -/
theorem window_passes {R : ℕ} (hR : 2 ≤ R) {q : ℝ[X]} (hq : q.natDegree ≤ 2)
    (h : Passes R q 0 1) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ R) :
    Passes 2 q ((k - 1) / R) (2 / R) := by
  have hqR : q.natDegree ≤ R := hq.trans hR
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < q.eval u := by
    intro u hu
    exact passes_pos hqR h u (by simpa using hu)
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) + 1 ≤ R := by exact_mod_cast hk2
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (0 : ℝ) < R - 1 := by linarith
  refine passes_two hq ?_ ?_ ?_
  · refine hpos _ ⟨div_nonneg (by linarith) hR0.le, ?_⟩
    rw [div_le_one hR0]
    linarith
  · set c₀ := q.coeff 0
    set c₁ := q.coeff 1
    set c₂ := q.coeff 2
    have hm : restricted 2 q ((k - 1) / R) (2 / R) 1 =
        c₀ + c₁ * k / R + c₂ * (k ^ 2 - 1) / R ^ 2 := by
      rw [restricted_middle]
      field_simp
      ring
    have hb : 0 ≤ c₀ + c₁ * k / R + c₂ * (k * (k - 1)) / (R * (R - 1)) := by
      have := h.1 ⟨k, by omega⟩
      rw [restricted_unit, bernstein_quadratic hR hq] at this
      exact this
    have hmid : 0 < c₀ + c₁ * (k / R) + c₂ * (k / R) ^ 2 := by
      rw [← eval_quadratic hq]
      refine hpos _ ⟨div_nonneg (by linarith) hR0.le, ?_⟩
      rw [div_le_one hR0]
      linarith
    rw [hm]
    rcases le_or_gt 0 c₂ with hc | hc
    · have hdiff : c₀ + c₁ * k / R + c₂ * (k ^ 2 - 1) / R ^ 2 -
          (c₀ + c₁ * k / R + c₂ * (k * (k - 1)) / (R * (R - 1))) =
          c₂ * ((k - 1) * (R - k - 1)) / (R ^ 2 * (R - 1)) := by
        field_simp
        ring
      have hnn : 0 ≤ c₂ * ((k - 1) * (R - k - 1)) / (R ^ 2 * (R - 1)) := by
        apply div_nonneg _ (by positivity)
        exact mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
      linarith
    · have hdiff : c₀ + c₁ * k / R + c₂ * (k ^ 2 - 1) / R ^ 2 =
          c₀ + c₁ * (k / R) + c₂ * (k / R) ^ 2 - c₂ / R ^ 2 := by
        field_simp
        ring
      have : 0 < -c₂ / R ^ 2 := div_pos (by linarith) (by positivity)
      rw [hdiff]
      linarith [show -c₂ / R ^ 2 = -(c₂ / R ^ 2) by ring]
  · refine hpos _ ⟨by positivity, ?_⟩
    rw [← add_div, div_le_one hR0]
    linarith

/-- L7 at `d = 2` on `[0, 1]`: if `natDegree q ≤ 2 ≤ R` and `[0, 1]` passes at degree `R`, every
subinterval `[s, s + μ] ⊆ [0, 1]` with `R μ ≤ 1` passes at degree `2`. -/
theorem passes_two_of_width {R : ℕ} (hR : 2 ≤ R) {q : ℝ[X]} (hq : q.natDegree ≤ 2)
    (h : Passes R q 0 1) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hsμ : s + μ ≤ 1)
    (hRμ : R * μ ≤ 1) : Passes 2 q s μ := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  set f := ⌊s * R⌋₊ with hf
  have hf1 : (f : ℝ) ≤ s * R := Nat.floor_le (by positivity)
  have hf2 : s * R < f + 1 := Nat.lt_floor_add_one _
  obtain ⟨k, hk1, hk2, hlow, hhigh⟩ : ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ R ∧
      ((k : ℝ) - 1) / R ≤ s ∧ s + μ ≤ ((k : ℝ) - 1) / R + 2 / R := by
    by_cases hfR : f + 2 ≤ R
    · refine ⟨f + 1, by omega, by omega, ?_, ?_⟩
      · push_cast
        rw [div_le_iff₀ hR0]
        linarith
      · push_cast
        rw [← add_div, le_div_iff₀ hR0]
        nlinarith
    · have hfR' : (R : ℝ) - 1 ≤ f := by
        have : R ≤ f + 1 := by omega
        have : (R : ℝ) ≤ f + 1 := by exact_mod_cast this
        linarith
      refine ⟨R - 1, by omega, by omega, ?_, ?_⟩
      · rw [Nat.cast_sub (by omega), div_le_iff₀ hR0]
        push_cast
        nlinarith
      · rw [Nat.cast_sub (by omega), ← add_div]
        push_cast
        rw [show ((R : ℝ) - 1 - 1 + 2) / R = 1 by field_simp; ring]
        exact hsμ
  have hw := window_passes hR hq h hk1 hk2
  set a := ((k : ℝ) - 1) / R
  have hW : (0 : ℝ) < 2 / R := by positivity
  have hsub := passes_affine hq hw (s := (s - a) / (2 / R)) (t := (s + μ - a) / (2 / R))
    ⟨div_nonneg (by linarith) hW.le, by rw [div_le_one hW]; linarith⟩
    ⟨div_nonneg (by linarith) hW.le, by rw [div_le_one hW]; linarith⟩
  convert hsub using 2
  · field_simp
    ring
  · field_simp
    ring

/-- L7 at `d = 2` on any interval passing at degree `R`: pieces `[l + w s, l + w (s + μ)]` with
`0 ≤ s`, `0 ≤ μ`, `s + μ ≤ 1`, `R μ ≤ 1`. -/
theorem passes_descend_two {R : ℕ} (hR : 2 ≤ R) {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    {l w s μ : ℝ} (h : Passes R p l w) (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hsμ : s + μ ≤ 1)
    (hRμ : R * μ ≤ 1) : Passes 2 p (l + w * s) (w * μ) := by
  rw [passes_comp_iff hp]
  have h0 : Passes R (p.comp (C l + C w * X)) 0 1 := by
    rw [← passes_comp_iff (hp.trans hR)]
    simpa using h
  exact passes_two_of_width hR (natDegree_affine_comp_le hp l w) h0 hs hμ hsμ hRμ

/-- L7 at `d = 2` on dyadic cells: descendants at relative depth `≥ ⌈log₂ R⌉` of a cell passing
at degree `R`. -/
theorem leaf_descend_two {R : ℕ} (hR : 2 ≤ R) {p : ℝ[X]} (hp : p.natDegree ≤ 2) {a c : Leaf}
    (ha : LeafPositive R p a) (hb : Below a c) (hrel : R ≤ 2 ^ (c.depth - a.depth)) :
    LeafPositive 2 p c := by
  have h2' : (R : ℝ) ≤ 2 ^ (c.depth - a.depth) := by exact_mod_cast hrel
  obtain ⟨hlow, hhigh⟩ := hb.within
  have hw := a.width_pos
  have hpow : (2 : ℝ) ^ c.depth = 2 ^ a.depth * 2 ^ (c.depth - a.depth) := by
    rw [← pow_add, Nat.add_sub_cancel' hb.1]
  have hμ : c.width / a.width = 1 / 2 ^ (c.depth - a.depth) := by
    unfold Leaf.width
    rw [hpow]
    field_simp
  unfold Leaf.high at hhigh
  have hd := passes_descend_two hR hp ha (s := (c.low - a.low) / a.width)
    (μ := c.width / a.width) (div_nonneg (by linarith) hw.le) (div_nonneg c.width_pos.le hw.le)
    (by rw [← add_div, div_le_one hw]; linarith) (by
      rw [hμ, mul_one_div, div_le_one (by positivity)]
      exact h2')
  unfold LeafPositive
  convert hd using 2
  · field_simp
    ring
  · field_simp

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.passes_descend_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.passes_descend_two

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.leaf_descend_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.leaf_descend_two
