import Max.Hypotheses.PolyMax.Balance.Variation.Extreme

/-! # A sign bound for the exceptional locus

With at most two more sites than dimensions, one isolated off-span
equilibrium bounds the entire exceptional count by four times the
smaller sign class plus two. This count charges singular points twice.
Near equality in the dimension bound, the order of the charge signs
is constrained by the slope parametrization of the weight vectors.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics Module Five Transverse Filter Topology PowerKernel

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {x : V}

/-- Count all exceptional points with an extra count for every
singular one. If there is a singular off-span point, the distinct
count is at most four times the smaller sign class. -/
theorem exceptional_sign_bound (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard ≤ ↑(4 * minority q + 2) ∧
    (∀ y, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) →
      ¬Nondegenerate p q y → {z | Exceptional p q z}.encard ≤ ↑(4 * minority q)) := by
  have h := Five.encard_of_size hq size hx off iso
  have fin := Set.encard_lt_top_iff.mp (h.trans_lt (ENat.coe_lt_top _))
  have ex := exceptional_of_off_span hx off
  have hk (j : ι) : 0 < 2 * minority q := by
    letI : Nonempty ι := ⟨j⟩
    exact Nat.mul_pos (by decide) (Variation.minority_pos hq ex)
  have bound := of_profile hq size hx off fin hk
    (Variation.minority_profile hq size ex off (isolated fin off))
  rwa [show 2 * (2 * minority q + 1) = 4 * minority q + 2 by omega,
    show 2 * (2 * minority q) = 4 * minority q by omega] at bound

/-- Near the dimension bound the site count is maximal, at least
half the ambient dimension is needed in each sign class, and the
weight slopes order the charges with at most one same-sign gap. -/
theorem exceptional_sign_pattern (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hd : 2 ≤ finrank ℝ V) (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x)
    (many : ↑(2 * finrank ℝ V) < {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard) :
    Fintype.card ι = finrank ℝ V + 2 ∧ finrank ℝ V ≤ 2 * minority q ∧
    ∃ (s : ι → ℝ) (e : Fin (finrank ℝ V + 2) ≃ ι),
      StrictMono (s ∘ e) ∧ finrank ℝ V ≤ changes (q ∘ e) ∧
      ∀ m, combine p x m = 0 ↔ ∃ u v : ℝ, ∀ i, m i = weight p q x i * (u + v * s i) := by
  have h := Five.encard_of_size hq size hx off iso
  exact Variation.extreme hq size hd hx off
    (Set.encard_lt_top_iff.mp (h.trans_lt (ENat.coe_lt_top _))) many

end
end Max.Hypotheses.PolyMax.Balance
