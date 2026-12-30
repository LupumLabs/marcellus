import Max.Hypotheses.PolyMax.Balance.Variation.Functional

/-! # The cost of a line of normalized weights -/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics Module Five PowerKernel Transverse Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x : V}

/-- The smaller of the two sign counts, counting indices. -/
def minority (q : ι → ℝ) : ℕ :=
  min (univ.filter fun i => q i < 0).card (univ.filter fun i => 0 < q i).card

namespace Variation

theorem minority_pos [Nonempty ι] (hq : ∀ i, q i ≠ 0) (hx : Exceptional p q x) :
    0 < minority q := by
  have hp (i : ι) : 0 < dist x (p i) ^ 3 := pow_pos (dist_pos.mpr (hx.1.1 i)) _
  rw [minority, lt_min_iff, card_pos, card_pos]
  constructor
  · by_contra no
    have positive (i : ι) : 0 < q i := (lt_or_gt_of_ne (hq i)).resolve_left fun h =>
      no ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    exact not_exceptional_of_pos positive x hx
  by_contra no
  have negative (i : ι) : q i < 0 := (lt_or_gt_of_ne (hq i)).resolve_right fun h =>
    no ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  exact (sum_neg (fun i _ => div_neg_of_neg_of_pos (negative i) (hp i)) univ_nonempty).ne hx.2

theorem aligned_minority (q s : ι → ℝ) :
    ∃ B : List ℝ, B.length = 2 * minority q ∧ Aligned s q B := by
  unfold minority
  rcases le_total (univ.filter fun i => q i < 0).card
      (univ.filter fun i => 0 < q i).card with h | h
  · rw [min_eq_left h]
    apply aligned_outside
    intro i hi j hj
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi hj
    exact mul_nonneg hi hj
  rw [min_eq_right h]
  apply aligned_outside
  intro i hi j hj
  simp only [mem_filter, mem_univ, true_and, not_lt] at hi hj
  exact mul_nonneg_of_nonpos_of_nonpos hi hj

variable [FiniteDimensional ℝ V] {s : ι → ℝ} {j : ι}

/-- The affine multiplier from the distance functional adds at most
one to any sign bound on the original strengths. -/
theorem line_bound (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (fixed : s j = 0) (ne : s ≠ 0)
    (rel : ∀ y, combine p y (fun i => weight p q x i * s i) = 0)
    {T U : Finset ℝ} (sub : U ⊆ T) (pos : ∀ t ∈ T, ∀ i, 0 < 1 + t * s i)
    (rows : ∀ t ∈ T, row (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x))
    (marks : ∀ t ∈ U, tangentRow (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x))
    {B : List ℝ} (h : Aligned s q B) : T.card + U.card ≤ B.length + 1 := by
  obtain ⟨c, a, b, active, affine, annihilate⟩ := detector hq size hx off iso fixed ne rel
  have ha : Aligned s (fun i => weight p q x i * square p x i) B := by
    intro i j
    have pp (k : ι) : 0 < dist x (p k) := dist_pos.mpr (hx.1.1 k)
    have form (k : ι) : weight p q x k * square p x k * multiplier B (s k) =
        q k * multiplier B (s k) / dist x (p k) := by
      have := pp k
      unfold weight square
      field_simp
    rw [form, form, div_mul_div_comm]
    exact div_nonneg (h i j) (mul_pos (pp i) (pp j)).le
  obtain ⟨L, cost, ok⟩ := ha.affine a b
  rw [← funext affine] at ok
  refine (count_of_aligned (by norm_num : (0 : ℝ) < 2 / 3) active ok T U sub ?_ ?_ ?_).trans cost
  · intro t ht i
    rw [mul_comm]
    exact pos t ht i
  · intro t ht
    apply annihilate (fun a => value (2 / 3) a t)
    simp only [value, mul_comm _ t]
    exact rows t ht
  intro t ht
  exact annihilate (fun a => tangent (2 / 3) a t) (marks t ht)

/-- The smaller sign class costs at most two pivots per site. -/
theorem minority_profile (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) :
    ProfileBound p q x (2 * minority q) := by
  intro j s fixed ne rel T U sub pos rows marks
  obtain ⟨B, len, h⟩ := aligned_minority q s
  rw [← len]
  exact line_bound hq size hx off iso fixed ne rel sub pos rows marks h

end Variation
end
end Max.Hypotheses.PolyMax.Balance
