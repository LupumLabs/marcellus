import Max.Hypotheses.PolyMax.Axial
import Max.Hypotheses.PolyMax.Cauchy.Positive

/-! # A sharp axial multiplicity bound for signed collinear charges

The order at infinity plus the sum of the spatial orders of all axial
equilibria is at most `n - 1`. Every isolated equilibrium lies on the axis.
The underlying scalar bound for any positive even exponent is
`Cauchy.projective_order_bound`.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Electrostatics Axial Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

section Field

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → Space} {q a : ι → ℝ} {o u : Space}

/-- Any lower bounds certified by spatial jets count toward the same
bound as the order at infinity. -/
theorem sum_field_orders (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset ℝ) (away : ∀ t ∈ s, ∀ i, point o u t ≠ p i)
    (k : ℝ → ℕ) (hz : ∀ t ∈ s, ∀ j < k t, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) :
    analyticOrderAt (atInfinity univ a q 2) 0 + ↑(∑ t ∈ s, k t) ≤
      ((Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  have off (t) (ht : t ∈ s) (i : ι) : t ≠ a i :=
    fun h => away t ht i (by rw [h, pos])
  refine le_trans (add_le_add_right ?_ _) (Cauchy.projective_order_bound univ_nonempty
    (inj_sites pos hp).injOn (fun i _ => hq i) (by decide : 0 < 2) (by decide) s
      (fun t ht i _ => off t ht i))
  rw [Nat.cast_sum]
  refine sum_le_sum fun t ht => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analytic_sum (fun i _ => off t ht i) q 2)]
  exact fun j hj => (jet_eq_zero_iff pos hu (off t ht) q j).mp (hz t ht j hj)

/-- A finite list of all axial equilibria, with their exact spatial
orders and the simultaneous sharp bound. -/
theorem all_field_orders (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ (s : Finset ℝ) (k : ℝ → ℕ),
      (∀ t, t ∈ s ↔ Equilibrium p q (point o u t)) ∧
      (∀ t ∈ s, 0 < k t ∧
        (∀ j < k t, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) ∧
          iteratedFDeriv ℝ (k t) (field p q) (point o u t) ≠ 0) ∧
      analyticOrderAt (atInfinity univ a q 2) 0 + ↑(∑ t ∈ s, k t) ≤
        ((Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  obtain ⟨s, k, hs, hk, _⟩ := Axial.all_field_orders pos hu hp hq
  exact ⟨s, k, hs, hk, Cauchy.sum_field_orders pos hu hp hq s
    (fun t ht => ((hs t).mp ht).1) k (fun t ht => (hk t ht).2.1)⟩

/-- Isolated equilibria count with spatial multiplicity, for any
collinear configuration with nonzero weights of either sign. -/
theorem sum_isolated_orders (line : Collinear ℝ (Set.range p))
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset Space) (hs : (↑s : Set Space) ⊆ isolatedLocus p q)
    (k : Space → ℕ) (hz : ∀ x ∈ s, ∀ j < k x, iteratedFDeriv ℝ j (field p q) x = 0) :
    ∑ x ∈ s, k x ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨o, u, hu, a, pos⟩ := parametrize line
  have eq (x) (hx : x ∈ s) := isolated_on_axis hu pos (hs hx)
  have away (t) (ht : t ∈ s.image (coord o u)) : ∀ i, point o u t ≠ p i := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [← eq x hx]
    exact (hs hx).1.1
  have bound := Cauchy.sum_field_orders pos hu hp hq _ away (fun t => k (point o u t)) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [← eq x hx]
    exact hz x hx)
  rw [sum_image (coords_inj pos hu hs)] at bound
  exact le_trans (sum_le_sum fun x hx => le_of_eq (congrArg k (eq x hx)))
    (ENat.coe_le_coe.mp (le_add_self.trans bound))

omit [Nonempty ι] in
/-- For fixed sites, any allocation of `n - 1` units of order among
ordinary axial points and infinity is realized by signed nonzero weights.
All other finite, pole-free axial points have nonvanishing field. At
ordinary points the prescribed order refers to the full spatial jets. -/
theorem prescribe_field_orders (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (hp : Function.Injective p) {s : Finset ℝ} {k : ℝ → ℕ} {z : ℕ}
    (away : ∀ t ∈ s, ∀ i, point o u t ≠ p i)
    (size : z + (∑ t ∈ s, k t) + 1 = Fintype.card ι) :
    ∃ q : ι → ℝ, (∀ i, q i ≠ 0) ∧ analyticOrderAt (atInfinity univ a q 2) 0 = ↑z ∧
      ∀ t, (∀ i, point o u t ≠ p i) →
        (∀ j < (if t ∈ s then k t else 0), iteratedFDeriv ℝ j (field p q) (point o u t) = 0) ∧
          iteratedFDeriv ℝ (if t ∈ s then k t else 0) (field p q) (point o u t) ≠ 0 := by
  have off (t) (ht : ∀ i, point o u t ≠ p i) (i : ι) : t ≠ a i :=
    fun h => ht i (by rw [h, pos])
  obtain ⟨q, nz, inf, exactOrder⟩ := prescribe_orders (inj_sites pos hp)
    (by decide : 0 < 2) (by decide) (fun t ht => off t (away t ht)) size
  exact ⟨q, nz, inf, fun t ht => (order_eq_iff pos hu (off t ht) q _).mp
    (exactOrder t (off t ht))⟩

end Field

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The sharp finite-subset form of the signed collinear bound. -/
theorem collinear_isolated_bound (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (line : Collinear ℝ (Set.range p))
    (s : Finset Space) (hs : (↑s : Set Space) ⊆ isolatedLocus p q) :
    s.card ≤ n - 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have jet (x) (hx : x ∈ s) (j : ℕ) (hj : j < 1) :
      iteratedFDeriv ℝ j (field p q) x = 0 := by
    rw [Nat.lt_one_iff.mp hj]
    exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, (hs hx).1.2, norm_zero])
  simpa using Cauchy.sum_isolated_orders line hp hq s hs (fun _ => 1) jet

/-- Extended cardinality also certifies finiteness of the entire isolated locus. -/
theorem collinear_isolated_encard (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (line : Collinear ℝ (Set.range p)) :
    (isolatedLocus p q).encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
  have bound := collinear_isolated_bound hn hp hq line
  have fin := finite_of_card_bound bound
  refine Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound _ (le_of_eq fin.coe_toFinset)

end
end Max.Hypotheses.PolyMax.Cauchy
