import Max.Hypotheses.PolyMax.Axial.Jets

/-! # A quadratic multiplicity bound for collinear signed charges

For any line containing the sites, the sum of spatial field orders of
all axial equilibria is at most `n * (n+1) / 2 - 1`, with one further
unit saved for even `n`. Every isolated equilibrium lies on the axis.

The projective theorem for general exponents, including the order at
infinity, is `Axial.projective_order_bound`. The exact equivalence of
scalar and spatial multiplicities is `Axial.order_eq_iff`. For the sharp
bound and the converse interpolation result see `Cauchy`.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

namespace Axial

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → Space} {q a : ι → ℝ} {o u : Space}

/-- Count any lower bounds on spatial orders, using just the vanishing
jets below the specified orders. No isolation assumption is needed. -/
theorem sum_field_orders (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset ℝ) (away : ∀ t ∈ s, ∀ i, point o u t ≠ p i)
    (k : ℝ → ℕ) (hz : ∀ t ∈ s, ∀ j < k t, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) :
    ∑ t ∈ s, k t ≤ zeroBound 2 (Fintype.card ι) := by
  have off (t) (ht : t ∈ s) (i : ι) : t ≠ a i :=
    fun h => away t ht i (by rw [h, pos])
  refine ENat.coe_le_coe.mp (le_trans ?_ (sum_order_bound univ_nonempty (inj_sites pos hp).injOn
    (fun i _ => hq i) (by decide : 0 < 2) s (fun t ht i _ => off t ht i)))
  rw [Nat.cast_sum]
  refine sum_le_sum fun t ht => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analytic_sum (fun i _ => off t ht i) q 2)]
  exact fun j hj => (jet_eq_zero_iff pos hu (off t ht) q j).mp (hz t ht j hj)

/-- A single finite set lists every axial equilibrium, with exact spatial
orders and a simultaneous bound on their sum. -/
theorem all_field_orders (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ (s : Finset ℝ) (k : ℝ → ℕ),
      (∀ t, t ∈ s ↔ Equilibrium p q (point o u t)) ∧
      (∀ t ∈ s, 0 < k t ∧
        (∀ j < k t, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) ∧
          iteratedFDeriv ℝ (k t) (field p q) (point o u t) ≠ 0) ∧
      ∑ t ∈ s, k t ≤ zeroBound 2 (Fintype.card ι) := by
  have fin : {t | Equilibrium p q (point o u t)}.Finite :=
    finite_of_card_bound (fun s hs => card_on_line pos hu hp hq s (fun _ ht => hs ht))
  let f := reciprocalSum univ a q 2
  let k := analyticOrderNatAt f
  let s := fin.toFinset
  have iff_eq (t) : t ∈ s ↔ Equilibrium p q (point o u t) := fin.mem_toFinset
  have exact_order (t) (ht : t ∈ s) :
      (∀ j < k t, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) ∧
      iteratedFDeriv ℝ (k t) (field p q) (point o u t) ≠ 0 := by
    have off := ((equilibrium_iff pos hu t).mp ((iff_eq t).mp ht)).1
    have h := sum_order_bound univ_nonempty (inj_sites pos hp).injOn
      (fun i _ => hq i) (by decide : 0 < 2) {t} (by simpa using off)
    rw [sum_singleton] at h
    exact (order_eq_iff pos hu off q _).mp
      (Nat.cast_analyticOrderNatAt (ne_top_of_le_ne_top (ENat.coe_ne_top _) h)).symm
  refine ⟨s, k, iff_eq, fun t ht => ⟨?_, exact_order t ht⟩,
    sum_field_orders pos hu hp hq s (fun t ht => ((iff_eq t).mp ht).1)
      k (fun t ht => (exact_order t ht).1)⟩
  apply Nat.pos_of_ne_zero
  intro he
  apply (exact_order t ht).2
  exact norm_eq_zero.mp (by rw [he, norm_iteratedFDeriv_zero, ((iff_eq t).mp ht).2, norm_zero])

/-- Spatial orders count against the same budget for isolated equilibria
given as points of space, with no choice of line in the statement. -/
theorem sum_isolated_orders (line : Collinear ℝ (Set.range p))
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset Space) (hs : (↑s : Set Space) ⊆ isolatedLocus p q)
    (k : Space → ℕ) (hz : ∀ x ∈ s, ∀ j < k x, iteratedFDeriv ℝ j (field p q) x = 0) :
    ∑ x ∈ s, k x ≤ zeroBound 2 (Fintype.card ι) := by
  classical
  obtain ⟨o, u, hu, a, pos⟩ := parametrize line
  have eq (x) (hx : x ∈ s) := isolated_on_axis hu pos (hs hx)
  have away (t) (ht : t ∈ s.image (coord o u)) : ∀ i, point o u t ≠ p i := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [← eq x hx]
    exact (hs hx).1.1
  have bound := sum_field_orders pos hu hp hq _ away (fun t => k (point o u t)) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [← eq x hx]
    exact hz x hx)
  rw [sum_image (coords_inj pos hu hs)] at bound
  exact le_trans (sum_le_sum fun x hx => le_of_eq (congrArg k (eq x hx))) bound

theorem zeroBound_two (n : ℕ) :
    zeroBound 2 n = n * (n+1) / 2 - 1 - if Even n then 1 else 0 := by
  by_cases h : 2 ≤ n
  · simp [zeroBound, h, Nat.even_add]
  interval_cases n <;> decide

end Axial

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Collinear signed Maxwell bound in the finite-subset form of `IsolatedBound`. -/
theorem collinear_isolated_bound (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (line : Collinear ℝ (Set.range p))
    (s : Finset Space) (hs : (↑s : Set Space) ⊆ isolatedLocus p q) :
    s.card ≤ n * (n+1) / 2 - 1 - if Even n then 1 else 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin, Axial.zeroBound_two] using Axial.card_isolated line hp hq s hs

/-- Extended cardinality also certifies finiteness of the entire isolated locus. -/
theorem collinear_isolated_encard (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (line : Collinear ℝ (Set.range p)) :
    (isolatedLocus p q).encard ≤ ((n * (n+1) / 2 - 1 - if Even n then 1 else 0 : ℕ) : ℕ∞) := by
  have bound := collinear_isolated_bound hn hp hq line
  have fin := Axial.finite_of_card_bound bound
  refine Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound _ (le_of_eq fin.coe_toFinset)

end
end Max.Hypotheses.PolyMax
