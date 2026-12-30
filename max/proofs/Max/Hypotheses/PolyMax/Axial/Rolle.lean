import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Set.Card

/-! # Rolle's theorem with multiplicities and finitely many excluded points

Between consecutive zeros there is either a pole or a new derivative zero.
At the old zeros the derivative retains all but one unit of order. Extended
natural orders also rule out identically zero germs.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Finset
open scoped ENat

set_option autoImplicit false

theorem card_le_sum_order {f : ℝ → ℝ} {s : Finset ℝ}
    (h : ∀ x ∈ s, AnalyticAt ℝ f x ∧ f x = 0) :
    (s.card : ℕ∞) ≤ ∑ x ∈ s, analyticOrderAt f x := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  exact sum_le_sum fun x hx => by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, analyticOrderAt_ne_zero]
    exact h x hx

theorem finite_of_card_bound {α : Type*} {Z : Set α} {N : ℕ}
    (bound : ∀ s : Finset α, (↑s : Set α) ⊆ Z → s.card ≤ N) : Z.Finite := by
  by_contra inf
  obtain ⟨s, hs, size⟩ := Set.Infinite.exists_subset_card_eq inf (N + 1)
  exact Nat.not_succ_le_self N (size.symm.le.trans (bound s hs))

private theorem interlace {P s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∉ P, AnalyticAt ℝ f x)
    (Z : {x | x ∉ P ∧ deriv f x = 0}.Finite)
    (away : ∀ x ∈ s, x ∉ P) (zero : ∀ x ∈ s, f x = 0) :
    s.card ≤ (Z.toFinset \ s).card + P.card + 1 := by
  refine le_trans (card_le_of_interleaved (t := (Z.toFinset \ s) ∪ P) ?_)
    (Nat.add_le_add_right (card_union_le _ _) 1)
  intro x hx y hy lt gap
  by_cases pole : ∃ z ∈ P, z ∈ Set.Ioo x y
  · obtain ⟨z, hz, hz'⟩ := pole
    exact ⟨z, mem_union_right _ hz, hz'⟩
  have regular (z) (hz : z ∈ Set.Icc x y) : z ∉ P := by
    rcases hz.1.eq_or_lt with rfl | hxz
    · exact away _ hx
    rcases hz.2.eq_or_lt with rfl | hzy
    · exact away _ hy
    exact fun h => pole ⟨z, h, hxz, hzy⟩
  obtain ⟨z, hz, d⟩ := exists_deriv_eq_zero lt
    (fun t ht => (hf t (regular t ht)).continuousAt.continuousWithinAt)
    ((zero x hx).trans (zero y hy).symm)
  exact ⟨z, mem_union_left _ (mem_sdiff.mpr
    ⟨Z.mem_toFinset.mpr ⟨regular z (Set.Ioo_subset_Icc_self hz), d⟩,
      fun h => gap z h hz⟩), hz⟩

/-- Every additional excluded point costs at most one unit in Rolle's bound. -/
theorem sum_order_rolle {P : Finset ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hf : ∀ x ∉ P, AnalyticAt ℝ f x)
    (bound : ∀ t : Finset ℝ, (∀ x ∈ t, x ∉ P) →
      ∑ x ∈ t, analyticOrderAt (deriv f) x ≤ (N : ℕ∞))
    (s : Finset ℝ) (away : ∀ x ∈ s, x ∉ P) :
    ∑ x ∈ s, analyticOrderAt f x ≤ ((N + P.card + 1 : ℕ) : ℕ∞) := by
  have Z : {x | x ∉ P ∧ deriv f x = 0}.Finite := by
    refine finite_of_card_bound (N := N) fun t ht => ENat.coe_le_coe.mp ?_
    exact (card_le_sum_order (fun x hx => ⟨(hf x (ht hx).1).deriv, (ht hx).2⟩)).trans
      (bound t fun _ hx => (ht hx).1)
  let r := s.filter fun x => f x = 0
  let t := Z.toFinset \ r
  have off (x) (hx : x ∈ r) := away x (mem_filter.mp hx).1
  have hz (x) (hx : x ∈ r) := (mem_filter.mp hx).2
  have extra (x) (hx : x ∈ t) : x ∉ P ∧ deriv f x = 0 :=
    Z.mem_toFinset.mp (mem_sdiff.mp hx).1
  have inter : (r.card : ℕ∞) ≤ ((t.card + P.card + 1 : ℕ) : ℕ∞) :=
    ENat.coe_le_coe.mpr (interlace hf Z off hz)
  have more : (t.card : ℕ∞) ≤ ∑ x ∈ t, analyticOrderAt (deriv f) x :=
    card_le_sum_order fun x hx => ⟨(hf x (extra x hx).1).deriv, (extra x hx).2⟩
  have both := bound (r ∪ t) (by
    intro x hx
    exact (mem_union.mp hx).elim (off x) (fun h => (extra x h).1))
  rw [sum_union (show Disjoint r t from disjoint_sdiff)] at both
  simp only [Nat.cast_add, Nat.cast_one] at inter ⊢
  calc
    _ = ∑ x ∈ r, analyticOrderAt f x :=
      (sum_filter_of_ne (fun _ _ h => apply_eq_zero_of_analyticOrderAt_ne_zero h)).symm
    _ = ∑ x ∈ r, (analyticOrderAt (deriv f) x + 1) := by
      refine sum_congr rfl fun x hx => ?_
      simpa [hz x hx] using (hf x (off x hx)).analyticOrderAt_deriv_add_one.symm
    _ = (∑ x ∈ r, analyticOrderAt (deriv f) x) + r.card := by simp [sum_add_distrib]
    _ ≤ (∑ x ∈ r, analyticOrderAt (deriv f) x) + (t.card + (P.card : ℕ∞) + 1) :=
      add_le_add_right inter _
    _ ≤ _ := by
      rw [← add_assoc, ← add_assoc]
      exact add_le_add_left (add_le_add_left ((add_le_add_right more _).trans both) _) _

end Max.Hypotheses.PolyMax.Axial
