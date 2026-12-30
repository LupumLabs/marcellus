import Max.Hypotheses.PolyMax.Balance.Four
import Max.Hypotheses.PolyMax.Balance.Control.Count
import Max.Hypotheses.PolyMax.Balance.Control.Distances

/-! # A globally regular counterexample to rigidity from distance ratios

For a fixed planar support with two negative and three positive unit charges,
the exceptional equilibria are exactly four off-plane points. Every one of
them has the same ratio of distances to the two negative sites. They form
two distinct reflected pairs, with different distances to the sites.
The unscaled rigidity statement is `Balance.dist_eq_of_negative`.
-/

namespace Max.Hypotheses.PolyMax.Balance.Control

open Electrostatics

set_option autoImplicit false
noncomputable section

def offPlane : Set Space :=
  {x | Equilibrium sites charges x ∧ x ∉ affineSpan ℝ (Set.range sites)}

theorem offPlane_eq {z w : ℝ} (hz : 0 < z) (lt : z < w)
    (ez : profile z = 2) (ew : profile w = 2) :
    offPlane = {axis z, axis (-z), axis w, axis (-w)} := by
  rw [← exceptional_set hz lt ez ew]
  ext x
  refine ⟨fun h => exceptional_of_off_span h.1 h.2, fun h => ?_⟩
  refine ⟨h.1, fun hi => ?_⟩
  have e := axis_eq_of_total_zero h.1 h.2
  rw [plane x hi] at e
  exact h.1.1 4 (e.trans (by rw [site₄]; ext i; fin_cases i <;> rfl))

private theorem axis_inj : Function.Injective axis := fun _ _ eq =>
  congrArg (fun x : Space => x 2) eq

theorem offPlane_encard : offPlane.encard = 4 := by
  obtain ⟨z, w, hz, lt, large, _, ez, ew⟩ := exists_heights
  have h₁ : axis z ∉ ({axis (-z), axis w, axis (-w)} : Set Space) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, axis_inj.eq_iff]
    rintro (h | h | h) <;> linarith
  have h₂ : axis (-z) ∉ ({axis w, axis (-w)} : Set Space) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, axis_inj.eq_iff]
    rintro (h | h) <;> linarith
  have h₃ : axis w ≠ axis (-w) := axis_inj.ne (by linarith)
  rw [offPlane_eq (zero_lt_one.trans hz) (lt.trans large) ez ew,
    Set.encard_insert_of_notMem h₁, Set.encard_insert_of_notMem h₂, Set.encard_pair h₃]
  norm_num

theorem offPlane_ratio {x : Space} (hx : x ∈ offPlane) {i j : Fin 5}
    (hi : charges i < 0) (hj : charges j < 0) :
    dist x (sites i) / dist x (sites j) = 1 := by
  have h := axis_eq_of_total_zero hx.1 (exceptional_of_off_span hx.1 hx.2).2
  have eq (k : Fin 5) (hk : charges k < 0) : dist x (sites k) = a (x 2) := by
    change radius x k = _
    conv_lhs => rw [h]
    rcases (negative_iff k).mp hk with rfl | rfl
    · exact (vertical_radii _).1
    exact (vertical_radii _).2.1
  rw [eq i hi, eq j hj, div_self (ap _).ne']

/-- Even in the same open half-space, all normalized negative-site
distances agree while the two distance profiles differ. -/
theorem different_heights :
    ∃ x ∈ offPlane, ∃ y ∈ offPlane,
      1 < x 2 ∧ x 2 < 2 ∧ 2 < y 2 ∧
      dist x (sites 0) < dist y (sites 0) ∧
      ∀ i j, charges i < 0 → charges j < 0 →
        dist x (sites i) / dist x (sites j) = dist y (sites i) / dist y (sites j) := by
  obtain ⟨z, w, hz, lt, large, _, ez, ew⟩ := exists_heights
  have pair := offPlane_eq (zero_lt_one.trans hz) (lt.trans large) ez ew
  have x : axis z ∈ offPlane := by rw [pair]; simp
  have y : axis w ∈ offPlane := by rw [pair]; simp
  refine ⟨_, x, _, y, hz, lt, large, ?_,
    fun _ _ hi hj => (offPlane_ratio x hi hj).trans (offPlane_ratio y hi hj).symm⟩
  change radius (axis z) 0 < radius (axis w) 0
  rw [(vertical_radii _).1, (vertical_radii _).1,
    ← sq_lt_sq₀ (ap _).le (ap _).le, a_sq, a_sq, add_lt_add_iff_left]
  exact pow_lt_pow_left₀ (lt.trans large) (zero_lt_one.trans hz).le (by decide)

/-- The sign count, geometric hypotheses, global regularity, and
counterexample all hold simultaneously for this rational witness. -/
theorem example_five :
    Function.Injective sites ∧ (∀ i, |charges i| = 1) ∧
    (∀ i, charges i < 0 ↔ i = 0 ∨ i = 1) ∧
    ¬ Collinear ℝ (Set.range sites) ∧ affineSpan ℝ (Set.range sites) ≠ ⊤ ∧
    (∀ x, Equilibrium sites charges x → Nondegenerate sites charges x) ∧
    offPlane.encard = 4 ∧
    ∃ x ∈ offPlane, ∃ y ∈ offPlane, 1 < x 2 ∧ x 2 < 2 ∧ 2 < y 2 ∧
      dist x (sites 0) < dist y (sites 0) ∧
      ∀ i j, charges i < 0 → charges j < 0 →
        dist x (sites i) / dist x (sites j) = dist y (sites i) / dist y (sites j) :=
  ⟨injective, unit_charge, negative_iff, noncollinear, proper, regular, offPlane_encard,
    different_heights⟩

/-- Five is the smallest possible site count for more than two
off-span equilibria under global regularity. The lower bound applies
to all signs and magnitudes. The witness has unit magnitudes. -/
theorem minimal :
    IsLeast {n : ℕ | ∃ (p : Fin n → Space) (q : Fin n → ℝ),
      Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      (∀ x, Equilibrium p q x → Nondegenerate p q x) ∧
      2 < {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard} 5 := by
  constructor
  · refine ⟨sites, charges, injective, nonzero, regular, ?_⟩
    change 2 < offPlane.encard
    rw [offPlane_encard]
    norm_num
  rintro n ⟨p, q, hp, hq, reg, many⟩
  by_contra! small
  have size : Fintype.card (Fin n) ≤ 4 := by rw [Fintype.card_fin]; omega
  exact many.not_ge (off_span_four_regular hp hq size reg)

end
end Max.Hypotheses.PolyMax.Balance.Control
