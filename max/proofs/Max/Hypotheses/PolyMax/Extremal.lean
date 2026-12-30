import Max.Hypotheses.PolyMax.Extremal.Unique

/-! # Rigidity and uniqueness at the sharp Coulomb jet bound

At an equilibrium of n distinct sites, field order n−1 is possible only
on a line containing every site. At most one equilibrium attains that
order. Away from the common line the field order is at most n−2 and the
potential has a nonconstant term of degree at most n−1.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Saturating the site bound forces the entire configuration, including
the observation point, onto a single line. -/
theorem collinear_of_extremal_field (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (zero : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0) :
    Collinear ℝ (insert x (Set.range p)) :=
  (Extremal.rigidity_field hp hq away zero).2.2

theorem collinear_of_extremal_potential (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i)
    (zero : ∀ d, 1 ≤ d → d < n → iteratedFDeriv ℝ d (Kelvin.potential p q) x = 0) :
    Collinear ℝ (insert x (Set.range p)) :=
  collinear_of_extremal_field hp hq away fun k hk =>
    (potential_jet_succ_eq_zero_iff away q k).mp (zero (k+1) (Nat.succ_pos _) (by omega))

/-- The field and potential bounds both improve by one off the collinear case. -/
theorem exists_coulomb_jet_of_not_collinear (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (line : ¬ Collinear ℝ (insert x (Set.range p))) :
    ∃ k < n - 1, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k+1) (Kelvin.potential p q) x ≠ 0 := by
  have h : ¬ ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0 :=
    fun hz => line (collinear_of_extremal_field hp hq away hz)
  push Not at h
  obtain ⟨k, hk, ne⟩ := h
  exact ⟨k, hk, ne, (potential_jet_succ_eq_zero_iff away q k).not.mpr ne⟩

/-- Even in the collinear case, at most one equilibrium attains field
order n−1. No isolation assumption is needed. -/
theorem extremal_equilibria_subsingleton (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) :
    {x | Equilibrium p q x ∧ ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0}.Subsingleton :=
  fun _ hx _ hy => Extremal.unique hp hq hx.1 hy.1 hx.2 hy.2

end Max.Hypotheses.PolyMax
