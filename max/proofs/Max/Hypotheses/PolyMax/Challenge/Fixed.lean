import Max.Hypotheses.PolyMax.Challenge.Fixed.Ray
import Max.Hypotheses.PolyMax.Challenge.Fixed.Small

/-! # The stable count spectrum at fixed strengths

For n ≥ 1 active sites, the lower endpoint is n−1 for nonzero
total charge and n−2 for neutral charges with nonzero dipole. Every
second integer up to the fixed-strength record occurs. The record also
bounds the isolated equilibria of configurations with singularities
or vanishing dipole. One progression of integer positions suffices,
even with arbitrary prescribed real strengths.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {q : Fin n → ℝ}

theorem trajectory (hn : 0 < n) (hq : ∀ i, q i ≠ 0) (sep : Separated q) :
    ∃ (A B : Fin n → Fin 3 → ℤ) (K : ℕ → ℕ),
      Walk (baseline q + 1) (record q) (baseline q) K ∧
      (RegularPosition (latticeSite ∘ B) q ∧ Realizes (latticeSite ∘ B) q (baseline q)) ∧
      ∀ j : ℕ, RegularPosition (latticeSite ∘ progression A B j) q ∧
        Realizes (latticeSite ∘ progression A B j) q (K j) := by
  obtain ⟨_,h,_⟩ := maximum hn hq
  exact progression_to_minimum h sep

theorem attain (hn : 0 < n) (hq : ∀ i, q i ≠ 0) (sep : Separated q)
    (lo : baseline q ≤ k) (hi : k ≤ record q) (par : k%2 = baseline q%2) :
    ∃ A : Fin n → Fin 3 → ℤ, RegularPosition (latticeSite ∘ A) q ∧
      Realizes (latticeSite ∘ A) q k := by
  obtain ⟨A,B,K,walk,_,atStep⟩ := trajectory hn hq sep
  obtain ⟨j,rfl⟩ := walk.visit lo hi (by omega)
  exact ⟨_,atStep j⟩

theorem spectrum_of_separated (hn : 0 < n) (hq : ∀ i, q i ≠ 0) (sep : Separated q) :
    (∃ p, Realizes p q k) ↔ baseline q ≤ k ∧ k ≤ record q ∧ k%2 = baseline q%2 := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨h.lower,h.upper,h.parity⟩
  rintro ⟨lo,hi,par⟩
  obtain ⟨_,_,r⟩ := attain hn hq sep lo hi par
  exact ⟨_,r⟩

theorem spectrum (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    (∃ p, Realizes p q k) ↔ baseline q ≤ k ∧ k ≤ record q ∧ k%2 = baseline q%2 :=
  spectrum_of_separated hn hq (separated hn hq)

theorem integer_trajectory (hn : 0 < n) (u : Fin n → ℤ) (active : ∀ i, u i ≠ 0) :
    let q := fun i => (u i : ℝ)
    ∃ (S : Trajectory n) (K : ℕ → ℕ), S.weights = u ∧
      Walk (baseline q + 1) (record q) (baseline q) K ∧
      ∀ j : ℕ, ∃ C : Certificate n (K j), C.Valid ∧ C.sites = S.sites j ∧ C.charges = u ∧
        RegularPosition (sites C) q ∧ (equilibria q (sites C)).encard = K j := by
  intro q
  have hq : ∀ i, q i ≠ 0 := fun i => Int.cast_ne_zero.mpr (active i)
  obtain ⟨A,B,K,walk,_,atStep⟩ := trajectory hn hq (separated hn hq)
  refine ⟨⟨A,B,u⟩,K,rfl,walk,fun j => ?_⟩
  obtain ⟨gp,r⟩ := atStep j
  obtain ⟨C,v,a,w⟩ := certified (u := u) rfl r
  refine ⟨C,v,a,w,?_⟩
  rw [sites,a]
  exact ⟨gp,r.count⟩

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
