import Max.Hypotheses.PolyMax.Challenge.Bound
import Max.Hypotheses.PolyMax.Witness

/-! # The integer reduction with the original sign pattern

R3 counts the nondegenerate subset at integer inputs, even if other
roots are degenerate. The witness can retain the entire isolated count.
Integer heights and the bit sizes of the boxes remain uncontrolled.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {a : Fin n → Space} {q : Fin n → ℝ}

/-- The counting predicate in R3.H2, with an arbitrary proposed bound. -/
def LatticeBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (nondegenerateEquilibria (fun j => (p j : ℝ)) (latticeSite ∘ b)).encard ≤ B n

theorem certified {C : Certificate n m} (pass : C.Valid) :
    (m : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (C.charges j : ℝ))
      (latticeSite ∘ C.sites)).encard := by
  obtain ⟨x,hx,reg⟩ := pass.roots
  simpa using hx.encard_range.trans (encard_mono
    (range_subset_iff.mpr fun j => mem_nondegenerate_iff.mpr (reg j)))

/-- The roots remain real. Only the input data and certificate are discrete. -/
theorem lattice (hn : 0 < n) (ha : Function.Injective a) (nz : ∀ j, q j ≠ 0) :
    ∃ C : Certificate n (isolatedLocus a q).ncard, C.Valid ∧
      (∀ j, 0 < (C.charges j : ℝ) * q j) ∧
      (isolatedLocus a q).encard ≤
        (nondegenerateEquilibria (fun j => (C.charges j : ℝ)) (latticeSite ∘ C.sites)).encard := by
  letI := (isolated_equilibria_finite a q).1.fintype
  obtain ⟨C,h,sign⟩ := certificate_of_isolated hn ha nz
    ((Fintype.equivFinOfCardEq (fintypeCard_eq_ncard (isolatedLocus a q))).symm.toEmbedding)
  exact ⟨C,h,sign,by rw [← coe_ncard_eq_encard]; exact certified h⟩

theorem bound_iff_lattice (B : ℕ → ℕ) : Bound B ↔ LatticeBound B := by
  rw [bound_iff_isolated]
  constructor
  · intro count n hn p b hb hp
    let a := latticeSite ∘ b
    let q := fun j => (p j : ℝ)
    have fin := (isolated_equilibria_finite a q).1
    refine (encard_mono (le_isolated _ (Subset.refl _))).trans ?_
    rw [fin.encard_eq_coe_toFinset_card]
    exact_mod_cast count n hn a q (latticeSite_injective.comp hb)
      (fun j => Int.cast_ne_zero.mpr (hp j)) fin.toFinset (by simp)
  · intro count n hn a q ha hq S sub
    obtain ⟨C,h,_,le⟩ := lattice hn ha hq
    have size := (encard_mono sub).trans
      (le.trans (count n hn C.charges C.sites h.2.1 h.2.2.1))
    rw [encard_coe_eq_coe_finsetCard] at size
    exact_mod_cast size

theorem bound_iff_certificate (B : ℕ → ℕ) : Bound B ↔ CertificateBound B :=
  (bound_iff_isolated B).trans (isolated_iff_certificate B)

theorem polynomial_iff_lattice :
    PolynomialBound ↔ ∃ C d : ℕ, LatticeBound (fun n => C * n ^ d) :=
  exists_congr fun _ => exists_congr fun _ => bound_iff_lattice _

end
end Max.Hypotheses.PolyMax.Challenge
