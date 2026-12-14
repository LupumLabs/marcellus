import Max.Arithmetic.DyadicJetIntegral
import Max.Arithmetic.DyadicJetSymmetryNodes

/-!
#. From the original marked jets to the reciprocal coordinate

Substitution s = 9q + 8 is integral in both directions. Subtracting the
input from an interpolant centers the mark at the middle jet.
-/

namespace Max.Arithmetic.DyadicJetAffine

open Polynomial DyadicJetIntegral DyadicJetSymmetry

set_option autoImplicit false

noncomputable section

def Marked (n : ℕ) (f : R[X]) : Prop :=
  ∃ g : R[X], X^n ∣ g ∧ (X-8)^n ∣ g-f ∧ (X-80)^n ∣ g-2*f

private theorem nine : IsUnit (9 : R) := by
  convert units 4 using 1
  norm_num

private def changeVar : R[X] ≃ₐ[R] R[X] :=
  letI := nine.invertible
  algEquivCMulXAddC 9 8

def equiv : R[X] ≃ₗ[R] R[X] := changeVar.toLinearEquiv

theorem equiv_apply (f : R[X]) : equiv f = f.comp (9 * X + 8) := by
  change changeVar f = _
  simp only [changeVar, algEquivCMulXAddC_apply, comp_eq_aeval, map_ofNat]

private theorem changeVar_X : changeVar X = 9 * X + 8 := by
  change equiv X = _
  rw [equiv_apply, X_comp]

/-- Reflect divisibility before substitution, where the original factor is monic. -/
private theorem outer {p : R[X]} (hp : p.Monic) (f : R[X]) :
    p ∣ f ↔ (changeVar p).map (algebraMap R ℚ) ∣ (changeVar f).map (algebraMap R ℚ) := by
  letI : Invertible (9 : ℚ) := (isUnit_iff_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0)).invertible
  let T := algEquivCMulXAddC (9 : ℚ) 8
  have h (g : R[X]) : (changeVar g).map (algebraMap R ℚ) = T (g.map (algebraMap R ℚ)) := by
    change (equiv g).map _ = _
    rw [equiv_apply, Polynomial.map_comp]
    simp only [T, algEquivCMulXAddC_apply, ← comp_eq_aeval, map_ofNat, Polynomial.map_ofNat,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
  rw [h, h, map_dvd_iff, Polynomial.map_dvd_map (algebraMap R ℚ) localRing.subtype_injective hp]

private theorem first (n : ℕ) (g : R[X]) :
    X^n ∣ g ↔ (9 * X + 8)^n ∣ (changeVar g).map (algebraMap R ℚ) := by
  rw [outer (monic_X.pow n), map_pow, changeVar_X]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X]

private theorem middle (n : ℕ) (g : R[X]) :
    (X-8)^n ∣ g ↔ X^n ∣ changeVar g := by
  have u : IsUnit (9 : R[X]) := by simpa only [map_ofNat] using nine.map (C : R →+* R[X])
  rw [← map_dvd_iff changeVar, map_pow, map_sub, changeVar_X, map_ofNat,
    add_sub_cancel_right, mul_pow, (u.pow n).mul_left_dvd]

private theorem last (n : ℕ) (g : R[X]) :
    (X-80)^n ∣ g ↔ (X-8)^n ∣ (changeVar g).map (algebraMap R ℚ) := by
  have hm : (X-80 : R[X]).Monic := by
    rw [← map_ofNat C 80]
    exact monic_X_sub_C _
  have u : IsUnit (9 : ℚ[X]) := by
    simpa only [map_ofNat] using (nine.map (algebraMap R ℚ)).map (C : ℚ →+* ℚ[X])
  rw [outer (hm.pow n), map_pow, map_sub, changeVar_X, map_ofNat,
    show (9 * X + 8 - 80 : R[X]) = 9 * (X - 8) by ring]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X, mul_pow, (u.pow n).mul_left_dvd]

theorem marked_iff (n : ℕ) (f : R[X]) : Marked n f ↔ Interpolates ℚ n (equiv f) := by
  change Marked n f ↔ Interpolates ℚ n (changeVar f)
  constructor
  · rintro ⟨g, h₀, h₁, h₂⟩
    refine ⟨changeVar (g-f), (middle n _).mp h₁, ?_, ?_⟩
    · rw [map_sub, sub_add_cancel]
      exact (first n _).mp h₀
    rw [← map_sub, show g - f - f = g - 2*f by ring]
    exact (last n _).mp h₂
  rintro ⟨h, h₁, h₀, h₂⟩
  obtain ⟨g, rfl⟩ := changeVar.surjective h
  refine ⟨g + f, (first n _).mpr ?_, (middle n _).mpr ?_, (last n _).mpr ?_⟩
  · rwa [map_add]
  · rwa [add_sub_cancel_right]
  rwa [show g + f - 2*f = g-f by ring, map_sub]

theorem exists_equiv :
    ∃ E : R[X] ≃ₗ[R] R[X], ∀ n f, Marked n f ↔ Interpolates ℚ n (E f) :=
  ⟨equiv, marked_iff⟩

end
end Max.Arithmetic.DyadicJetAffine
