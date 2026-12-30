import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Separating the simple fibers of a polynomial over a domain

A squarefree polynomial over a characteristic zero unique factorization domain
admits a Bézout identity with its derivative, up to a nonzero constant.
The constant records a sufficient condition for specialization.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open Polynomial
open scoped nonZeroDivisors

set_option autoImplicit false
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem radical_localize (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (inj : Function.Injective (algebraMap R S)) {p : R} (hp : IsRadical p) :
    IsRadical (algebraMap R S p) := by
  apply (isRadical_iff_pow_one_lt 2 (by decide)).mpr
  rintro f ⟨g, eq⟩
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj M f
  obtain ⟨⟨b, v⟩, hv⟩ := IsLocalization.surj M g
  change f * algebraMap R S u = algebraMap R S a at hu
  change g * algebraMap R S v = algebraMap R S b at hv
  have h : p ∣ a * v := by
    apply hp 2
    refine ⟨b * v * (u : R) ^ 2, inj ?_⟩
    simp only [map_pow, map_mul, ← hu, ← hv]
    linear_combination (algebraMap R S u * algebraMap R S v) ^ 2 * eq
  rw [← (IsLocalization.map_units S v).dvd_mul_right,
    ← (IsLocalization.map_units S u).dvd_mul_right, mul_right_comm, hu, ← map_mul]
  exact map_dvd _ h

private theorem coprime_localize (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (inj : Function.Injective (algebraMap R S)) {p q : R}
    (h : IsCoprime (algebraMap R S p) (algebraMap R S q)) :
    ∃ d ∈ M, ∃ a b : R, a * p + b * q = d := by
  obtain ⟨f, g, eq⟩ := h
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj M f
  obtain ⟨⟨b, v⟩, hv⟩ := IsLocalization.surj M g
  change f * algebraMap R S u = algebraMap R S a at hu
  change g * algebraMap R S v = algebraMap R S b at hv
  refine ⟨↑u * ↑v, M.mul_mem u.property v.property, a * v, b * u, inj ?_⟩
  simp only [map_add, map_mul, ← hu, ← hv]
  linear_combination (algebraMap R S u * algebraMap R S v) * eq

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- Outside the zero set of one nonzero constant in the coefficient domain,
the polynomial and its derivative cannot acquire a common zero. -/
theorem bezout [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R]
    {p : R[X]} (hp : Squarefree p) :
    ∃ d : R, d ≠ 0 ∧ ∃ a b : R[X], a * p + b * derivative p = C d := by
  let K := FractionRing R
  letI : CharZero K := ⟨fun _ _ h => Nat.cast_injective (R := R)
    (IsFractionRing.injective R K (by simpa using h))⟩
  let M := Submonoid.map (C : R →+* R[X]) R⁰
  have inj : Function.Injective (algebraMap R[X] K[X]) :=
    Polynomial.map_injective _ (IsFractionRing.injective R K)
  have nz : algebraMap R[X] K[X] p ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr hp.ne_zero
  have sq := (radical_localize M inj hp.isRadical).squarefree nz
  have sep : IsCoprime (algebraMap R[X] K[X] p) (algebraMap R[X] K[X] (derivative p)) := by
    change IsCoprime (p.map (algebraMap R K)) ((derivative p).map (algebraMap R K))
    rw [← derivative_map]
    exact PerfectField.separable_iff_squarefree.mpr sq
  obtain ⟨_, ⟨d, hd, rfl⟩, cert⟩ := coprime_localize M inj sep
  exact ⟨d, nonZeroDivisors.ne_zero hd, cert⟩

end
end Max.Hypotheses.PolyMax.HarmonicForm
