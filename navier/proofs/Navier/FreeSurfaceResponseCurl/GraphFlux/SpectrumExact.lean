import Navier.FreeSurfaceResponseCurl.GraphFlux.FourierProjection
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! Exact coefficients for Gaussian numbers over the rational square-root-two
extension. The native common-denominator representation decodes into these
rational components. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators Classical

set_option autoImplicit false
set_option warningAsError true

abbrev Radical := QuadraticAlgebra ℚ 2 0
abbrev GaussianRadical := QuadraticAlgebra Radical (-1) 0
abbrev ExactSpectrum := AddMonoidAlgebra GaussianRadical Wavevector

namespace ExactSpectrum

noncomputable section

def realRadical : Radical →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, by
    change Real.sqrt 2 * Real.sqrt 2 = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • Real.sqrt 2
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Algebra.smul_def]⟩

@[simp] theorem realRadical_apply (z : Radical) :
    realRadical z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [realRadical, QuadraticAlgebra.lift, Algebra.smul_def]

theorem realRadical_injective : Function.Injective realRadical := by
  suffices no_kernel : ∀ z : Radical, realRadical z = 0 → z = 0 by
    intro a b hab
    apply sub_eq_zero.mp
    exact no_kernel (a - b) (by rw [map_sub, hab, sub_self])
  rintro ⟨a, b⟩ hz
  rw [realRadical_apply] at hz
  change (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 at hz
  by_cases hb : b = 0
  · subst b
    have ha : (a : ℝ) = 0 := by simpa using hz
    have ha' : a = 0 := by exact_mod_cast ha
    subst a
    rfl
  · have b_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have radical_eq : ((-a / b : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      apply (div_eq_iff b_ne).2
      linarith
    exact (irrational_sqrt_two ⟨_, radical_eq⟩).elim

def complexRadical : GaussianRadical →+* ℂ where
  toFun z := ⟨realRadical z.re, realRadical z.im⟩
  map_zero' := by apply Complex.ext <;> exact map_zero realRadical
  map_one' := by apply Complex.ext; exact map_one realRadical; exact map_zero realRadical
  map_add' x y := by apply Complex.ext <;> exact map_add realRadical _ _
  map_mul' x y := by
    apply Complex.ext
    · change realRadical (x * y).re = realRadical x.re * realRadical y.re -
        realRadical x.im * realRadical y.im
      simp only [QuadraticAlgebra.re_mul, map_add, map_mul, map_neg, neg_mul, one_mul,
        sub_eq_add_neg]
    · change realRadical (x * y).im = realRadical x.re * realRadical y.im +
        realRadical x.im * realRadical y.re
      simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul]

@[simp] theorem complexRadical_re (z : GaussianRadical) :
    (complexRadical z).re = realRadical z.re := rfl

@[simp] theorem complexRadical_im (z : GaussianRadical) :
    (complexRadical z).im = realRadical z.im := rfl

theorem complexRadical_injective : Function.Injective complexRadical := by
  intro a b hab
  exact QuadraticAlgebra.ext
    (realRadical_injective (congrArg Complex.re hab))
    (realRadical_injective (congrArg Complex.im hab))

def lift : ExactSpectrum →+* Spectrum := AddMonoidAlgebra.mapRingHom Wavevector complexRadical

@[simp] theorem lift_coeff (a : ExactSpectrum) (k : Wavevector) :
    lift a k = complexRadical (a k) := AddMonoidAlgebra.mapRingHom_apply _ _ _

@[simp] theorem lift_single (k : Wavevector) (z : GaussianRadical) :
    lift (AddMonoidAlgebra.single k z) = AddMonoidAlgebra.single k (complexRadical z) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem lift_omitted (a : ExactSpectrum) :
    lift (Spectrum.omitted a) = Spectrum.omitted (lift a) := by
  apply AddMonoidAlgebra.ext
  intro k
  by_cases hk : Spectrum.InCatalogue k <;> simp [Spectrum.omitted, hk]

/-- The exact sum uses one term per signed row of the finite support. -/
def power (a : ExactSpectrum) : Radical :=
  ∑ k ∈ a.support, ((a k).re ^ 2 + (a k).im ^ 2)

theorem power_cast (a : ExactSpectrum) : realRadical (power a) = Spectrum.power (lift a) := by
  unfold power Spectrum.power
  rw [map_sum]
  calc
    _ = ∑ k ∈ a.support, Complex.normSq (lift a k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [lift_coeff, Complex.normSq_apply, complexRadical_re, complexRadical_im, pow_two,
        map_add, map_mul]
    _ = _ := by
      symm
      apply Finset.sum_subset
      · intro k hk
        change k ∈ (lift a).coeff.support at hk
        change k ∈ a.coeff.support
        rw [Finsupp.mem_support_iff] at hk ⊢
        change lift a k ≠ 0 at hk
        change a k ≠ 0
        exact fun h => hk (by simp [h])
      · intro k _ hk
        change k ∉ (lift a).coeff.support at hk
        have hz := Finsupp.notMem_support_iff.1 hk
        change lift a k = 0 at hz
        simp [hz]

/-- A real exact accumulator represented by two signed numerator limbs over a
common denominator. -/
def decodeLimbs (a b d : ℤ) : Radical :=
  ⟨(a : ℚ) / (d : ℚ), (b : ℚ) / (d : ℚ)⟩

theorem realRadical_decodeLimbs (a b d : ℤ) :
    realRadical (decodeLimbs a b d) = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ) := by
  simp [decodeLimbs]
  ring

end
end ExactSpectrum
end Navier.FreeSurfaceResponseCurl.GraphFlux
