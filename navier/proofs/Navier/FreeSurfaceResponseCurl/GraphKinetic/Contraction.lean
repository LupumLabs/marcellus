import Navier.FreeSurfaceResponseCurl.GraphFlux.ReportWords

/-! The signed DC contraction performed by the native kinetic report. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.Semantics.FreeSurfaceHorizontalRealization (Wavevector)
open GraphFlux (CoefficientNumerators ExactSpectrum GaussianRadical IntegerSpectrum Radical)
open GraphFlux.ExactSpectrum (decodeLimbs)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The two real limbs of a Gaussian radical product. The imaginary limbs
of each factor enter with the signs of complex multiplication. -/
def productNumerators (x y : CoefficientNumerators) : ℤ × ℤ :=
  let ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  let ⟨⟨e, f⟩, ⟨g, h⟩⟩ := y
  (a * e - b * f + 2 * (c * g - d * h), a * g - b * h + c * e - d * f)

/-- Native iteration takes every stored signed wave of the first spectrum
and looks up its opposite in the second. This also pairs DC with DC. -/
def oppositeNumerators (x y : IntegerSpectrum) : ℤ × ℤ :=
  ∑ k ∈ x.coefficients.support, productNumerators (x.coefficients k) (y.coefficients (-k))

def oppositeMean (x y : IntegerSpectrum) : Radical :=
  let n := oppositeNumerators x y
  decodeLimbs n.1 n.2 (x.denominator * y.denominator)

def realPart : GaussianRadical →+ Radical where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def decodePair (denominator : ℤ) : (ℤ × ℤ) →+ Radical where
  toFun n := decodeLimbs n.1 n.2 denominator
  map_zero' := by apply QuadraticAlgebra.ext <;> simp [decodeLimbs]
  map_add' a b := by
    apply QuadraticAlgebra.ext <;>
      simp [decodeLimbs, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_div]

private theorem decode_productNumerators (x y : IntegerSpectrum) (k : Wavevector) :
    decodePair (x.denominator * y.denominator)
      (productNumerators (x.coefficients k) (y.coefficients (-k))) =
        ((x.coefficient k) * (y.coefficient (-k))).re := by
  have dx : (x.denominator : ℚ) ≠ 0 := by exact_mod_cast x.denominator_pos.ne'
  have dy : (y.denominator : ℚ) ≠ 0 := by exact_mod_cast y.denominator_pos.ne'
  generalize hx : x.coefficients k = A
  generalize hy : y.coefficients (-k) = B
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := A
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := B
  apply QuadraticAlgebra.ext <;>
    simp [decodePair, productNumerators, IntegerSpectrum.coefficient, hx, hy, decodeLimbs,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;>
    field_simp [dx, dy] <;> ring

private theorem coefficient_agrees (a : IntegerSpectrum) {x : ExactSpectrum}
    (checked : a.Matches x) (k : Wavevector) : a.coefficient k = x k := by
  classical
  by_cases hk : k ∈ a.coefficients.support ∪ x.support
  · exact checked k hk
  · rw [Finset.mem_union, not_or] at hk
    simp [IntegerSpectrum.coefficient, Finsupp.notMem_support_iff.1 hk.1,
      Finsupp.notMem_support_iff.1 hk.2, decodeLimbs]
    rfl

/-- Coefficient-wise checks of both operands suffice to certify the exact
real zero coefficient of their convolution. -/
theorem oppositeMean_eq (a b : IntegerSpectrum) {x y : ExactSpectrum}
    (left : a.Matches x) (right : b.Matches y) :
    oppositeMean a b = ((x * y) 0).re := by
  classical
  have subset : x.support ⊆ a.coefficients.support := by
    intro k hx
    by_contra hk
    apply (Finsupp.mem_support_iff.1 hx)
    rw [← coefficient_agrees a left k]
    simp [IntegerSpectrum.coefficient, Finsupp.notMem_support_iff.1 hk, decodeLimbs]
    rfl
  change decodePair (a.denominator * b.denominator) (oppositeNumerators a b) = _
  rw [oppositeNumerators, map_sum]
  simp_rw [decode_productNumerators, coefficient_agrees a left, coefficient_agrees b right]
  rw [AddMonoidAlgebra.mul_apply_left]
  change _ = realPart (∑ k ∈ x.support, x k * y (-k + 0))
  rw [map_sum]
  simp only [add_zero]
  symm
  apply Finset.sum_subset subset
  intro k _ hk
  rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
