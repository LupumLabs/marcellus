import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormComplex
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect

/-! # The vertical resultant over a coefficient domain

Passing to the fraction field preserves squarefreeness. A proposed
repeated factor, after clearing denominators, must already divide a
nonzero scalar. In characteristic zero this gives a nonzero resultant
with the vertical derivative, without assuming a monic leading term.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFraction

open Polynomial IsLocalization
open scoped nonZeroDivisors

set_option autoImplicit false
noncomputable section

variable {A : Type} [CommRing A] [IsDomain A] [DecompositionMonoid A[X]] {p : A[X]}

theorem fraction (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (h : Squarefree p) :
    Squarefree (p.map (algebraMap A K)) := by
  rintro u ⟨v,eq⟩
  obtain ⟨a,ha,ea⟩ := integerNormalization_spec A⁰ u
  obtain ⟨b,hb,eb⟩ := integerNormalization_spec A⁰ v
  rw [Algebra.smul_def,algebraMap_apply] at ea eb
  rw [mem_nonZeroDivisors_iff_ne_zero] at ha hb
  let φ := algebraMap A K
  have inj := IsFractionRing.injective A K
  have dvd : integerNormalization A⁰ u ∣ C (a*a*b) := by
    apply h.dvd_of_squarefree_of_mul_dvd_mul_right
    refine ⟨integerNormalization A⁰ v,?_⟩
    apply Polynomial.map_injective (algebraMap A K) inj
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,eq,ea,eb,map_C]
    simp only [_root_.map_mul]
    ring
  have lift : (integerNormalization A⁰ u).map φ ∣ (C (a*a*b)).map φ :=
    map_dvd (Polynomial.mapRingHom φ) dvd
  have unit : IsUnit ((C (a*a*b)).map φ) := by
    rw [map_C,isUnit_C,isUnit_iff_ne_zero]
    exact fun zero => mul_ne_zero (mul_ne_zero ha ha) hb (inj (zero.trans (map_zero φ).symm))
  have d : u ∣ (integerNormalization A⁰ u).map φ :=
    ⟨_,ea.trans (mul_comm _ _)⟩
  exact isUnit_of_dvd_unit (d.trans lift) unit

variable [CharZero A]

def disc (p : A[X]) : A := p.resultant (derivative p)

theorem nonzero (h : Squarefree p) : disc p ≠ 0 := by
  let K := FractionRing A
  let φ := algebraMap A K
  have inj : Function.Injective φ := IsFractionRing.injective A K
  have sep : (p.map φ).Separable :=
    PerfectField.separable_iff_squarefree.mpr (fraction K h)
  have ne := resultant_ne_zero (p.map φ) _ sep
  rw [derivative_map,natDegree_map_eq_of_injective inj,
    natDegree_map_eq_of_injective inj,resultant_map_map] at ne
  exact fun z => ne ((congrArg φ z).trans (map_zero φ))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFraction
