import Navier.FreeSurface.ResidualMoment
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime

/-! Rational, spatial L2 and affine-time denotation of successful source sums. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualMoment

namespace Navier.FreeSurface.ResidualMomentIntegral

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

def momentDenominator (dA dB : Denominator) : Denominator :=
  ⟨momentLcm * dA.val * dB.val,
    Nat.mul_pos (Nat.mul_pos (by decide) dA.property) dB.property⟩

def timeDenominator (dA dB : Denominator) : Denominator :=
  ⟨6 * (momentDenominator dA dB).val, Nat.mul_pos (by decide) (momentDenominator dA dB).property⟩

theorem moment_finset_sum (s : Finset Nat) (f : Nat → Polynomial ℚ) :
    Navier.Semantics.FreeSurfacePolynomial.moment (∑ i ∈ s, f i) =
      ∑ i ∈ s, Navier.Semantics.FreeSurfacePolynomial.moment (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Navier.Semantics.FreeSurfacePolynomialDenotation.moment_zero]
  | @insert i s outside induction =>
    simp only [Finset.sum_insert outside, Navier.Semantics.FreeSurfacePolynomial.moment_add, induction]

theorem rational_moment_expansion (a b : Stored) (dA dB : Denominator) :
    Navier.Semantics.FreeSurfacePolynomial.moment (rational a dA * rational b dB) =
      ∑ first ∈ Finset.range 12, ∑ second ∈ Finset.range 12,
        ((coefficient a first : ℚ) / dA.val) * ((coefficient b second : ℚ) / dB.val) /
          (first + second + 1 : ℚ) := by
  simp only [rational, rationalNumerator, Finset.sum_mul, Finset.mul_sum, moment_finset_sum,
    Polynomial.monomial_mul_monomial, Navier.Semantics.FreeSurfacePolynomialDenotation.moment_monomial,
    Nat.cast_add]
  rw [Finset.sum_comm]

theorem rational_moment_factor (a b : Int) (dA dB : Denominator) (first second : Nat)
    (first_bound : first < 12) (second_bound : second < 12) :
    ((a * b * (momentLcm / (first + second + 1) : Nat) : Int) : ℚ) /
        (momentDenominator dA dB).val =
      ((a : ℚ) / dA.val) * ((b : ℚ) / dB.val) / (first + second + 1 : ℚ) := by
  have factor := moment_lcm_divisible (first + second + 1) (by omega) (by omega)
  have factor_rat : ((momentLcm / (first + second + 1) : Nat) : ℚ) *
      (first + second + 1 : ℚ) = momentLcm := by exact_mod_cast factor
  have a_ne : (dA.val : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dA.property
  have b_ne : (dB.val : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dB.property
  have index_ne : (first + second + 1 : ℚ) ≠ 0 := by positivity
  have lcm_ne : (momentLcm : ℚ) ≠ 0 := by norm_num [momentLcm]
  simp only [momentDenominator, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp
  linear_combination (a : ℚ) * (b : ℚ) * factor_rat

theorem moment_numerator_rational (a b : Stored) (dA dB : Denominator) :
    (momentNumerator a b : ℚ) / (momentDenominator dA dB).val =
      Navier.Semantics.FreeSurfacePolynomial.moment (rational a dA * rational b dB) := by
  rw [rational_moment_expansion]
  simp only [momentNumerator, momentRow, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro first first_mem
  apply Finset.sum_congr rfl
  intro second second_mem
  exact rational_moment_factor _ _ dA dB first second
    (Finset.mem_range.mp first_mem) (Finset.mem_range.mp second_mem)

theorem moment_pair_rational_success (a b : Stored) (out : Signed) (dA dB : Denominator)
    (actual : free_surface.residual.moment_pair a b = ok (.Ok out)) :
    (signedValue out : ℚ) / (momentDenominator dA dB).val =
      Navier.Semantics.FreeSurfacePolynomial.moment (rational a dA * rational b dB) := by
  rw [(moment_pair_success a b out actual).2]
  exact moment_numerator_rational a b dA dB

theorem moment_pair_inner_success (a b : Stored) (out : Signed) (dA dB : Denominator)
    (actual : free_surface.residual.moment_pair a b = ok (.Ok out)) :
    inner ℝ (Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational a dA))
      (Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational b dB)) =
        (((signedValue out : ℚ) / (momentDenominator dA dB).val : ℚ) : ℝ) := by
  rw [Navier.Semantics.FreeSurfacePolynomialDenotation.rational_inner,
    moment_pair_rational_success a b out dA dB actual]

def phasePolynomials (a : PhaseArray) (d : Denominator) : Fin 2 → Polynomial ℚ :=
  fun phase => rational (arrayEntry a phase) d

def phasePairRat (a b : PhaseArray) (dA dB : Denominator) : ℚ :=
  Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.pairRat
    (phasePolynomials a dA) (phasePolynomials b dB)

def normalizedTime (a0 a1 b0 b1 : PhaseArray) (dA dB : Denominator) : ℚ :=
  phasePairRat a0 b0 dA dB + (phasePairRat a0 b1 dA dB + phasePairRat a1 b0 dA dB) / 2 +
    phasePairRat a1 b1 dA dB / 3

theorem phase_term_rational (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2) (dA dB : Denominator) :
    (phaseTerm a0 a1 b0 b1 phase.val : ℚ) / (timeDenominator dA dB).val =
      Navier.Semantics.FreeSurfacePolynomial.moment
        (rational (arrayEntry a0 phase) dA * rational (arrayEntry b0 phase) dB) +
      (Navier.Semantics.FreeSurfacePolynomial.moment
        (rational (arrayEntry a0 phase) dA * rational (arrayEntry b1 phase) dB) +
      Navier.Semantics.FreeSurfacePolynomial.moment
        (rational (arrayEntry a1 phase) dA * rational (arrayEntry b0 phase) dB)) / 2 +
      Navier.Semantics.FreeSurfacePolynomial.moment
        (rational (arrayEntry a1 phase) dA * rational (arrayEntry b1 phase) dB) / 3 := by
  rcases phase with ⟨phase, inside⟩
  simp only [phaseTerm, dif_pos inside]
  simp [phasePair, phaseLeft, phaseRight]
  rw [← moment_numerator_rational, ← moment_numerator_rational,
    ← moment_numerator_rational, ← moment_numerator_rational]
  simp only [timeDenominator, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem time_numerator_rational (a0 a1 b0 b1 : PhaseArray) (dA dB : Denominator) :
    (timeNumerator a0 a1 b0 b1 : ℚ) / (timeDenominator dA dB).val =
      normalizedTime a0 a1 b0 b1 dA dB := by
  simp only [timeNumerator, Int.cast_sum, Finset.sum_div]
  have sum_eq : (∑ i ∈ Finset.range 2,
      (phaseTerm a0 a1 b0 b1 i : ℚ) / (timeDenominator dA dB).val) =
      ∑ phase : Fin 2, (phaseTerm a0 a1 b0 b1 phase.val : ℚ) / (timeDenominator dA dB).val :=
    (Fin.sum_univ_eq_sum_range _ 2).symm
  rw [sum_eq]
  simp only [phase_term_rational, normalizedTime, phasePairRat,
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.pairRat, phasePolynomials,
    Finset.sum_add_distrib, Finset.sum_div, add_div]

theorem time_pair_rational_success (a0 a1 b0 b1 : PhaseArray) (out : Signed) (dA dB : Denominator)
    (actual : free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out)) :
    (signedValue out : ℚ) / (timeDenominator dA dB).val = normalizedTime a0 a1 b0 b1 dA dB := by
  rw [(time_pair_success a0 a1 b0 b1 out actual).2]
  exact time_numerator_rational a0 a1 b0 b1 dA dB

def phaseL2 (a : PhaseArray) (d : Denominator) :=
  Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational (phasePolynomials a d)

theorem phase_inner (a b : PhaseArray) (dA dB : Denominator) :
    inner ℝ (phaseL2 a dA) (phaseL2 b dB) = (phasePairRat a b dA dB : ℝ) :=
  Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational_pair _ _

theorem time_pair_integral_success (a0 a1 b0 b1 : PhaseArray) (out : Signed)
    (dA dB : Denominator) (start : ℝ)
    (actual : free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out)) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      inner ℝ
        (phaseL2 a0 dA + ((t - start) / Navier.Semantics.FreeSurfaceCellCertificate.step) • phaseL2 a1 dA)
        (phaseL2 b0 dB + ((t - start) / Navier.Semantics.FreeSurfaceCellCertificate.step) • phaseL2 b1 dB)) =
      Navier.Semantics.FreeSurfaceCellCertificate.step *
        (((signedValue out : ℚ) / (timeDenominator dA dB).val : ℚ) : ℝ) := by
  rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.pair_integral]
  simp only [Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.pairIntegral, phase_inner,
    time_pair_rational_success a0 a1 b0 b1 out dA dB actual, normalizedTime,
    Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]

end
end Navier.FreeSurface.ResidualMomentIntegral
