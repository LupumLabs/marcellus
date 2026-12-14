import Navier.Stokes3Analytic.EnergyBasis
import Navier.Stokes3Analytic.Reference.Supplier

/-! Exact initial velocity for the primary sharp-patch fixture. -/

namespace Navier.Stokes3Analytic.Reference.PrimarySeeds

open Bilinear FinitePath Lattice Supplier

/-- The ordered phases of the three original sine velocities, in turns. -/
def turns : Fin 3 → ℚ := ![1 / 7, 2 / 9, 3 / 11]

/-- One row per seed frequency column, in metres per second. -/
def amplitudes : Fin 3 → Fin 3 → ℚ :=
  ![![1 / 10, -3 / 10, 1 / 4], ![1 / 20, 9 / 40, 1 / 8], ![1 / 25, -3 / 50, 1 / 10]]

noncomputable def velocity : Coeff := initialField fixtureK turns amplitudes

theorem velocity_onCarrier : OnCarrier (carrier fixtureK 1) velocity :=
  initialField_onCarrier le_rfl fixtureK turns amplitudes

theorem velocity_real : IsReal velocity := by
  classical
  intro l i
  simp only [velocity, initialField_apply, map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [pairScalar, map_add, neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> simp only [map_zero, starRingEnd_self_apply, zero_add, add_zero]
  ring

private theorem transverse (j : Fin 3) :
    ∑ i, (EnergyBasis.wave EnergyBasis.fixtureScale (frequency fixtureK (unit j)) i : ℚ) *
      amplitudes j i = 0 := by
  rw [frequency_unit]
  rw [Fin.sum_univ_three]
  fin_cases j
  · change 15 * (1 / 10 : ℚ) + 10 * (-3 / 10) + 6 * (1 / 4) = 0
    norm_num
  · change 15 * (1 / 20 : ℚ) + (-10) * (9 / 40) + 12 * (1 / 8) = 0
    norm_num
  · change 30 * (1 / 25 : ℚ) + 10 * (-3 / 50) + (-6) * (1 / 10) = 0
    norm_num

theorem velocity_solenoidal : Solenoidal fixtureLengths velocity := by
  classical
  intro l
  simp only [velocity, initialField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  let a := sineAmplitude turns (unit j) fun i => ((amplitudes j i / 2 : ℚ) : ℝ)
  have d : ∑ i, ((kappa fixtureLengths (frequency fixtureK (unit j)) i : ℝ) : ℂ) * a i = 0 := by
    let w := EnergyBasis.wave EnergyBasis.fixtureScale (frequency fixtureK (unit j))
    have z : ∑ i, (w i : ℂ) * (amplitudes j i : ℂ) = 0 := by
      exact_mod_cast transverse j
    have halves : ∑ i, (w i : ℂ) * (((amplitudes j i / 2 : ℚ) : ℝ) : ℂ) = 0 := by
      push_cast
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      rw [z, zero_div]
    calc
      _ = ((Real.pi / (15 : ℕ) : ℝ) : ℂ) *
          (-Complex.I * Residual.phase (fun i => (turns i : ℝ)) (unit j)) *
          ∑ i, (w i : ℂ) * (((amplitudes j i / 2 : ℚ) : ℝ) : ℂ) := by
        simp only [EnergyBasis.fixture_kappa, Complex.ofReal_mul, Complex.ofReal_intCast,
          a, sineAmplitude, Finset.mul_sum, w]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [halves, mul_zero]
  change ∑ i, (kappa fixtureLengths l i : ℂ) * pairScalar fixtureK (unit j) a l i = 0
  simp only [pairScalar, mul_add, Finset.sum_add_distrib]
  have pos : ∑ i, (kappa fixtureLengths l i : ℂ) *
      (if l = frequency fixtureK (unit j) then a i else 0) = 0 := by
    by_cases h : l = frequency fixtureK (unit j)
    · subst l
      simpa using d
    · simp [h]
  have neg : ∑ i, (kappa fixtureLengths l i : ℂ) *
      (if l = -frequency fixtureK (unit j) then starRingEnd ℂ (a i) else 0) = 0 := by
    by_cases h : l = -frequency fixtureK (unit j)
    · subst l
      have reflected := congrArg (starRingEnd ℂ) d
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at reflected
      simpa only [if_pos rfl, if_true, kappa_neg, PiLp.neg_apply, Complex.ofReal_neg, neg_mul,
        Finset.sum_neg_distrib, neg_eq_zero] using reflected
    · simp [h]
  rw [pos, neg, add_zero]

end Navier.Stokes3Analytic.Reference.PrimarySeeds

/-- info: 'Navier.Stokes3Analytic.Reference.PrimarySeeds.velocity_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrimarySeeds.velocity_solenoidal
