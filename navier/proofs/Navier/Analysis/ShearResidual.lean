import Navier.Analysis.ShearJetTransfer
import Navier.Analysis.ShearResidualCenter
import Navier.Analysis.ShearResidualTesting
import Navier.Analysis.ShearLocalRise

/-!
#. Residual comparison at observable amplitude

The smooth comparison path need not be admissible. The endpoint estimate
in `compare` can be supplied by `ResidualTesting.compare` for each weak
competitor, with the signed primal residual already in the center.
Only the lower witness is required to start at the trial datum.
-/

namespace Navier.Shear.Nonlinear

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Set (ℝ → H)} {C : H → ℂ} {t T ε : ℝ}

/-- Common trial data before estimating the comparison. Z is the squared tangent norm. -/
structure ResidualTrial (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ) where
  h : H
  a : ℝ
  μ : ℝ
  D : ℝ
  Z : ℝ
  tail : ℝ
  unit : ‖h‖ = 1
  radial : 4 / 5 ≤ μ
  gain : a ∈ Icc (0 : ℝ) 2
  frozen : |D| ≤ 10
  tangent : Z ∈ Icc (0 : ℝ) 4
  selfInteraction : |tail| ≤ 27
  linear : a^2 = G t
  cubic : 2 * a * (D + a / 2 * Z) = quartic t
  align : ∀ v ∈ S, ∃ u ∈ S, ‖C (v t)‖ = (C (u t)).re
  witness : ∃ v ∈ S, v 0 = ε • h

structure ResidualSlab (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ)
    (caps : ResidualCaps := scalarCaps) extends ResidualTrial S C ε t where
  compare : ∀ v ∈ S, ∃ k, v 0 = ε • k ∧ ‖k‖ ≤ 1 ∧
    |(C (v t)).re - residualCenter ε a D Z tail - ⟪μ • h, ε • k - ε • h⟫_ℝ| ≤
      caps.quadratic * ε^2 * ‖k - h‖^2 + caps.directional * ε^3 * ‖k - h‖ + caps.constant * ε^5

def solenoidalCaps : ResidualCaps := ⟨155, 125, 825⟩

/-- Pay for the lower witness, absorb the directional defect for every
competitor, then square the common amplitude enclosure. -/
private structure Allowance (caps : ResidualCaps) (ε A D : ℝ) : Prop where
  nonneg : 0 ≤ A
  lower : 107 + caps.constant ≤ A
  upper : ∀ d : ℝ, caps.quadratic * ε * d^2 + caps.directional * ε^2 * d +
    (87 + caps.constant) * ε^4 ≤ 2/5 * d^2 + A * ε^4
  square : 14^2 + A * (2 * (2 + ε^2 * 14) + ε^4 * A) ≤ D

private theorem scalar_allowance (he : ε ∈ Ioc (0 : ℝ) (11/10000)) :
    Allowance scalarCaps ε 60000 241000 where
  nonneg := by norm_num
  lower := by norm_num [scalarCaps]
  upper d := by
    simp only [scalarCaps]
    linarith only [mul_le_mul_of_nonneg_right he.2 (sq_nonneg d),
      sq_nonneg (d - 700 * ε^2), sq_nonneg (ε^2), sq_nonneg d]
  square := by
    linarith only [pow_le_pow_left₀ he.1.le he.2 2, pow_le_pow_left₀ he.1.le he.2 4]

private theorem solenoidal_allowance (he : ε ∈ Ioc (0 : ℝ) (1/625)) :
    Allowance solenoidalCaps ε 27000 109000 where
  nonneg := by norm_num
  lower := by norm_num [solenoidalCaps]
  upper d := by
    simp only [solenoidalCaps]
    linarith only [mul_le_mul_of_nonneg_right he.2 (sq_nonneg d),
      sq_nonneg (d - 1250/3 * ε^2), sq_nonneg (ε^2), sq_nonneg d]
  square := by
    linarith only [pow_le_pow_left₀ he.1.le he.2 2, pow_le_pow_left₀ he.1.le he.2 4]

variable {caps : ResidualCaps} {A D : ℝ}

namespace ResidualSlab

variable (s : ResidualSlab S C ε t caps)

def beta := s.D + s.a / 2 * s.Z

private theorem beta_bound : |s.beta| ≤ 14 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (div_nonneg s.gain.1 (by norm_num)) s.tangent.1)]
  linarith only [s.frozen, mul_le_mul s.gain.2 s.tangent.2 s.tangent.1 (by norm_num)]

private theorem amplitude_of (ep : 0 < ε) (budget : Allowance caps ε A D) :
    (∀ v ∈ S, ‖C (v t)‖ ≤ ε * s.a + ε^3 * s.beta + A * ε^5) ∧
    ∃ v ∈ S, ε * s.a + ε^3 * s.beta - A * ε^5 ≤ ‖C (v t)‖ := by
  have mp : 0 < s.μ := by linarith [s.radial]
  have center := residualCenter_bounds ep.le s.gain s.frozen s.tangent s.selfInteraction
  unfold beta
  constructor
  · intro v hv
    obtain ⟨u, hu, phase⟩ := s.align v hv
    obtain ⟨k, _, ball, err⟩ := s.compare u hu
    rw [phase]
    rw [radial_deficit s.unit] at err
    have slack := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ball (n := 2))
    linarith only [center.2, (abs_le.mp err).2, mul_nonneg (mul_pos ep mp).le slack,
      mul_le_mul_of_nonneg_right s.radial (show 0 ≤ ε * ‖k - s.h‖^2 by positivity),
      mul_le_mul_of_nonneg_left (budget.upper ‖k - s.h‖) ep.le]
  · obtain ⟨v, hv, init⟩ := s.witness
    obtain ⟨k, hk, _, err⟩ := s.compare v hv
    have eq := smul_right_injective H ep.ne' (hk.symm.trans init)
    rw [eq, sub_self, inner_zero_right, sub_self, norm_zero] at err
    have lo := mul_le_mul_of_nonneg_right budget.lower (pow_pos ep 5).le
    exact ⟨v, hv, le_trans (by linarith only [center.1, (abs_le.mp err).1, lo])
      (Complex.re_le_norm _)⟩

include s in
private theorem energy_of (ep : 0 < ε) (budget : Allowance caps ε A D) :
    |sSup (energies S C t) - ε^2 * G t - ε^4 * quartic t| ≤ D * ε^6 := by
  have b := s.beta_bound
  have amp : |s.a + ε^2 * s.beta| ≤ 2 + ε^2 * 14 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg s.gain.1, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    gcongr
    exact s.gain.2
  rw [← s.linear, ← s.cubic]
  refine (energy_of_cubic ep (s.amplitude_of ep budget)).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ budget.square) (by positivity))
  have := budget.nonneg
  rw [← sq_abs s.beta]
  gcongr

theorem amplitude (s : ResidualSlab S C ε t) (he : ε ∈ Ioc (0 : ℝ) (11 / 10000)) :
    (∀ v ∈ S, ‖C (v t)‖ ≤ ε * s.a + ε^3 * s.beta + 60000 * ε^5) ∧
    ∃ v ∈ S, ε * s.a + ε^3 * s.beta - 60000 * ε^5 ≤ ‖C (v t)‖ :=
  s.amplitude_of he.1 (scalar_allowance he)

theorem energy (s : ResidualSlab S C ε t) (he : ε ∈ Ioc (0 : ℝ) (11 / 10000)) :
    |sSup (energies S C t) - ε^2 * G t - ε^4 * quartic t| ≤ 241000 * ε^6 :=
  s.energy_of he.1 (scalar_allowance he)

end ResidualSlab

def ResidualCover (S : Set (ℝ → H)) (C : H → ℂ) (ε : ℝ)
    (caps : ResidualCaps := scalarCaps) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, Nonempty (ResidualSlab S C ε t caps)

/-- Reserve one tenth of the time gap to absorb the linear rise. -/
private theorem LinearPeak.optimized_of (p : LinearPeak T)
    (he : ε ∈ Ioc (0 : ℝ) (1/625)) (cover : ResidualCover S C ε caps)
    (loss : quartic T ≤ -0.30954) (budget : Allowance caps ε A D) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) ≤
      ε^2 * G T - ε^4 * (0.30954 - (D + 40) * ε^2) := by
  refine csSup_le ⟨_, mem_image_of_mem _ p.mem⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s⟩ := cover t ht
  have fixed := (abs_le.mp (s.energy_of he.1 budget)).2
  have gap : G t + 1/4 * |t - T|^2 ≤ G T := by
    linarith only [p.gap t ht, mul_le_mul_of_nonneg_right quarter_lt_gap.le (sq_nonneg |t - T|)]
  have small := pow_le_pow_left₀ he.1.le he.2 2
  have scale := mul_le_mul_of_nonneg_left gap (sq_nonneg ε)
  have fourth : 0 ≤ ε^4 := by positivity
  by_cases near : |t - T| ≤ 1 / 40
  · have absorb : 52000 * ε^2 ≤ 3/20 := by linarith only [small]
    linarith only [fixed, scale, mul_le_mul_of_nonneg_left (p.wide_rise ht near) fourth,
      mul_le_mul_of_nonneg_left loss fourth,
      mul_le_mul_of_nonneg_right absorb (sq_nonneg (ε * |t - T|)),
      sq_nonneg (ε * |t - T| - 20 * ε^3)]
  · have coarse : quartic t ≤ 56 := by
      rw [← s.cubic]
      have b : s.D + s.a / 2 * s.Z ≤ 14 := (abs_le.mp s.beta_bound).2
      exact (mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num) s.gain.1)).trans
        (by linarith only [s.gain.2])
    have far := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/40) (le_of_not_ge near) 2
    linarith only [fixed, scale, mul_le_mul_of_nonneg_left coarse fourth,
      mul_le_mul_of_nonneg_left far (sq_nonneg ε), mul_le_mul_of_nonneg_left small (sq_nonneg ε),
      sq_nonneg ε, show 0 ≤ ε^6 by positivity]

theorem LinearPeak.residual_upper (p : LinearPeak T)
    (he : ε ∈ Ioc (0 : ℝ) (11 / 10000)) (cover : ResidualCover S C ε)
    (loss : quartic T ≤ -0.30954) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) ≤
      ε^2 * G T - ε^4 * (0.30954 - 241200 * ε^2) := by
  have h := p.optimized_of ⟨he.1, by linarith only [he.2]⟩ cover loss (scalar_allowance he)
  linarith only [h, show 0 ≤ ε^6 by positivity]

theorem LinearPeak.solenoidal_upper (p : LinearPeak T)
    (he : ε ∈ Ioc (0 : ℝ) (1/625)) (cover : ResidualCover S C ε solenoidalCaps)
    (loss : quartic T ≤ -0.30954) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) ≤
      ε^2 * G T - ε^4 * (0.30954 - 109040 * ε^2) := by
  simpa only [show (109000 : ℝ) + 40 = 109040 by norm_num] using
    p.optimized_of he cover loss (solenoidal_allowance he)

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.ResidualSlab.amplitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualSlab.amplitude

/-- info: 'Navier.Shear.Nonlinear.ResidualSlab.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualSlab.energy

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.residual_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.residual_upper

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.solenoidal_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.solenoidal_upper
