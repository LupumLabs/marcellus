import Max.Remeshing.RemeshingRadialCertificate
import Max.BackwardEuler.NeutralQuadraticEnvelopeDynamics

/-! # Exact planar controls for the radial rule -/

namespace Max.RemeshingRadialCertificate

set_option autoImplicit false

namespace Controls

noncomputable section

abbrev PlanarSector := Sector ℂ

def quarterFeed : ℂ →ₗ[ℝ] ℝ := (1 / 4 : ℝ) • Complex.reLm

@[simp] theorem quarterFeed_apply (u : ℂ) : quarterFeed u = (1 / 4) * u.re := rfl

theorem quarter_reset_admitted : Admitted (1 / 4) (resetAction quarterFeed) := by
  apply Admitted.reset
  intro u
  simp only [quarterFeed_apply, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg u.im]

/-- Anisotropic damping of the two real directions uses the same radial rule. -/
def anisotropy : ℂ →ₗ[ℝ] ℂ where
  toFun u := ⟨u.re / 2, u.im / 3⟩
  map_add' u v := by
    apply Complex.ext <;> simp [add_div]
  map_smul' c u := by
    apply Complex.ext <;> simp <;> ring

theorem anisotropy_coordinates (u : ℂ) : anisotropy u = ⟨u.re / 2, u.im / 3⟩ := rfl

theorem anisotropy_contractive (u : ℂ) : ‖anisotropy u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, anisotropy_coordinates]
  nlinarith [sq_nonneg u.re, sq_nonneg u.im]

theorem anisotropy_admitted (a : ℝ) : Admitted a (transverseAction anisotropy) :=
  Admitted.transverse _ anisotropy_contractive

def neutralTransverse : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mul ℝ ℂ (NeutralQuadraticEnvelope.generator : ℂ)

theorem neutralTransverse_norm (u : ℂ) : ‖neutralTransverse u‖ = ‖u‖ := by
  change ‖(NeutralQuadraticEnvelope.generator : ℂ) * u‖ = _
  rw [Complex.norm_mul, Circle.norm_coe, one_mul]

theorem neutral_turn_admitted (a : ℝ) : Admitted a (transverseAction neutralTransverse) :=
  Admitted.transverse _ (fun u => by rw [neutralTransverse_norm])

theorem neutral_envelope_eq (x : PlanarSector) :
    envelope (1 / 4) x = NeutralQuadraticEnvelope.envelope x := by
  unfold envelope energy NeutralQuadraticEnvelope.envelope NeutralQuadraticEnvelope.energy
  congr 2
  ring

/-- A perturbed rotation retains its isometric horizontal block and fixes the scalar axis. -/
def fedRotation (ε : ℝ) : PlanarSector →ₗ[ℝ] PlanarSector :=
  let horizontal := LinearMap.fst ℝ ℂ ℝ
  (neutralTransverse.comp horizontal).prod
    (LinearMap.snd ℝ ℂ ℝ + ε • (Complex.reLm.comp horizontal))

theorem fedRotation_apply (ε : ℝ) (x : PlanarSector) :
    fedRotation ε x = ((NeutralQuadraticEnvelope.rotate x).1, x.2 + ε * x.1.re) := rfl

theorem fedRotation_axis (ε t : ℝ) : fedRotation ε (0, t) = (0, t) := by
  change (neutralTransverse 0, t + ε * (0 : ℂ).re) = _
  simp

theorem fedRotation_transverse_norm (ε : ℝ) (x : PlanarSector) :
    ‖(fedRotation ε x).1‖ = ‖x.1‖ :=
  neutralTransverse_norm x.1

/-- Every positive vertical feed on the neutral rotation breaks the old gain after one reset. -/
theorem vertical_feed_breaks_gain {ε : ℝ} (positive : 0 < ε) :
    ∃ x : PlanarSector, (17 / 16 : ℝ) * energy x <
      energy (resetAction quarterFeed (fedRotation ε x)) := by
  refine ⟨(⟨3 / 20, -(1 / 5)⟩, 1), ?_⟩
  simp only [fedRotation_apply, NeutralQuadraticEnvelope.rotate_coordinates, resetAction_apply,
    quarterFeed_apply, energy, Complex.sq_norm, Complex.normSq_apply, map_zero, zero_add]
  norm_num
  nlinarith [sq_nonneg ε]

/-- A reset with a nonzero horizontal output and the original unchanged axial block. -/
def leakyReset (ε : ℝ) : PlanarSector →ₗ[ℝ] PlanarSector :=
  let horizontal := LinearMap.fst ℝ ℂ ℝ
  (ε • horizontal).prod (LinearMap.snd ℝ ℂ ℝ + quarterFeed.comp horizontal)

theorem leakyReset_apply (ε : ℝ) (x : PlanarSector) :
    leakyReset ε x = (ε • x.1, x.2 + quarterFeed x.1) := rfl

theorem leakyReset_axis (ε t : ℝ) : leakyReset ε (0, t) = (0, t) := by
  simp [leakyReset_apply]

/-- Any nonzero transverse output coefficient breaks the sharp gain in one reset. -/
theorem transverse_output_breaks_gain {ε : ℝ} (nonzero : ε ≠ 0) :
    ∃ x : PlanarSector, (17 / 16 : ℝ) * energy x < energy (leakyReset ε x) := by
  refine ⟨((↑(1 / 4 : ℝ) : ℂ), 1), ?_⟩
  simp only [energy, leakyReset_apply, quarterFeed_apply, Complex.ofReal_re, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  norm_num
  nlinarith [sq_pos_of_ne_zero nonzero]

end

end Controls

end Max.RemeshingRadialCertificate

/-- info: 'Max.RemeshingRadialCertificate.Controls.anisotropy_admitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Controls.anisotropy_admitted

/-- info: 'Max.RemeshingRadialCertificate.Controls.vertical_feed_breaks_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Controls.vertical_feed_breaks_gain

/-- info: 'Max.RemeshingRadialCertificate.Controls.transverse_output_breaks_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Controls.transverse_output_breaks_gain
