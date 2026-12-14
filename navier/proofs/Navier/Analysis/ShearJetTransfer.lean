import Navier.Analysis.ShearJetBounds
import Navier.Analysis.ShearNonlinear

/-!
# From finite trial paths to the unrestricted energy supremum

For one terminal time, test every competitor but require existence
only at the normalized tangent input. Neither an exact stationary
reference nor an analytic extension of the nonlinear flow is needed.
-/

namespace Navier.Shear.Nonlinear

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Set (ℝ → H)} {C : H → ℂ} {t ε : ℝ}

private theorem square_error {x A B : ℝ} (h : |x - A| ≤ B) :
    |x^2 - A^2| ≤ B * (2 * |A| + B) := by
  rw [sq_sub_sq, abs_mul, mul_comm |x + A|]
  have pos := (abs_nonneg _).trans h
  refine mul_le_mul h ?_ (abs_nonneg _) pos
  have aux := abs_add_le (x - A) A
  rw [sub_add_cancel] at aux
  linarith only [abs_add_le x A, aux, h]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The lower witness need not have real output. The upper estimate
does need to control its phase along with every other competitor. -/
theorem energy_of_amplitude {A B : ℝ}
    (upper : ∀ v ∈ S, ‖C (v t)‖ ≤ A + B)
    (lower : ∃ v ∈ S, A - B ≤ ‖C (v t)‖) :
    |sSup (energies S C t) - A^2| ≤ B * (2 * |A| + B) := by
  obtain ⟨v, hv, lo⟩ := lower
  have hi := upper v hv
  have err := square_error (abs_le.mpr (show -B ≤ ‖C (v t)‖ - A ∧ ‖C (v t)‖ - A ≤ B by
    constructor <;> linarith))
  have witness : ‖C (v t)‖^2 ∈ energies S C t := ⟨v, hv, rfl⟩
  have top : (A + B)^2 ∈ upperBounds (energies S C t) := by
    rintro _ ⟨u, hu, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (upper u hu) 2
  refine abs_le.mpr ⟨(abs_le.mp err).1.trans (sub_le_sub ?_ le_rfl), ?_⟩
  · exact le_csSup ⟨_, top⟩ witness
  · have b : 0 ≤ B := by linarith
    have h : |A + B - A| ≤ B := by rw [add_sub_cancel_left, abs_of_nonneg b]
    exact (sub_le_sub (csSup_le ⟨_, witness⟩ top) le_rfl).trans (abs_le.mp (square_error h)).2

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Squaring a cubic amplitude enclosure retains a sixth-order energy error. -/
theorem energy_of_cubic {a β R : ℝ} (hε : 0 < ε)
    (bound : (∀ v ∈ S, ‖C (v t)‖ ≤ ε * a + ε^3 * β + R * ε^5) ∧
      ∃ v ∈ S, ε * a + ε^3 * β - R * ε^5 ≤ ‖C (v t)‖) :
    |sSup (energies S C t) - ε^2 * a^2 - ε^4 * (2 * a * β)| ≤
      (β^2 + R * (2 * |a + ε^2 * β| + ε^4 * R)) * ε^6 := by
  obtain ⟨upper, lower⟩ := bound
  have b := energy_of_amplitude upper lower
  rw [show ε * a + ε^3 * β = ε * (a + ε^2 * β) by ring,
    abs_mul, abs_of_pos hε] at b
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp b).1, (abs_le.mp b).2, sq_nonneg (ε^3 * β)]

/-- One set of finite coefficients for a fixed terminal time.
The true witness starts at the normalized input, while the expansion
is centered at the generally infeasible unnormalized input. -/
structure JetSlab (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ) where
  f : ℝ → H
  g : ℝ → H
  ψ : ℝ → H
  a : ℝ
  frozen : ℝ
  growth : ℝ
  residual : ℝ
  size : ℝ
  positive : 0 < a
  unit : ‖f 0‖ = 1
  tangent : ⟪f 0, g 0⟫_ℝ = 0
  radial : ψ 0 = a • (f 0 + ε • g 0)
  terminal : ∀ x, ⟪ψ t, x⟫_ℝ = (C x).re
  align : ∀ v ∈ S, ∃ u ∈ S, ‖C (v t)‖ = ⟪ψ t, u t⟫_ℝ
  compare : ∀ v ∈ S, ∃ k : H, ‖k‖ ≤ 1 ∧
    JetComparison v f g ψ t ε growth residual size frozen k (f 0) (g 0)
  witness : ∃ v ∈ S, v 0 = ε • jetInput (f 0) (g 0) ε

namespace JetSlab

variable (j : JetSlab S C ε t)

def beta := jetBeta j.a j.frozen (j.g 0)
def allowance := jetError j.a j.growth j.residual j.size ‖j.g 0‖

def energyCost :=
  j.beta^2 + j.allowance * (2 * |j.a + ε^2 * j.beta| + ε^4 * j.allowance)

theorem amplitude (hε : ε ∈ Ioc (0 : ℝ) 1)
    (small : 16 * j.size * j.growth^2 * ε ≤ j.a) :
    let A := ε * j.a + ε^3 * j.beta
    let B := j.allowance * ε^5
    (∀ v ∈ S, ‖C (v t)‖ ≤ A + B) ∧ ∃ v ∈ S, A - B ≤ ‖C (v t)‖ := by
  have ep := Ioc_subset_Icc_self hε
  constructor
  · intro v hv
    obtain ⟨u, hu, phase⟩ := j.align v hv
    obtain ⟨k, hk, comp⟩ := j.compare u hu
    rw [phase]
    exact comp.upper ep j.positive small j.unit j.tangent j.radial hk
  · obtain ⟨v, hv, init⟩ := j.witness
    obtain ⟨k, _, comp⟩ := j.compare v hv
    have eq : k = jetInput (j.f 0) (j.g 0) ε :=
      smul_right_injective H hε.1.ne' (comp.initial.symm.trans init)
    subst k
    refine ⟨v, hv, (comp.lower ep j.positive small j.unit j.tangent j.radial).trans ?_⟩
    rw [j.terminal]
    exact Complex.re_le_norm _

theorem energy (hε : ε ∈ Ioc (0 : ℝ) 1)
    (small : 16 * j.size * j.growth^2 * ε ≤ j.a) :
    |sSup (energies S C t) - ε^2 * j.a^2 - ε^4 * (2 * j.a * j.beta)| ≤
      j.energyCost * ε^6 := by
  exact energy_of_cubic hε.1 (j.amplitude hε small)

end JetSlab

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.JetSlab.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetSlab.energy
