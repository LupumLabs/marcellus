import Navier.DriftBaseWindowPilot.Meaning
import Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute
import Navier.Semantics.DriftRisingRampStage

/-! The original affine assessment as a moment supplier for the drift port cells. -/

namespace Navier.DriftBaseWindowPilot

open Aeneas Aeneas.Std Result
open Set
open NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.affine
open Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute
open Navier.Semantics.DriftDepthMonotone
open Navier.Semantics.DriftShearNative (nativeMoment)
open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.DriftAffineFlux (affineStress)

set_option autoImplicit false

/-- A successful assessment supplies the impulse word on every contained cell of the same slab. -/
theorem port_injected_of_evaluate_affine_moment (p : Point) {n M : ℕ} {node : ℕ → ℝ}
    {Q : ℝ → ℝ} {W U : ℝ → ℝ → ℝ} {w : ℕ → SharpCell}
    (window : AffineBaseStressWords) (impulse : ImpulseUpperWords) (moment : MomentUpperWords)
    (out : AffineMomentAssessment) (actual : evaluate_affine_moment window impulse moment = ok (.Ok out))
    (density : p.1.density = (densityValue window : ℝ))
    (agreement : SmoothStages.MatchesStress p.1.depth n node Q W U
      (affineStress (durationValue window) (stressValue window 0) (stressValue window 1)) p.1.density)
    (origin : node 0 = 0) (finish : node n = (durationValue window : ℝ)) (initial : Q (node 0) = 0)
    (within : ∀ c < M, Icc (w c).start (w c).stop ⊆ Icc 0 (durationValue window : ℝ)) :
    ∀ c < M, ∀ t ∈ Icc (w c).start (w c).stop, 0 ≤ Q t ∧ Q t ≤ (impulseValue out.impulse : ℝ) := by
  obtain ⟨rfl, data, _⟩ := evaluate_affine_moment_successful window impulse moment out actual
  refine injected_of_affine_base p agreement origin finish initial
    (by exact_mod_cast data.duration_pos) (by exact_mod_cast data.stress_nonneg 0)
    (by exact_mod_cast data.stress_nonneg 1) ?_ within
  rw [density]
  exact_mod_cast data.impulse_le

/-- A successful assessment bounds the normalized moment of the matching inherited profile. -/
theorem port_moment_of_evaluate_affine_moment (p : Point) {n M : ℕ} {node : ℕ → ℝ}
    {Q : ℝ → ℝ} {W U u : ℝ → ℝ → ℝ} {w : ℕ → SharpCell}
    (window : AffineBaseStressWords) (impulse : ImpulseUpperWords) (moment : MomentUpperWords)
    (out : AffineMomentAssessment) (actual : evaluate_affine_moment window impulse moment = ok (.Ok out))
    (density : p.1.density = (densityValue window : ℝ))
    (agreement : SmoothStages.MatchesStress p.1.depth n node Q W U
      (affineStress (durationValue window) (stressValue window 0) (stressValue window 1)) p.1.density)
    (origin : node 0 = 0) (finish : node n = (durationValue window : ℝ)) (initial : Q (node 0) = 0)
    (rest : ∀ y ∈ Icc 0 p.1.depth, U (node 0) y = 0)
    (same : ∀ t ∈ Icc 0 (durationValue window : ℝ), ∀ y ∈ Icc 0 p.1.depth,
      u t (1 - y / p.1.depth) = U t y)
    (within : ∀ c < M, Icc (w c).start (w c).stop ⊆ Icc 0 (durationValue window : ℝ)) :
    ∀ c < M, ∀ t ∈ Icc (w c).start (w c).stop,
      nativeMoment p.1.depth (u t) ≤ (momentValue out.moment : ℝ) := by
  have continuous_stress : Continuous
      (affineStress (durationValue window) (stressValue window 0) (stressValue window 1)) := by
    unfold affineStress
    fun_prop
  have injected := agreement.impulse_eq initial (continuous_stress.intervalIntegrable _ _)
  have profile := agreement.smoothStages.profileMoment_le_from_rest p.2.depth rest
  rw [origin, finish, density] at injected
  rw [origin, finish] at profile
  have bounded := nativeMoment_le_of_evaluate_affine_moment window impulse moment out actual
    p.2.depth.le same profile injected
  exact fun c hc t ht => bounded t (within c hc ht)

/-- A successful assessment of a ramp starting at zero bounds the actual slab moment. -/
theorem port_moment_of_evaluate_rising_ramp (p : Point) {M : ℕ} {w : ℕ → SharpCell}
    (window : AffineBaseStressWords) (impulse : ImpulseUpperWords) (moment : MomentUpperWords)
    (out : AffineMomentAssessment) (actual : evaluate_affine_moment window impulse moment = ok (.Ok out))
    (density : p.1.density = (densityValue window : ℝ))
    (first : stressValue window 0 = 0)
    (within : ∀ c < M, Icc (w c).start (w c).stop ⊆ Icc 0 (durationValue window : ℝ)) :
    let a := (stressValue window 1 : ℝ) / ((durationValue window : ℝ) * p.1.density)
    ∀ c < M, ∀ t ∈ Icc (w c).start (w c).stop,
      nativeMoment p.1.depth (fun s => Semantics.DriftRisingRamp.speed p a t (p.1.depth * (1 - s))) ≤
        (momentValue out.moment : ℝ) := by
  dsimp only
  obtain ⟨_, data, _⟩ := evaluate_affine_moment_successful window impulse moment out actual
  have duration : 0 < (durationValue window : ℝ) := by exact_mod_cast data.duration_pos
  have last : 0 ≤ (stressValue window 1 : ℝ) := by exact_mod_cast data.stress_nonneg 1
  have zero : (stressValue window 0 : ℝ) = 0 := by exact_mod_cast first
  have agreement := Semantics.DriftRisingRamp.matchesStress p duration last
  dsimp only at agreement
  rw [← zero] at agreement
  refine port_moment_of_evaluate_affine_moment p window impulse moment out actual density
    agreement rfl rfl ?_ ?_ ?_ within
  · simp [Semantics.DriftRisingRamp.node, Semantics.DriftRisingRamp.impulse]
  · intro y _
    exact Semantics.DriftRisingRamp.speed_rest p _ y
  · intro t _ y _
    rw [sub_sub_cancel, mul_div_cancel₀ _ p.2.depth.ne']

end Navier.DriftBaseWindowPilot

/-- info: 'Navier.DriftBaseWindowPilot.port_injected_of_evaluate_affine_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.port_injected_of_evaluate_affine_moment

/-- info: 'Navier.DriftBaseWindowPilot.port_moment_of_evaluate_affine_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.port_moment_of_evaluate_affine_moment

/-- info: 'Navier.DriftBaseWindowPilot.port_moment_of_evaluate_rising_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.port_moment_of_evaluate_rising_ramp
