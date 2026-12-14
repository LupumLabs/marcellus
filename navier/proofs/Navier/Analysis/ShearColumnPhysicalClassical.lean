import Navier.Analysis.ShearColumnPhysicalVelocity

/-!
# Pointwise real formulation

Continuous derivatives on compact spatial slices allow differentiation
in the uniform norm. Apply the fundamental theorem before evaluation
and again after evaluation to identify the two derivatives.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

open Set AddCircle MeasureTheory Complex
open scoped Real

set_option autoImplicit false
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev RealScalar := C(Angle, C(Angle, ℝ))

def embed : RealScalar →L[ℝ] Scalar :=
  (ofRealCLM.compLeftContinuous ℝ Angle).compLeftContinuous ℝ Angle

theorem embed_apply (u : RealScalar) (y z : Angle) : embed u y z = ↑(u y z) := rfl

theorem uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u d : ℝ → C(Angle, E)} {J : Set ℝ} (op : IsOpen J) (ord : J.OrdConnected)
    (cont : ContinuousOn d J)
    (point : ∀ s ∈ J, ∀ z, HasDerivAt (fun t => u t z) (d s z) s)
    {s : ℝ} (hs : s ∈ J) : HasDerivAt u (d s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := s)
    (cont.mono (ord.uIcc_subset hs hs)).intervalIntegrable
    (cont.stronglyMeasurableAtFilter op s hs) (cont.continuousAt (op.mem_nhds hs))
  refine (h.add_const (u s)).congr_of_eventuallyEq ?_
  filter_upwards [op.mem_nhds hs] with t ht
  apply ContinuousMap.ext
  intro z
  let ev : C(Angle, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ z
  have sub := ord.uIcc_subset hs ht
  change u t z = ev (∫ x in s..t, d x) + u s z
  rw [← ev.intervalIntegral_comp_comm (cont.mono sub).intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x => ev (d x)) (f := fun x => u x z)
      (fun x hx => point x (sub hx) z)
      (ev.continuous.comp_continuousOn (cont.mono sub)).intervalIntegrable,
    sub_add_cancel]

theorem uniform_y {u dy : RealScalar}
    (h : ∀ y : ℝ, ∀ z : Angle,
      HasDerivAt (fun r : ℝ => u (r : Angle) z) (dy (y : Angle) z) y) :
    Spatial (embed u) (embed dy) := by
  intro y
  apply uniform (d := fun r : ℝ => embed dy (r : Angle)) isOpen_univ ordConnected_univ
  · exact ((embed dy).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
  · exact fun x _ z => (h x z).ofReal_comp
  exact mem_univ _

/-- Pointwise derivatives of the disturbance. Continuity at the time
endpoints is required only for the scalar itself. -/
structure ClassicalSolution (a b T : ℝ) (u : ℝ → RealScalar) : Prop where
  state : ContinuousOn u (Icc 0 T)
  equation : ∃ dt : ℝ → RealScalar, ContinuousOn dt (Ioo 0 T) ∧
    ∀ s ∈ Ioo 0 T, ∃ dy dyy dz dzz : RealScalar,
      (∀ y z, HasDerivAt (fun t => u t y z) (dt s y z) s) ∧
      (∀ y : ℝ, ∀ z, HasDerivAt (fun r : ℝ => u s (r : Angle) z) (dy (y : Angle) z) y) ∧
      (∀ y : ℝ, ∀ z, HasDerivAt (fun r : ℝ => dy (r : Angle) z) (dyy (y : Angle) z) y) ∧
      (∀ y, Spatial (u s y) (dz y)) ∧ (∀ y, Spatial (dz y) (dzz y)) ∧
      ∀ y z : ℝ, dt s y z = dyy y z + dzz y z - speed a b s y * (dz y z + 12 * Real.cos z)

theorem ClassicalSolution.solution {a b T : ℝ} {u : ℝ → RealScalar}
    (sol : ClassicalSolution a b T u) : Solution a b T (fun s => embed (u s)) where
  state := embed.continuous.comp_continuousOn sol.state
  real _ _ y z := conj_ofReal _
  pde := by
    intro s hs
    obtain ⟨dt,continuous,eqn⟩ := sol.equation
    have cont := embed.continuous.comp_continuousOn continuous
    have derivative : HasDerivAt (fun t => embed (u t)) (embed (dt s)) s := by
      apply uniform (d := fun t => embed (dt t)) isOpen_Ioo ordConnected_Ioo cont _ hs
      intro t ht y
      apply uniform (d := fun r => embed (dt r) y) isOpen_Ioo ordConnected_Ioo
      · exact (ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn cont
      · intro r hr z
        obtain ⟨_,_,_,_,time,_⟩ := eqn r hr
        exact (time y z).ofReal_comp
      exact ht
    obtain ⟨dy,dyy,dz,dzz,_,hy,hyy,hz,hzz,e⟩ := eqn s hs
    refine ⟨embed (dt s),embed dy,embed dyy,embed dz,embed dzz,
      derivative, uniform_y hy, uniform_y hyy,
      fun y z => (hz y z).ofReal_comp, fun y z => (hzz y z).ofReal_comp, ?_⟩
    intro y
    apply ContinuousMap.ext
    intro z
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      induction z using QuotientAddGroup.induction_on with
      | _ z =>
        simp only [embed_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
          ContinuousMap.smul_apply, smul_eq_mul, profile_lift, gradient_lift]
        exact_mod_cast e y z

/-- Real scalar energy and signed detector, with probability Haar measure. -/
def launch (u : RealScalar) :=
  (∫ y, ∫ z, (u y z)^2 ∂haarAddCircle ∂haarAddCircle) / 2

def observation (u : RealScalar) :=
  ∫ y, ∫ z, (fourier 1 y * fourier 1 z).re * u y z ∂haarAddCircle ∂haarAddCircle

theorem launch_eq (u : RealScalar) : launch u = energy (embed u) := by
  simp only [launch, energy, embed_apply, norm_real, Real.norm_eq_abs, sq_abs]

theorem observation_eq (u : RealScalar) : observation u = reading (embed u) := rfl

theorem ClassicalSolution.sector {a b T : ℝ} {u : ℝ → RealScalar}
    (sol : ClassicalSolution a b T u) :
    ∃ f : ℝ → Sector, Evolution a b T f ∧ ‖f 0‖^2 ≤ launch (u 0) ∧
      observation (u T) = (f T 1).re := by
  refine ⟨_, sol.solution.evolution, ?_, ?_⟩
  · rw [launch_eq]
    exact energy_le (fun _ _ => conj_ofReal _)
  rw [observation_eq]
  exact reading_eq (fun _ _ => conj_ofReal _)

def periodMean (g : ℝ → ℝ) := (2 * π)⁻¹ * ∫ x in (0:ℝ)..2 * π, g x

private theorem mean_lift (g : Angle → ℝ) :
    (∫ z, g z ∂haarAddCircle) = periodMean (fun z => g z) := by
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0 g,
    zero_add, smul_eq_mul, periodMean]

theorem launch_lift (u : RealScalar) :
    launch u = periodMean (fun y => periodMean (fun z => (u y z)^2)) / 2 := by
  simp only [launch, mean_lift]

theorem spend_lift (a b : ℝ) : spend a b = periodMean (fun y => (speed a b 0 y)^2) / 2 := by
  simp only [spend, mean_lift, profile_lift, norm_real, Real.norm_eq_abs, sq_abs]

theorem observation_lift (u : RealScalar) :
    observation u = periodMean (fun y => periodMean (fun z => Real.cos (y+z) * u y z)) := by
  simp only [observation, mean_lift, detector_lift]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.ClassicalSolution.sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.ClassicalSolution.sector

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.observation_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.observation_lift
