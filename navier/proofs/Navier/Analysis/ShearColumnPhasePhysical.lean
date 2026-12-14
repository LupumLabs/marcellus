import Navier.Analysis.ShearColumnPhasePhysicalVelocity

/-!
# Projection of the phased two-harmonic scalar equation

The physical data may contain every vertical frequency. Project onto
frequency +1 only after differentiating the real solution.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Complex
open scoped Real
open Physical (Angle RealScalar Spatial embed embed_apply vertical vertical_eq
  project_eq mode_derivative vertical_derivative series gradient gradient_mode gradient_lift
  launch_eq energy_le observation_eq reading_eq)

set_option autoImplicit false
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Pointwise periodic equation, with continuous derivatives on interior slices. -/
structure ClassicalSolution (a b c d T : ℝ) (u : ℝ → RealScalar) : Prop where
  state : ContinuousOn u (Icc 0 T)
  equation : ∃ dt : ℝ → RealScalar, ContinuousOn dt (Ioo 0 T) ∧
    ∀ s ∈ Ioo 0 T, ∃ dy dyy dz dzz : RealScalar,
      (∀ y z, HasDerivAt (fun t => u t y z) (dt s y z) s) ∧
      (∀ y : ℝ, ∀ z, HasDerivAt (fun r : ℝ => u s (r : Angle) z) (dy (y : Angle) z) y) ∧
      (∀ y : ℝ, ∀ z, HasDerivAt (fun r : ℝ => dy (r : Angle) z) (dyy (y : Angle) z) y) ∧
      (∀ y, Spatial (u s y) (dz y)) ∧ (∀ y, Spatial (dz y) (dzz y)) ∧
      ∀ y z : ℝ, dt s y z = dyy y z + dzz y z - speed a b c d s y * (dz y z + 12 * Real.cos z)

private theorem projected_pde {u dt dy dyy dz dzz : Physical.Scalar} {a b c d s : ℝ}
    (hy : Spatial u dy) (hyy : Spatial dy dyy)
    (hz : ∀ y, Spatial (u y) (dz y)) (hzz : ∀ y, Spatial (dz y) (dzz y))
    (eqn : ∀ y, dt y = dyy y + dzz y - profile a b c d s y • (dz y + gradient)) (j : ℤ) :
    Physical.project dt j = -((j : ℂ)^2 + 1) * Physical.project u j - advection a b c d s (Physical.project u) j -
      6 * forcing a b c d s j := by
  have e : vertical dt = vertical dyy + (-vertical u) -
      (profile a b c d s * (I • vertical u) + (6 : ℂ) • profile a b c d s) := by
    ext y
    simp only [vertical_eq, eqn, map_sub, map_add, map_smul, smul_eq_mul,
      ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, gradient_mode,
      mode_derivative (hzz y), mode_derivative (hz y), Int.cast_one, mul_one]
    ring_nf
    simp [I_sq]
    ring
  rw [project_eq, e, map_sub, map_add, map_neg, map_add, map_smul, smul_eq_mul,
    profile_transport, profile_mode, mode_derivative (vertical_derivative hyy),
    mode_derivative (vertical_derivative hy), project_eq]
  change _ = _ - advection a b c d s (series (vertical u)) j - _
  ring_nf
  simp [I_sq]

variable {a b c d T : ℝ} {u : ℝ → RealScalar}

theorem ClassicalSolution.evolution (sol : ClassicalSolution a b c d T u) :
    Evolution a b c d T (fun s => Physical.project (embed (u s))) where
  state := Physical.project.continuous.comp_continuousOn (embed.continuous.comp_continuousOn sol.state)
  row := by
    intro s hs
    obtain ⟨dt,cont,eqn⟩ := sol.equation
    have ht : HasDerivAt u (dt s) s := by
      apply Physical.uniform (E := C(Angle, ℝ)) (u := u) (d := dt) isOpen_Ioo ordConnected_Ioo cont _ hs
      intro t ht y
      apply Physical.uniform (E := ℝ) (u := fun r => u r y) (d := fun r => dt r y) isOpen_Ioo ordConnected_Ioo
      · exact (ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn cont
      · intro r hr z
        obtain ⟨_,_,_,_,time,_⟩ := eqn r hr
        exact time y z
      exact ht
    obtain ⟨dy,dyy,dz,dzz,_,hy,hyy,hz,hzz,e⟩ := eqn s hs
    refine ⟨Physical.project (embed (dt s)),
      ((Physical.project.restrictScalars ℝ).comp embed).hasFDerivAt.comp_hasDerivAt s ht,
      projected_pde (dz := embed dz) (dzz := embed dzz)
        (Physical.uniform_y hy) (Physical.uniform_y hyy)
        (fun y z => (hz y z).ofReal_comp) (fun y z => (hzz y z).ofReal_comp) ?_⟩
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

theorem ClassicalSolution.sector (sol : ClassicalSolution a b c d T u) :
    ∃ f : ℝ → Sector, Evolution a b c d T f ∧ ‖f 0‖^2 ≤ Physical.launch (u 0) ∧
      Physical.observation (u T) = (f T 1).re := by
  refine ⟨_, sol.evolution, ?_, ?_⟩
  · rw [launch_eq]
    exact energy_le (fun _ _ => conj_ofReal _)
  rw [observation_eq]
  exact reading_eq (fun _ _ => conj_ofReal _)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.sector
