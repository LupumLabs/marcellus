import Navier.Semantics.FreeSurfaceModeWeakEnergy
import Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions
import Navier.Semantics.FreeSurfaceModeResolventRegressions

/-! Signed higher-mode equilibria with positive forcing work and dissipation. -/

namespace Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeWeakEnergy
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def signedPhases : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]

/-- A nonzero form velocity with both transverse phases and zero normal trace. -/
def transverseVelocity (p : Point) (k : Frequency) : V p k :=
  WithLp.toLp 2 (fun _ => strainCoordinates p k (WithLp.toLp 2 ![(0 : L2), one]))

theorem transverseVelocity_normal_trace (p : Point) (k : Frequency) :
    normalTrace p k (inclusion p k (transverseVelocity p k)) = 0 := by
  apply PiLp.ext
  intro i
  change scalarTrace p k (scalarInclusion p k
    (strainCoordinates p k (WithLp.toLp 2 ![(0 : L2), one]))) = 0
  rw [scalarInclusion_coordinates, scalarTrace_coordinates]
  change trace (K (0 : L2)) = 0
  simp

theorem transverseVelocity_ne_zero (p : Point) (k : Frequency) : transverseVelocity p k ≠ 0 := by
  intro zero
  have coordinates := congrArg (fun v : V p k => (strainCoordinates p k).symm (v 0)) zero
  have second := congrArg (fun d : Data => d 1) coordinates
  have oneZero : one = 0 := by simpa [transverseVelocity] using second
  have norm := one_norm_sq
  rw [oneZero, norm_zero] at norm
  norm_num at norm

def balancedLoad (p : Point) (k : Frequency) : StrongDual ℝ (V p k) :=
  InnerProductSpace.toDual ℝ (V p k) (transverseVelocity p k) +
    FreeSurfaceModeResolventRegressions.normalLoad p k (restoringWeight p k • signedPhases)

private theorem balancedLoad_apply (p : Point) (k : Frequency) (v : V p k) :
    balancedLoad p k v = inner ℝ (transverseVelocity p k) v +
      inner ℝ (restoringWeight p k • signedPhases) (normalTrace p k (inclusion p k v)) := rfl

def stationaryForm (p : Point) (k : Frequency) : W p k :=
  encodeForm p k (transverseVelocity p k) signedPhases

def stationaryState (p : Point) (k : Frequency) : X p k :=
  encodeState p k (inclusion p k (transverseVelocity p k)) signedPhases

theorem balanced_work_is_positive_dissipation (p : Point) (k : Frequency) :
    balancedLoad p k (transverseVelocity p k) = ‖transverseVelocity p k‖ ^ 2 ∧
      0 < balancedLoad p k (transverseVelocity p k) ∧ balancedLoad p k ≠ 0 := by
  have work : balancedLoad p k (transverseVelocity p k) = ‖transverseVelocity p k‖ ^ 2 := by
    rw [balancedLoad_apply, transverseVelocity_normal_trace, inner_zero_right,
      add_zero, real_inner_self_eq_norm_sq]
  have positive : 0 < balancedLoad p k (transverseVelocity p k) := by
    rw [work]
    exact sq_pos_of_pos (norm_pos_iff.mpr (transverseVelocity_ne_zero p k))
  refine ⟨work, positive, ?_⟩
  intro zero
  simp [zero] at positive

theorem stationary_form_balances_actual_operator (p : Point) (k : Frequency) :
    coupledForm p k (stationaryForm p k) = momentumInsert p k (balancedLoad p k) := by
  ext test
  rw [coupledForm_apply, stationaryForm, encodeForm_velocity, encodeForm_heightEnergy,
    momentumInsert_apply, balancedLoad_apply, energyNormalTrace_apply,
    energyNormalTrace_apply, transverseVelocity_normal_trace]
  simp only [smul_zero, inner_zero_left, sub_zero, real_inner_smul_left, inner_smul_right]
  rw [← heightScale_sq]
  ring

theorem stationary_evolution_rhs_is_zero (p : Point) (k : Frequency) (t : ℝ) :
    evolutionRhs p k (fun _ => balancedLoad p k) (fun _ => stationaryForm p k) t = 0 := by
  simp only [evolutionRhs, stationary_form_balances_actual_operator, sub_self]

theorem stationary_history_has_actual_weak_equation (p : Point) (k : Frequency)
    {a b : ℝ} (hab : a < b) :
    HasWeakTimeDerivative p k a b (fun _ => stationaryForm p k)
      (evolutionRhs p k (fun _ => balancedLoad p k) (fun _ => stationaryForm p k)) := by
  have weak := FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative
    (stateInclusion p k) hab (stationaryForm p k)
  exact weak.congr (stateInclusion p k) ae_eq_rfl
    (ae_of_all _ (fun t => (stationary_evolution_rhs_is_zero p k t).symm))

/-- The force residual is also the actual implicit-step equilibrium residual. -/
theorem balanced_state_is_resolvent_fixed_point (p : Point) (k : Frequency)
    (h : ℝ) (positive : 0 < h) :
    FreeSurfaceModeResolvent.stateStep p k h positive (stationaryState p k) (balancedLoad p k) =
      stationaryState p k := by
  have included : stateInclusion p k (stationaryForm p k) = stationaryState p k := by
    rw [stationaryForm, stationaryState, stateInclusion_encodeForm]
  have solution := (FreeSurfaceModeResolvent.resolvent_unique p k h positive
    (stationaryState p k) (balancedLoad p k) (stationaryForm p k)
    (by rw [included, stationary_form_balances_actual_operator])).symm
  rw [FreeSurfaceModeResolvent.stateStep, solution, included]

theorem signed_diagonal_has_weight_three_and_positive_work :
    restoringWeight nominalPoint diagonal = 3 ∧
      ‖physicalHeight nominalPoint diagonal (stationaryState nominalPoint diagonal)‖ ^ 2 = 2 ∧
      stateNormSq nominalPoint diagonal
        (velocity nominalPoint diagonal (stationaryState nominalPoint diagonal))
        (physicalHeight nominalPoint diagonal (stationaryState nominalPoint diagonal)) =
          ‖inclusion nominalPoint diagonal (transverseVelocity nominalPoint diagonal)‖ ^ 2 + 6 ∧
      0 < balancedLoad nominalPoint diagonal (transverseVelocity nominalPoint diagonal) := by
  have weight : restoringWeight nominalPoint diagonal = 3 := by
    rw [diagonal_restoring_is_density_gravity_plus_twice_tension]
    norm_num [nominalPoint]
  have phases : ‖signedPhases‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [signedPhases]
  refine ⟨weight, ?_, ?_, (balanced_work_is_positive_dissipation nominalPoint diagonal).2.1⟩
  · rw [stationaryState, encodeState_physicalHeight, phases]
  · rw [stationaryState, encodeState_velocity, encodeState_physicalHeight, stateNormSq, weight, phases]
    norm_num

theorem signed_double_has_weight_five_and_positive_work :
    restoringWeight nominalPoint doubleX = 5 ∧
      ‖physicalHeight nominalPoint doubleX (stationaryState nominalPoint doubleX)‖ ^ 2 = 2 ∧
      stateNormSq nominalPoint doubleX
        (velocity nominalPoint doubleX (stationaryState nominalPoint doubleX))
        (physicalHeight nominalPoint doubleX (stationaryState nominalPoint doubleX)) =
          ‖inclusion nominalPoint doubleX (transverseVelocity nominalPoint doubleX)‖ ^ 2 + 10 ∧
      0 < balancedLoad nominalPoint doubleX (transverseVelocity nominalPoint doubleX) := by
  have weight : restoringWeight nominalPoint doubleX = 5 := by
    rw [(higher_mode_restoring_weights_are_not_primary_kappa nominalPoint).2]
    norm_num [nominalPoint]
  have phases : ‖signedPhases‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [signedPhases]
  refine ⟨weight, ?_, ?_, (balanced_work_is_positive_dissipation nominalPoint doubleX).2.1⟩
  · rw [stationaryState, encodeState_physicalHeight, phases]
  · rw [stationaryState, encodeState_velocity, encodeState_physicalHeight, stateNormSq, weight, phases]
    norm_num

/-- The supplied nonzero forced history yields a trace with exact oriented physical energy. -/
theorem balanced_history_has_closed_cell_physical_energy (p : Point) (k : Frequency)
    {a b : ℝ} (hab : a < b) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      EqOn U (fun _ => stationaryState p k) (Icc a b) ∧
      U a = stationaryState p k ∧ U b = stationaryState p k ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        stateNormSq p k (velocity p k (U t)) (physicalHeight p k (U t)) -
          stateNormSq p k (velocity p k (U s)) (physicalHeight p k (U s)) +
          2 * ∫ _ in s..t, ‖transverseVelocity p k‖ ^ 2 =
            2 * ∫ _ in s..t, balancedLoad p k (transverseVelocity p k)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := forced_weak_energy_representative p k hab
    (memLp_const (balancedLoad p k)) (memLp_const (stationaryForm p k))
    (stationary_history_has_actual_weak_equation p k hab)
  have included : stateInclusion p k (stationaryForm p k) = stationaryState p k := by
    rw [stationaryForm, stationaryState, stateInclusion_encodeForm]
  have same : EqOn U (fun _ => stationaryState p k) (Icc a b) := by
    apply (unique (fun _ => stationaryState p k) continuousOn_const ?_).symm
    exact ae_of_all _ (fun _ => included.symm)
  refine ⟨U, continuousU, same, same ⟨le_rfl, hab.le⟩, same ⟨hab.le, le_rfl⟩, ?_⟩
  intro s hs t ht
  simpa only [stationaryForm, encodeForm_velocity] using energy s hs t ht

section PublicValueGuards

example (p : Point) (k : Frequency) (v w : W p k) :
    formPivot p k v w = pivot p k (stateInclusion p k v) w := rfl

example (p : Point) (k : Frequency) (a b : ℝ) (u : ℝ → W p k)
    (g : ℝ → StrongDual ℝ (W p k)) :
    HasWeakTimeDerivative p k a b u g =
      FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative (stateInclusion p k) a b u g := rfl

example (p : Point) (k : Frequency) (f : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (t : ℝ) :
    evolutionRhs p k f u t = momentumInsert p k (f t) - coupledForm p k (u t) := rfl

example : signedPhases = WithLp.toLp 2 ![(1 : ℝ), -1] := rfl

example (p : Point) (k : Frequency) (i : Fin 2) :
    transverseVelocity p k i = strainCoordinates p k (WithLp.toLp 2 ![(0 : L2), one]) := rfl

example (p : Point) (k : Frequency) (v : V p k) :
    balancedLoad p k v = inner ℝ (transverseVelocity p k) v +
      inner ℝ (restoringWeight p k • signedPhases) (normalTrace p k (inclusion p k v)) := rfl

example (p : Point) (k : Frequency) :
    stationaryForm p k = encodeForm p k (transverseVelocity p k) signedPhases := rfl

example (p : Point) (k : Frequency) :
    stationaryState p k = encodeState p k (inclusion p k (transverseVelocity p k)) signedPhases := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions

noncomputable section
section PublicStatementGuards

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{0, 0}
          (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
        (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_pivot

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)
          (StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
          (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
        (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_formPivot

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_v _w : Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k) _v) _w)
        (Inner.inner.{0, 0} Real (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) _v)
          (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) _w)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_apply

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_v : Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k),
      LE.le.{0} (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k) _v))
        (HMul.hMul.{0, 0, 0}
          (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Norm.norm.{0} _v)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_norm_le

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Real →
          Real →
            (Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) →
              (Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)) → Prop :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (_a _b : Real)
      (_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)
      (_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)),
      Iff (Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative _p _k _a _b _u _g)
        (∀ (_θ : Real → Real),
          ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0}) _θ →
            HasCompactSupport.{0, 0} _θ →
              HasSubset.Subset.{0} (tsupport.{0, 0} _θ) (Set.Ioo.{0} _a _b) →
                Eq.{1}
                  (MeasureTheory.integral.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)
                    fun (_t : Real) =>
                    HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                      (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k) (_u _t)))
                  (Neg.neg.{0}
                    (MeasureTheory.integral.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)
                      fun (_t : Real) => HSMul.hSMul.{0, 0, 0} (_θ _t) (_g _t)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k}
      {_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)},
      MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, 0} _g (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative _p _k _a _b _u _g →
            And
              (∀ (_n : Nat),
                ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0})
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{0} _a _b _hab _u _n))
              (And
                (∀ (_n : Nat),
                  ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0})
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab _g _n))
                (And
                  (∀ (_n : Nat) (_t : Real),
                    Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                      Eq.{1}
                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k)
                          (deriv.{0, 0}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{0} _a _b _hab _u _n) _t))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab _g _n _t))
                  (And
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, 0}
                          (HSub.hSub.{0, 0, 0}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{0} _a _b _hab _u _n) _u)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, 0}
                          (HSub.hSub.{0, 0, 0}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab _g _n) _g)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.graph_approximation

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      {_a _b _t : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)
          (_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)),
          (∀ (_x : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x → HasDerivAt.{0, 0} _v (_dv _x) _x) →
            ContinuousOn.{0, 0} _g (Set.Icc.{0} _a _b) →
              (∀ (_x : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x →
                    Eq.{1} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k) (_dv _x))
                      (_g _x)) →
                Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                  LE.le.{0}
                    (HPow.hPow.{0, 0, 0}
                      (Norm.norm.{0}
                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) (_v _t)))
                      (OfNat.ofNat.{0} (nat_lit 2)))
                    (HAdd.hAdd.{0, 0, 0}
                      (HMul.hMul.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HMul.hMul.{0, 0, 0}
                            (HPow.hPow.{0, 0, 0}
                              (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
                              (OfNat.ofNat.{0} (nat_lit 2)))
                            (Inv.inv.{0} (HSub.hSub.{0, 0, 0} _b _a)))
                          (OfNat.ofNat.{0} (nat_lit 1)))
                        (MeasureTheory.integral.{0, 0}
                          (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                          fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_v _x)) (OfNat.ofNat.{0} (nat_lit 2))))
                      (MeasureTheory.integral.{0, 0}
                        (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                        fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_g _x)) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.classical_interval_trace_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k}
          {_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k)},
          MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, 0} _g (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative _p _k _a _b _u _g →
                Exists.{1} fun (_U : Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) =>
                  And (ContinuousOn.{0, 0} _U (Set.Icc.{0} _a _b))
                    (And
                      (Filter.EventuallyEq.{0, 0}
                        (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                        fun (_t : Real) =>
                        DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) (_u _t))
                      (And
                        (∀ (_s : Real),
                          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                            ∀ (_t : Real),
                              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                                Eq.{1}
                                  (HSub.hSub.{0, 0, 0}
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_U _t)) (OfNat.ofNat.{0} (nat_lit 2)))
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_U _s)) (OfNat.ofNat.{0} (nat_lit 2))))
                                  (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
                                    (intervalIntegral.{0} (fun (_x : Real) => DFunLike.coe.{1, 1, 1} (_g _x) (_u _x)) _s _t
                                      MeasureTheory.MeasureSpace.volume.{0})))
                        (∀ (_V : Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k),
                          ContinuousOn.{0, 0} _V (Set.Icc.{0} _a _b) →
                            (Filter.EventuallyEq.{0, 0}
                                (MeasureTheory.ae.{0, 0}
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                _V fun (_t : Real) =>
                                DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                                  (_u _t)) →
                              Set.EqOn.{0, 0} _V _U (Set.Icc.{0} _a _b)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.weak_energy_representative

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        (Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
          (Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) →
            Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) (_t : Real)
      (_w : Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k),
      Eq.{1} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k _f _u _t) _w)
        (HSub.hSub.{0, 0, 0}
          (DFunLike.coe.{1, 1, 1} (_f _t)
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) _w))
          (DFunLike.coe.{1, 1, 1}
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k) (_u _t)) _w)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_apply

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) (_t : Real),
      Eq.{1} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k _f _u _t) (_u _t))
        (HSub.hSub.{0, 0, 0}
          (DFunLike.coe.{1, 1, 1} (_f _t)
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _t)))
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _t)))
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_self

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) (_t : Real),
      LE.le.{0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k _f _u _t))
        (HAdd.hAdd.{0, 0, 0} (Norm.norm.{0} (_f _t))
          (HMul.hMul.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k))
            (Norm.norm.{0} (_u _t)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_norm_le

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_a _b : Real}
      {_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)}
      {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k},
      MeasureTheory.MemLp.{0, 0} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          MeasureTheory.MemLp.{0, 0} (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k _f _u)
            (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_memL2

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_a _b : Real}
      {_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)}
      {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k},
      MeasureTheory.MemLp.{0, 0} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          MeasureTheory.Integrable.{0, 0}
            (fun (_t : Real) =>
              DFunLike.coe.{1, 1, 1} (_f _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _t)))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.forcing_work_integrable

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_a _b : Real}
      {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k},
      MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.Integrable.{0, 0}
          (fun (_t : Real) =>
            HPow.hPow.{0, 0, 0}
              (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _t)))
              (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.dissipation_integrable

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)}
          {_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k},
          MeasureTheory.MemLp.{0, 0} _f (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative _p _k _a _b _u
                  (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k _f _u) →
                Exists.{1} fun (_U : Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) =>
                  And (ContinuousOn.{0, 0} _U (Set.Icc.{0} _a _b))
                    (And
                      (Filter.EventuallyEq.{0, 0}
                        (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                        fun (_t : Real) =>
                        DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) (_u _t))
                      (And
                        (∀ (_s : Real),
                          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                            ∀ (_t : Real),
                              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                                Eq.{1}
                                  (HAdd.hAdd.{0, 0, 0}
                                    (HSub.hSub.{0, 0, 0}
                                      (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k)
                                          (_U _t))
                                        (DFunLike.coe.{1, 1, 1}
                                          (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k) (_U _t)))
                                      (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k)
                                          (_U _s))
                                        (DFunLike.coe.{1, 1, 1}
                                          (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k) (_U _s))))
                                    (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
                                      (intervalIntegral.{0}
                                        (fun (_x : Real) =>
                                          HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{0}
                                              (DFunLike.coe.{1, 1, 1}
                                                (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _x)))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                        _s _t MeasureTheory.MeasureSpace.volume.{0})))
                                  (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
                                    (intervalIntegral.{0}
                                      (fun (_x : Real) =>
                                        DFunLike.coe.{1, 1, 1} (_f _x)
                                          (DFunLike.coe.{1, 1, 1}
                                            (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) (_u _x)))
                                      _s _t MeasureTheory.MeasureSpace.volume.{0})))
                        (∀ (_V : Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k),
                          ContinuousOn.{0, 0} _V (Set.Icc.{0} _a _b) →
                            (Filter.EventuallyEq.{0, 0}
                                (MeasureTheory.ae.{0, 0}
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                _V fun (_t : Real) =>
                                DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                                  (_u _t)) →
                              Set.EqOn.{0, 0} _V _U (Set.Icc.{0} _a _b)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergy.forced_weak_energy_representative

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signedPhases

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) → Navier.Semantics.FreeSurfaceModeFamily.V _p _k :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeFamily.normalTrace _p _k)
          (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeFamily.inclusion _p _k)
            (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k)))
        (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_normal_trace

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      Ne.{1} (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k) (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_ne_zero

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      And
        (Eq.{1}
          (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
            (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k))
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k))
            (OfNat.ofNat.{0} (nat_lit 2))))
        (And
          (LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k)))
          (Ne.{1} (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k) (OfNat.ofNat.{0} (nat_lit 0)))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_work_is_positive_dissipation

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k)
          (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm _p _k))
        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert _p _k)
          (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_form_balances_actual_operator

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (_t : Real),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k
          (fun (_x : Real) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
          (fun (_x : Real) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm _p _k) _t)
        (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_evolution_rhs_is_zero

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      {_a _b : Real},
      LT.lt.{0} _a _b →
        Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative _p _k _a _b
          (fun (_x : Real) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm _p _k)
          (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k
            (fun (_x : Real) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k) fun (_x : Real) =>
            Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_history_has_actual_weak_equation

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (_h : Real)
      (_positive : LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _h),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeResolvent.stateStep _p _k _h _positive
          (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k)
          (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k))
        (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_state_is_resolvent_fixed_point

example :
    And
      (Eq.{1}
        (Navier.Semantics.FreeSurfaceModeFamily.restoringWeight
          Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
          Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
        (OfNat.ofNat.{0} (nat_lit 3)))
      (And
        (Eq.{1}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (OfNat.ofNat.{0} (nat_lit 2)))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.velocity
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal))
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{0}
                  (DFunLike.coe.{1, 1, 1}
                    (Navier.Semantics.FreeSurfaceModeFamily.inclusion
                      Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
                    (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity
                      Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (OfNat.ofNat.{0} (nat_lit 6))))
          (LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0))
            (DFunLike.coe.{1, 1, 1}
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad
                Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity
                Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal))))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_diagonal_has_weight_three_and_positive_work

example :
    And
      (Eq.{1}
        (Navier.Semantics.FreeSurfaceModeFamily.restoringWeight
          Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
          Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
        (OfNat.ofNat.{0} (nat_lit 5)))
      (And
        (Eq.{1}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (OfNat.ofNat.{0} (nat_lit 2)))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.velocity
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState
                  Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{0}
                  (DFunLike.coe.{1, 1, 1}
                    (Navier.Semantics.FreeSurfaceModeFamily.inclusion
                      Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                    (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity
                      Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (OfNat.ofNat.{0} (nat_lit 10))))
          (LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0))
            (DFunLike.coe.{1, 1, 1}
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad
                Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity
                Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_double_has_weight_five_and_positive_work

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      {_a _b : Real},
      LT.lt.{0} _a _b →
        Exists.{1} fun (_U : Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) =>
          And (ContinuousOn.{0, 0} _U (Set.Icc.{0} _a _b))
            (And
              (Set.EqOn.{0, 0} _U
                (fun (_x : Real) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k)
                (Set.Icc.{0} _a _b))
              (And (Eq.{1} (_U _a) (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k))
                (And (Eq.{1} (_U _b) (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k))
                  (∀ (_s : Real),
                    Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                      ∀ (_t : Real),
                        Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                          Eq.{1}
                            (HAdd.hAdd.{0, 0, 0}
                              (HSub.hSub.{0, 0, 0}
                                (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                                  (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k) (_U _t))
                                  (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k)
                                    (_U _t)))
                                (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                                  (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k) (_U _s))
                                  (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k)
                                    (_U _s))))
                              (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
                                (intervalIntegral.{0}
                                  (fun (_x : Real) =>
                                    HPow.hPow.{0, 0, 0}
                                      (Norm.norm.{0}
                                        (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k))
                                      (OfNat.ofNat.{0} (nat_lit 2)))
                                  _s _t MeasureTheory.MeasureSpace.volume.{0})))
                            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
                              (intervalIntegral.{0}
                                (fun (_x : Real) =>
                                  DFunLike.coe.{1, 1, 1}
                                    (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                                    (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity _p _k))
                                _s _t MeasureTheory.MeasureSpace.volume.{0})))))) :=
  @Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_history_has_closed_cell_physical_energy

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_pivot

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_formPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.generic_formPivot

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.classical_interval_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.classical_interval_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.weak_energy_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.weak_energy_representative

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_self

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs_memL2

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.forcing_work_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.forcing_work_integrable

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.dissipation_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.dissipation_integrable

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergy.forced_weak_energy_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergy.forced_weak_energy_representative

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signedPhases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signedPhases

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.transverseVelocity_ne_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_work_is_positive_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_work_is_positive_dissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_form_balances_actual_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_form_balances_actual_operator

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_evolution_rhs_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_evolution_rhs_is_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_history_has_actual_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationary_history_has_actual_weak_equation

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_state_is_resolvent_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_state_is_resolvent_fixed_point

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_diagonal_has_weight_three_and_positive_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_diagonal_has_weight_three_and_positive_work

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_double_has_weight_five_and_positive_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.signed_double_has_weight_five_and_positive_work

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_history_has_closed_cell_physical_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balanced_history_has_closed_cell_physical_energy

end ExactPublicAxiomGuards
end
