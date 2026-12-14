import Navier.Semantics.FreeSurfaceGlobalEnergy

/-! The bounded global longitudinal projection transports actual countable weak solutions. -/

namespace Navier.Semantics.FreeSurfaceGlobalProjection

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceGlobalStateSpace FreeSurfaceCountableEnergy FreeSurfaceGlobalTraction
open FreeSurfaceGlobalEvolution FreeSurfaceGlobalEnergy
open FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionContinuousProjection
open FreeSurfaceModeTractionContinuous
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem modal_longitudinal_norm_le (p : Point) (k : Frequency) (x : X p k) :
    ‖stateLongitudinal p k x‖ ≤ ‖x‖ := by
  have split := energyLongitudinal_norm_split p k (velocity p k x)
  have before := FreeSurfaceModeStateSpace.state_norm_sq p k x
  have after := FreeSurfaceModeStateSpace.state_norm_sq p k (stateLongitudinal p k x)
  rw [stateLongitudinal_velocity, stateLongitudinal_heightEnergy] at after
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖velocity p k x - energyLongitudinal p k (velocity p k x)‖]

def longitudinal (p : Point) : State p →L[ℝ] State p :=
  ({ toFun := fun x => ofFamily (fun i => stateLongitudinal p (frequency i) (x i))
       (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
         (fun i => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
           (modal_longitudinal_norm_le p (frequency i) (x i))) (lp2_summable x))
     map_add' := fun x y => lp.ext (funext (fun i => by simp only [ofFamily_apply, lp.coeFn_add, Pi.add_apply, map_add]))
     map_smul' := fun c x => lp.ext (funext (fun i => by simp only [ofFamily_apply, lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply])) } :
       State p →ₗ[ℝ] State p).mkContinuous 1 (fun x => by
    simpa only [one_mul] using lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun i => modal_longitudinal_norm_le p (frequency i) (x i)))

theorem longitudinal_apply (p : Point) (x : State p) (i : Index) :
    longitudinal p x i = stateLongitudinal p (frequency i) (x i) := rfl

theorem longitudinal_idempotent (p : Point) (x : State p) :
    longitudinal p (longitudinal p x) = longitudinal p x := by
  apply lp.ext
  funext i
  exact stateLongitudinal_idempotent p (frequency i) (x i)

theorem longitudinal_physicalHeight (p : Point) (x : State p) (i : Index) :
    physicalHeight p (frequency i) (longitudinal p x i) = physicalHeight p (frequency i) (x i) :=
  stateLongitudinal_physicalHeight p (frequency i) (x i)

def longitudinalInput {p : Point} {a b : ℝ} (f : Input p a b) : Input p a b where
  normal := f.normal
  longitudinal := f.longitudinal
  transverse := fun _ _ => 0
  normal_memL2 := f.normal_memL2
  longitudinal_memL2 := f.longitudinal_memL2
  transverse_memL2 := fun _ => memLp_const _
  budget_summable := by
    have integrable (i : Index) := tractionBudgetDensity_integrable p (frequency i)
      (f.normal_memL2 i) (f.longitudinal_memL2 i) (memLp_const (0 : PhaseVector))
    have nonnegative (i : Index) (r : ℝ) : 0 ≤ tractionBudgetDensity p (frequency i)
        (f.normal i) (f.longitudinal i) (fun _ => 0) r := by
      have μ := p.2.viscosity
      have κ := waveNumber_pos (frequency i)
      unfold tractionBudgetDensity
      positivity
    have bound (i : Index) (r : ℝ) : tractionBudgetDensity p (frequency i)
        (f.normal i) (f.longitudinal i) (fun _ => 0) r ≤ budgetDensity f i r := by
      have μ := p.2.viscosity
      have κ := waveNumber_pos (frequency i)
      simp only [budgetDensity, tractionBudgetDensity, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, add_zero]
      exact le_add_of_nonneg_right (by positivity)
    exact Summable.of_nonneg_of_le (fun i => integral_nonneg (nonnegative i))
      (fun i => integral_mono (integrable i) (budgetDensity_integrable f i) (bound i))
      (integratedBudget_summable f)

theorem longitudinalInput_modalLoad {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) :
    modalLoad (longitudinalInput f) i =
      fun r => longitudinalLoadPullback p (frequency i) (modalLoad f i r) := by
  funext r
  exact (physicalLoad_longitudinal p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) r).symm

/-- Bounded projection of the global energy trace preserves every original temporal weak interface. -/
def projectedSolution {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : Solution (longitudinalInput f) (longitudinal p initial) where
  raw := fun i r => stateFormLongitudinal p (frequency i) (solution.raw i r)
  trace := fun r => longitudinal p (solution.trace r)
  raw_memL2 := fun i => projected_memL2 p (frequency i) (solution.raw_memL2 i)
  equation := fun i => by
    rw [longitudinalInput_modalLoad]
    exact projected_weak_solution p (frequency i) (modalLoad_memL2 f i) (solution.raw_memL2 i) (solution.equation i)
  continuous := (longitudinal p).continuous.comp_continuousOn solution.continuous
  trace_ae := fun i => projected_ae p (frequency i) (solution.trace_ae i)
  initial_eq := congrArg (longitudinal p) solution.initial_eq

theorem projected_solution_comparison {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : Input p a b} {initial other : State p} (u : Solution f initial) (v : Solution g other)
    (initialProjection : longitudinal p initial = longitudinal p other)
    (loads : ∀ i, (fun r => longitudinalLoadPullback p (frequency i) (modalLoad f i r)) =ᵐ[timeMeasure a b]
      fun r => longitudinalLoadPullback p (frequency i) (modalLoad g i r)) :
    EqOn (fun r => longitudinal p (u.trace r)) (fun r => longitudinal p (v.trace r)) (Icc a b) ∧
      (∀ i, (fun r => stateFormLongitudinal p (frequency i) (u.raw i r)) =ᵐ[timeMeasure a b]
        fun r => stateFormLongitudinal p (frequency i) (v.raw i r)) ∧
      (∀ i, EqOn (fun r => physicalHeight p (frequency i) (u.trace r i))
        (fun r => physicalHeight p (frequency i) (v.trace r i)) (Icc a b)) := by
  have initialCoordinate (i : Index) : stateLongitudinal p (frequency i) (u.trace a i) =
      stateLongitudinal p (frequency i) (v.trace a i) := by
    rw [u.initial_eq, v.initial_eq]
    exact congrArg (fun x : State p => x i) initialProjection
  have each (i : Index) := longitudinal_solution_unique p (frequency i) ordered
    (fun r => u.trace r i) (fun r => v.trace r i) (modalLoad_memL2 f i) (modalLoad_memL2 g i)
    (u.raw_memL2 i) (v.raw_memL2 i) (u.equation i) (v.equation i)
    (coordinate_continuous u i) (coordinate_continuous v i) (u.trace_ae i) (v.trace_ae i)
    (initialCoordinate i) (loads i)
  exact ⟨fun r hr => lp.ext (funext (fun i => (each i).1 hr)),
    fun i => (each i).2, fun i => (longitudinal_energy_height_unique p (frequency i) (each i).1).2⟩

theorem pure_transverse_zero_surface {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (normalZero : ∀ i, f.normal i = fun _ => 0) (longitudinalZero : ∀ i, f.longitudinal i = fun _ => 0)
    (initialProjection : longitudinal p initial = 0) :
    (∀ r ∈ Icc a b, longitudinal p (solution.trace r) = 0) ∧
      (∀ i r, r ∈ Icc a b → physicalHeight p (frequency i) (solution.trace r i) = 0) := by
  have each (i : Index) : (∀ r ∈ Icc a b, stateLongitudinal p (frequency i) (solution.trace r i) = 0) ∧
      (∀ r ∈ Icc a b, physicalHeight p (frequency i) (solution.trace r i) = 0) ∧
      ((fun r => stateFormLongitudinal p (frequency i) (solution.raw i r)) =ᵐ[timeMeasure a b] fun _ => 0) := by
    have weak := solution.equation i
    change FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative p (frequency i) a b (solution.raw i)
      (FreeSurfaceModeWeakSolution.evolutionRhs p (frequency i)
        (physicalLoad p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i)) (solution.raw i)) at weak
    rw [normalZero i, longitudinalZero i] at weak
    apply FreeSurfaceModeTractionContinuousProjection.pure_transverse_zero_surface p (frequency i) ordered
      (fun r => solution.trace r i) (f.transverse_memL2 i) (solution.raw_memL2 i) weak
      (coordinate_continuous solution i) (solution.trace_ae i)
    rw [solution.initial_eq]
    exact congrArg (fun x : State p => x i) initialProjection
  exact ⟨fun r hr => lp.ext (funext (fun i => (each i).1 r hr)),
    fun i r hr => (each i).2.1 r hr⟩

end
end Navier.Semantics.FreeSurfaceGlobalProjection
