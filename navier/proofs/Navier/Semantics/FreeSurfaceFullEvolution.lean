import Navier.Semantics.FreeSurfaceGlobalEvolution
import Navier.Semantics.FreeSurfaceMeanEvolution

/-! The exact finite Hilbert product of the mean sector and the existing
nonzero evolution. Both components retain one actual positive parameter point,
one absolute interval and their original traction history. The normalization
is the existing 2π horizontal average; no period-scaling extension is asserted. -/
namespace Navier.Semantics.FreeSurfaceFullEvolution

open Set Filter MeasureTheory
open FreeSurfaceMeanState (Point)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Component (p : Point) : Bool → Type
  | false => FreeSurfaceMeanState.State p
  | true => FreeSurfaceGlobalStateSpace.State p
instance componentNormedAddCommGroup (p : Point) (b : Bool) :
    NormedAddCommGroup (Component p b) := by cases b <;> infer_instance
instance componentInnerProductSpace (p : Point) (b : Bool) :
    InnerProductSpace ℝ (Component p b) := by cases b <;> infer_instance
instance componentCompleteSpace (p : Point) (b : Bool) :
    CompleteSpace (Component p b) := by cases b <;> infer_instance

abbrev State (p : Point) := PiLp 2 (Component p)


def mean (p : Point) : State p →L[ℝ] FreeSurfaceMeanState.State p := PiLp.proj 2 (Component p) false
def nonzero (p : Point) : State p →L[ℝ] FreeSurfaceGlobalStateSpace.State p := PiLp.proj 2 (Component p) true

def state (p : Point) (m : FreeSurfaceMeanState.State p) (x : FreeSurfaceGlobalStateSpace.State p) : State p :=
  WithLp.toLp 2 (fun | false => m | true => x)

theorem state_norm_sq (p : Point) (x : State p) :
    ‖x‖ ^ 2 = ‖mean p x‖ ^ 2 + ‖nonzero p x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  exact add_comm _ _

theorem physical_energy (p : Point) (v : FreeSurfaceMeanState.Data) (m : ℝ)
    (x : FreeSurfaceGlobalStateSpace.State p) :
    ‖state p (FreeSurfaceMeanState.encodeState p v m) x‖ ^ 2 =
      p.1.density * p.1.depth * ‖v‖ ^ 2 + p.1.density * p.1.gravity * m ^ 2 +
        ∑' i, ‖x i‖ ^ 2 := by
  rw [state_norm_sq]
  change ‖FreeSurfaceMeanState.encodeState p v m‖ ^ 2 + ‖x‖ ^ 2 = _
  rw [FreeSurfaceMeanState.encodeState_energy, FreeSurfaceGlobalStateSpace.state_norm_sq]

structure Input (p : Point) (a b : ℝ) where
  mean : FreeSurfaceMeanState.Input p a b
  nonzero : FreeSurfaceGlobalTraction.Input p a b

/-- Components have the exact same parameter point, interval and original inputs. -/
structure Solution {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) where
  mean : FreeSurfaceMeanEvolution.Solution f.mean (FreeSurfaceFullEvolution.mean p initial)
  nonzero : FreeSurfaceGlobalEvolution.Solution f.nonzero (FreeSurfaceFullEvolution.nonzero p initial)

def trace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) : State p :=
  state p (FreeSurfaceMeanEvolution.trace solution.mean t) (solution.nonzero.trace t)

theorem trace_continuous {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : ContinuousOn (trace solution) (Icc a b) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (Component p)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro c
  cases c
  · exact FreeSurfaceMeanEvolution.trace_continuous solution.mean
  · exact solution.nonzero.continuous

theorem trace_initial {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : trace solution a = initial := by
  apply PiLp.ext
  intro c
  cases c
  · exact FreeSurfaceMeanEvolution.trace_initial solution.mean
  · exact solution.nonzero.initial_eq

theorem solution_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f : Input p a b) (initial : State p) : Nonempty (Solution f initial) := by
  obtain ⟨m⟩ := FreeSurfaceMeanEvolution.solution_exists p a b ordered f.mean (mean p initial)
  obtain ⟨x,_⟩ := FreeSurfaceGlobalEvolution.solution_exists p a b ordered f.nonzero (nonzero p initial)
  exact ⟨⟨m,x⟩⟩

theorem solution_unique {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (u v : Solution f initial) :
    EqOn (trace u) (trace v) (Icc a b) ∧
      (u.mean.raw =ᵐ[timeMeasure a b] v.mean.raw) ∧
        (∀ i, u.nonzero.raw i =ᵐ[timeMeasure a b] v.nonzero.raw i) := by
  obtain ⟨meanSame,meanRaw⟩ := FreeSurfaceMeanEvolution.solution_unique ordered u.mean v.mean
  obtain ⟨nonzeroSame,nonzeroRaw⟩ := FreeSurfaceGlobalEvolution.solution_unique ordered u.nonzero v.nonzero
  refine ⟨?_,meanRaw,nonzeroRaw⟩
  intro t ht
  apply PiLp.ext
  intro c
  cases c
  · exact meanSame ht
  · exact congrArg (fun x => x) (nonzeroSame ht)

theorem mean_height_constant {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) :
    FreeSurfaceMeanState.physicalHeight p (mean p (trace solution t)) =
      FreeSurfaceMeanState.physicalHeight p (mean p initial) := rfl

/-- Truncation retains the entire mean sector; only existing nonzero tails are omitted. -/
def truncate (p : Point) (s : Finset FreeSurfaceModeIndex.Index) (x : State p) : State p :=
  state p (mean p x) (FreeSurfaceGlobalStateSpace.truncate s (nonzero p x))

theorem truncation_tail_sq (p : Point) (s : Finset FreeSurfaceModeIndex.Index) (x : State p) :
    ‖x - truncate p s x‖ ^ 2 =
      ‖nonzero p x - FreeSurfaceGlobalStateSpace.truncate s (nonzero p x)‖ ^ 2 := by
  rw [state_norm_sq]
  change ‖mean p x - mean p x‖ ^ 2 + _ = _
  rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rw [map_sub]
  rfl

theorem truncation_preserves_mean (p : Point) (s : Finset FreeSurfaceModeIndex.Index) (x : State p) :
    mean p (truncate p s x) = mean p x := rfl

theorem uniform_squared_tail {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (s : Finset FreeSurfaceModeIndex.Index) :
    ∀ t ∈ Icc a b, ‖trace solution t - truncate p s (trace solution t)‖ ^ 2 ≤
      (∑' i, FreeSurfaceGlobalEvolution.stateBudget f.nonzero (nonzero p initial) i) -
        ∑ i ∈ s, FreeSurfaceGlobalEvolution.stateBudget f.nonzero (nonzero p initial) i := by
  intro t ht
  rw [truncation_tail_sq]
  exact FreeSurfaceGlobalEvolution.uniform_squared_tail ordered solution.nonzero s t ht


end
end Navier.Semantics.FreeSurfaceFullEvolution
