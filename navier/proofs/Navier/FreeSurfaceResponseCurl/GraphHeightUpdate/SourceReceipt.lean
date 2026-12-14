import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Source

/-! The source and stage vertices of the original dense velocity and graph. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseResidualSource
open GraphWindImpulse (Trajectory)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

/-- Vertex 0 is the original source, vertex 1 the first stored stage, and
vertex 2 the second stored stage. Backward Euler uses the first two. -/
def originalVertex (c : Trajectory) (vertex : Fin 3) : Continuation.StageState :=
  { velocity := fun s m ph i =>
      PhysicalCoefficients.wordQ c.receipt m ph (Trajectory.component s) i vertex
    height := fun m ph => PhysicalCoefficients.wordQ c.receipt m ph 2 0 vertex }

private theorem storedPower_euler (c : Trajectory) (method : c.receipt.method = .BackwardEuler)
    (θ : ℝ) (m : Fin 3) (ph : Fin 2) (a : Fin 3) (i : Fin 8) :
    Trajectory.powerValue θ (PhysicalCoefficients.amplitude c.receipt m ph a i) =
      (1 - θ) * (PhysicalCoefficients.wordQ c.receipt m ph a i 0 : ℝ) +
        θ * (PhysicalCoefficients.wordQ c.receipt m ph a i 1 : ℝ) := by
  rw [Trajectory.powerValue_eq_path]
  have coefficients : (fun j =>
      (PhysicalCoefficients.amplitude c.receipt m ph a i j : ℝ)) =
        ResidualMoments.eulerCoefficients (PhysicalCoefficients.wordQ c.receipt m ph a i 0 : ℝ)
          (PhysicalCoefficients.wordQ c.receipt m ph a i 1 : ℝ) := by
    funext j
    rw [PhysicalCoefficients.euler_amplitude _ _ _ _ _ _ method]
    fin_cases j <;> simp [ResidualMoments.eulerCoefficients]
  rw [coefficients, ResidualMoments.euler_path]
  rfl

private theorem storedPower_radau (c : Trajectory) (method : c.receipt.method = .RadauIIA)
    (θ : ℝ) (m : Fin 3) (ph : Fin 2) (a : Fin 3) (i : Fin 8) :
    Trajectory.powerValue θ (PhysicalCoefficients.amplitude c.receipt m ph a i) =
      Temporal.quadratic (PhysicalCoefficients.wordQ c.receipt m ph a i 0 : ℝ)
        (PhysicalCoefficients.wordQ c.receipt m ph a i 1 : ℝ)
        (PhysicalCoefficients.wordQ c.receipt m ph a i 2 : ℝ) θ := by
  rw [Trajectory.powerValue_eq_path]
  simp_rw [PhysicalCoefficients.radau_amplitude _ _ _ _ _ _ method]
  exact ResidualMoments.radau_path _ _ _ _

private theorem graph_velocity_of_word (c : Trajectory) (θ : ℝ) (vertex : Fin 3)
    (word : ∀ m ph a i, Trajectory.powerValue θ (PhysicalCoefficients.amplitude c.receipt m ph a i) =
      (PhysicalCoefficients.wordQ c.receipt m ph a i vertex : ℝ)) :
    c.graph θ = Continuation.resetGraph c.parameters (originalVertex c vertex) ∧
      c.velocity θ = Projection.activeVelocity c.parameters c.order
        (fun s m ph i => ((originalVertex c vertex).velocity s m ph i : ℝ)) := by
  constructor
  · unfold Trajectory.graph Continuation.resetGraph
    congr 1
    funext m
    apply PiLp.ext
    exact fun ph => word m ph 2 0
  · unfold Trajectory.velocity
    congr 1
    funext s m ph i
    exact word m ph (Trajectory.component s) i

/-- Backward Euler uses its original source and its original single stage
for both the graph and all three Cartesian velocity components. -/
theorem euler_dense_nodes (c : Trajectory) (method : c.receipt.method = .BackwardEuler)
    (v : Fin 2) :
    c.graph (v.val : ℝ) = Continuation.resetGraph c.parameters (originalVertex c v.castSucc) ∧
      c.velocity (v.val : ℝ) = Projection.activeVelocity c.parameters c.order
        (fun s m ph i => ((originalVertex c v.castSucc).velocity s m ph i : ℝ)) := by
  apply graph_velocity_of_word
  intro m ph a i
  rw [storedPower_euler c method]
  have cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases cases v with rfl | rfl
  · rw [show (0 : Fin 2).castSucc = (0 : Fin 3) by decide]
    norm_num
  · rw [show (1 : Fin 2).castSucc = (1 : Fin 3) by decide]
    norm_num

/-- Radau IIA uses the original source and both original stored stages at
normalized times 0, 1/3 and 1, for every height and velocity phase. -/
theorem radau_dense_nodes (c : Trajectory) (method : c.receipt.method = .RadauIIA)
    (v : Fin 3) :
    let θ := (![0, 1 / 3, 1] : Fin 3 → ℝ) v
    c.graph θ = Continuation.resetGraph c.parameters (originalVertex c v) ∧
      c.velocity θ = Projection.activeVelocity c.parameters c.order
        (fun s m ph i => ((originalVertex c v).velocity s m ph i : ℝ)) := by
  apply graph_velocity_of_word
  intro m ph a i
  rw [storedPower_radau c method]
  have cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases cases v with rfl | rfl | rfl <;> norm_num [Temporal.quadratic, Matrix.cons_val_two]

/-- The exact native lower-bound limbs in metres, before outward rounding. -/
def wetDepthLower (c : Trajectory) : GraphFlux.Radical :=
  ⟨c.parametersQ.depth, -GraphWindImpulse.heightCap c⟩

theorem wetDepthLower_denotes (c : Trajectory) :
    GraphFlux.ExactSpectrum.realRadical (wetDepthLower c) =
      c.parameters.physical.1.depth - Real.sqrt 2 * (GraphWindImpulse.heightCap c : ℝ) := by
  simp only [wetDepthLower, GraphFlux.ExactSpectrum.realRadical_apply, Rat.cast_neg]
  change (c.parametersQ.depth : ℝ) + _ = (c.parametersQ.depth : ℝ) - _
  ring

theorem wetDepthLower_le_originalSeconds (c : Trajectory) {t : ℝ}
    (inside : t ∈ Set.Icc (GraphWindImpulse.startSeconds c)
      (GraphWindImpulse.startSeconds c + wordValue c.receipt.duration.bits.val)) (x : Horizontal) :
    GraphFlux.ExactSpectrum.realRadical (wetDepthLower c) ≤ c.parameters.physical.1.depth +
      GraphKinetic.storedGraph c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) x := by
  have normalized : (t - GraphWindImpulse.startSeconds c) / (c.duration : ℝ) ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr inside.1) c.duration_pos.le, (div_le_one c.duration_pos).2 ?_⟩
    rw [c.duration_word]
    linarith only [inside.2]
  have bound := GraphWindImpulse.heightCap_bound c normalized x
  rw [c.graph_stored] at bound
  rw [wetDepthLower_denotes]
  linarith only [(neg_le_of_abs_le bound)]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
