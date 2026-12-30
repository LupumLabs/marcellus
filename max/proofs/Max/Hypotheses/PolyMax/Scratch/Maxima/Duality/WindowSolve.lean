import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowBlock
import Mathlib.Topology.Instances.Matrix

/-! # Continuous interpolation of the contact rows

Fix the first two weights and solve the other eight from the eight contact
equations. Invertibility is required only at the base pair. This local test
does not assume constant rank on all admissible configurations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSolve

open WindowBlock Filter Topology
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {p : Pair} {W : Data}

set_option maxHeartbeats 1800000 in
private theorem add (z : Ray) (W U : Data) : rows (W + U) z = rows W z + rows U z := by
  ext i
  fin_cases i <;> simp [rows, matrix, slope, offset, Schur.form] <;> ring

set_option maxHeartbeats 1800000 in
private theorem scale (z : Ray) (s : ℝ) (W : Data) :
    rows (s • W) z = s • rows W z := by
  ext i
  fin_cases i <;> simp [rows, matrix, slope, offset, Schur.form] <;> ring

/-- A square linear system with the first two weights as the first two rows. -/
def system (p : Pair) : Data →ₗ[ℝ] Data where
  toFun W := ![W 0, W 1, rows W p.1 0, rows W p.1 1, rows W p.1 2, rows W p.1 3,
    rows W p.2 0, rows W p.2 1, rows W p.2 2, rows W p.2 3]
  map_add' W U := by ext i; fin_cases i <;> simp [add]
  map_smul' s W := by ext i; fin_cases i <;> simp [scale]

/-- The last eight prescribed values are zero. -/
def rhs (W : Data) : Data := ![W 0, W 1, 0, 0, 0, 0, 0, 0, 0, 0]

theorem base (a : Hit W p.1) (b : Hit W p.2) : system p W = rhs W := by
  unfold Hit at a b
  simp [system, rhs, a, b]

theorem equations {U : Data} (h : system p W = rhs U) : Hit W p.1 ∧ Hit W p.2 := by
  have e (i) := congrFun h i
  constructor
  · ext i
    fin_cases i
    exacts [e 2, e 3, e 4, e 5]
  ext i
  fin_cases i
  exacts [e 6, e 7, e 8, e 9]

/-- The coefficient matrix of the interpolation system. -/
def coeff (p : Pair) : Matrix (Fin 10) (Fin 10) ℝ := LinearMap.toMatrix' (system p)

/-- The interpolated weights, used near points of invertibility. -/
def solve (W : Data) (p : Pair) : Data := (coeff p)⁻¹ *ᵥ rhs W

theorem unit (inj : Function.Injective (system p)) : IsUnit (coeff p).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro V U h
  exact inj (by simpa only [coeff, LinearMap.toMatrix'_mulVec] using h)

theorem correct (W : Data) (u : IsUnit (coeff p).det) : system p (solve W p) = rhs W := by
  rw [← LinearMap.toMatrix'_mulVec, solve, ← coeff, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec]

theorem initial (inj : Function.Injective (system p)) (a : Hit W p.1) (b : Hit W p.2) :
    solve W p = W := inj ((correct W (unit inj)).trans (base a b).symm)

private theorem continuous_rows (W : Data) (i : Fin 4) : Continuous (fun z => rows W z i) := by
  fin_cases i <;> simp [rows, matrix, slope, offset, height, Schur.form] <;> fun_prop

private theorem continuous_system (W : Data) (i : Fin 10) :
    Continuous (fun p => system p W i) := by
  have fst (j : Fin 4) := (continuous_rows W j).comp (@continuous_fst Ray Ray _ _)
  have snd (j : Fin 4) := (continuous_rows W j).comp (@continuous_snd Ray Ray _ _)
  fin_cases i
  exacts [continuous_const, continuous_const, fst 0, fst 1, fst 2, fst 3,
    snd 0, snd 1, snd 2, snd 3]

theorem continuous_coeff : Continuous coeff :=
  continuous_matrix fun i j => by
    simp only [coeff, LinearMap.toMatrix'_apply]
    exact continuous_system _ _

theorem continuous (W : Data) (inj : Function.Injective (system p)) :
    ContinuousAt (solve W) p := by
  have c : ContinuousAt Ring.inverse (coeff p).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (unit inj).ne_zero
  have f : Continuous (fun A : Matrix (Fin 10) (Fin 10) ℝ => A *ᵥ rhs W) :=
    continuous_id.matrix_mulVec continuous_const
  exact f.continuousAt.comp ((continuousAt_matrix_inv _ c).comp continuous_coeff.continuousAt)

/-- Both moving contacts hold identically in some neighborhood. -/
theorem near (W : Data) (inj : Function.Injective (system p)) :
    ∀ᶠ q in 𝓝 p, Hit (solve W q) q.1 ∧ Hit (solve W q) q.2 := by
  filter_upwards [continuous_coeff.matrix_det.continuousAt.eventually_ne (unit inj).ne_zero]
    with q hq using equations (correct W (isUnit_iff_ne_zero.mpr hq))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSolve
