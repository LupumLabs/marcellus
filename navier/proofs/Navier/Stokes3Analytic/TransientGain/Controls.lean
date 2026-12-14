import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact two-dimensional controls for the spectral, metric and compression claims. -/

namespace Navier.Stokes3Analytic.TransientGain.Controls

open Matrix

abbrev State := Fin 2 → ℝ
abbrev Generator := Matrix (Fin 2) (Fin 2) ℝ

/-- The diagonal control has `c = 0`, and the transient control has `c = 4`. -/
def generator (c : ℝ) : Generator := !![-1, c; 0, -2]

noncomputable def propagator (c t : ℝ) : Generator :=
  !![Real.exp (-t), c * (Real.exp (-t) - Real.exp (-2 * t)); 0, Real.exp (-2 * t)]

noncomputable def energy (x : State) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem propagator_zero (c : ℝ) : propagator c 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [propagator]

theorem propagator_add (c s t : ℝ) :
    propagator c (s + t) = propagator c s * propagator c t := by
  rw [propagator, propagator, propagator, Matrix.mul_fin_two, neg_add, mul_add,
    Real.exp_add, Real.exp_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals ring

private theorem propagator_apply_first (c t : ℝ) (x : State) :
    (propagator c t *ᵥ x) 0 =
      Real.exp (-t) * x 0 + c * (Real.exp (-t) - Real.exp (-2 * t)) * x 1 := by
  simp [propagator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem propagator_apply_second (c t : ℝ) (x : State) :
    (propagator c t *ᵥ x) 1 = Real.exp (-2 * t) * x 1 := by
  simp [propagator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The displayed semigroup solves the control's linear evolution. -/
theorem propagator_hasDerivAt (c t : ℝ) (x : State) :
    HasDerivAt (fun s => propagator c s *ᵥ x) (generator c *ᵥ (propagator c t *ᵥ x)) t := by
  have h₁ : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  have h₂ : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · change HasDerivAt (fun s => (propagator c s *ᵥ x) 0)
      ((generator c *ᵥ (propagator c t *ᵥ x)) 0) t
    have hd : (generator c *ᵥ (propagator c t *ᵥ x)) 0 =
        -Real.exp (-t) * x 0 + c * (-Real.exp (-t) - -2 * Real.exp (-2 * t)) * x 1 := by
      simp [generator, propagator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    simp_rw [propagator_apply_first, hd]
    exact (h₁.mul_const (x 0)).add (((h₁.sub h₂).const_mul c).mul_const (x 1))
  · simpa [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, propagator, mul_assoc]
      using h₂.mul_const (x 1)

/-- The entire complex spectrum consists of the two negative diagonal entries. -/
theorem generator_spectrum (c : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((generator c).map Complex.ofRealHom) ↔ z = -1 ∨ z = -2 := by
  have hmap : (generator c).map Complex.ofRealHom = !![(-1 : ℂ), (c : ℂ); 0, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator]
  rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two,
    Polynomial.IsRoot.def, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_zero, sub_zero]
  have heq : z ^ 2 - (-1 + -2) * z + (-1) * (-2) = (z + 1) * (z + 2) := by ring
  rw [heq, mul_eq_zero]
  simp only [add_eq_zero_iff_eq_neg]

theorem spectrum_real_part_negative (c : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((generator c).map Complex.ofRealHom)) : z.re < 0 := by
  rcases (generator_spectrum c z).mp hz with rfl | rfl <;> norm_num

theorem log_two_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem propagator_log_two (c : ℝ) :
    propagator c (Real.log 2) = !![1 / 2, c / 4; 0, 1 / 4] := by
  have h₁ : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h₂ : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, h₁]
    norm_num
  unfold propagator
  rw [h₁, h₂]
  rw [show c * (1 / 2 - 1 / 4) = c / 4 by ring]

def e1 : State := ![1, 0]
def e2 : State := ![0, 1]

theorem diagonal_control :
    energy (propagator 0 (Real.log 2) *ᵥ e2) / energy e2 = 1 / 16 := by
  rw [propagator_log_two]
  norm_num [energy, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem triangular_control :
    energy (propagator 4 (Real.log 2) *ᵥ e2) / energy e2 = 17 / 16 := by
  rw [propagator_log_two]
  norm_num [energy, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A strictly negative spectrum alone allows gain above one. -/
theorem negative_spectrum_allows_growth :
    (∀ z ∈ spectrum ℂ ((generator 4).map Complex.ofRealHom), z.re < 0) ∧
      ∃ t > 0, 1 < energy (propagator 4 t *ᵥ e2) / energy e2 := by
  refine ⟨fun _ hz => spectrum_real_part_negative 4 hz, Real.log 2, log_two_positive, ?_⟩
  rw [triangular_control]
  norm_num

def retained : Generator := !![1, 0; 0, 0]
def omitted : Generator := !![0, 0; 0, 1]

theorem triangular_compression :
    retained * propagator 4 (Real.log 2) * retained = !![1 / 2, 0; 0, 0] := by
  rw [propagator_log_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [retained, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every retained-only input gives the compressed bound with equality. -/
theorem triangular_retained_energy (x : State) (hx : x 1 = 0) :
    energy (propagator 4 (Real.log 2) *ᵥ x) = (1 / 4) * energy x := by
  rw [propagator_log_two]
  simp [energy, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx]
  ring

/-- Initially omitted data can enter the retained output as well as survive in the tail. -/
theorem triangular_omitted_input :
    retained *ᵥ e2 = 0 ∧
    energy (retained *ᵥ (propagator 4 (Real.log 2) *ᵥ e2)) = 1 ∧
    energy (omitted *ᵥ (propagator 4 (Real.log 2) *ᵥ e2)) = 1 / 16 ∧
    (1 / 4) * energy e2 < energy (propagator 4 (Real.log 2) *ᵥ e2) := by
  rw [propagator_log_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [retained, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals
    norm_num [energy, retained, omitted, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- This frame's columns use the physical coordinate scale of the diagonal control. -/
def frame : Generator := !![1, 5; 0, 1]

theorem frame_gram : frame.transpose * frame = !![1, 5; 5, 26] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, Matrix.mul_apply, Fin.sum_univ_two]

theorem frame_generator : frame * generator 5 = generator 0 * frame := by
  norm_num [frame, generator]

theorem frame_propagator (t : ℝ) : frame * propagator 5 t = propagator 0 t * frame := by
  simp [frame, propagator]
  ring

noncomputable def physicalEnergy (x : State) : ℝ := energy (frame *ᵥ x)

theorem physicalEnergy_eq_gram (x : State) :
    physicalEnergy x = x 0 ^ 2 + 10 * x 0 * x 1 + 26 * x 1 ^ 2 := by
  simp [physicalEnergy, energy, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The raw-coordinate gain creates a false positive on the same input. -/
theorem frame_e2_energy :
    energy (propagator 5 (Real.log 2) *ᵥ e2) / energy e2 = 13 / 8 ∧
    physicalEnergy e2 = 26 ∧
    physicalEnergy (propagator 5 (Real.log 2) *ᵥ e2) = 101 / 16 ∧
    physicalEnergy (propagator 5 (Real.log 2) *ᵥ e2) / physicalEnergy e2 = 101 / 416 := by
  rw [propagator_log_two]
  norm_num [physicalEnergy, energy, frame, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The physical squared-energy bound is valid over the entire coordinate space. -/
theorem frame_physical_bound (x : State) :
    physicalEnergy (propagator 5 (Real.log 2) *ᵥ x) ≤ (1 / 4) * physicalEnergy x := by
  have h : (1 / 4) * physicalEnergy x - physicalEnergy (propagator 5 (Real.log 2) *ᵥ x) =
      (3 / 16) * x 1 ^ 2 := by
    rw [propagator_log_two]
    simp [physicalEnergy, energy, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hnonneg : 0 ≤ (3 / 16) * x 1 ^ 2 := by positivity
  linarith

theorem frame_physical_bound_attained :
    physicalEnergy e1 = 1 ∧ physicalEnergy (propagator 5 (Real.log 2) *ᵥ e1) = 1 / 4 := by
  rw [propagator_log_two]
  norm_num [physicalEnergy, energy, frame, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Navier.Stokes3Analytic.TransientGain.Controls
