import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Hall mode

In coordinates (bx, ux, by, uy) after velocity rephasing, the generator
is real but the storage offset may be any Hermitian matrix. At a finite
rate the performance penalty forces strict trace bounds even under weak
positivity. The calculation is for one mode only.
-/

namespace Mhd.HallCycleMode
noncomputable section

open Matrix
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Vec := Fin 4 → ℂ

def generator (s : ℝ) : Mat :=
  !![0, s, -(s : ℂ)^2, 0; -s, 0, 0, 0; (s : ℂ)^2, 0, 0, s; 0, 0, -s, 0]

def supply : Mat := diagonal ![-1,-1,7/5,7/5]

def affine (s : ℝ) (A : Mat) : Mat :=
  supply + (2 : ℂ) • (A * generator s - generator s * A)

/-- Performance on all complex vectors for the offset A = l(U - 6I/5). -/
def Weak (s l : ℝ) (A : Mat) : Prop :=
  ∀ x : Vec, 0 ≤ (star x ⬝ᵥ (affine s A *ᵥ x)).re -
    15 / (4*l^2) * (Complex.normSq ((A *ᵥ x) 2) + Complex.normSq ((A *ᵥ x) 3))

variable {s l : ℝ} {A : Mat}

private theorem diagonal_bound (hl : 0 < l) (h : Weak s l A) (i : Fin 4) :
    15 / (4*l^2) * (A 2 i).re^2 ≤ (affine s A i i).re := by
  have he : star (Pi.single i 1 : Vec) = Pi.single i 1 := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have ht := h (Pi.single i 1)
  rw [he, mulVec_single_one, mulVec_single_one, single_dotProduct, one_mul, col_apply,
    col_apply, col_apply] at ht
  apply le_trans _ (sub_nonneg.mp ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Complex.normSq_apply]
  nlinarith only [sq_nonneg (A 2 i).im, sq_nonneg (A 3 i).re, sq_nonneg (A 3 i).im]

private theorem real_symm (ha : A.IsHermitian) (i j : Fin 4) :
    (A j i).re = (A i j).re := by
  simpa [Complex.star_def] using congrArg Complex.re (ha.apply i j)

/-- Both polarization traces, including the cancellation of the two
unrestricted magnetic-velocity couplings. -/
theorem traces (s : ℝ) (ha : A.IsHermitian) :
    (affine s A 0 0).re + (affine s A 1 1).re = -2 + 4*s^2*(A 0 2).re ∧
    (affine s A 2 2).re + (affine s A 3 3).re = 14/5 - 4*s^2*(A 0 2).re ∧
    (affine s A 3 3).re = 7/5 + 4*s*(A 2 3).re := by
  norm_num [affine, supply, generator, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_four, sq,
    real_symm ha 0 1, real_symm ha 0 2, real_symm ha 2 3]
  constructor
  · ring
  · constructor <;> ring

/-- The scalar interval is open even for a weak terminal inequality. -/
theorem strict_interval (hl : 0 < l) (ha : A.IsHermitian) (h : Weak s l A) :
    1/2 < s^2*(A 0 2).re ∧ s^2*(A 0 2).re < 7/10 := by
  obtain ⟨hx,hy,hv⟩ := traces s ha
  have h₀ (i : Fin 4) : 0 ≤ (affine s A i i).re :=
    le_trans (by positivity) (diagonal_bound hl h i)
  have h₁ (i : Fin 4) (hi : (A 2 i).re ≠ 0) : 0 < (affine s A i i).re :=
    lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_ne_zero hi)) (diagonal_bound hl h i)
  constructor
  · have hp : (A 2 0).re ≠ 0 := by
      rw [real_symm ha 0 2]
      intro hz
      rw [hz] at hx
      linarith only [hx, h₀ 0, h₀ 1]
    linarith only [hx, h₁ 0 hp, h₀ 1]
  · have hv' : 0 < (affine s A 3 3).re := by
      by_cases hz : (A 2 3).re = 0
      · rw [hv, hz]
        norm_num
      · exact h₁ 3 hz
    linarith only [hy, h₀ 2, hv']

/-- The open storage interval I/2 < U < 2I written for A = l(U - 6I/5). -/
def StorageBounds (l : ℝ) (A : Mat) : Prop :=
  ∀ x : Vec, x ≠ 0 →
    let q := (star x ⬝ᵥ (A *ᵥ x)).re
    let n := (star x ⬝ᵥ x).re
    (-7/10)*l*n < q ∧ q < 4/5*l*n

/-- Testing the sum and difference of the two magnetic axes bounds the
cross entry by three quarters of the rate, independently of the stencil. -/
theorem rate_lower (hl : 0 < l) (ha : A.IsHermitian) (hb : StorageBounds l A)
    (h : Weak s l A) : 2 < 3*l*s^2 := by
  have plus := (hb ![1,0,1,0] (by intro he; simpa using congrFun he 0)).2
  have minus := (hb ![1,0,-1,0] (by intro he; simpa using congrFun he 0)).1
  norm_num [mulVec, dotProduct, Fin.sum_univ_four, Complex.star_def,
    real_symm ha 0 2] at plus minus
  have hu : (A 0 2).re ≤ 3*l/4 := by linarith only [plus,minus]
  linarith only [(strict_interval hl ha h).1, mul_le_mul_of_nonneg_left hu (sq_nonneg s)]

/-- Matched internal couplings cancel the off-diagonal affine entries. -/
def trial (s p : ℝ) : Mat :=
  let x := (s : ℂ)*p/2
  let w := (1 - (s : ℂ)^2/2)*p
  !![0,x,p,0; x,0,0,w; p,0,0,-x; 0,w,-x,0]

theorem trial_hermitian (s p : ℝ) : (trial s p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trial, Complex.star_def]

set_option maxHeartbeats 600000 in
theorem trial_diagonal (s p : ℝ) :
    affine s (trial s p) =
      let a := (-1 + 2*s^2*p : ℝ)
      let b := (7/5 - 2*s^2*p : ℝ)
      diagonal ![(a : ℂ),a,b,b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [affine, supply, generator, trial, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_four, diagonal_apply, Fin.ext_iff] <;> ring

/-- At the lower endpoint the affine residual is nonnegative on all
vectors, yet this very offset fails weak performance at every finite rate. -/
theorem endpoint_no_lift {p : ℝ} (hp : s^2*p = 1/2) :
    (∀ x : Vec, 0 ≤ (star x ⬝ᵥ (affine s (trial s p) *ᵥ x)).re) ∧
    ∀ l : ℝ, 0 < l → ¬ Weak s l (trial s p) := by
  constructor
  · intro x
    rw [trial_diagonal]
    have ha : -1 + 2*s^2*p = 0 := by linarith only [hp]
    have hb : 7/5 - 2*s^2*p = 2/5 := by linarith only [hp]
    norm_num [ha, hb, mulVec_diagonal, dotProduct, Fin.sum_univ_four, Complex.star_def]
    nlinarith only [sq_nonneg (x 2).re, sq_nonneg (x 3).re, sq_nonneg (x 2).im,
      sq_nonneg (x 3).im]
  · intro l hl hw
    have hx := (strict_interval hl (trial_hermitian s p) hw).1
    simp [trial, hp] at hx

end
end Mhd.HallCycleMode
