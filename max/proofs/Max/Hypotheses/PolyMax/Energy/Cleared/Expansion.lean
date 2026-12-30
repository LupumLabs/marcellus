import Max.Hypotheses.PolyMax.Energy.Basic
import Max.Hypotheses.PolyMax.Index.Physical.Cleared
import Max.Hypotheses.PolyMax.Energy.Cleared.Matrix

/-! # Removing the diagonal singularities from the tilted energy gradient

For site i, split the cleared field into its i-th summand and the
cleared field with i omitted, multiplied by the i-th distance cube.
The degree-three matrix acts smoothly on the second term. Its action
on the radial first term cancels the remaining denominator exactly.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

namespace Clearing

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : ℝ :=
  Index.factor p (univ.erase i) x * q i

def rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  ∑ j ∈ univ.erase i, (Index.factor p ((univ.erase i).erase j) x * q j) • (x - p j)

def response (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  (-2 * coeff p q i x) • (x - p i) + matrix (x - p i) (rest p q i x)

def term (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  coeff p q i x • response p q i x

theorem smooth_coeff (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (coeff p q i) :=
  (Index.contDiff_factor p _).mul contDiff_const

theorem smooth_rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (rest p q i) :=
  ContDiff.sum (f := fun j x =>
    (Index.factor p ((univ.erase i).erase j) x * q j) • (x - p j))
      fun _ _ => ((Index.contDiff_factor p _).mul contDiff_const).smul
        (contDiff_id.sub contDiff_const)

theorem smooth_response (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (response p q i) :=
  ((contDiff_const.mul (smooth_coeff p q i)).smul (contDiff_id.sub contDiff_const)).add
    ((contDiff_matrix.comp (contDiff_id.sub contDiff_const)).clm_apply (smooth_rest p q i))

theorem smooth_term (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (term p q i) :=
  (smooth_coeff p q i).smul (smooth_response p q i)

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    Index.cleared p q x = coeff p q i x • (x - p i) + dist x (p i) ^ 3 • rest p q i x := by
  rw [Index.cleared, ← add_sum_erase _ _ (mem_univ i), rest, smul_sum]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro j hj
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ _⟩
  rw [smul_smul, Index.factor, Index.factor, ← mul_prod_erase _ _ hi, erase_right_comm, mul_assoc]

theorem dist_response (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    dist x (p i) ^ 3 • response p q i x = matrix (x - p i) (Index.cleared p q x) := by
  rw [response, split p q i, smul_add, map_add, map_smul, map_smul, matrix_self,
    ← dist_eq_norm, smul_smul, smul_smul]
  congr 2
  ring

theorem term_eq (q : Fin n → ℝ) (i : Fin n) (away : ∀ j, x ≠ p j) :
    term p q i x = Index.factor p univ x ^ 2 •
      ((q i / dist x (p i) ^ 3) • field p q x -
        (3 * q i / dist x (p i) ^ 5 * ⟪x - p i, field p q x⟫) • (x - p i)) := by
  have nz := (dist_pos.mpr (away i)).ne'
  apply smul_right_injective _ (pow_ne_zero 3 nz)
  dsimp only
  rw [term, smul_comm (dist x (p i) ^ 3), dist_response, Index.cleared_eq q away,
    map_smul, matrix_apply, ← dist_eq_norm]
  have h : Index.factor p univ x = dist x (p i) ^ 3 * Index.factor p (univ.erase i) x :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [h, coeff]
  simp only [smul_sub, smul_smul]
  congr 2 <;> field_simp

end Clearing

/-- A global extension of the tilted gradient multiplied by the product
of all sixth powers of the site distances. -/
def cleared (p : Fin n → Space) (q : Fin n → ℝ) (a x : Space) : Space :=
  (∑ i, Clearing.term p q i x) + ‖Index.cleared p q x‖ ^ 2 • a

theorem contDiff_cleared (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) :
    ContDiff ℝ 2 (cleared p q a) :=
  (ContDiff.sum (f := Clearing.term p q) (fun i _ => Clearing.smooth_term p q i)).add
    (((contDiff_norm_sq ℝ).comp (Index.contDiff_cleared p q)).smul contDiff_const)

theorem cleared_eq (q : Fin n → ℝ) (a : Space) (away : ∀ i, x ≠ p i) :
    cleared p q a x = Index.factor p univ x ^ 2 • tilted p q a x := by
  rw [cleared, tilted, jacobian_apply, smul_add, smul_sum, Index.cleared_eq q away,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul]
  exact congrArg (· + _) (sum_congr rfl fun i _ => Clearing.term_eq q i away)

end
end Max.Hypotheses.PolyMax.Energy
