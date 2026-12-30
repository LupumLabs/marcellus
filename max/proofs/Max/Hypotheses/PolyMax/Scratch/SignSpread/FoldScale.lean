import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAtom
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Normalize the displacement of each site separately

A spatial step in units of the nearest gap moves every scaled site
direction by at most the length of that step. The two-site map is a
contraction for the product norm, even at arbitrarily different radii.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldScale

open Resolution.SplitScale FoldUniform FoldJet

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] {p : Fin n → Space} {x : Space}

def point (p : Fin n → Space) (x v : Space) := x + gap p x • v

def vec (p : Fin n → Space) (x : Space) (j : Fin n) (v : Space) :=
  (dist x (p j))⁻¹ • (point p x v - p j)

def pair (p : Fin n → Space) (x : Space) (i j : Fin n) (v : Space) : Pair :=
  (vec p x i v,vec p x j v)

theorem recover (off : ∀ j, x ≠ p j) (j : Fin n) (v : Space) :
    point p x v - p j = dist x (p j) • vec p x j v := by
  rw [vec,smul_inv_smul₀ (dist_ne_zero.mpr (off j))]

theorem length (off : ∀ j, x ≠ p j) (j : Fin n) (v : Space) :
    dist (point p x v) (p j) = dist x (p j)*‖vec p x j v‖ := by
  rw [dist_eq_norm,recover off,norm_smul,Real.norm_eq_abs,abs_of_nonneg dist_nonneg]

theorem unit (off : ∀ j, x ≠ p j) (j : Fin n) : ‖vec p x j 0‖ = 1 := by
  rw [vec,point,smul_zero,add_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (inv_nonneg.mpr dist_nonneg),← dist_eq_norm,inv_mul_cancel₀ (dist_ne_zero.mpr (off j))]

def move (p : Fin n → Space) (x : Space) (j : Fin n) : Space →L[ℝ] Space :=
  (gap p x / dist x (p j)) • ContinuousLinearMap.id ℝ Space

theorem step (p : Fin n → Space) (x : Space) (j : Fin n) (v : Space) :
    vec p x j v = vec p x j 0 + move p x j v := by
  simp only [vec,point,move,smul_zero,add_zero,_root_.smul_apply,
    ContinuousLinearMap.id_apply,div_eq_mul_inv,mul_comm (gap p x),mul_smul]
  rw [add_sub_right_comm,smul_add]

theorem short (off : ∀ j, x ≠ p j) (j : Fin n) (v : Space) : ‖move p x j v‖ ≤ ‖v‖ := by
  have pos := dist_pos.mpr (off j)
  have gp := gap_pos off
  rw [move,_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one pos).mpr (nearest p x j))

theorem pull {C : ℝ} {k : Pair → ℝ} (h : Uniform k C) (off : ∀ j, x ≠ p j) (i j : Fin n) :
    Bound (fun v => k (pair p x i j v)) C := by
  let L := (move p x i).prod (move p x j)
  have eq : pair p x i j = fun v => pair p x i j 0 + L v := by
    funext v
    exact Prod.ext (step p x i v) (step p x j v)
  rw [eq]
  refine h (pair p x i j 0) (unit off i) (unit off j) L ?_
  intro v
  rw [Prod.norm_def]
  exact max_le (short off i v) (short off j v)

theorem distance (off : ∀ j, x ≠ p j) (v : Space) :
    dist x (point p x v) = gap p x*‖v‖ := by
  rw [dist_comm,dist_eq_norm,point,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (gap_pos off)]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldScale
