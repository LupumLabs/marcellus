import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePolar

/-! # Variation of one null moment under translation

The kth power contributes k times the node variation. Differentiating
the inverse radius adds one to twice this index in the radial part.
The output coordinate is unrestricted and the source charge may vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTranslation

open Complex Angular HeightAdaptiveConic HeightAdaptiveCofactors NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x a b : Space} {z : NullDirection} {F : Frame}

def path (x b : Space) (s : ℝ) := x + s • (-b)

theorem path_at (x b : Space) : path x b 0 = x := by simp [path]

theorem motion (x b : Space) : HasDerivAt (path x b) (-b) 0 := by
  exact (((hasDerivAt_id' (0:ℝ)).smul_const (-b)).const_add x).congr_deriv (one_smul ℝ _)

theorem distance (away : x ≠ a) (b : Space) :
    HasDerivAt (fun s => dist (path x b s) a) (-⟪b,normalize (x-a)⟫) 0 := by
  have d := (motion x b).sub_const a
  have ne : path x b 0-a ≠ 0 := by rw [path_at]; exact sub_ne_zero.mpr away
  have raw := HeightAdaptiveDerivative.norm_derivative d ne
  simp only [dist_eq_norm,path_at,inner_neg_right] at raw ⊢
  rw [NormedSpace.normalize,real_inner_smul_right,real_inner_comm (x-a) b]
  exact raw.congr_deriv (by ring)

theorem radial (away : x ≠ a) (q : ℝ) (b : Space) :
    HasDerivAt (fun s => (q / dist (path x b s) a : ℝ)) (q / dist x a^2*⟪b,normalize (x-a)⟫)
      0 := by
  have nz : dist (path x b 0) a ≠ 0 := by rw [path_at]; exact dist_ne_zero.mpr away
  exact ((hasDerivAt_const (0:ℝ) q).div (distance away b) nz).congr_deriv
    (by simp only [path_at]; ring)

theorem node (away : x ≠ a) (z : NullDirection) (t : ℝ) :
    z.scaledNode t a x = (-(t:ℂ)/dist x a)*z.coord (normalize (x-a)) := by
  rw [NullDirection.scaledNode,NullDirection.node_eq,NormedSpace.normalize,map_smul,real_smul,
    ← dist_eq_norm,ofReal_inv]
  have nz : (dist x a:ℂ) ≠ 0 := ofReal_ne_zero.mpr (dist_ne_zero.mpr away)
  field_simp

theorem change (away : x ≠ a) (z : NullDirection) (t : ℝ) (b : Space) :
    HasDerivAt (fun s => z.scaledNode t a (path x b s))
      ((t:ℂ)/(dist x a:ℂ)^2*(z.coord b-2*⟪b,normalize (x-a)⟫*z.coord (normalize (x-a)))) 0 := by
  have nz : (dist (path x b 0) a:ℂ)^2 ≠ 0 := by
    rw [path_at]
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (dist_ne_zero.mpr away))
  have d := z.coord.hasFDerivAt.comp_hasDerivAt 0 ((motion x b).sub_const a)
  have f := (d.div ((distance away b).ofReal_comp.pow 2) nz).const_mul (-(t:ℂ))
  simp only [NullDirection.scaledNode,NullDirection.node_eq]
  refine f.congr_deriv ?_
  have eq : z.coord (normalize (x-a)) =
      (dist x a:ℂ)⁻¹*z.coord (x-a) := by
    rw [NormedSpace.normalize,map_smul,real_smul,← dist_eq_norm,ofReal_inv]
  have ne : (dist x a:ℂ) ≠ 0 := ofReal_ne_zero.mpr (dist_ne_zero.mpr away)
  simp only [Function.comp_apply,path_at,map_neg,Pi.pow_apply,ofReal_neg,eq]
  push_cast
  field_simp
  ring

theorem term (away : x ≠ a) (e : ∀ y, z.coord y = base F y) (q t : ℝ) (b : Space) (k : ℕ) :
    HasDerivAt (fun s => (q / dist (path x b s) a : ℝ) *
        z.scaledNode t a (path x b s)^k)
      (((q/dist x a^2 * ((-t)/dist x a)^k : ℝ):ℂ)*component F (normalize (x-a)) b k) 0 := by
  refine ((radial away q b).ofReal_comp.mul ((change away z t b).pow k)).congr_deriv ?_
  simp only [path_at,Pi.pow_apply,node away,e,component]
  push_cast
  cases k <;> simp only [pow_succ,Nat.cast_succ,Nat.cast_zero,Nat.succ_sub_one,
    zero_tsub,pow_zero] <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTranslation
