import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffine

/-! # Angular Jacobians of the frozen affine models

The same triple product appears with each denominator choice, with
the sign of the selected coordinate kept until taking absolute values.
No lower bound on the affine field norm enters the comparison.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffineJac

open RayVolume RayRatio RaySurface RayAffine
set_option autoImplicit false
noncomputable section

variable {M : Model} {C : Chart M} {k : Fin 3} {f : Plane → Space} {y : Plane}

def ratio (u v : Space) (k h : Fin 3) := (v h * u k - u h * v k) / (u k)^2

theorem cycle (u v w : Space) (k : Fin 3) :
    triple u v w =
      u k * (v (k+1)*w (k+2) - v (k+2)*w (k+1)) +
      u (k+1) * (v (k+2)*w k - v k*w (k+2)) +
      u (k+2) * (v k*w (k+1) - v (k+1)*w k) := by
  fin_cases k <;> simp only [triple,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    zero_add,show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] <;> ring

theorem wedge (u v w : Space) (nz : u k ≠ 0) :
    ratio u v k (k+1) * ratio u w k (k+2) - ratio u w k (k+1) * ratio u v k (k+2) =
      triple u v w / (u k)^3 := by
  rw [cycle u v w k]
  unfold ratio
  field_simp
  ring

theorem exact (hf : ContDiffAt ℝ 1 f y) (ok : Legal (test C k) (f y)) :
    let D := fderiv ℝ f y
    (fderiv ℝ (probe (test C k) ∘ f) y).det =
      triple (value M (f y)) (M.J (D fst)) (M.J (D snd)) / (C.U (value M (f y)) k)^3 := by
  have nz : C.U (value M (f y)) k ≠ 0 := by rw [← den_eq C k (k+1)]; exact ok.1.1
  have d (h : Fin 3) := ((RayRatio.smooth (r := entry C k h) (x := f y)
    (by rwa [den_eq])).differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [show fderiv ℝ (probe (test C k) ∘ f) y = _ from ((d (k+1)).prodMk (d (k+2))).fderiv,jac]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    RayAffine.differential C nz]
  exact (wedge _ _ _ nz).trans (by rw [C.ok.preserve])

theorem upper (hf : ContDiffAt ℝ 1 f y) (ok : Legal (test C k) (f y)) :
    let D := fderiv ℝ f y
    |triple (value M (f y)) (M.J (D fst)) (M.J (D snd))| ≤
      (2 * ‖value M (f y)‖)^3 * |(fderiv ℝ (probe (test C k) ∘ f) y).det| := by
  have nz : C.U (value M (f y)) k ≠ 0 := by rw [← den_eq C k (k+1)]; exact ok.1.1
  dsimp only
  rw [exact hf ok,abs_div,abs_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (C.ok.small (value M (f y)) k) 3) (by positivity))
  exact le_of_eq (mul_div_cancel₀ _ (pow_ne_zero _ (abs_ne_zero.mpr nz))).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffineJac
