import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

/-! # The projected field and its angular Jacobian

The two Jacobians have the same cofactor and the same spatial
tangent factor. Multiplying inequalities instead of dividing by these
factors handles rank loss and vanishing coordinate area exactly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldProjection

open Electrostatics RayVolume RayControl RayRadial RayAdjugate RayNormal
open RaySurface RayAtlas RayIntegral RayBudget
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {f : Plane → Space} {y : Plane} {k : Fin 3} {w : ℝ}

def image (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin 3) := drop k ∘ field p q

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (k : Fin 3) :
    ContDiffAt ℝ 1 (image p q k) x :=
  (drop k).contDiff.contDiffAt.comp x (analyticAt_field off q).contDiffAt

theorem component (e : Space) (k : Fin 3) : ⟪basis k,e⟫ = e k := by
  simp [basis,PiLp.inner_apply]

theorem projected (off : ∀ i, f y ≠ p i) (hf : ContDiffAt ℝ 1 f y)
    (q : Fin n → ℝ) (k : Fin 3) :
    (fderiv ℝ (image p q k ∘ f) y).det =
      tangent f y (action (fderiv ℝ (field p q) (f y)) (basis k)) := by
  let J := fderiv ℝ (field p q) (f y)
  let L := J.comp (fderiv ℝ f y)
  have der := ((analyticAt_field off q).differentiableAt.hasFDerivAt.comp y
    (hf.differentiableAt one_ne_zero).hasFDerivAt)
  have d : fderiv ℝ (image p q k ∘ f) y = (drop k).comp L :=
    ((drop k).hasFDerivAt.comp y der).fderiv
  rw [d]
  have h := RayRadial.split (basis k) L
  simp [basis] at h
  rw [← h,← EuclideanSpace.basisFun_apply]
  exact transfer (trace_fderiv_field off q) (basis k) (fderiv ℝ f y fst) (fderiv ℝ f y snd)

theorem absolute (off : ∀ i, f y ≠ p i) (hf : ContDiffAt ℝ 1 f y)
    (axis : Axis p q (f y) e) (k : Fin 3) :
    |(fderiv ℝ (image p q k ∘ f) y).det| =
      ‖fderiv ℝ (field p q) (f y)‖^2 * |e k| * |tangent f y e| := by
  rw [projected off hf,RayKernel.action_eq (symmetric_fderiv_field off q)
    (trace_fderiv_field off q) axis.1 axis.2,map_smul,smul_eq_mul,component,
    abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]

theorem compare (ok : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (inside : bearing p q (f y) ∈ square) (axis : Axis p q (f y) e)
    (view : 1 ≤ 4*|e k|) (pos : 0 ≤ w)
    (paid : 32 * |⟪field p q (f y),e⟫| ≤ w * ‖field p q (f y)‖^3) :
    |(fderiv ℝ (bearing p q ∘ f) y).det| ≤
      |(fderiv ℝ (image p q k ∘ f) y).det| * w := by
  have live := ok.2
  have h := paid.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (RayRows.amplitude ok inside) 3) pos)
  have bound : |⟪field p q (f y),e⟫| ≤ |e k| * w * (field p q (f y) 0)^3 := by
    linarith only [h,mul_le_mul_of_nonneg_right view
      (mul_nonneg pos (pow_nonneg live.le 3))]
  rw [RayNormal.absolute ok hf axis,absolute ok.1.1 hf axis,div_le_iff₀ (pow_pos live 3)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (sq_nonneg _))
    (abs_nonneg _)).trans_eq
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldProjection
