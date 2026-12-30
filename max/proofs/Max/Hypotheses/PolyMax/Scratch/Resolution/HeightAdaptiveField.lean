import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProfile
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # A polynomial field attaining the signed moment example

The first two components are the real and negative imaginary parts of a
holomorphic polynomial with simple zeros on the observation line. The
remaining terms restore a uniform pair of transverse coefficients without
changing the divergence. This is a test of harmonic interpolation. There is
no finite Coulomb representation hypothesis in this construction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveField

open HeightAdaptiveNodes HeightAdaptiveProfile Complex Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {d : ℕ}

def sample (d : ℕ) : ℂ[X] :=
  C ((4:ℂ)⁻¹^d) * ∏ j ∈ range (d+1), (X - C (node d j : ℂ))

def axisMap : Space →L[ℝ] ℂ :=
  ofRealCLM.comp (EuclideanSpace.proj 0) + I • ofRealCLM.comp (EuclideanSpace.proj 1)

theorem point (v : Space) : axisMap v = v 0 + I*(v 1:ℂ) := rfl

theorem coord (i : Fin (d+1)) : axisMap (rows d i) = node d i := by
  rw [point,axis,transverse _ (by decide : (1:Fin 3) ≠ 0)]
  simp

theorem zero (i : Fin (d+1)) : eval (axisMap (rows d i)) (sample d) = 0 := by
  rw [coord,sample,eval_mul,eval_prod]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_range.mpr i.isLt) (by simp))

theorem derivative (i : Fin (d+1)) :
    eval (axisMap (rows d i)) (Polynomial.derivative (sample d)) =
      HeightAdaptiveNodes.slope d i := by
  let g (j : ℕ) : ℂ[X] := X - C (node d j : ℂ)
  have eq : sample d = C ((4:ℂ)⁻¹^d) * (g i * ∏ j ∈ rest d i, g j) := by
    rw [rest,mul_prod_erase _ g (mem_range.mpr i.isLt)]
    rfl
  rw [eq,coord,derivative_C_mul,derivative_mul,eval_mul,eval_C,eval_add,eval_mul,
    eval_prod,eval_mul]
  simp [g,HeightAdaptiveNodes.slope,Complex.ofReal_prod]

theorem primitive (P : ℂ[X]) : ∃ Q, Polynomial.derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q p q =>
    obtain ⟨a,rfl⟩ := p
    obtain ⟨b,rfl⟩ := q
    exact ⟨a+b,map_add ..⟩
  | monomial k a =>
    refine ⟨monomial (k+1) (a/(↑(k+1 : ℕ):ℂ)),?_⟩
    rw [derivative_monomial,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
    rfl

def force (P : ℂ[X]) (x : Space) : Space :=
  WithLp.toLp 2 ![(eval (axisMap x) P).re, -(eval (axisMap x) P).im - x 1, x 2]

theorem root (i : Fin (d+1)) : force (sample d) (rows d i) = 0 := by
  rw [force,zero]
  ext j
  fin_cases j <;> simp [rows]

theorem smooth (P : ℂ[X]) : ContDiff ℝ 2 (fun x => eval (axisMap x) P) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q => simpa only [eval_add] using p.add q
  | monomial k a =>
    simp only [eval_monomial]
    exact contDiff_const.mul (axisMap.contDiff.pow k)

theorem regular (P : ℂ[X]) (x : Space) : DifferentiableAt ℝ (force P) x := by
  have h : ContDiff ℝ 2 (force P) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact reCLM.contDiff.comp (smooth P)
    · exact (imCLM.contDiff.comp (smooth P)).neg.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff
  exact h.differentiable (by decide) x

def linear (P : ℂ[X]) (x : Space) : Space →L[ℝ] ℂ :=
  ((ContinuousLinearMap.toSpanSingleton ℂ
    (eval (axisMap x) (Polynomial.derivative P))).restrictScalars ℝ).comp axisMap

theorem diff (P : ℂ[X]) (x : Space) :
    HasFDerivAt (fun t => eval (axisMap t) P) (linear P x) x :=
  ((P.hasDerivAt (axisMap x)).hasFDerivAt.restrictScalars ℝ).comp x axisMap.hasFDerivAt

theorem expand (P : ℂ[X]) (x v : Space) :
    linear P x v = axisMap v * eval (axisMap x) (Polynomial.derivative P) := rfl

theorem action (P : ℂ[X]) (x v : Space) :
    fderiv ℝ (force P) x v =
      WithLp.toLp 2 ![(linear P x v).re,-(linear P x v).im-v 1,v 2] := by
  have proj (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
    (regular P x).hasFDerivAt
  ext j
  fin_cases j
  · exact DFunLike.congr_fun ((proj 0).unique (reCLM.hasFDerivAt.comp x (diff P x))) v
  · exact DFunLike.congr_fun ((proj 1).unique
      ((imCLM.hasFDerivAt.comp x (diff P x)).neg.sub
        (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt)) v
  · exact DFunLike.congr_fun ((proj 2).unique
      (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt) v

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveField
