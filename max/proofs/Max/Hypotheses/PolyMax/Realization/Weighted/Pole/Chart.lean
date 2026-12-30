import Max.Hypotheses.PolyMax.Realization.Weighted.Pole.Response
import Max.Hypotheses.PolyMax.Realization.Weighted.Solve
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A smooth chart at the limiting pole

We remove the common normalizing factor from all weights. The parameter
is translated so that the limiting value corresponds to zero.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted.Pole

open Complex Topology Filter Finset

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

def output (D : ℕ) (a : ℝ) (p : Fin (2*L) → ℂ) :=
  data D p (fun j => Fourier.sign j * gain a (p j))

def system (D L : ℕ) (v : ℝ × Data D) :=
  output D (1+v.1) (deform (L := L) v.2)

private theorem at_pole (L : ℕ) (x : Data D) :
    system D L (0,x) =
      ((signal L 0 x).re, fun m : Fin D => signal L (m.val+1) x) := by
  simp [system, output, data, signal, re_sum]

private theorem zero (h : D < L) : system D L (0,0) = 0 := by
  rw [at_pole, signal_zero h 0 (by omega)]
  exact Prod.ext (by simp) (funext fun m => signal_zero h _ m.isLt)

private theorem derivative (h : D < L) : HasFDerivAt (fun x => system D L (0,x))
    (ContinuousLinearEquiv.refl ℝ (Data D) : Data D →L[ℝ] Data D) 0 := by
  simp_rw [at_pole]
  have real := reCLM.hasFDerivAt.comp 0 (mass_deriv h)
  have complex := hasFDerivAt_pi.mpr (positive_deriv h)
  refine (real.prodMk complex).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  exact Prod.ext (ofReal_re x.1) rfl

private theorem radicand (j : Fin (2*L)) :
    1 - 2 * (1 + (0:ℝ)) * (deform (0:Data D) j).re + (1 + (0:ℝ))^2 ≠ 0 := by
  rw [deform_zero]
  have sq : (node j).re * (node j).re + (node j).im * (node j).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, unit, one_pow]
  intro h
  have re : (node j).re = 1 := by linarith
  rw [re] at sq
  nlinarith [sq_pos_of_ne_zero (imag j)]

private theorem smooth (D L : ℕ) : ContDiffAt ℝ 2 (system D L) (0,0) := by
  let E := ℝ × Data D
  have arg (i : Fin (2*L)) : ContDiffAt ℝ 2 (fun v : E => deform v.2 i) (0,0) :=
    (contDiffAt_apply ℝ ℂ i _).comp _ ((deform_smooth D L).contDiffAt.comp _ contDiffAt_snd)
  have c (i : Fin (2*L)) : ContDiffAt ℝ 2
      (fun v : E => Fourier.sign i * gain (1+v.1) (deform v.2 i)) (0,0) := by
    have t : ContDiffAt ℝ 2 (fun v : E => 1+v.1) (0,0) := contDiffAt_const.add contDiffAt_fst
    apply contDiffAt_const.mul
    exact ((contDiffAt_const.sub
      ((contDiffAt_const.mul t).mul (reCLM.contDiff.contDiffAt.comp _ (arg i)))).add
      (t.pow 2)).sqrt (radicand i)
  unfold system output data
  apply ContDiffAt.prodMk
  · exact ContDiffAt.sum fun i _ => c i
  · apply contDiffAt_pi.mpr
    intro m
    exact ContDiffAt.sum fun i _ =>
      (ofRealCLM.contDiff.contDiffAt.comp _ (c i)).mul ((arg i).pow (m.val+1))

/-- First invert the zero-parameter map itself, then retain that
coordinate system while moving the parameter. -/
theorem solve_pole (h : D < L) :
    ∃ g : ℝ × Data D → Data D, g (0,0) = 0 ∧ ContDiffAt ℝ 2 g (0,0) ∧
      ∀ᶠ v in 𝓝 ((0:ℝ),(0:Data D)), system D L (v.1,g v) = v.2 := by
  let F (x : Data D) := system D L (0,x)
  have z : F 0 = 0 := zero h
  have cf : ContDiffAt ℝ 2 F 0 :=
    (smooth D L).comp (f := fun x => (0,x)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let r := cf.localInverse (derivative h) hn
  have base : r 0 = 0 := by
    have : r (F 0) = 0 := cf.localInverse_apply_image (derivative h) hn
    rwa [z] at this
  have cr : ContDiffAt ℝ 2 r 0 := by
    have : ContDiffAt ℝ 2 r (F 0) := cf.to_localInverse (derivative h) hn
    rwa [z] at this
  have inv : ∀ᶠ x in 𝓝 (F 0), F (r x) = x :=
    (cf.hasStrictFDerivAt' (derivative h) hn).eventually_right_inverse
  rw [z] at inv
  let G (v : ℝ × Data D) := system D L (v.1,r v.2)
  have cg : ContDiffAt ℝ 2 G (0,0) := by
    have cs : ContDiffAt ℝ 2 (system D L) (0,r 0) := by rw [base]; exact smooth _ _
    exact cs.comp (f := fun v : ℝ × Data D => (v.1,r v.2)) _
      (contDiffAt_fst.prodMk (cr.comp (f := @Prod.snd ℝ (Data D)) (0,0) contDiffAt_snd))
  obtain ⟨g,g0,cd,good⟩ := solve (B := ContinuousLinearMap.id ℝ (Data D)) cg
    Function.injective_id inv
  refine ⟨r ∘ g, by rw [Function.comp_apply, g0, base], ?_, good⟩
  have cr' : ContDiffAt ℝ 2 r (g (0,0)) := by rwa [g0]
  exact cr'.comp _ cd

end
end Max.Hypotheses.PolyMax.Realization.Weighted.Pole
