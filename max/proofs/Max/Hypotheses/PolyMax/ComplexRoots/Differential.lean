import Max.Hypotheses.PolyMax.ComplexRoots.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! # Polynomial differentials under substitution -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι κ : Type}

namespace CPoly

variable {f : Vec ι → ℂ}

theorem analytic_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : CPoly f) {v : E → Vec ι} {x : E}
    (a : ∀ i, AnalyticAt ℂ (fun z => v z i) x) :
    AnalyticAt ℂ (fun z => f (v z)) x := by
  induction h with
  | const c => exact analyticAt_const
  | coord i => exact a i
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

variable [Fintype ι]

theorem analytic (h : CPoly f) (x : Vec ι) : AnalyticAt ℂ f x :=
  h.analytic_comp (v := id) fun i => (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : ι => ℂ) i).analyticAt x

theorem direction (h : CPoly f) (v : Vec ι) :
    CPoly (fun z => fderiv ℂ f z v) := by
  induction h with
  | const c => simp only [fderiv_fun_const]; exact const 0
  | coord i =>
    have eq (z : Vec ι) : fderiv ℂ (fun w => w i) z v = v i := by
      rw [(hasFDerivAt_apply (𝕜 := ℂ) i z).fderiv]
      rfl
    simp_rw [eq]
    exact const _
  | @add f g hf hg a b =>
    have eq (z) : fderiv ℂ (fun w => f w + g w) z v =
        fderiv ℂ f z v + fderiv ℂ g z v := by
      rw [fderiv_fun_add (hf.analytic z).differentiableAt (hg.analytic z).differentiableAt]
      rfl
    simp_rw [eq]
    exact a.add b
  | @mul f g hf hg a b =>
    have eq (z) : fderiv ℂ (fun w => f w * g w) z v =
        f z * fderiv ℂ g z v + g z * fderiv ℂ f z v := by
      rw [fderiv_fun_mul (hf.analytic z).differentiableAt (hg.analytic z).differentiableAt]
      rfl
    simp_rw [eq]
    exact (hf.mul b).add (hg.mul a)

end CPoly

/-- Insert the pencil parameter before all spatial variables. -/
def join (t : ℂ) (x : Vec ι) : Vec (Option ι) := fun i => i.elim t x

namespace Pencil

variable {F : ℂ → Vec ι → Vec ι} {t : Vec κ → ℂ} {x : Vec κ → Vec ι}

theorem substitute (h : Pencil F) (ht : CPoly t) (hx : ∀ i, CPoly (fun w => x w i)) (j) :
    CPoly (fun w => F (t w) (x w) j) := by
  apply (h j).comp (v := fun w => join (t w) (x w))
  rintro (_|i)
  · exact ht
  exact hx i

variable [Fintype ι]

theorem analytic (h : Pencil F) (u : ℂ × Vec ι) :
    AnalyticAt ℂ (Function.uncurry F) u := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply (h i).analytic_comp (v := fun w : ℂ × Vec ι => join w.1 w.2)
  rintro (_|j)
  · exact analyticAt_fst
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt _).comp
    analyticAt_snd

theorem slice (h : Pencil F) (u : ℂ) (y : Vec ι) : AnalyticAt ℂ (F u) y :=
  analyticAt_pi_iff.mpr fun i => (h.substitute (CPoly.const u) (x := id) CPoly.coord i).analytic y

theorem directional (h : Pencil F) (v : Vec ι) (i : ι) :
    CPoly (fun z : Vec (Option ι) => fderiv ℂ (F (z none)) (z ∘ some) v i) := by
  let f := fun z : Vec (Option ι) => F (z none) (z ∘ some) i
  have eq (z : Vec (Option ι)) :
      fderiv ℂ (F (z none)) (z ∘ some) v i = fderiv ℂ f z (join 0 v) := by
    have hj : HasFDerivAt (join (z none)) (ContinuousLinearMap.pi fun j : Option ι =>
        j.elim 0 (fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k))
        (z ∘ some) := by
      apply hasFDerivAt_pi.mpr
      rintro (_|k)
      · exact hasFDerivAt_const _ _
      exact hasFDerivAt_apply _ _
    have base : join (z none) (z ∘ some) = z := by funext j; cases j <;> rfl
    have ha : DifferentiableAt ℂ f (join (z none) (z ∘ some)) :=
      ((h i).analytic _).differentiableAt
    have he := congrArg (fun L : Vec ι →L[ℂ] ℂ => L v)
      (ha.hasFDerivAt.comp _ hj).fderiv
    rw [base] at he
    have he' : fderiv ℂ (fun w => F (z none) w i) (z ∘ some) v =
        fderiv ℂ f z (join 0 v) := by
      rw [show (fun w => F (z none) w i) = f ∘ join (z none) from rfl,he,
        ContinuousLinearMap.comp_apply]
      apply congrArg (fderiv ℂ f z)
      funext j; cases j <;> rfl
    rw [fderiv_apply (h.slice _ _).differentiableAt] at he'
    exact he'
  simp_rw [eq]
  exact (h i).direction _

end Pencil

end
end Max.Hypotheses.PolyMax.ComplexRoots
