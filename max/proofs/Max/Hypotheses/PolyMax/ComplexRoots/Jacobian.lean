import Max.Hypotheses.PolyMax.ComplexRoots.Differential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The Jacobian inequation of a square polynomial pencil -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {ι κ : Type}

theorem CPoly.prod (s : Finset κ) {u : κ → Vec ι → ℂ} (h : ∀ i ∈ s, CPoly (u i)) :
    CPoly (fun z => ∏ i ∈ s, u i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using (CPoly.const (ι := ι) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι]

def jacobian (F : ℂ → Vec ι → Vec ι) (t : ℂ) (x : Vec ι) :=
  (LinearMap.toMatrix' (fderiv ℂ (F t) x).toLinearMap).det

variable {F : ℂ → Vec ι → Vec ι}

theorem jacobian_ne (t : ℂ) (x : Vec ι) :
    jacobian F t x ≠ 0 ↔ Function.Injective (fderiv ℂ (F t) x) := by
  rw [jacobian,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (fun v => (LinearMap.toMatrix' _).mulVec v) ↔ _
  simp only [LinearMap.toMatrix'_mulVec,ContinuousLinearMap.coe_coe]

theorem Pencil.jac (h : Pencil F) :
    CPoly (fun z : Vec (Option ι) => jacobian F (z none) (z ∘ some)) := by
  simp only [jacobian,Matrix.det_apply',LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
  refine CPoly.sum _ fun s _ => (CPoly.const _).mul ?_
  exact CPoly.prod _ fun i _ => h.directional _ _

theorem Pencil.open_regular (h : Pencil F) {t : ℂ} {x : Vec ι}
    (reg : Function.Injective (fderiv ℂ (F t) x)) :
    ∀ᶠ y in 𝓝 (t,x), Function.Injective (fderiv ℂ (F y.1) y.2) := by
  have a : AnalyticAt ℂ (fun y : ℂ × Vec ι => jacobian F y.1 y.2) (t,x) := by
    apply h.jac.analytic_comp (v := fun y : ℂ × Vec ι => join y.1 y.2)
    rintro (_|j)
    · exact analyticAt_fst
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt _).comp
      analyticAt_snd
  exact (a.continuousAt.eventually_ne ((jacobian_ne t x).mpr reg)).mono
    fun _ he => (jacobian_ne _ _).mp he

end
end Max.Hypotheses.PolyMax.ComplexRoots
