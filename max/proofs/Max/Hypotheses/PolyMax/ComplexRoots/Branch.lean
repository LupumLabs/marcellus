import Max.Hypotheses.PolyMax.ComplexRoots.Jacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Following a simple complex root in joint analytic parameters -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι]

/-- A simple root persists uniquely in a neighborhood in parameter and root
space. No assumption is made about other components of the fiber. -/
theorem Simple.local_branch {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {F : A → Vec ι → Vec ι} {t : A} {z : Vec ι} (hz : Simple (F t) z)
    (an : ∀ x, AnalyticAt ℂ (Function.uncurry F) x) :
    ∃ g : A → Vec ι, g t = z ∧ AnalyticAt ℂ g t ∧
      (∀ᶠ u in 𝓝 t, Simple (F u) (g u)) ∧
      ∀ᶠ w in 𝓝 (t,z), F w.1 w.2 = 0 → g w.1 = w.2 := by
  have hf : ContDiffAt ℂ ⊤ (Function.uncurry F) (t,z) := (an _).contDiffAt
  let inc := ContinuousLinearMap.inr ℂ A (Vec ι)
  have eq (u : A × Vec ι) :
      fderiv ℂ (Function.uncurry F) u ∘L inc = fderiv ℂ (F u.1) u.2 := by
    have hi := (hasFDerivAt_const (𝕜 := ℂ) u.1 u.2).prodMk (hasFDerivAt_id u.2)
    exact ((an _).differentiableAt.hasFDerivAt.comp u.2 hi).fderiv.symm
  have inv : (fderiv ℂ (Function.uncurry F) (t,z) ∘L inc).IsInvertible := by
    rw [eq]
    have bij : Function.Bijective (fderiv ℂ (F t) z).toLinearMap :=
      ⟨hz.regular,LinearMap.injective_iff_surjective.mp hz.regular⟩
    exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv,rfl⟩
  let g := hf.implicitFunction WithTop.top_ne_zero inv
  have base : g t = z := hf.implicitFunction_apply_self _ _
  have a : AnalyticAt ℂ g t := (hf.contDiffAt_implicitFunction _ _).analyticAt
  have ct : ContinuousAt (fun u => fderiv ℂ (Function.uncurry F) u ∘L inc) (t,z) :=
    (hf.continuousAt_fderiv WithTop.top_ne_zero).clm_comp continuousAt_const
  have reg : ∀ᶠ w in 𝓝 (t,z), Function.Injective (fderiv ℂ (F w.1) w.2) := by
    simp_rw [← eq]
    exact ct.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem
      (show Function.Injective (fderiv ℂ (Function.uncurry F) (t,z) ∘L inc) by
        rw [eq]; exact hz.regular))
  have cont : Tendsto (fun u => (u,g u)) (𝓝 t) (𝓝 (t,z)) := by
    rw [← base]
    exact continuousAt_id.prodMk a.continuousAt
  refine ⟨g,base,a,?_,?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunction WithTop.top_ne_zero inv,
      cont.eventually reg] with u sol regular
    exact ⟨sol.trans hz.root,regular⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction WithTop.top_ne_zero inv]
    with w hw root
  exact hw.mp (root.trans hz.root.symm)

variable {F : ℂ → Vec ι → Vec ι} {t : ℂ} {z : Vec ι}

/-- Only the selected root must be simple. Other components of the
fiber need not be discrete or bounded. -/
theorem Pencil.branch (h : Pencil F) (hz : Simple (F t) z) :
    ∃ g : ℂ → Vec ι, g t = z ∧ AnalyticAt ℂ g t ∧ ∀ᶠ u in 𝓝 t, Simple (F u) (g u) := by
  obtain ⟨g,base,a,sol,_⟩ := hz.local_branch h.analytic
  exact ⟨g,base,a,sol⟩

end
end Max.Hypotheses.PolyMax.ComplexRoots
