import Max.Hypotheses.PolyMax.Curve
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! # A rational parametrization cannot pause on an interval

A second distinct image point suffices. No nonvanishing tangent or
global injectivity hypothesis is imposed on the parametrization.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcSeparation

open Curve Polynomial Filter Topology Set

set_option autoImplicit false
noncomputable section


variable {a : Coordinates} {b : ℝ[X]} {t : ℝ}

theorem smooth (a : Coordinates) (h : b.eval t ≠ 0) :
    DifferentiableAt ℝ (rational a b) t := by
  apply (differentiableAt_piLp 2).mpr
  intro j
  exact ((b.hasDerivAt t).differentiableAt.inv h).mul ((a j).hasDerivAt t).differentiableAt

theorem avoid (h : b.eval t ≠ 0) (other : ∃ y ∈ chart a b, y ≠ rational a b t) :
    ∀ᶠ u in 𝓝[≠] t, rational a b u ≠ rational a b t := by
  obtain ⟨_,⟨s,k,rfl⟩,ne⟩ := other
  let x := rational a b t
  obtain ⟨j,diff⟩ : ∃ j, rational a b s j ≠ x j := by
    by_contra! no
    exact ne (PiLp.ext no)
  let D := a j - C (x j)*b
  have eval (u : ℝ) (hu : b.eval u ≠ 0) : D.eval u = 0 ↔ rational a b u j = x j := by
    simp only [D,eval_sub,eval_mul,eval_C,sub_eq_zero,rational,PiLp.smul_apply,
      smul_eq_mul,path_apply]
    rw [mul_comm (b.eval u)⁻¹,← div_eq_mul_inv,div_eq_iff hu]
  have e : Single (fun u => D.eval u = 0) t :=
    single_of_nonzero isPreconnected_univ (fun _ _ => analytic_eval D _) (mem_univ t)
      ((eval t h).mpr rfl) ⟨s,mem_univ _,mt (eval s k).mp diff⟩
  filter_upwards [e.2,((analytic_eval b t).continuousAt.eventually_ne h).filter_mono
    nhdsWithin_le_nhds] with u hu hn eq
  exact hu ((eval u hn).mpr (congrArg (fun z : Space => z j) eq))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcSeparation
