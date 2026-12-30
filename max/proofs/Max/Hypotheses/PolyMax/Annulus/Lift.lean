import Max.Hypotheses.PolyMax.Annulus.Cuts
import Mathlib.Analysis.Analytic.Constructions

/-! # A square polynomial lift with independent signed inverse distances -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Lift

variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin 3 ⊕ Fin n

abbrev Point (n : ℕ) := Coord n → ℂ

def system (p : Fin n → Space) (a : Fin n → ℂ) (z : Point n) : Point n :=
  Sum.elim (fun j => ∑ i, a i * z (.inr i)^3 * (z (.inl j) - (p i j : ℂ)))
    (fun i => z (.inr i)^2 * quad (z ∘ Sum.inl) (p i) - 1)

def radii (z : Point n) (i : Fin n) := (z (.inr i))⁻¹

theorem joint_analytic (p : Fin n → Space) (w : (Fin n → ℂ) × Point n) :
    AnalyticAt ℂ (Function.uncurry (system p)) w := by
  have proj (i : Coord n) : AnalyticAt ℂ (fun y : (Fin n → ℂ) × Point n => y.2 i) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) i).analyticAt _).comp
      analyticAt_snd
  have coeff (i : Fin n) : AnalyticAt ℂ (fun y : (Fin n → ℂ) × Point n => y.1 i) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp
      analyticAt_fst
  apply analyticAt_pi_iff.mpr
  rintro (j|i)
  · simp only [Function.uncurry,system,Sum.elim_inl]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((coeff i).mul ((proj (.inr i)).pow _)).mul ((proj (.inl j)).sub analyticAt_const)
  simp only [Function.uncurry,system,Sum.elim_inr,quad,Function.comp_apply]
  exact (((proj (.inr i)).pow 2).mul (Finset.analyticAt_fun_sum _ fun j _ =>
    ((proj (.inl j)).sub analyticAt_const).pow _)).sub analyticAt_const

theorem analytic_system (p : Fin n → Space) (a : Fin n → ℂ) (z : Point n) :
    AnalyticAt ℂ (system p a) z :=
  (joint_analytic p (a,z)).comp (analyticAt_const.prod analyticAt_id)

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
