import Max.Hypotheses.PolyMax.Annulus.Lift
import Max.Hypotheses.PolyMax.Annulus.Path.Basic

/-! # Recovering the signed roots of the squared distances -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Lift

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Point n}

private theorem radial (h : system p a z = 0) (i) :
    z (.inr i)^2 * quad (z ∘ Sum.inl) (p i) = 1 :=
  sub_eq_zero.mp (congrFun h (.inr i))

theorem squares (h : system p a z = 0) (i) :
    radii z i ^ 2 = quad (z ∘ Sum.inl) (p i) := by
  rw [radii,inv_pow]
  exact inv_eq_of_mul_eq_one_right (radial h i)

theorem active (h : system p a z = 0) (i) : z (.inr i) ≠ 0 := by
  intro e
  have eq := radial h i
  simp [e] at eq

theorem nonzero (h : system p a z = 0) (i) : radii z i ≠ 0 :=
  inv_ne_zero (active h i)

theorem force (h : system p a z = 0) (j) :
    ∑ i, a i * (z (.inl j) - (p i j : ℂ)) / radii z i ^ 3 = 0 := by
  refine Eq.trans ?_ (show ∑ i, a i * z (.inr i)^3 * (z (.inl j) - (p i j : ℂ)) = 0
    from congrFun h (.inl j))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [radii,inv_pow,div_inv_eq_mul,mul_right_comm]

def weight {m : ℕ} (e : Fin m → Fin n) (z : Point n) := Path.weight (radii z ∘ e)

theorem analytic_weight {m : ℕ} (h : system p a z = 0) (e : Fin m → Fin n) :
    AnalyticAt ℂ (weight e) z := by
  have an (i) : AnalyticAt ℂ (fun w : Point n => radii w i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr i)).analyticAt z).inv
      (active h i)
  unfold weight Path.weight
  exact Finset.analyticAt_fun_prod _ fun i _ =>
    analyticAt_const.add ((an _).div (an _) (nonzero h _))

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
