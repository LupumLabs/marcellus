import Max.Hypotheses.PolyMax.Annulus.Sample.Basic
import Max.Hypotheses.PolyMax.Annulus.Sample.Path
import Max.Hypotheses.PolyMax.Annulus.Trace
import Max.Hypotheses.PolyMax.Annulus.Equations

/-! # Harmonic support for a geometric mean of selected denominators -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n m : ℕ} {a : ℝ}

/-- For nonzero sampled radii this is the log of their geometric mean squared.
An empty sample gives zero. The counting estimates use a nonempty one. -/
def reference (u : Fin m → Fin n) (r : Fin n → ℂ) :=
  average (fun j => level (r (u j)))

private theorem weighted {f : ℂ → ℂ} {h : ℂ → ℝ} {t : ℂ}
    (an : AnalyticAt ℂ f t) (ha : 0 < a) (ok : SupportedAt h t) :
    SupportedAt (fun z => (‖f z‖^2)^a * Real.exp (a*h z)) t := by
  by_cases zero : f t = 0
  · refine ⟨(an.continuousAt.norm.pow 2 |>.rpow_const (Or.inr ha.le)).mul
      (continuousAt_const.mul ok.continuous).rexp,fun _ => 0,
      analyticAt_const,?_,Eventually.of_forall fun z => ?_⟩
    · simp [zero,Real.zero_rpow ha.ne']
    exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le
  have log := (SupportedAt.log_norm (an.pow 2) (pow_ne_zero _ zero)).add ok
  refine (log.scale ha.le).exp.congr ?_
  filter_upwards [an.continuousAt.eventually_ne zero] with z nz
  rw [Pi.pow_apply,norm_pow,mul_add,Real.exp_add,mul_comm a,Real.exp_mul,
    Real.exp_log (pow_pos (norm_pos_iff.mpr nz) _)]

private theorem correction {r : ℂ → Fin n → ℂ} {t : ℂ}
    (an : ∀ i, AnalyticAt ℂ (fun z => r z i) t) (nz : ∀ i, r t i ≠ 0)
    (u : Fin m → Fin n) (e : Equiv.Perm (Fin n)) :
    SupportedAt (fun z => shift (r z ∘ e) (reference u (r z))) t := by
  have pos (i) : SupportedAt (fun z => level (r z i)) t := by
    simp only [level,← norm_pow]
    exact SupportedAt.log_norm ((an i).pow 2) (pow_ne_zero _ (nz i))
  have neg (j) : SupportedAt (fun z => -level (r z (u j))) t := by
    refine (SupportedAt.log_norm (((an (u j)).pow 2).inv (pow_ne_zero _ (nz _)))
      (inv_ne_zero (pow_ne_zero _ (nz _)))).congr ?_
    exact Eventually.of_forall fun z => by
      simp only [Pi.inv_apply,Pi.pow_apply,norm_inv,Real.log_inv,norm_pow,level]
  have ref : SupportedAt (fun z => -reference u (r z)) t := by
    simp only [reference,average,← mul_neg,← sum_neg_distrib]
    exact (SupportedAt.sum univ fun i _ => neg i).scale (by positivity)
  simp only [shift,sub_eq_add_neg]
  exact SupportedAt.sum univ fun i _ => (pos _).add ref

open Lift

/-- The powers are taken on real moduli. No holomorphic choice of a
fractional power is needed, even where an edge numerator vanishes. -/
theorem support (p : Fin n → Space) (u : Fin m → Fin n) (e : Equiv.Perm (Fin n))
    (ha : 0 < a) :
    SupportedWeight p (fun z => adjusted a (radii z ∘ e) (reference u (radii z))) where
  nonneg _ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  support {f t} analytic reg := by
    obtain ⟨b,hb⟩ := reg.self_of_nhds
    have an (i) : AnalyticAt ℂ (fun z => radii (f z) i) t :=
      ((analyticAt_pi_iff.mp analytic) (.inr i)).inv (active hb i)
    have h := weighted ((analytic_weight hb e).comp analytic) ha
      (correction (r := radii ∘ f) an (nonzero hb) u e)
    refine (h.scale (Real.rpow_nonneg (by positivity : 0 ≤ ((4:ℝ)^(n-1))⁻¹) a)).congr ?_
    refine Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply,adjusted,Fractional.test,weight,div_eq_mul_inv]
    rw [Real.mul_rpow (sq_nonneg _) (by positivity)]
    ring

end
end Max.Hypotheses.PolyMax.Annulus.Sample
