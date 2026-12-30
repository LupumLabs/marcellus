import Max.Hypotheses.PolyMax.ComplexRoots.Phases
import Max.Hypotheses.PolyMax.ComplexRoots.Matching

/-! # Joint approximation of finitely many holomorphic measurements -/

namespace Max.Hypotheses.PolyMax.ComplexRoots.Bounded

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {A I ι : Type} [Fintype ι] [Fintype I] [Nonempty I] {F : A → Vec ι → Vec ι}
  {D : ℕ} {h : Bounded F D} {u : ℂ → A} {f : I → Vec ι → ℂ} {z : Vec ι} {R : ℝ}

/-- All coordinates are approximated at the same simple root. The price in
the radius depends on their total size and the degree of one fiber. -/
theorem near_values (pol : Pencil (F ∘ u)) (big : 1 < R)
    (ref : u 1 ∈ h.good) (root : Simple (F (u 0)) z)
    (an : ∀ i t w, Simple (F (u t)) w → AnalyticAt ℂ (f i) w)
    {C δ : ℝ} (pos : 0 < δ) (small : δ ≤ Fintype.card I * (2*C))
    (radius : 1/R < (δ/(Fintype.card I * (2*C)))^D)
    (bound : ∀ i, ∀ t : ℂ, ‖t‖ < R → ∀ w, Simple (F (u t)) w → ‖f i w‖ ≤ C) :
    ∃ w ∈ h.fiber (u 1), ∀ i, ‖f i w - f i z‖ < δ := by
  let B : ℝ := Fintype.card I * (2*C)
  have c : 0 < B := pos.trans_le small
  let x (w) (i) := (f i w - f i z) / (B:ℂ)
  have norm (w i) : ‖x w i‖ = ‖f i w - f i z‖ / B := by
    simp only [x,norm_div,Complex.norm_real,Real.norm_of_nonneg c.le]
  have control (θ : I → ℂ) (unit : ∀ i, ‖θ i‖ = 1) :
      ∏ w ∈ h.fiber (u 1), ‖∑ i, x w i * θ i‖ ≤ 1/R := by
    rw [← norm_prod]
    refine product_decay (f := fun w => ∑ i, x w i * θ i) pol big ref root ?_ ?_
      (by simp [x])
    · intro t w hw
      apply analyticAt_fun_sum
      intro i _
      exact (((an i t w hw).sub analyticAt_const).div_const).mul analyticAt_const
    intro t lt w hw
    refine (norm_sum_le_of_le _ (n := fun _ => (2*C)/B) ?_).trans ?_
    · intro i _
      rw [norm_mul,unit,mul_one,norm]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        ((add_le_add (bound i t lt w hw) (bound i 0
          (by simpa using zero_lt_one.trans big) _ root)).trans_eq (two_mul C).symm)) c.le
    rw [sum_const,nsmul_eq_mul,card_univ,← mul_div_assoc]
    exact le_of_eq (div_self c.ne')
  by_contra! miss
  choose! j far using miss
  have le := Phases.select (by positivity : 0 < 1/R) (h.fiber (u 1)) j x control
  apply radius.not_ge
  refine (pow_le_pow_of_le_one (div_nonneg pos.le c.le)
    (div_le_one_of_le₀ small c.le) (h.card (u 1))).trans ?_
  rw [← prod_const]
  refine le_trans (prod_le_prod (fun _ _ => div_nonneg pos.le c.le) ?_) le
  intro w hw
  rw [norm]
  exact div_le_div_of_nonneg_right (far w hw) c.le

end
end Max.Hypotheses.PolyMax.ComplexRoots.Bounded
