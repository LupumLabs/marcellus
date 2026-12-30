import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! # Recovering simultaneous estimates from scalar projections -/

namespace Max.Hypotheses.PolyMax.ComplexRoots.Phases

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {W I : Type*} {B : ℝ}

private theorem unit_bound (p : ℂ[X]) (unit : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) :
    p.mahlerMeasure ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [mahlerMeasure_def_of_ne_zero hp,Real.exp_le_one_iff]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have step := intervalIntegral.integral_mono_on (g := fun _ => (0:ℝ))
    (by positivity) p.intervalIntegrable_mahlerMeasure (by simp)
    (fun x _ => Real.log_nonpos (norm_nonneg _) (unit _ (by simp)))
  simpa using step

private theorem bounded (pos : 0 < B) (p : ℂ[X])
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) : p.mahlerMeasure ≤ B := by
  have h : (C (B:ℂ)⁻¹ * p).mahlerMeasure ≤ 1 := by
    apply unit_bound
    intro z hz
    rw [eval_mul,eval_C,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,
      inv_mul_le_iff₀ pos,mul_one]
    exact bound z hz
  rwa [mahlerMeasure_mul,mahlerMeasure_const,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg pos.le,inv_mul_le_iff₀ pos,mul_one] at h

private theorem linear (a b : ℂ) :
    max ‖a‖ ‖b‖ ≤ (C a * X + C b).mahlerMeasure := by
  let P := C a * X + C b
  have le : P.natDegree ≤ 1 := natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (by simp)) (by simp)
  apply max_le
  · have h := norm_coeff_le_choose_mul_mahlerMeasure 1 P
    have first : P.coeff 1 = a := by simp [P]
    rw [first,Nat.choose_one_right] at h
    exact h.trans (mul_le_of_le_one_left P.mahlerMeasure_nonneg (by exact_mod_cast le))
  have h := norm_coeff_le_choose_mul_mahlerMeasure 0 P
  simpa [P] using h

private theorem product (s : Finset W) (p : W → ℂ[X]) :
    ∏ w ∈ s, (p w).mahlerMeasure = (∏ w ∈ s, p w).mahlerMeasure := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,mahlerMeasure_mul,ih]

/-- At each factor either coefficient can be retained, although the phase
is shared across all factors. -/
private theorem eliminate (pos : 0 < B) (s : Finset W) (a b : W → ℂ)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∏ w ∈ s, ‖a w * z + b w‖ ≤ B) :
    ∏ w ∈ s, max ‖a w‖ ‖b w‖ ≤ B := by
  refine (prod_le_prod (fun _ _ => (norm_nonneg _).trans (le_max_left _ _))
    (fun i _ => linear (a i) (b i))).trans ?_
  rw [product]
  apply bounded pos
  intro z hz
  simpa [eval_prod,norm_prod] using bound z hz

private theorem select_aux (pos : 0 < B) (s : Finset W) (u : Finset I) (j : W → I)
    (a : W → ℂ) (x : W → I → ℂ)
    (bound : ∀ θ : I → ℂ, (∀ i, ‖θ i‖ = 1) →
      ∏ w ∈ s, ‖a w + ∑ i ∈ u, x w i * θ i‖ ≤ B) :
    ∏ w ∈ s, ‖if j w ∈ u then x w (j w) else a w‖ ≤ B := by
  induction u using Finset.induction_on generalizing a x with
  | empty => simpa using bound (fun _ => 1) (by simp)
  | @insert i u hi ih =>
    let a' (w) := if j w = i then x w i else a w
    let x' (w) (k) := if j w = i then 0 else x w k
    have step (θ : I → ℂ) (unit : ∀ k, ‖θ k‖ = 1) :
        ∏ w ∈ s, ‖a' w + ∑ k ∈ u, x' w k * θ k‖ ≤ B := by
      let b (w) := a w + ∑ k ∈ u, x w k * θ k
      have estimate (z : ℂ) (hz : ‖z‖ = 1) :
          ∏ w ∈ s, ‖x w i * z + b w‖ ≤ B := by
        let φ := Function.update θ i z
        have tail (w) : ∑ k ∈ u, x w k * φ k = ∑ k ∈ u, x w k * θ k := by
          refine sum_congr rfl fun k hk => ?_
          rw [show φ k = θ k from Function.update_of_ne (fun e : k = i => hi (e ▸ hk)) _ _]
        have unit' (k) : ‖φ k‖ = 1 := by
          by_cases h : k = i
          · simp [φ,h,hz]
          simp [φ,h,unit]
        have bd := bound φ unit'
        simp only [sum_insert hi,tail,show φ i = z from Function.update_self ..] at bd
        simpa only [b,add_left_comm (a _) (x _ i * z)] using bd
      refine (prod_le_prod (fun _ _ => norm_nonneg _) ?_).trans
        (eliminate pos s (fun w => x w i) b estimate)
      intro w _
      by_cases h : j w = i
      · simp [a',x',h]
      simp [a',x',h,b]
    refine le_trans (le_of_eq (prod_congr rfl ?_)) (ih a' x' step)
    intro w _
    by_cases h : j w = i <;> simp [h,a',x',hi]

/-- A uniform product bound on scalar projections controls arbitrary coordinate
choices, one per factor. There is no loss depending on the number of factors. -/
theorem select [Fintype I] (pos : 0 < B) (s : Finset W) (j : W → I) (x : W → I → ℂ)
    (bound : ∀ θ : I → ℂ, (∀ i, ‖θ i‖ = 1) →
      ∏ w ∈ s, ‖∑ i, x w i * θ i‖ ≤ B) : ∏ w ∈ s, ‖x w (j w)‖ ≤ B := by
  simpa using select_aux pos s univ j (fun _ => 0) x (by simpa using bound)

end
end Max.Hypotheses.PolyMax.ComplexRoots.Phases
