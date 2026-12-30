import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesCost
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesMixture

/-! # A signed normalized approximation from n initial moments

No bounds on the individual coefficients or their derivatives enter
the theorem. All measured moments have strictly positive exponent.
Their common vanishing forces zero response when no base is zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesEstimate

open RaySeriesPower RaySeriesGrowth RaySeriesMixture RayRationalJet RaySeriesCost
open Conditioned.InvCube Finset
set_option autoImplicit false
noncomputable section

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {u c : ι → Space → ℝ}
  {x v : Space} {R : ℝ}

theorem zero (ok : ∀ i ∈ s, 0 < u i x ∧ u i x < 1)
    (start : ∀ k < s.card, term s u c (k+1) x = 0) :
    ∑ i ∈ s, c i x * value (u i x) = 0 := by
  have all := vanish (fun i hi => (ok i hi).1.ne') start
  have h : HasSum (fun j => coeff j * term s u c j x)
      (∑ i ∈ s, c i x * value (u i x)) := by
    have t (i) (hi : i ∈ s) : HasSum (fun j => c i x * (coeff j * u i x^j))
        (c i x * value (u i x)) := by
      simpa [truncation] using
        (tail 0 (ok i hi).1.le (ok i hi).2).mul_left (c i x)
    refine (hasSum_sum t).congr_fun fun j => ?_
    rw [term,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  simp only [all,mul_zero] at h
  exact h.unique hasSum_zero

theorem all_terms (hr : 0 ≤ R) (nodes : ∀ i ∈ s, Node x v R (u i))
    (start : ∀ k < s.card, Bound x v R (term s u c (k+1)) 1) (k : ℕ) :
    Bound x v (128*R) (term s u c (k+1)) (envelope s.card k 1) := by
  have shift (j : ℕ) : term s u c (j+1) =
      term s u (fun i y => c i y * u i y) j := by
    funext y
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  simp_rw [shift] at start ⊢
  exact growth hr zero_le_one nodes (fun j hj =>
    ⟨(start j hj).diff,(start j hj).size,(start j hj).rate.trans (by linarith)⟩) k

theorem estimate (hr : 0 ≤ R) (nodes : ∀ i ∈ s, Node x v R (u i))
    (pos : ∀ i ∈ s, 0 ≤ u i x) (hc : ∀ i ∈ s, DifferentiableAt ℝ (c i) x)
    (start : ∀ k < s.card, Bound x v R (term s u c (k+1)) 1) (d : ℕ) :
    Bound x v R (rest s u c (depth s.card d)) (1/2^d) := by
  have ok (i) (hi : i ∈ s) : 0 ≤ u i x ∧ u i x < 1 :=
    ⟨pos i hi,((le_abs_self _).trans (nodes i hi).2).trans_lt (by norm_num)⟩
  have hu (i) (hi : i ∈ s) := (nodes i hi).1.diff
  have all := all_terms hr nodes start
  refine ⟨DifferentiableAt.fun_sum (fun i hi =>
    (hc i hi).fun_mul (smooth (ok i hi).2 (hu i hi) _)),?_,?_⟩
  · have h := RaySeriesCost.bound (f := fun k => term s u c (k+1) x) zero_le_one
      (RaySeriesMixture.exact s c ok (depth s.card d))
      (fun k => (all k).size.trans_eq (mul_one _).symm)
    rw [mul_one] at h
    exact h.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  refine (RaySeriesCost.bound (f := fun k => fderiv ℝ (term s u c (k+1)) x v)
    (by positivity : 0 ≤ 128*R) (derivative ok hu hc v (depth s.card d))
    (fun k => (all k).rate)).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesEstimate
