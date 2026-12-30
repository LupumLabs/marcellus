import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finsupp.Weight

/-! # Counting solutions by reduction of coordinate powers

A pure power in each coordinate equals a polynomial of lower weighted
degree. Evaluation on a finite set of solutions factors through the
monomials in the exponent box. No multiplicity assumption is needed.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Finset
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] {D : ℕ}

omit [Fintype σ] in
private theorem indicator {x : ι → σ → K} (hx : Function.Injective x) (i : ι) (a : K)
    [DecidableEq ι] :
    ∃ p : MvPolynomial σ K, (fun j => eval (x j) p) = Pi.single i a := by
  classical
  have h (j : ι) : ∃ p : MvPolynomial σ K, eval (x i) p = 1 ∧ (j ≠ i → eval (x j) p = 0) := by
    by_cases he : j = i
    · exact ⟨1, by simp, by simp [he]⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hx.ne (Ne.symm he))
    exact ⟨(X k - C (x j k)) * C (x i k - x j k)⁻¹,
      by simp [sub_ne_zero.mpr hk], by simp⟩
  choose p hp hzero using h
  refine ⟨C a * ∏ j, p j, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    simp [hp]
  · rw [map_mul, map_prod, prod_eq_zero (mem_univ j) (hzero j hj)]
    simp [hj]

section Weighted

variable {d w : σ → ℕ} {x : ι → σ → K} {f : σ → MvPolynomial σ K}

omit [Fintype ι] in
private theorem reduce_monomial
    (small : ∀ i, ∀ v ∈ (f i).support, Finsupp.weight w v < d i * w i)
    (eq : ∀ j i, x j i ^ d i = eval (x j) (f i))
    (S : Submodule K (ι → K))
    (base : ∀ e : (i : σ) → Fin (d i), (fun j => ∏ i, x j i ^ (e i).val) ∈ S)
    (v : σ →₀ ℕ) (a : K) : (fun j => eval (x j) (monomial v a)) ∈ S := by
  classical
  induction h : Finsupp.weight w v using Nat.strong_induction_on generalizing v a with
  | h n ih =>
    by_cases inBox : ∀ i, v i < d i
    · convert S.smul_mem a (base fun i => ⟨v i,inBox i⟩) using 1
      ext j
      simp [eval_monomial,Finsupp.prod_fintype]
    push Not at inBox
    obtain ⟨i,hi⟩ := inBox
    let u := v - Finsupp.single i (d i)
    have split : u + Finsupp.single i (d i) = v := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr hi)
    let g := monomial u a * f i
    have same : (fun j => eval (x j) (monomial v a)) = fun j => eval (x j) g := by
      have factor : monomial u a * X i ^ d i = monomial v a := by
        simp only [X_pow_eq_monomial,monomial_mul,split,mul_one]
      ext j
      unfold g
      rw [← factor,map_mul,map_pow,eval_X,eq,map_mul]
    rw [same,g.as_sum,show (fun j => eval (x j) (∑ z ∈ g.support, monomial z (coeff z g))) =
      ∑ z ∈ g.support, fun j => eval (x j) (monomial z (coeff z g)) by
        ext j; simp only [map_sum,sum_apply]]
    refine S.sum_mem fun z hz => ih _ ?_ _ _ rfl
    obtain ⟨u',hu,r,hr,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hz)
    obtain rfl : u' = u := mem_singleton.mp (support_monomial_subset hu)
    rw [← h,← split,map_add,map_add,Finsupp.weight_single,smul_eq_mul]
    exact Nat.add_lt_add_left (small i r hr) _

/-- Weight may distinguish variables of the same ordinary degree.
The bound charges the product of individual power thresholds. -/
theorem weighted_power_system_bound (hx : Function.Injective x)
    (small : ∀ i, ∀ v ∈ (f i).support, Finsupp.weight w v < d i * w i)
    (eq : ∀ j i, x j i ^ d i = eval (x j) (f i)) :
    Fintype.card ι ≤ ∏ i, d i := by
  classical
  let b (e : (i : σ) → Fin (d i)) (j : ι) := ∏ i, x j i ^ (e i).val
  have full : Submodule.span K (Set.range b) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    rw [← univ_sum_single y]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨p,hp⟩ := indicator hx i (y i)
    rw [← hp,p.as_sum,show (fun j => eval (x j) (∑ v ∈ p.support, monomial v (coeff v p))) =
      ∑ v ∈ p.support, fun j => eval (x j) (monomial v (coeff v p)) by
        ext j; simp only [map_sum,sum_apply]]
    exact Submodule.sum_mem _ fun v _ => reduce_monomial small eq (Submodule.span K (Set.range b))
      (fun e => Submodule.subset_span ⟨e,rfl⟩) v (coeff v p)
  simpa [Fintype.card_pi] using finrank_le_of_span_eq_top full

end Weighted

/-- Count distinct solutions, even if the Jacobian is singular. -/
theorem power_system_bound {x : ι → σ → K} (hx : Function.Injective x)
    {f : σ → MvPolynomial σ K} (small : ∀ i, (f i).totalDegree < D)
    (eq : ∀ j i, x j i ^ D = eval (x j) (f i)) :
    Fintype.card ι ≤ D ^ Fintype.card σ := by
  have h (i : σ) (v) (hv : v ∈ (f i).support) :
      Finsupp.weight (fun _ : σ => (1 : ℕ)) v < D * 1 := by
    simpa [Finsupp.weight_apply] using (le_totalDegree hv).trans_lt (small i)
  simpa using weighted_power_system_bound (d := fun _ => D) hx h eq

end
end Max.Hypotheses.PolyMax
