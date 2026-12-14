import Mhd.Certificates.Polynomial.ExteriorEnvelope

/-! Stability of signed mass under a change of the rightmost sample cap. -/

namespace Mhd.Certificates.Polynomial.SignedMoments.Exchange
noncomputable section

open Finset _root_.Polynomial

variable {ι : Type*} {x : ι → ℝ} {k : ι} {d : ℕ} {L δ : ℝ}

private theorem endpoint_product [DecidableEq ι] (h1 : x k < 1)
    (hk : ∀ i, i ≠ k → x i < x k) (hl : ∀ i, L ≤ x i) (hL : L < x k)
    {s : Finset ι} (hs : s.card = d+1) (h : k ∈ s) :
    ((1-L)/(x k-L))^d ≤ weight x s k := by
  have hc : (s.erase k).card = d := by have := card_erase_add_one h; omega
  rw [weight,Lagrange.basis,eval_prod,← hc,← prod_const]
  refine prod_le_prod (fun _ _ => div_nonneg (sub_nonneg.mpr (hL.trans h1).le)
    (sub_nonneg.mpr hL.le)) fun i hi => ?_
  have hi' := hk i (mem_erase.mp hi).1
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,inv_mul_eq_div,
    div_le_div_iff₀ (sub_pos.mpr hL) (sub_pos.mpr hi')]
  linarith only [mul_nonneg (sub_nonneg.mpr (hl i)) (sub_nonneg.mpr h1.le)]

/-- Any polynomial separating the rightmost node supplies a stability
bound for every signed rule. The comparison rule v is independent of w. -/
theorem endpoint_stability [Fintype ι] (hx : Function.Injective x) (h1 : ∀ i, x i < 1)
    (hk : ∀ i, i ≠ k → x i < x k) (hl : ∀ i, L ≤ x i) (hL : L < x k)
    (hd : d < Fintype.card ι) (hδ : 0 < δ) {f : ℝ[X]} (hf : f.natDegree ≤ d)
    (hb : ∀ i, i ≠ k → |f.eval (x i)| ≤ 1) (he : 1+δ < f.eval (x k)) :
    ∃ v, Moments d x v ∧ ∀ w, Moments d x w →
      mass v + δ*((1-L)/(x k-L))^d ≤ mass w + δ*w k := by
  classical
  let c (i : ι) : ℝ := if i = k then 1+δ else 1
  have hc (i : ι) : 0 ≤ c i := by unfold c; split <;> positivity
  obtain ⟨s,_,hs,hb'⟩ := minimum_on_subset hx (fun i => (h1 i).ne) hc
    (show d+1 ≤ (univ : Finset ι).card by simpa using hd)
  let p := profile x c s
  have hks : k ∈ s := by
    by_contra hu
    have ht := taylor_envelope hx (fun i _ => h1 i)
      (fun i _ => show x i ≤ x k from le_of_eq_or_lt (by
        by_cases h : i = k
        · exact Or.inl (congrArg x h)
        exact Or.inr (hk i h)))
      (p := f) (degree_le_natDegree.trans_lt (by rw [hs]; exact_mod_cast Nat.lt_succ_of_le hf))
      (c := c) (fun i hi => by
        have hn : i ≠ k := fun h => hu (h ▸ hi)
        simpa only [c,if_neg hn] using hb i hn) 0
    rw [taylor_coeff_zero,taylor_coeff_zero] at ht
    have h := (ht.trans (le_abs_self _)).trans (hb' k (mem_univ _))
    simp only [c,if_pos rfl] at h
    exact he.not_ge ((le_abs_self _).trans h)
  let v := rule x s
  have hv : ((1-L)/(x k-L))^d ≤ v k := by
    simpa only [v,rule,if_pos hks] using endpoint_product (h1 k) hk hl hL hs hks
  have hv0 : 0 < v k := lt_of_lt_of_le (pow_pos
    (div_pos (sub_pos.mpr (hL.trans (h1 k))) (sub_pos.mpr hL)) _) hv
  have hweight : 0 < weight x s k := by simpa only [v,rule,if_pos hks] using hv0
  have hpk : p.eval (x k) = 1+δ := by
    rw [profile_node hx hks,orient,if_neg hweight.not_gt,one_mul]
    exact if_pos rfl
  refine ⟨v,rule_moments hx hs,fun w hw => ?_⟩
  have hval : p.eval 1 = mass v + δ*v k := by
    rw [profile_target,← rule_cost,mass,← sum_erase_add _ _ (mem_univ k),
      ← sum_erase_add univ (fun i => |v i|) (mem_univ k)]
    have h (i : ι) (hi : i ∈ univ.erase k) : |rule x s i| * c i = |v i| := by
      simp only [v,c,if_neg (mem_erase.mp hi).1,mul_one]
    rw [sum_congr rfl h,show rule x s k = v k by rfl,abs_of_pos hv0,
      show c k = 1+δ from if_pos rfl]
    ring
  have hbound : p.eval 1 ≤ mass w + δ*w k := by
    rw [← reproduce_polynomial hw (profile_natDegree (c := c) hx hs),mass,
      ← sum_erase_add _ _ (mem_univ k),← sum_erase_add univ (fun i => |w i|) (mem_univ k),
      add_assoc,hpk]
    refine add_le_add (sum_le_sum fun i hi => ?_) ?_
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by
        simpa only [c,if_neg (mem_erase.mp hi).1] using hb' i (mem_univ _))
    linarith only [le_abs_self (w k)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hv hδ.le) _).trans (hval.ge.trans hbound)

end
end Mhd.Certificates.Polynomial.SignedMoments.Exchange
