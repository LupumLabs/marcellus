import Mhd.Certificates.Polynomial.LagrangeExchange

/-!
# Factoring signed moment rules

On d+r+1 live nodes, a degree d rule is the full rule times a unique
polynomial of degree at most r taking value one at the target. Interpolate
the multiplier at r nodes. The remaining d+1 weights are then forced.
-/

namespace Mhd.Certificates.Polynomial.SignedMoments.Exchange
noncomputable section

open Finset _root_.Polynomial

variable {ι : Type*} [Fintype ι] {x a w : ι → ℝ} {d r : ℕ}

theorem complement_moments (ha : Moments (d+r) x a) {q : ℝ[X]}
    (hq : q.natDegree ≤ r) (h1 : q.eval 1 = 1) :
    Moments d x (fun i => a i * q.eval (x i)) := by
  intro k
  have hd : (q * X^k.val).natDegree < d+r+1 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  simpa only [eval_mul,eval_pow,eval_X,h1,one_pow,mul_one,mul_assoc] using
    reproduce_polynomial ha hd

theorem full_rule_ne_zero (h1 : ∀ i, x i ≠ 1) (hn : d+1 = Fintype.card ι)
    (ha : Moments d x a) (i : ι) : a i ≠ 0 := by
  have h := support_lower_bound h1 ha
  rw [hn] at h
  have he := eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
  exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ univ.filter fun j => a j ≠ 0)).2

/-- Two degree d rules can differ on at least d+2 nodes or none. -/
theorem moments_ext (hx : Function.Injective x) {v : ι → ℝ}
    (hw : Moments d x w) (hv : Moments d x v)
    {s : Finset ι} (hs : s.card ≤ d+1) (he : ∀ i ∉ s, w i = v i) : w = v := by
  classical
  funext i
  by_cases hi : i ∈ s
  · let p := Lagrange.basis s x i
    have hp : p.natDegree < d+1 := by
      rw [Lagrange.natDegree_basis hx.injOn hi]
      omega
    have hz : ∑ j, (w j-v j) * p.eval (x j) = 0 := by
      simp only [sub_mul,sum_sub_distrib,reproduce_polynomial hw hp,
        reproduce_polynomial hv hp,sub_self]
    rw [sum_eq_single_of_mem i (mem_univ _),Lagrange.eval_basis_self hx.injOn hi,
      mul_one,sub_eq_zero] at hz
    · exact hz
    intro j _ hji
    by_cases hj : j ∈ s
    · rw [Lagrange.eval_basis_of_ne hji.symm hj,mul_zero]
    rw [he j hj,sub_self,zero_mul]
  exact he i hi

/-- The full rule is allowed in any representation. Distinct nodes and
avoidance of the target suffice, with no assumption on signs. -/
theorem moments_iff_complement (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hn : d+r+1 = Fintype.card ι) (ha : Moments (d+r) x a) :
    Moments d x w ↔ ∃! q : ℝ[X], q.natDegree ≤ r ∧ q.eval 1 = 1 ∧
      ∀ i, w i = a i * q.eval (x i) := by
  classical
  have hne := full_rule_ne_zero h1 hn ha
  constructor
  · intro hw
    obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
      (show r ≤ (univ : Finset ι).card by rw [card_univ]; omega)
    have hc := (mem_powersetCard.mp hs).2
    let b (i : ι) := (w i / a i - 1) / (x i - 1)
    let p := Lagrange.interpolate s x b
    let q := 1 + (X-C 1)*p
    have hq : q.natDegree ≤ r := by
      by_cases hp : p = 0
      · simp [q,hp]
      have hdeg := (natDegree_lt_iff_degree_lt hp).mpr
        (Lagrange.degree_interpolate_lt b hx.injOn)
      apply natDegree_add_le _ _ |>.trans
      refine max_le (by simp) (natDegree_mul_le.trans ?_)
      rw [natDegree_X_sub_C]
      omega
    have hq1 : q.eval 1 = 1 := by simp [q]
    have he : w = fun i => a i * q.eval (x i) := by
      refine moments_ext hx hw (complement_moments ha hq hq1) (s := sᶜ)
        (by rw [card_compl]; omega) ?_
      intro i hi
      have hi' : i ∈ s := by simpa using hi
      have hu : p.eval (x i) = b i := Lagrange.eval_interpolate_at_node _ hx.injOn hi'
      simp only [q,eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C,hu,b,
        mul_div_cancel₀ _ (sub_ne_zero.mpr (h1 i))]
      rw [add_sub_cancel, mul_div_cancel₀ _ (hne i)]
    refine ⟨q,⟨hq,hq1,congrFun he⟩,?_⟩
    rintro u ⟨hu,_,hew⟩
    have hlt (f : ℝ[X]) (hf : f.natDegree ≤ r) :
        f.degree < ↑(univ : Finset ι).card := by
      refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,← hn]
      exact_mod_cast (show f.natDegree < d+r+1 by omega)
    exact eq_of_degrees_lt_of_eval_index_eq _ hx.injOn (hlt u hu) (hlt q hq)
      fun i _ => mul_left_cancel₀ (hne i) ((hew i).symm.trans (congrFun he i))
  rintro ⟨q,⟨hq,hq1,he⟩,_⟩
  rw [funext he]
  exact complement_moments ha hq hq1

end
end Mhd.Certificates.Polynomial.SignedMoments.Exchange
