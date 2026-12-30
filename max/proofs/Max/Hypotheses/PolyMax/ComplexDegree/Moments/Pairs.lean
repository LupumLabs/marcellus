import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Cycle

/-! # Paired denominators on disjoint paths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {s : Finset (Fin n)}

def pair (e : Equiv.Perm (Fin n)) (b r : Fin n → ℂ) (i : Fin n) : ℂ :=
  b i / (r (e i) * r (e (finRotate n i)))

namespace Pair

/-- Select a homogeneous quadratic at each retained edge. The other edges
supply the inverse factors to cancel from the common denominator. -/
def numerator (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (Q : (Fin n → ℂ) → Fin n → ℂ) (r : Fin n → ℂ) :=
  ∏ i, if i ∈ s then Q r i else r (e i) * r (e (finRotate n i))

theorem balanced (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (Q : (Fin n → ℂ) → Fin n → ℂ)
    (an : ∀ i r, AnalyticAt ℂ (fun v => Q v i) r)
    (hom : ∀ i (c : ℂ) r, Q (c • r) i = c^2 * Q r i) :
    Form (numerator e s Q) where
  analytic r _ := by
    have proj (i) : AnalyticAt ℂ (fun v : Fin n → ℂ => v i) r :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt r
    apply analyticAt_fun_prod
    intro i _
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      exact an _ _
    · simp only [if_neg hi]
      exact (proj _).mul (proj _)
  homogeneous c r := by
    rw [numerator,numerator,pow_mul,(show (c^2)^n = ∏ _ : Fin n, c^2 by simp),← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split
    · exact hom _ _ _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem identify (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (Q : (Fin n → ℂ) → Fin n → ℂ) {r : Fin n → ℂ} (hr : ∀ i, r i ≠ 0) :
    quotient (numerator e s Q) r = ∏ i ∈ s, pair e (Q r) r i := by
  have denom : ∏ i, (r i)^2 = ∏ i, r (e i) * r (e (finRotate n i)) := by
    rw [prod_mul_distrib,Equiv.prod_comp (finRotate n) (fun i => r (e i)),
      Equiv.prod_comp e,prod_pow,sq]
  rw [quotient,numerator,denom,← prod_div_distrib]
  conv_rhs => rw [← univ_inter s,← prod_ite_mem]
  apply prod_congr rfl
  intro i _
  split
  · rfl
  exact div_self (mul_ne_zero (hr _) (hr _))

private theorem endpoint (ne : s.Nonempty) (cut : s ≠ univ) :
    ∃ i ∈ s, finRotate n i ∉ s := by
  by_contra! step
  obtain ⟨i,hi⟩ := ne
  have reach (k : ℕ) : (finRotate n)^[k] i ∈ s := by
    induction k with
    | zero => exact hi
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  apply cut
  apply eq_univ_iff_forall.mpr
  intro j
  haveI := i.neZero
  simpa [← finCycle_eq_finRotate_iterate] using reach (j-i).val

/-- The chosen reflection negates the product for every fixed vector
of numerators. No analytic or homogeneity condition is needed here. -/
theorem odd (e : Equiv.Perm (Fin n)) (ne : s.Nonempty) (cut : s ≠ univ) :
    ∃ j, ∀ b r, (∏ k ∈ s, pair e b (Path.flip (switch j) r) k) =
      -∏ k ∈ s, pair e b r k := by
  obtain ⟨i,hi,stop⟩ := endpoint ne cut
  let j := e (finRotate n i)
  refine ⟨j,fun b r => ?_⟩
  have left (k) (hk : k ∈ s) : e k ≠ j := e.injective.ne (ne_of_mem_of_not_mem hk stop)
  have rest : (∏ k ∈ s.erase i, pair e b (Path.flip (switch j) r) k) =
      ∏ k ∈ s.erase i, pair e b r k := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨diff,mem⟩ := mem_erase.mp hk
    have right : e (finRotate n k) ≠ j := e.injective.ne ((finRotate n).injective.ne diff)
    simp [pair,Path.flip,switch,left k mem,right,-finRotate_apply]
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (pair e b r) hi,rest]
  have same : e (finRotate n i) = j := rfl
  simp [pair,Path.flip,switch,same,left i hi,div_neg_eq_neg_div,-finRotate_apply]

end Pair

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
