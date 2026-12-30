import Max.Hypotheses.PolyMax.Height.Dependence.Simplex.Count
import Max.Hypotheses.PolyMax.Height.Dependence.Basic

/-! # A monomial for each coefficient row

Every monomial of degree at most `(m+1)*d` is divisible by some
`Xᵢ^(d+1)`, or has degree at most `m*d` and can use the constant target.
Taking out the chosen factor leaves room for every term of degree at most
`d`. This suffices for the full square elimination matrix.
-/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open MvPolynomial Finset Dependence.Simplex

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d L : ℕ}

def cap (ι : Type) [Fintype ι] (d : ℕ) := (Fintype.card ι + 1) * d

abbrev Row (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) := ↥(rows ι (cap ι d))

def mon (a : ι →₀ ℕ) : Poly ι := monomial a 1

omit [Fintype ι] [DecidableEq ι] in
theorem mon_weight (a : ι →₀ ℕ) : weight (mon a) = 1 := by simp [mon]

def target (d : ℕ) (i : Option ι) : ι →₀ ℕ := i.elim 0 (fun j => Finsupp.single j (d+1))

theorem divide (a : Row ι d) :
    ∃ i : Option ι, ∃ b : ι →₀ ℕ, a.val = b + target d i ∧ (∑ j, b j) + d ≤ cap ι d := by
  by_cases large : ∃ j, d+1 ≤ a.val j
  · obtain ⟨j,hj⟩ := large
    let b := a.val - Finsupp.single j (d+1)
    have eq : a.val = b + Finsupp.single j (d+1) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)).symm
    refine ⟨some j,b,eq,?_⟩
    have h := mem_rows.mp a.2
    rw [eq] at h
    simp only [Finsupp.add_apply,Finsupp.single_apply,sum_add_distrib,
      sum_ite_eq,mem_univ,if_true] at h
    omega
  push Not at large
  refine ⟨none,a.val,(add_zero _).symm,?_⟩
  have le : (∑ j, a.val j) ≤ Fintype.card ι * d := by
    simpa using sum_le_sum (s := univ) (fun j _ => Nat.le_of_lt_succ (large j))
  simpa only [cap,add_mul,one_mul] using Nat.add_le_add_right le d

omit [DecidableEq ι] in
theorem mon_degree {a : ι →₀ ℕ} (h : (∑ j, a j) + d ≤ L) :
    (mon a).totalDegree + d ≤ L := by
  have low := totalDegree_monomial_le a (1:ℤ)
  rw [Finsupp.sum_fintype _ _ (by simp)] at low
  exact (Nat.add_le_add_right low d).trans h

theorem expand {P : Poly ι} (deg : P.totalDegree ≤ L) (x : ι → ℝ) :
    ∑ a : rows ι L, ((P.coeff a.val : ℤ) : ℝ) * value (mon a.val) x = value P x := by
  have sub : P.support ⊆ rows ι L := by
    intro a ha
    have h := (le_totalDegree ha).trans deg
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact mem_rows.mpr h
  rw [Finset.sum_coe_sort (f := fun a => ((P.coeff a : ℤ) : ℝ) * value (mon a) x)]
  conv => rhs; arg 1; rw [P.as_sum]
  rw [value_sum]
  symm
  refine Eq.trans (sum_subset sub ?_) (sum_congr rfl fun a _ => ?_)
  · intro a _ ha
    simp [notMem_support_iff.mp ha]
  simp [mon,value_monomial]

end
end Max.Hypotheses.PolyMax.Height.Quadratic
