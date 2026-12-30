import Max.Hypotheses.PolyMax.Degree

/-! # Upper bounds for the weights of supported monomials -/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Finset
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {σ K : Type*} [Field K] {w : σ → ℕ} {a b : ℕ}
    {p q : MvPolynomial σ K}

/-- Every term has weight at most a. The zero polynomial qualifies
for every budget, including zero. -/
def WeightLE (w : σ → ℕ) (p : MvPolynomial σ K) (a : ℕ) : Prop :=
  ∀ v ∈ p.support, Finsupp.weight w v ≤ a

namespace WeightLE

theorem mono (h : WeightLE w p a) (ab : a ≤ b) : WeightLE w p b :=
  fun v hv => (h v hv).trans ab

theorem const (w : σ → ℕ) (c : K) : WeightLE w (C c) 0 := by
  intro v hv
  have zero : v = 0 := mem_singleton.mp (support_monomial_subset (s := 0) (a := c) hv)
  rw [zero,map_zero]

theorem variable_le (w : σ → ℕ) (i : σ) : WeightLE w (X i : MvPolynomial σ K) (w i) := by
  intro v hv
  rw [support_X,mem_singleton] at hv
  rw [hv,Finsupp.weight_single,one_smul]

theorem add (h : WeightLE w p a) (k : WeightLE w q a) : WeightLE w (p+q) a := by
  classical
  intro v hv
  exact (mem_union.mp (support_add hv)).elim (h v) (k v)

theorem mul (h : WeightLE w p a) (k : WeightLE w q b) : WeightLE w (p*q) (a+b) := by
  classical
  intro v hv
  obtain ⟨s,hs,t,ht,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hv)
  rw [map_add]
  exact Nat.add_le_add (h _ hs) (k _ ht)

theorem pow (h : WeightLE w p a) (k : ℕ) : WeightLE w (p^k) (a*k) := by
  induction k with
  | zero => simpa using const w (1 : K)
  | succ k ih =>
    rw [pow_succ,mul_add,mul_one]
    exact ih.mul h

variable {ι : Type*} {S : Finset ι} {f : ι → MvPolynomial σ K}

theorem sum (h : ∀ i ∈ S, WeightLE w (f i) a) :
    WeightLE w (∑ i ∈ S, f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [WeightLE]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (h : ∀ i ∈ S, WeightLE w (f i) a) :
    WeightLE w (∏ i ∈ S, f i) (a * S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const w (1 : K)
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,mul_add,mul_one,Nat.add_comm]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end WeightLE
end
end Max.Hypotheses.PolyMax
