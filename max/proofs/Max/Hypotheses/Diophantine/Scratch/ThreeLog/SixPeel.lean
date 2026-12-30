import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrimitive

/-! # Descent through a short integral relation

For a nonzero coefficient of a relation orthogonal to the exponent vector,
remove that coordinate and replace each remaining base by a quotient of
two short powers. The new form is a nonzero integral power of the old one.
The other case, a base equal to one, needs no change to the other bases.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPeel

open SixMatrix SixPrimitive OneUnit

set_option autoImplicit false
noncomputable section

variable {d p s n H B W : ℕ} {γ : Roots (d + 1)} {a c : Keys (d + 1)}

def Short (c : Keys (d + 1)) (W : ℕ) : Prop :=
  ∃ a : Keys (d + 1), a ≠ 0 ∧ (∑ i, a i * c i) = 0 ∧ ∀ i, (a i).natAbs ≤ W

def base (γ : Roots (d + 1)) (a : Keys (d + 1)) (i : Fin (d + 2)) : Roots d :=
  fun j => γ (i.succAbove j) ^ a i * γ i ^ (-a (i.succAbove j))

theorem product {ι : Type} (u : Finset ι) {x : ℚ} (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ j ∈ u, x ^ f j = x ^ (∑ j ∈ u, f j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hx, ih]

theorem formula (i : Fin (d + 2)) (pos : 0 < γ i) (ort : (∑ j, a j * c j) = 0) :
    form (base γ a i) (c ∘ i.succAbove) = form γ c ^ a i := by
  have h : (∑ j, -a (i.succAbove j) * c (i.succAbove j)) = c i * a i := by
    rw [Fin.sum_univ_succAbove _ i] at ort
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [mul_comm]
    exact (eq_neg_of_add_eq_zero_left ort).symm
  unfold form
  conv => rhs; rw [Fin.prod_univ_succAbove _ i, mul_zpow]
  simp only [base, Function.comp_apply, mul_zpow, ← zpow_mul,
    Finset.prod_mul_distrib]
  rw [product _ pos.ne', h, mul_comm, ← Finset.prod_zpow]
  apply congrArg ((γ i ^ (c i * a i)) * ·)
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_mul, mul_comm]

variable [hp : Fact p.Prime]

/-- The reduced form retains at least as many valuation digits as the original. -/
def Lower (p : ℕ) [Fact p.Prime] (s n B : ℕ) (γ : Roots (d + 1)) (c : Keys (d + 1)) :
    Prop :=
  ∃ (β : Roots d) (b : Keys d), Data p s n B β b ∧
    padicValRat p (form γ c - 1) ≤ padicValRat p (form β b - 1)

theorem drop (h : Data p s n H γ c) (le : H ≤ B) {i : Fin (d + 2)} (eq : γ i = 1) :
    Lower p s n B γ c := by
  have e : form γ c = form (γ ∘ i.succAbove) (c ∘ i.succAbove) := by
    rw [form, Fin.prod_univ_succAbove _ i, eq, one_zpow, one_mul]
    rfl
  refine ⟨γ ∘ i.succAbove, c ∘ i.succAbove,
    ⟨fun j => h.pos _, fun j => h.units _, ?_, fun j => h.key _, ?_⟩, ?_⟩
  · exact fun j => (h.height _).trans (Nat.pow_le_pow_right (by decide) le)
  · rw [← e]
    exact h.nontrivial
  rw [e]

theorem lower (hs : 0 < s) (h : Data p s n H γ c) (le : 2 * H * W ≤ B)
    (short : Short c W) : Lower p s n B γ c := by
  obtain ⟨a, ne, ort, size⟩ := short
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have nz : form γ c ^ a i ≠ 1 := fun bad =>
    hi ((zpow_eq_one_iff_right₀ (SixRational.positive h.pos c).le h.nontrivial).mp bad)
  have e := formula i (h.pos i) ort
  refine ⟨base γ a i, c ∘ i.succAbove, ⟨?_, ?_, ?_, fun j => h.key _, ?_⟩, ?_⟩
  · exact fun j => mul_pos (zpow_pos (h.pos _) _) (zpow_pos (h.pos _) _)
  · exact fun j => OneUnit.mul (power hs (h.units _) _) (power hs (h.units _) _)
  · intro j
    refine (SixRational.mul _ _).trans ?_
    have small : (-a (i.succAbove j)).natAbs ≤ W := by rw [Int.natAbs_neg]; exact size _
    refine (Nat.mul_le_mul (SixRational.power (h.height _) (size i))
      (SixRational.power (h.height _) small)).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    linarith only [le]
  · rwa [e]
  rw [e]
  exact monotone hs (SixLift.principal hs h.units c) h.nontrivial nz

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPeel
