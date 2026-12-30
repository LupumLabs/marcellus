import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProjection

/-! # Clearing three small denominators

If every ratio to a fixed nonzero coordinate of a rational normal is
a quotient of two integers of height at most q, multiplying the three
denominators yields an orthogonal vector of height at most q³.
No primitivity assumption is needed on the original exponent vector.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixHeight

open SixProjection

set_option autoImplicit false
noncomputable section

variable {w : Vector} {c : Quad} {q : ℕ} {p : Fin 4}

theorem prod_bound (s : Finset (Fin 4)) (f : Quad) (h : ∀ i ∈ s, (f i).natAbs ≤ q) :
    (∏ i ∈ s, f i).natAbs ≤ q ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Int.natAbs_mul, pow_succ']
    exact Nat.mul_le_mul (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem clear (nz : w p ≠ 0) (vanish : ∑ i, w i * c i = 0)
    (small : ∀ i, i ≠ p → ∃ d b : ℤ, d ≠ 0 ∧ d.natAbs ≤ q ∧ b.natAbs ≤ q ∧
      d * w i = b * w p) : Short c (q ^ 3) := by
  let s := Finset.univ.erase p
  have ratios (i : Fin 4) : ∃ d b : ℤ, ∀ _ : i ∈ s, d ≠ 0 ∧ d.natAbs ≤ q ∧
      b.natAbs ≤ q ∧ d * w i = b * w p := by
    by_cases h : i ∈ s
    · obtain ⟨d, b, r⟩ := small _ (Finset.mem_erase.mp h).1
      exact ⟨d, b, fun _ => r⟩
    exact ⟨0, 0, fun e => (h e).elim⟩
  choose d b h using ratios
  let D := ∏ i ∈ s, d i
  let g (i j : Fin 4) := if i = j then b j else d j
  let a (i) := ∏ j ∈ s, g i j
  have atp : a p = D := by
    refine Finset.prod_congr rfl fun j hj => ?_
    exact if_neg (Finset.mem_erase.mp hj).1.symm
  have nonzero : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i m => (h i m).1
  have line (i) : (a i : ℚ) * w p = D * w i := by
    by_cases eq : i = p
    · rw [eq, atp]
    have m : i ∈ s := Finset.mem_erase.mpr ⟨eq, Finset.mem_univ _⟩
    have e : (∏ j ∈ s.erase i, g i j) = ∏ j ∈ s.erase i, d j :=
      Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
    unfold a D
    rw [← s.prod_erase_mul (g i) m, e, ← s.prod_erase_mul d m,
      show g i i = b i from if_pos rfl, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc,
      (h i m).2.2.2]
  refine ⟨a, fun z => nonzero (atp.symm.trans (congrFun z p)), ?_, fun i => ?_⟩
  · unfold Relation
    apply Int.cast_injective (α := ℚ)
    push_cast
    apply mul_right_cancel₀ nz
    rw [Finset.sum_mul, zero_mul, ← mul_zero (D : ℚ), ← vanish, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, line, mul_assoc]
  have len : s.card = 3 := by simp [s]
  rw [← len]
  apply prod_bound
  intro j hj
  unfold g
  split
  exacts [(h j hj).2.2.1, (h j hj).2.1]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixHeight
