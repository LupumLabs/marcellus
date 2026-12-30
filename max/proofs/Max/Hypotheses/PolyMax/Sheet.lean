import Max.Hypotheses.PolyMax.Sheet.Branch
import Max.Hypotheses.PolyMax.Sheet.Regularize

/-! # A cubic average over signings

Fix the sites and the magnitudes. The two continuations at opposite
displacements pay for all the isolated roots even when individual sheets
have singularities. All regular sheets then share one polynomial budget.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem card_signs (n : ℕ) : Fintype.card (Signs n) = 2^n := by
  simp [Signs]

/-- The sum counts a location once for each sign pattern on which it is isolated.
Only one prescribed site has to be active. -/
theorem total (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    (∑ s : Signs n, (isolatedLocus p (charges q s)).ncard) ≤ 2^n * budget n := by
  obtain ⟨b,_,reg,keep⟩ := regularize_family (q := charges q) hp j
    (fun s => mul_ne_zero (polarity_ne _) hq)
  let R (s : Signs n) := isolatedLocus b (charges q s)
  letI (s : Signs n) : Fintype (R s) := (isolated_equilibria_finite b (charges q s)).1.fintype
  have inj : Function.Injective (fun k : Σ s, R s => (k.1,k.2.val)) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ eq
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk s) (Subtype.ext he : x = y)
  have le := count_regular (p := b) (q := q) (Nat.zero_lt_of_lt j.isLt)
    inj (fun k => reg k.1 _ k.2.property.1)
  rw [Fintype.card_sigma] at le
  simp only [Set.fintypeCard_eq_ncard,R] at le
  exact keep.trans le

theorem reverse_eq (p : Fin n → Space) (q : Fin n → ℝ) :
    isolatedLocus p (-q) = isolatedLocus p q := by
  have eq (x : Space) : field p (-q) x = -field p q x := by
    simp [field,weight,neg_div,Finset.sum_neg_distrib]
  simp [isolatedLocus,Equilibrium,eq]

/-- A fixed assignment and its global reversal consume equal shares. -/
theorem single (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    (isolatedLocus p q).ncard ≤ 2^n * degree n ^ 3 := by
  classical
  let plus : Signs n := fun _ => true
  let minus : Signs n := fun _ => false
  have ne : plus ≠ minus := fun eq => (by decide : true ≠ false) (congrFun eq j)
  have pos : charges q plus = q := by ext; simp [charges,polarity,plus]
  have neg : charges q minus = -q := by ext; simp [charges,polarity,minus]
  have le := (sum_le_sum_of_subset (subset_univ ({plus,minus} : Finset (Signs n)))).trans
    (total hp j hq)
  rw [sum_pair ne,pos,neg,reverse_eq,budget,← two_mul,mul_left_comm] at le
  exact Nat.le_of_mul_le_mul_left le (by decide)

end
end Max.Hypotheses.PolyMax.Sheet
