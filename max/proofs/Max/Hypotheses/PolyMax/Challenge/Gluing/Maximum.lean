import Max.Hypotheses.PolyMax.Challenge.Gluing.Integer
import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Five

/-! # Superadditivity after shifting the number of sites by one -/

namespace Max.Hypotheses.PolyMax.Challenge

set_option autoImplicit false

variable {n m : ℕ}

private theorem maximizer (hn : 0 < n) : Nonempty (Gluing.Sample n (maxCount n)) := by
  obtain ⟨C,valid,pos,sums,net,count⟩ := maxCount_certified 0 hn
  obtain ⟨A,_,_⟩ := Gluing.Sample.of_exact
    (show Gluing.Exact 0 C from ⟨valid,pos,sums,net,count⟩)
  exact ⟨A⟩

/-- The sum of the two maxima is itself attained as the exact full count
of a globally regular integer configuration at the reduced site count.
One may impose any fixed bound on integer relations among strengths. -/
theorem maxCount_glue_certified (h : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ C : Certificate (n+m-1) (maxCount n + maxCount m), Gluing.Exact h C := by
  obtain ⟨A⟩ := maximizer hn
  obtain ⟨B⟩ := maximizer hm
  obtain ⟨D,_⟩ := A.glue B
  obtain ⟨C,ok,_⟩ := D.integer h
  exact ⟨C,ok⟩

/-- Replace one site of a maximizing array by another maximizing array. -/
theorem maxCount_glue (hn : 0 < n) (hm : 0 < m) :
    maxCount n + maxCount m ≤ maxCount (n+m-1) := by
  obtain ⟨C,ok⟩ := maxCount_glue_certified 0 hn hm
  exact ENat.coe_le_coe.mp (ok.count.ge.trans
    (le_maxCount ok.position.injective ok.position.active ok.position.regular))

/-- Each further copy of the five-site certificate costs four new sites. -/
theorem maxCount_blocks (k : ℕ) : 24*k ≤ maxCount (4*k+1) := by
  have five : 24 ≤ maxCount 5 :=
    Five.lower_bound ((bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr fun _ _ => le_rfl))
  induction k with
  | zero => simp
  | succ k ih =>
    have glued := maxCount_glue (Nat.succ_pos (4*k)) (by decide : 0 < 5)
    rw [show (4*k).succ + 5 - 1 = 4*k.succ + 1 by omega] at glued
    exact (Nat.mul_succ 24 k).le.trans ((Nat.add_le_add ih five).trans glued)

theorem maxCount_insertions (hm : 0 < m) (le : m ≤ n) :
    maxCount m + (n-m) ≤ maxCount n := by
  induction n,le using Nat.le_induction with
  | base => simp
  | succ n h ih => have := maxCount_lt_succ (hm.trans_le h); omega

/-- Fill the remaining sites by one-site insertions. -/
theorem maxCount_linear (hn : 0 < n) :
    n-1 + 20*((n-1)/4) ≤ maxCount n := by
  have h := maxCount_insertions (m := 4*((n-1)/4)+1) (n := n) (by omega) (by omega)
  have lower := maxCount_blocks ((n-1)/4)
  omega

end Max.Hypotheses.PolyMax.Challenge
