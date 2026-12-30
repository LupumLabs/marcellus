import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One source is detected by a low projected power sum

The gain is the product of its gaps to the other nodes, divided by
the product of their individual coefficient costs 1+|u|. Peeling one
factor at a time proves this for real nodes without constructing
or inverting a Vandermonde matrix. Repeated nodes are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLagrange

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def power (u c : ι → ℝ) (S : Finset ι) (j : ℕ) := ∑ b ∈ S, c b * u b ^ j

private theorem peel (u c : ι → ℝ) (S : Finset ι) (b : ι) (hb : b ∉ S) (j : ℕ) :
    power u (fun x => c x * (u x-u b)) S j =
      power u c (insert b S) (j+1) - u b * power u c (insert b S) j := by
  unfold power
  rw [sum_insert hb,sum_insert hb,mul_add]
  have eq : c b * u b ^ (j+1) = u b * (c b * u b ^ j) := by rw [pow_succ]; ring
  rw [eq,add_sub_add_left_eq_sub,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [pow_succ]; ring

private theorem choose (x y z : ℝ) : |x-z*y| ≤ (1+|z|)*max |x| |y| := by
  apply (abs_sub ..).trans
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add (le_max_left ..)
    (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg z))

private theorem le (u : ι → ℝ) (a : ι) (I : Finset ι) (out : a ∉ I) (c : ι → ℝ) :
    ∃ j ≤ I.card, |c a| * (∏ b ∈ I, |u a-u b|) ≤
      (∏ b ∈ I, (1+|u b|)) * |power u c (insert a I) j| := by
  induction I using Finset.induction_on generalizing c with
  | empty => exact ⟨0,by simp,by simp [power]⟩
  | @insert b I fresh ih =>
    rw [mem_insert,not_or] at out
    have ab : a ≠ b := out.1
    have miss : b ∉ insert a I := by simp [ab.symm,fresh]
    obtain ⟨j,hj,hit⟩ := ih out.2 (fun x => c x * (u x-u b))
    rw [peel u c _ _ miss,abs_mul] at hit
    let S := insert b (insert a I)
    have bound := hit.trans (mul_le_mul_of_nonneg_left
      (choose (power u c S (j+1)) (power u c S j) (u b))
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (abs_nonneg _)))
    rw [card_insert_of_notMem fresh,prod_insert fresh,prod_insert fresh,insert_comm]
    rcases le_total |power u c S j| |power u c S (j+1)| with h|h
    · rw [max_eq_left h] at bound
      refine ⟨j+1,Nat.succ_le_succ hj,?_⟩
      unfold S at bound
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bound
    rw [max_eq_right h] at bound
    refine ⟨j,hj.trans (Nat.le_succ _),?_⟩
    unfold S at bound
    simpa only [mul_assoc,mul_left_comm,mul_comm] using bound

theorem detect (u c : ι → ℝ) {S : Finset ι} {a : ι} (ha : a ∈ S) :
    ∃ j < S.card, |c a| * (∏ b ∈ S.erase a, |u a-u b|) ≤
      (∏ b ∈ S.erase a, (1+|u b|)) * |power u c S j| := by
  obtain ⟨j,hj,hit⟩ := le u a (S.erase a) (by simp) c
  rw [insert_erase ha] at hit
  exact ⟨j,hj.trans_lt (card_erase_lt_of_mem ha),hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLagrange
