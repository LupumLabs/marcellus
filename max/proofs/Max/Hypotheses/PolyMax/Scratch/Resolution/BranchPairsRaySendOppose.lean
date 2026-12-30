import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendParity

/-! # The exact receiver correction in the sign test

Compare charges to the determinant of the original field derivative.
At a positive determinant the negative charges oppose it. At a
negative determinant the positive charges oppose it. Deduct two
exactly when the receiving pair already has the requested sign.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendOppose

open BranchPairsMoments BranchPairsData BranchPairsGeneric BranchPairsRaySendShift
open BranchCircleInverse Finset BranchJetShellMoment
open Electrostatics BranchPairsRaySendRows BranchPairsRaySendParity
open scoped Classical

set_option autoImplicit false
noncomputable section


variable {m n : ℕ} {a : Data (N m)} {x : Space}

def against (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  if decide (q i < 0) then 0 < (fderiv ℝ (field p q) x).det
  else (fderiv ℝ (field p q) x).det < 0

def parity (a : Data n) (x : Space) : ℕ := if 0 < (fderiv ℝ (field a.1 a.2) x).det then 1 else 0

theorem orientation (reg : Generic a) (root : Nondegenerate a.1 a.2 x) (j : Fin (N m)) :
    against a.1 a.2 j x ↔ (slot j).val % 2 = parity a x := by
  have nz := (LinearEquiv.ofBijective (fderiv ℝ (field a.1 a.2) x).toLinearMap
    root.2).isUnit_det'.ne_zero
  change (fderiv ℝ (field a.1 a.2) x).det ≠ 0 at nz
  have pos := sign reg j
  rcases Nat.mod_two_eq_zero_or_one (slot j).val with z|o
  · rw [Even.neg_one_pow (Nat.even_iff.mpr z),one_mul] at pos
    rcases nz.lt_or_gt with h|h <;>
      simp [against,parity,pos.not_gt,z,h,h.not_gt]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr o),neg_one_mul,neg_pos] at pos
    rcases nz.lt_or_gt with h|h <;>
      simp [against,parity,pos,o,h,h.not_gt]

theorem even_odd (k r : ℕ) (hr : r ≤ 1) :
    (∑ i : Fin k, if i.val % 2 = r then 1 else 0 : ℕ) = (k+1-r)/2 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, if i.val % 2 = r then 1 else 0 : ℕ) +
      (if k % 2 = r then 1 else 0) = _
    rw [ih]
    split <;> omega

theorem inventory (reg : Generic a) (root : Nondegenerate a.1 a.2 x) :
    (univ.filter (fun i => against a.1 a.2 i x)).card = 2*((m+2-parity a x)/2) := by
  have bd : parity a x ≤ 1 := by unfold parity; split <;> omega
  have cnt : (univ.filter (fun i => against a.1 a.2 i x)).card =
      ∑ i, if against a.1 a.2 i x then 1 else 0 := by simp
  rw [cnt,BranchPairsData.sum]
  simp only [orientation reg root,slot,label,Equiv.symm_apply_apply,sum_add_distrib]
  rw [even_odd _ _ bd,two_mul]

theorem exact_count (reg : Generic a) (root : Nondegenerate a.1 a.2 x) (j : Fin (N m)) :
    ((donors j).filter (fun i => against a.1 a.2 i x)).card +
      (if against a.1 a.2 j x then 2 else 0) = 2*((m+2-parity a x)/2) := by
  let A := univ.filter (fun i => against a.1 a.2 i x)
  have split := card_filter_add_card_filter_not (s := A) (fun i => slot i ≠ slot j)
  have left : A.filter (fun i => slot i ≠ slot j) =
      (donors j).filter (fun i => against a.1 a.2 i x) := by
    ext i
    simp [A,donors,and_comm]
  have right : A.filter (fun i => ¬slot i ≠ slot j) =
      if against a.1 a.2 j x then {label (slot j) 0,label (slot j) 1} else ∅ := by
    ext i
    obtain ⟨k,l,rfl⟩ := labels i
    have same : slot (label k l) = k := by simp [slot,label]
    rw [mem_filter,mem_filter,orientation reg root,orientation reg root,same]
    by_cases eq : k = slot j
    · subst k
      fin_cases l <;> split <;> simp_all
    split <;> simp [label,eq]
  have ne : label (slot j) 0 ≠ label (slot j) 1 := by simp [label]
  rw [left,right,show A.card = _ from inventory reg root] at split
  split <;> simp_all [card_pair ne]

theorem minimum (reg : Generic a) (root : Nondegenerate a.1 a.2 x) (j : Fin (N m)) :
    m-2 ≤ ((donors j).filter (fun i => against a.1 a.2 i x)).card := by
  have eq := exact_count reg root j
  have bd : parity a x ≤ 1 := by unfold parity; split <;> omega
  split at eq <;> omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendOppose
