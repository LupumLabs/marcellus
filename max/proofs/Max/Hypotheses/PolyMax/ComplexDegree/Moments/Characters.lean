import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Edges
import Max.Hypotheses.PolyMax.ComplexDegree.Physical

/-! # Orthogonality of the edge signs on every proper path -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Sheet

variable {n : ℕ} {e : Equiv.Perm (Fin n)} {s v w : Finset (Fin n)} {i j : Fin n}

theorem edge_ne (hn : 2 ≤ n) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    e j ≠ e (finRotate n j) :=
  e.injective.ne (Ne.symm (Equiv.Perm.mem_support.mp
    (by rw [support_finRotate_of_le hn]; exact mem_univ _)))

def parity (e : Equiv.Perm (Fin n)) (u : Signs n) (i : Fin n) :=
  polarity (u (e i)) * polarity (u (e (finRotate n i)))

def character (e : Equiv.Perm (Fin n)) (v : Finset (Fin n)) (u : Signs n) :=
  ∏ i ∈ v, parity e u i

theorem abs_char (e : Equiv.Perm (Fin n)) (v : Finset (Fin n)) (u : Signs n) :
    |character e v u| = 1 := by
  have eq (b) : |polarity b| = 1 := by cases b <;> simp [polarity]
  simp [character,abs_prod,parity,abs_mul,eq]

private def same (i j k : Fin n) := k.val ≤ i.val ↔ k.val ≤ j.val

private theorem boundary (ne : i ≠ j) (k : Fin n) :
    (same i j k ↔ same i j (finRotate n k)) ↔ k ≠ i ∧ k ≠ j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold same
    rw [coe_finRotate]
    split <;> simp only [Fin.ext_iff,Fin.val_last] at * <;> omega

/-- Reverse all vertex signs on the arc between an edge and a cut. -/
def reverseArc (e : Equiv.Perm (Fin n)) (i j : Fin n) : Equiv.Perm (Signs n) := by
  classical
  let f (u : Signs n) (a) := if same i j (e.symm a) then u a else !u a
  have inv : Function.Involutive f := by
    intro u
    funext a
    unfold f
    split <;> simp
  exact inv.toPerm

private theorem arc (e : Equiv.Perm (Fin n)) (ne : i ≠ j)
    (u : Signs n) (k : Fin n) (hk : k ≠ j) :
    parity e (reverseArc e i j u) k = (if k = i then -1 else 1) * parity e u k := by
  classical
  have eq (a) : reverseArc e i j u (e a) = if same i j a then u (e a) else !u (e a) := by
    change (if same i j (e.symm (e a)) then u (e a) else !u (e a)) = _
    rw [e.symm_apply_apply]
  have flip (b) : polarity (!b) = -polarity b := by cases b <;> simp [polarity]
  rw [parity,parity,eq,eq]
  have iff := boundary ne k
  by_cases l : same i j k <;> by_cases r : same i j (finRotate n k)
  · rw [if_pos l,if_pos r,if_neg (iff.mp (iff_of_true l r)).1,one_mul]
  · have h : k = i := by tauto
    rw [if_pos l,if_neg r,if_pos h,flip,mul_neg,neg_one_mul]
  · have h : k = i := by tauto
    rw [if_neg l,if_pos r,if_pos h,flip,neg_mul,neg_one_mul]
  · rw [if_neg l,if_neg r,if_neg (iff.mp (iff_of_false l r)).1,flip,flip,neg_mul_neg,one_mul]

theorem reverse (e : Equiv.Perm (Fin n)) (ne : i ≠ j)
    (miss : j ∉ v) (u : Signs n) :
    character e v (reverseArc e i j u) = (if i ∈ v then -1 else 1) * character e v u := by
  have eq (k) (hk : k ∈ v) := arc e ne u k (ne_of_mem_of_not_mem hk miss)
  rw [character,prod_congr rfl eq,prod_mul_distrib,prod_ite_eq',character]

private theorem zero_of_diff (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (sv : v ⊆ s)
    (sw : w ⊆ s) (vi : i ∈ v) (wi : i ∉ w) :
    ∑ u, character e v u * character e w u = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr cut)
  have ne := ne_of_mem_of_not_mem (sv vi) hj
  have eq := Equiv.sum_comp (reverseArc e i j) (fun u => character e v u * character e w u)
  simp only [reverse e ne (mt (@sv j) hj),reverse e ne (mt (@sw j) hj),
    vi,wi,if_true,if_false,one_mul,neg_mul,sum_neg_distrib] at eq
  linarith

theorem orthogonal (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (sv : v ⊆ s) (sw : w ⊆ s) :
    ∑ u, character e v u * character e w u =
      if v = w then (Fintype.card (Signs n) : ℝ) else 0 := by
  split
  · subst w
    have sq (u) : character e v u * character e v u = 1 := by
      rw [← sq,← sq_abs,abs_char,one_pow]
    simp [sq]
  · rename_i ne
    by_cases sub : v ⊆ w
    · obtain ⟨i,wi,vi⟩ := not_subset.mp (mt (Subset.antisymm sub) ne)
      simp_rw [mul_comm (character e v _)]
      exact zero_of_diff e cut sw sv wi vi
    obtain ⟨i,vi,wi⟩ := not_subset.mp sub
    exact zero_of_diff e cut sv sw vi wi

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
