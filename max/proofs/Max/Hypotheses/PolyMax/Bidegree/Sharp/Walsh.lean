import Max.Hypotheses.PolyMax.Bidegree.Sharp.System

/-! # A relation among low-degree evaluations

On the selected half, a Walsh character on a set and on its complement
give the same values. Multiplying by one coordinate changes the size of
the indexing set by at most one. A balanced character therefore annihilates
the restrictions of all polynomials below half degree.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Sharp

open Finset Set
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

private def null (s : Finset (Fin m)) : Submodule ℝ (Form Empty (Fin m)) where
  carrier := {f | ∑ t : Selected m, character s t.val * f (point t) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq,Pi.add_apply,mul_add,sum_add_distrib] at *
    rw [hf,hg,add_zero]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul] at *
    simp_rw [mul_left_comm (character s _) c]
    rw [← Finset.mul_sum,hf,mul_zero]

private theorem toggle (s : Finset (Fin m)) (i : Fin m) :
    ∃ r : Finset (Fin m), s.card ≤ r.card+1 ∧ r.card ≤ s.card+1 ∧
      ∀ t : Bits m, character r t = sign (t i) * character s t := by
  by_cases hi : i ∈ s
  · refine ⟨s.erase i,by rw [card_erase_of_mem hi]; omega,
      by rw [card_erase_of_mem hi]; omega,fun t => ?_⟩
    unfold character
    rw [← mul_prod_erase _ _ hi,← mul_assoc,← sq,sign_sq,one_mul]
  refine ⟨insert i s,by rw [card_insert_of_notMem hi]; omega,
    by rw [card_insert_of_notMem hi],fun t => ?_⟩
  exact prod_insert hi

private theorem step {s r : Finset (Fin m)} {i : Fin m}
    (flip : ∀ t : Bits m, character r t = sign (t i) * character s t)
    {f : Form Empty (Fin m)} (hs : f ∈ null s) (hr : f ∈ null r) :
    right i * f ∈ null s := by
  have split (t : Selected m) :
      2 * (character s t.val * (right i * f : Form Empty (Fin m)) (point t)) =
      3 * (character s t.val * f (point t)) + character r t.val * f (point t) := by
    rw [flip,Pi.mul_apply]
    cases ht : t.val i <;> simp [right,point,sign,ht] <;> ring
  change ∑ t : Selected m, character s t.val * f (point t) = 0 at hs
  change ∑ t : Selected m, character r t.val * f (point t) = 0 at hr
  change ∑ t : Selected m, character s t.val * (right i * f : Form Empty (Fin m)) (point t) = 0
  apply (mul_eq_zero.mp ?_).resolve_left (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Finset.mul_sum]
  simp_rw [split]
  rw [sum_add_distrib,← Finset.mul_sum,hs,hr,mul_zero,zero_add]

private theorem low (a b : ℕ) (s : Finset (Fin m)) (lo : b < s.card)
    (hi : b+s.card < m) : level Empty (Fin m) (a,b) ≤ null s := by
  induction b generalizing s with
  | zero =>
    have empty : linear (@left Empty (Fin m)) = 1 := by
      refine le_antisymm (sup_le le_rfl (Submodule.span_le.mpr ?_)) le_sup_left
      rintro _ ⟨i,_⟩
      exact i.elim
    simp only [level,empty,one_pow,pow_zero,one_mul,Submodule.one_le]
    change ∑ t : Selected m, character s t.val * 1 = 0
    simpa using character_sum s lo (by omega)
  | succ b ih =>
    rw [show ((a,b+1) : Degree) = (0,1)+(a,b) from
      Prod.ext (Nat.zero_add a).symm (Nat.add_comm b 1),add,r1,mul_comm,Submodule.mul_le]
    intro f hf
    let W := (null s).comap (LinearMap.mulRight ℝ f)
    have base := ih s (by omega) (by omega) hf
    have sub : linear (@right Empty (Fin m)) ≤ W := by
      refine sup_le (Submodule.one_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · change 1 * f ∈ null s
        rwa [one_mul]
      rintro _ ⟨i,rfl⟩
      obtain ⟨r,a,b,eq⟩ := toggle s i
      change right i * f ∈ null s
      exact step eq base (ih r (by omega) (by omega) hf)
    intro g hg
    rw [mul_comm]
    exact sub hg

/-- Any subset and complement both larger than the second degree give
an explicit nonzero relation on the evaluation vectors. -/
theorem walsh {d : Degree} {f : Form Empty (Fin m)} (hf : f ∈ level Empty (Fin m) d)
    (s : Finset (Fin m)) (lo : d.2 < s.card) (hi : d.2 + s.card < m) :
    ∑ t : Selected m, character s t.val * f (point t) = 0 :=
  low d.1 d.2 s lo hi hf

end
end Max.Hypotheses.PolyMax.Bidegree.Sharp
