import Max.Hypotheses.PolyMax.Bidegree.Kernel

/-! # A parity half of a positive cube

Every selected point has an even number of coordinates equal to one.
Flipping two coordinates permutes this family. In particular all Walsh
characters apart from the empty and full characters have mean zero.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Sharp

open Finset

set_option autoImplicit false
noncomputable section

abbrev Bits (m : ℕ) := Fin m → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {m : ℕ}

def character (s : Finset (Fin m)) (t : Bits m) : ℝ := ∏ i ∈ s, sign (t i)

abbrev Selected (m : ℕ) := {t : Bits m // character univ t = 1}

def high (m : ℕ) : Selected m :=
  ⟨fun _ => true,by simp [character,sign]⟩

instance (m : ℕ) : Nonempty (Selected m) := ⟨high m⟩

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem character_sq (s : Finset (Fin m)) (t : Bits m) : character s t ^ 2 = 1 := by
  simp [character,← prod_pow,sign_sq]

private def flip (i : Fin m) (t : Bits m) : Bits m := fun j => if j = i then !(t j) else t j

private theorem char_flip (s : Finset (Fin m)) (t : Bits m) (i : Fin m) :
    character s (flip i t) = (if i ∈ s then -1 else 1) * character s t := by
  have eq (j) : sign (flip i t j) = (if j = i then -1 else 1) * sign (t j) := by
    by_cases h : j = i
    · subst j
      cases ht : t i <;> simp [flip,ht,sign]
    simp [flip,h]
  unfold character
  simp_rw [eq]
  rw [prod_mul_distrib,prod_ite_eq']

private theorem flip_flip (i : Fin m) (t : Bits m) : flip i (flip i t) = t := by
  ext j
  by_cases e : j = i <;> simp [flip,e]

theorem card_selected (hm : 0 < m) : 2 * Fintype.card (Selected m) = 2^m := by
  let i : Fin m := ⟨0,hm⟩
  let f : Bool × Selected m → Bits m := fun p => if p.1 then p.2.val else flip i p.2.val
  have inj : Function.Injective f := by
    rintro ⟨b,t⟩ ⟨c,u⟩ eq
    have val := congrArg (character univ) eq
    cases b <;> cases c <;> simp [f,char_flip,t.property,u.property] at val eq ⊢
    · exact Subtype.ext (by simpa [flip_flip] using congrArg (flip i) eq)
    · linarith
    · linarith
    exact Subtype.ext eq
  have sur : Function.Surjective f := by
    intro t
    rcases sq_eq_one_iff.mp (character_sq univ t) with e|e
    · exact ⟨(true,⟨t,e⟩),rfl⟩
    exact ⟨(false,⟨flip i t,by simp [char_flip,e]⟩),flip_flip i t⟩
  simpa [Fintype.card_fun,Bits] using Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

private def pair (i j : Fin m) (t : Selected m) : Selected m :=
  ⟨flip i (flip j t.val),by simp [char_flip,t.property]⟩

private theorem twice (i j : Fin m) : Function.Involutive (pair i j) := by
  intro t
  apply Subtype.ext
  funext a
  simp only [pair,flip]
  split_ifs <;> simp

theorem character_sum (s : Finset (Fin m)) (pos : 0 < s.card) (lt : s.card < m) :
    (∑ t : Selected m, character s t.val) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin m)).card by simpa)
  have eq (t : Selected m) : character s (pair i j t).val = -character s t.val := by
    simp [pair,char_flip,hi,hj]
  have sum := Equiv.sum_comp (Function.Involutive.toPerm _ (twice i j))
    (fun t : Selected m => character s t.val)
  change (∑ t : Selected m, character s (pair i j t).val) = _ at sum
  simp only [eq,sum_neg_distrib] at sum
  linarith

end
end Max.Hypotheses.PolyMax.Bidegree.Sharp
