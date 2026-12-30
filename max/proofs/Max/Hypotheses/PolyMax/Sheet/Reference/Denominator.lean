import Max.Hypotheses.PolyMax.Sheet.Reference.Cost
import Max.Hypotheses.PolyMax.Sheet.Monic.Basic

/-! # Clearing the rational weights

One factor of degree ten per reference label suffices. The anchor
requires a different numerator, positive for every real scale.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing Monic
open Bidegree (constant)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}

theorem mul_mem {u v w : Bidegree.Degree} {f g : Point j E → ℝ}
    (hf : f ∈ block j E u) (hg : g ∈ block j E v) (le : u + v ≤ w) :
    (fun z => f z * g z) ∈ block j E w :=
  Bidegree.mono le (Bidegree.mul hf hg)

theorem pow_mem {u v : Bidegree.Degree} {f : Point j E → ℝ}
    (hf : f ∈ block j E u) (m : ℕ) (le : m • u ≤ v) :
    (fun z => f z ^ m) ∈ block j E v :=
  Bidegree.mono le (Bidegree.pow hf m)

theorem product_mem {ι : Type} (T : Finset ι) {f : ι → Point j E → ℝ}
    {m : ℕ} (hf : ∀ i, f i ∈ block j E (m,0)) (size : T.card ≤ n) :
    (fun z => ∏ i ∈ T, f i z) ∈ block j E (m * n,0) := by
  classical
  refine Bidegree.mono (show (m * T.card,0) ≤ (m*n,0) from
    ⟨Nat.mul_le_mul_left _ size,le_rfl⟩) ?_
  clear size
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact constant _ _
  | @insert i T hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (m * T.card)]
    exact mul_mem (hf i) ih le_rfl

theorem sum_mem {ι : Type} (T : Finset ι) {f : ι → Point j E → ℝ}
    {b : Bidegree.Degree} (hf : ∀ i, f i ∈ block j E b) :
    (fun z => ∑ i ∈ T, f i z) ∈ block j E b := by
  simpa only [← Finset.sum_apply] using (block j E b).sum_mem (t := T) fun i _ => hf i

def den (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n))
    (a : Fin n → ℝ) (t : ℝ) (l : Fin n) (z : Point j E) :=
  D p j E t z l ^ 8 * (D p j E t z l + a l ^ 2)^2

def num (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n))
    (a : Fin n → ℝ) (t : ℝ) (l : Fin n) (z : Point j E) :=
  if l = j then (D p j E t z l + a l ^ 2)^2 else (a l ^ 2)^2

def cleared (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n))
    (a : Fin n → ℝ) (t : ℝ) (l : Fin n) (z : Point j E) :=
  num p j E a t l z * ∏ u ∈ Eᶜ.erase l, den p j E a t u z

theorem den_mem (l : Fin n) : den p j E a t l ∈ block j E (10,0) :=
  mul_mem (Bidegree.pow (square_row l) 8)
    (Bidegree.pow ((block j E (1,0)).add_mem (square_row l) (constant _ _)) 2) (by decide)

theorem num_mem (l : Fin n) : num p j E a t l ∈ block j E (2,0) := by
  unfold num
  by_cases e : l = j
  · simp only [if_pos e]
    exact pow_mem ((block j E (1,0)).add_mem (square_row l) (constant _ _)) 2 (by decide)
  simp only [if_neg e]
  exact constant _ _

theorem cleared_mem (l : Fin n) : cleared p j E a t l ∈ block j E (2 + 10*n,0) := by
  have size : (Eᶜ.erase l).card ≤ n := by simpa using card_le_univ (Eᶜ.erase l)
  exact mul_mem (num_mem l)
    (product_mem (Eᶜ.erase l) (f := den p j E a t) den_mem size) le_rfl

theorem den_pos (ht : 0 < t) (l : Fin n) : 0 < den p j E a t l (lift p j E t s x) := by
  rw [den,D_lift]
  have := Soft.square_pos p ht.ne' x l
  positivity

theorem cleared_lift (ht : 0 < t) {l : Fin n} (hl : l ∈ Eᶜ) :
    cleared p j E a t l (lift p j E t s x) =
      weight p j a t x l * ∏ u ∈ Eᶜ, den p j E a t u (lift p j E t s x) := by
  have e : weight p j a t x l * den p j E a t l (lift p j E t s x) =
      num p j E a t l (lift p j E t s x) := by
    have hd := Soft.square_pos p ht.ne' x l
    have ha := add_pos_of_pos_of_nonneg hd (sq_nonneg (a l))
    rw [weight,den,num,D_lift]
    split <;> field_simp
  rw [cleared,← e,mul_assoc]
  exact congrArg _ (mul_prod_erase _ (fun u => den p j E a t u (lift p j E t s x)) hl)

end
end Max.Hypotheses.PolyMax.Sheet.Reference
