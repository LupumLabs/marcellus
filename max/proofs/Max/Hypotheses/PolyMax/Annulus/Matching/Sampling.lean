import Max.Hypotheses.PolyMax.Annulus.Matching.Multiplicity
import Mathlib.Data.Fintype.BigOperators

/-! # Resampling a coordinate

We work with finite sums on a sample space of labeled ranges, so one range
can occur many times. Given a sample, two labels with identical patterns form
a unit edge whenever the new coordinate separates them. Delete disjoint pairs
until no more than the number of possible patterns remain.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {n k C : ℕ} {R : Set (Set (Fin n))} {α : Type} [Fintype α]

/-- How many samples separate two labels, counting copies. -/
def separation (A : α → Set (Fin n)) (x y : Fin n) : ℕ :=
  (univ.filter fun a => ¬ (x ∈ A a ↔ y ∈ A a)).card

private def score (A : α → Set (Fin n)) (S : Finset (Fin n)) (r : Fin k → α) (j : Fin k) :=
  edgeMass S (pattern (A ∘ r)) j

variable {A : α → Set (Fin n)} {r : Fin k → α} {x y : Fin n} {S T : Finset (Fin n)}

omit [Fintype α] in
private theorem new_edge (eq : pattern (A ∘ r) x = pattern (A ∘ r) y)
    (j : Fin k) (a : α) (hy : y ∉ A a) :
    (pattern (A ∘ Function.update r j a) x).erase j =
      pattern (A ∘ Function.update r j a) y := by
  ext i
  by_cases h : i = j
  · subst i
    simp [hy]
  · have same : i ∈ pattern (A ∘ r) x ↔ i ∈ pattern (A ∘ r) y := by rw [eq]
    simpa [h, Ne.symm h, Function.update_of_ne h] using same

omit [Fintype α] in
private theorem gain (eq : pattern (A ∘ r) x = pattern (A ∘ r) y)
    (sub : T ⊆ S) (hx : x ∈ S) (hy : y ∈ S) (ox : x ∉ T) (oy : y ∉ T)
    (j : Fin k) (a : α) :
    score A T (Function.update r j a) j + (if ¬ (x ∈ A a ↔ y ∈ A a) then 1 else 0) ≤
      score A S (Function.update r j a) j := by
  split
  next bad =>
    by_cases h : x ∈ A a
    · have no : y ∉ A a := fun b => bad (iff_of_true h b)
      exact edgeMass_grow sub hx hy ox oy (by simp [h]) (new_edge eq j a no)
    · have yes : y ∈ A a := by_contra fun b => bad (iff_of_false h b)
      exact edgeMass_grow sub hy hx oy ox (by simp [yes]) (new_edge eq.symm j a h)
  next =>
    unfold score
    rw [Nat.add_zero]
    exact edgeMass_mono sub _ _

private theorem sampled_lower (h : Cubic R C) (allowed : ∀ a, A a ∈ R)
    {L : ℕ} (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L ≤ separation A x y)
    (r : Fin k → α) (j : Fin k) :
    S.card * L ≤ C * (k+1)^3 * L + 2 * ∑ a, score A S (Function.update r j a) j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ C * (k+1)^3
    · exact (Nat.mul_le_mul_right L small).trans (Nat.le_add_right _ _)
    let p := pattern (A ∘ r)
    have fewer : (univ.image p).card < S.card := by
      rw [card_patterns]
      exact (h _ _ (fun i => allowed (r i))).trans_lt (lt_of_not_ge small)
    obtain ⟨x, hx, y, hy, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to fewer
      (f := p) (fun i _ => mem_image_of_mem _ (mem_univ i))
    let T := (S.erase x).erase y
    have sub : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    have size : T.card + 2 = S.card := by
      rw [← card_erase_add_one hx, ← card_erase_add_one (mem_erase.mpr ⟨ne.symm, hy⟩)]
    have boost : (∑ a, score A T (Function.update r j a) j) + separation A x y ≤
        ∑ a, score A S (Function.update r j a) j := by
      rw [separation, card_filter, ← sum_add_distrib]
      exact sum_le_sum fun a _ => gain eq sub.subset hx hy (by simp [T]) (by simp [T]) j a
    have prev := ih T sub fun i hi m hm => sep i (sub.subset hi) m (sub.subset hm)
    have cost := sep x hx y hy ne
    rw [← size, Nat.add_mul]
    omega

private def swapOne (j : Fin k) : Equiv.Perm ((Fin k → α) × α) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by simp
  right_inv p := by simp

private theorem resample (g : (Fin k → α) → ℕ) (j : Fin k) :
    (∑ r, ∑ a, g (Function.update r j a)) = Fintype.card α * ∑ r, g r := by
  have eq := Equiv.sum_comp (swapOne (α := α) j) (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simpa only [swapOne, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum] using eq

/-- Packing estimate for a family of labels separated by at least `L` samples.
The sample length `k` is still free. -/
theorem Cubic.packing [Nonempty α] (h : Cubic R C) (allowed : ∀ a, A a ∈ R)
    {L : ℕ} (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L ≤ separation A x y) (k : ℕ) :
    k * (S.card * L) ≤ k * (C * (k+1)^3 * L) + 2 * Fintype.card α * (dimension C * S.card) := by
  have upper (r : Fin k → α) : ∑ j, score A S r j ≤ dimension C * S.card :=
    h.sum_edgeMass S (A ∘ r) (fun j => allowed _)
  have total := sum_le_sum (s := univ) (fun r _ => upper r)
  have lower := sum_le_sum (s := (univ : Finset (Fin k))) fun j _ =>
    sum_le_sum (s := (univ : Finset (Fin k → α))) fun r _ => sampled_lower h allowed sep r j
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at lower total
  have step (j : Fin k) := resample (fun r => score A S r j) j
  simp only [step, ← mul_sum] at lower
  rw [sum_comm (f := fun j r => score A S r j)] at lower
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Fin k → α))
  nlinarith only [lower, Nat.mul_le_mul_left (2 * Fintype.card α) total]

end

end Max.Hypotheses.PolyMax.Annulus.Matching
