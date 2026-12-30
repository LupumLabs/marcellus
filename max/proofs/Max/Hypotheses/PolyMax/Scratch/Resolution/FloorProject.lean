import Mathlib.Analysis.RCLike.Basic

/-! # A small integer projection separating a finite sample

At each coordinate at most one scalar per ordered pair is forbidden.
An extra zero vector enforces nonvanishing. All weights lie in the same
integer interval regardless of the ambient dimension. Applied to a set
of points x and scalars f(x), this separates f(x)(1 + c·x) even when
many of the original nonzero scalars coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProject

open Finset

set_option autoImplicit false
noncomputable section

variable {α κ : Type*}

theorem select (s : Finset α) (f g : α → ℝ) :
    ∃ c : ℕ, c ≤ s.card ^ 2 ∧ ∀ i ∈ s, ∀ j ∈ s,
      f i + c * g i = f j + c * g j → f i = f j ∧ g i = g j := by
  classical
  let bad := (s ×ˢ s).image fun u => (f u.2 - f u.1) / (g u.1 - g u.2)
  have leak : ¬ (range (s.card ^ 2 + 1)).image (Nat.cast : ℕ → ℝ) ⊆ bad := by
    intro sub
    have le := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ Nat.cast_injective, card_range, card_product, sq] at le
    omega
  obtain ⟨r, hr, good⟩ := not_subset.mp leak
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
  refine ⟨c, Nat.le_of_lt_succ (mem_range.mp hc), ?_⟩
  intro i hi j hj eq
  by_cases same : g i = g j
  · rw [same] at eq
    exact ⟨add_right_cancel eq, same⟩
  exfalso
  apply good
  exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩,
    (div_eq_iff (sub_ne_zero.mpr same)).mpr (by dsimp only; linarith)⟩

def partialSum (u : Finset κ) (f : α → ℝ) (x : α → κ → ℝ) (c : κ → ℕ) (i : α) :=
  f i + ∑ j ∈ u, (c j : ℝ) * x i j

theorem joint (s : Finset α) (f : α → ℝ) (x : α → κ → ℝ) (u : Finset κ) :
    ∃ c : κ → ℕ, (∀ j, c j ≤ s.card ^ 2) ∧ ∀ i ∈ s, ∀ l ∈ s,
      partialSum u f x c i = partialSum u f x c l →
        f i = f l ∧ ∀ j ∈ u, x i j = x l j := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [partialSum]⟩
  | @insert j u out ih =>
    obtain ⟨c, bd, prev⟩ := ih
    obtain ⟨a, low, good⟩ := select s (partialSum u f x c) (fun i => x i j)
    have eq (i) : partialSum (insert j u) f x (Function.update c j a) i =
        partialSum u f x c i + a * x i j := by
      rw [partialSum, sum_insert out, Function.update_self, partialSum,
        add_comm ((a : ℝ) * x i j),
        ← add_assoc]
      congr 2
      exact sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (show k ≠ j from fun e => out (e ▸ hk))]
    refine ⟨Function.update c j a, ?_, ?_⟩
    · intro k
      by_cases e : k = j
      · rw [e, Function.update_self]
        exact low
      rw [Function.update_of_ne e]
      exact bd k
    intro i hi l hl h
    rw [eq, eq] at h
    obtain ⟨same, atj⟩ := good i hi l hl h
    obtain ⟨eqf, rest⟩ := prev i hi l hl same
    refine ⟨eqf, fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl | h
    · exact atj
    exact rest k h

def affine [Fintype κ] (c : κ → ℕ) (x : κ → ℝ) := 1 + ∑ j, (c j : ℝ) * x j

theorem separate [Fintype κ] {s : Finset α} {f : α → ℝ} {x : α → κ → ℝ}
    (inj : Set.InjOn x (s : Set α)) (nz : ∀ i ∈ s, f i ≠ 0) :
    ∃ c : κ → ℕ, (∀ j, c j ≤ (s.card + 1) ^ 2) ∧
      Set.InjOn (fun i => f i * affine c (x i)) (s : Set α) ∧
      ∀ i ∈ s, f i * affine c (x i) ≠ 0 := by
  classical
  let t : Finset (Option α) := insert none (s.image some)
  let F (i : Option α) := i.elim 0 f
  let X (i : Option α) := i.elim 0 (fun l j => f l * x l j)
  have mem (i) (hi : i ∈ s) : some i ∈ t := mem_insert_of_mem (mem_image_of_mem some hi)
  obtain ⟨c, bd, eq⟩ := joint t F X univ
  have formula (i) : partialSum univ F X c (some i) = f i * affine c (x i) := by
    simp only [partialSum, F, X, Option.elim_some, affine, mul_add, mul_one, mul_sum]
    exact congrArg (f i + ·) (sum_congr rfl fun _ _ => by ring)
  refine ⟨c, fun j => (bd j).trans (Nat.pow_le_pow_left ?_ _), ?_, ?_⟩
  · exact (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
  · intro i hi l hl h
    have same := eq _ (mem i hi) _ (mem l hl) ((formula i).trans (h.trans (formula l).symm))
    apply inj hi hl
    funext j
    have e : f i * x i j = f l * x l j := same.2 j (mem_univ _)
    rw [show f l = f i from same.1.symm] at e
    exact mul_left_cancel₀ (nz i hi) e
  intro i hi h
  apply nz i hi
  exact (eq _ (mem i hi) none (mem_insert_self ..) (by
    rw [formula, h]
    simp [partialSum, F, X])).1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProject
