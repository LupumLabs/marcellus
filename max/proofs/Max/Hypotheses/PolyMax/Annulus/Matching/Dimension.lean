import Max.Hypotheses.PolyMax.Annulus.Matching.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both VC dimensions from a single shatter bound

A full binary table on sufficiently many columns violates cubic growth.
Conversely, shattering a set of rows large enough to contain all binary
vectors would give exactly such a table.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {n k C : ℕ} {R : Set (Set (Fin n))}

/-- Membership pattern of one label, represented as a finite set of columns. -/
def pattern (s : Fin k → Set (Fin n)) (i : Fin n) : Finset (Fin k) :=
  univ.filter fun j => i ∈ s j

@[simp] theorem mem_pattern {s : Fin k → Set (Fin n)} {i : Fin n} {j : Fin k} :
    j ∈ pattern s i ↔ i ∈ s j := by simp [pattern]

theorem card_patterns (s : Fin k → Set (Fin n)) :
    (univ.image (pattern s)).card = patterns s := by
  let g : Finset (Fin k) → Set (Fin k) := fun t => t
  have he : (fun i : Fin n => {j | i ∈ s j}) = g ∘ pattern s := by
    ext i j
    simp [g]
  rw [patterns, he, Set.range_comp, Set.ncard_image_of_injective _ Finset.coe_injective,
    ← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]

/-- A convenient strict upper limit for the number of shattered columns. -/
def dimension (C : ℕ) := 12 * (C+1)

private theorem exceeds (C : ℕ) :
    C * (dimension C + 1)^3 < 2 ^ dimension C := by
  suffices (C+1) * (dimension C + 1)^3 < 2 ^ dimension C from
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ C)) this
  induction C with
  | zero => decide
  | succ C ih =>
    rw [show dimension (C+1) = dimension C + 12 by unfold dimension; omega, pow_add]
    calc
      _ ≤ (2 * (C+1)) * (2 * (dimension C + 1))^3 := by
        apply Nat.mul_le_mul (by omega)
        exact Nat.pow_le_pow_left (by unfold dimension; omega) _
      _ = 16 * ((C+1) * (dimension C + 1)^3) := by ring
      _ < 16 * 2 ^ dimension C := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by decide)

private theorem no_full (h : Cubic R C) (s : Fin (dimension C) → Set (Fin n))
    (allowed : ∀ j, s j ∈ R)
    (full : ∀ t : Finset (Fin (dimension C)), ∃ i, ∀ j, i ∈ s j ↔ j ∈ t) : False := by
  have eq : univ.image (pattern s) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := full t
    exact mem_image.mpr ⟨i, mem_univ i, by ext j; exact mem_pattern.trans (hi j)⟩
  have bad := h _ s allowed
  rw [← card_patterns, eq, card_univ, Fintype.card_finset, Fintype.card_fin] at bad
  exact (exceeds C).not_ge bad

/-- VC bound for any subfamily of realized patterns, repetitions allowed. -/
theorem Cubic.pattern_dimension (h : Cubic R C) (s : Fin k → Set (Fin n))
    (allowed : ∀ j, s j ∈ R) {J : Finset (Fin k)}
    (sh : (univ.image (pattern s)).Shatters J) : J.card ≤ dimension C := by
  by_contra! big
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (dimension C)) ≤ Fintype.card J by simpa using big.le)
  let f := fun j => (e j).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  refine no_full h (fun j => s (f j)) (fun j => allowed _) ?_
  intro t
  obtain ⟨u, hu, eq⟩ := sh (show t.image f ⊆ J from
    image_subset_iff.mpr fun j _ => (e j).property)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hu
  refine ⟨i, fun j => ?_⟩
  have mem : f j ∈ J := (e j).property
  simpa only [mem_inter, mem, true_and, mem_pattern, mem_image, inj.eq_iff, exists_eq_right] using
    (show f j ∈ J ∩ pattern s i ↔ f j ∈ t.image f from eq ▸ Iff.rfl)

private theorem range_dimension (h : Cubic R C) {F : Finset (Finset (Fin n))}
    (allowed : ∀ s ∈ F, (s : Set (Fin n)) ∈ R) (J : Finset (Fin n)) (sh : F.Shatters J) :
    J.card ≤ 2 ^ dimension C := by
  by_contra! big
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Finset (Fin (dimension C))) ≤ Fintype.card J by simpa using big.le)
  have col (j : Fin (dimension C)) :
      ∃ s ∈ F, ∀ t, (e t).val ∈ s ↔ j ∈ t := by
    let col := J.filter fun i => ∃ t, (e t).val = i ∧ j ∈ t
    obtain ⟨s, hs, eq⟩ := sh (show col ⊆ J from filter_subset _ _)
    refine ⟨s, hs, fun t => ?_⟩
    have mem : (e t).val ∈ J := (e t).property
    have hmem : (e t).val ∈ J ∩ s ↔ (e t).val ∈ s := mem_inter.trans (and_iff_right mem)
    rw [← hmem, eq, mem_filter, and_iff_right mem]
    constructor
    · rintro ⟨u, he, hu⟩
      exact e.injective (Subtype.ext he) ▸ hu
    · exact fun ht => ⟨t, rfl, ht⟩
  choose s hs info using col
  exact no_full h (fun j => ↑(s j)) (fun j => allowed _ (hs j))
    (fun t => ⟨(e t).val, fun j => info j t⟩)

/-- A polynomial bound on the number of distinct ranges follows from the
dual hypothesis alone. -/
theorem Cubic.card_le (h : Cubic R C) [Fintype R] :
    Fintype.card R ≤ (2 ^ dimension C + 1) * (n+1) ^ (2 ^ dimension C) := by
  let F := univ.filter fun s : Finset (Fin n) => (s : Set (Fin n)) ∈ R
  have ok : ∀ s ∈ F, (s : Set (Fin n)) ∈ R := fun _ hm => (mem_filter.mp hm).2
  have dim : F.vcDim ≤ 2 ^ dimension C :=
    Finset.sup_le fun t ht => range_dimension h ok t (mem_shatterer.mp ht)
  have size : Fintype.card R ≤ F.card := by
    let g : R → F := fun s => ⟨s.val.toFinset, mem_filter.mpr
      ⟨mem_univ _, by simp⟩⟩
    have inj : Function.Injective g := fun _ _ eq =>
      Subtype.ext (Set.toFinset_inj.mp (congrArg Subtype.val eq))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  refine (size.trans ((card_le_card_shatterer F).trans card_shatterer_le_sum_vcDim)).trans ?_
  rw [Fintype.card_fin]
  calc
    _ ≤ ∑ _j ∈ Iic F.vcDim, (n+1)^(2^dimension C) := sum_le_sum fun j hj =>
      ((Nat.choose_le_pow n j).trans (Nat.pow_le_pow_left (Nat.le_succ _) j)).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((mem_Iic.mp hj).trans dim))
    _ = (F.vcDim+1) * (n+1)^(2^dimension C) := by
      rw [sum_const_nat (m := (n+1)^(2^dimension C)) (by intros; rfl), Nat.card_Iic]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ dim)

end

end Max.Hypotheses.PolyMax.Annulus.Matching
