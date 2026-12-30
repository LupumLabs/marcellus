import Max.Hypotheses.PolyMax.Meridian.Orders.Balance

/-! # A finite jet budget with inactive sites

Test any number of derivatives at specified points and any number
of leading moments at infinity. Discard zero charges before applying
the exact identity. Exhausting the budget leaves no unlisted roots.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Layers Orders Finset

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {a q : Fin n → ℝ} {ι : Type} {x : ι → ℂ} {k : ι → ℕ}

structure Constraints (a q : Fin n → ℝ) (x : ι → ℂ) (k : ι → ℕ) (d : ℕ) : Prop where
  injective : Function.Injective x
  pos : ∀ i, 0 < k i
  away : ∀ i j, x i ≠ (a j : ℂ)
  jets : ∀ i l, l < k i → iteratedFDeriv ℝ l (field (axis ∘ a) q) (embed (x i)) = 0
  moments : ∀ l < d, moment a q l = 0

namespace Constraints

theorem mem (h : Constraints a q x k d) (S : Orders a q) (i : ι) :
    x i ∈ S.roots := by
  refine (S.mem_iff _).mpr ⟨embed_away.mpr (h.away i), ?_⟩
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h.jets i 0 (h.pos i), norm_zero]

theorem le (h : Constraints a q x k d) (S : Orders a q) (i : ι) :
    k i ≤ S.order (x i) :=
  le_of_not_gt fun lt => (S.first (h.mem S i)).2 (h.jets _ _ lt)

theorem le_infinity (h : Constraints a q x k d) (S : Orders a q) : d ≤ S.infinity :=
  le_of_not_gt fun lt => S.active (h.moments _ lt)

variable [Fintype ι]

theorem sum_le (h : Constraints a q x k d) (S : Orders a q) :
    ∑ i, S.order (x i) ≤ ∑ z ∈ S.roots, S.order z := by
  classical
  rw [← sum_image h.injective.injOn]
  exact sum_le_sum_of_subset (image_subset_iff.mpr fun i _ => h.mem S i)

/-- If every available order is used, the listed locations are exhaustive,
all the prescribed orders are exact and so is the order at infinity. -/
theorem exhaust (h : Constraints a q x k d) (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0)
    (S : Orders a q) (full : (∑ i, k i) + d + 1 = n) :
    (∀ z, z ∈ S.roots ↔ z ∈ Set.range x) ∧ (∀ i, S.order (x i) = k i) ∧ S.infinity = d := by
  classical
  have count := S.balance ha nz
  have low := sum_le_sum (s := univ) (fun i _ => h.le S i)
  have upper := h.sum_le S
  have inf := h.le_infinity S
  refine ⟨fun z => ⟨fun hz => ?_, by rintro ⟨i,rfl⟩; exact h.mem S i⟩, ?_, by omega⟩
  · by_contra missing
    have outside : z ∉ univ.image x := fun he =>
      missing (by obtain ⟨i,_,hi⟩ := mem_image.mp he; exact ⟨i,hi⟩)
    have sub : insert z (univ.image x) ⊆ S.roots :=
      insert_subset hz (image_subset_iff.mpr fun i _ => h.mem S i)
    have b := sum_le_sum_of_subset (f := S.order) sub
    rw [sum_insert outside, sum_image h.injective.injOn] at b
    obtain ⟨H,principal⟩ := S.principal z hz
    have pos := principal.pos
    omega
  · have eq : ∑ i, k i = ∑ i, S.order (x i) := by omega
    exact fun i => ((sum_eq_sum_iff_of_le (fun j _ => h.le S j)).mp eq i (mem_univ i)).symm

/-- Only indices with nonzero strength contribute to the budget. -/
theorem active_bound (h : Constraints a q x k d) (ha : Function.Injective a)
    (act : ∃ i, q i ≠ 0) :
    (∑ i, k i) + d < (univ.filter fun i => q i ≠ 0).card := by
  classical
  let s := univ.filter fun i => q i ≠ 0
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let r (i) := (e i).val
  have nz (i) : (q ∘ r) i ≠ 0 := (mem_filter.mp (e i).property).2
  have sum {E : Type} [AddCommMonoid E] (f : Fin n → E) (z : ∀ i, q i = 0 → f i = 0) :
      ∑ i, f (r i) = ∑ i, f i := by
    rw [show (∑ i, f (r i)) = ∑ j : s, f j.val from e.sum_comp (fun j : s => f j.val),
      ← sum_subtype s (fun _ => Iff.rfl) f]
    exact sum_subset (subset_univ _) fun i _ h => z i (by simpa [s] using h)
  have eq : field (axis ∘ a ∘ r) (q ∘ r) = field (axis ∘ a) q := by
    funext y
    exact sum (fun i => weight (axis ∘ a) q y i • (y - (axis ∘ a) i))
      (fun _ hz => by simp [weight,hz])
  have hr : Constraints (a ∘ r) (q ∘ r) x k d := by
    refine ⟨h.injective,h.pos,fun i j => h.away i (r j),?_,?_⟩
    · rw [eq]
      exact h.jets
    · intro j hj
      exact (sum (fun i => q i * a i ^ j) (fun _ hz => by simp [hz])).trans (h.moments _ hj)
  haveI : NeZero s.card := ⟨(card_pos.mpr (by
    obtain ⟨i,hq⟩ := act; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hq⟩⟩ : s.Nonempty)).ne'⟩
  have inj := ha.comp (show Function.Injective r from Subtype.val_injective.comp e.injective)
  obtain ⟨S⟩ := exists_orders inj nz
  have b := (sum_le_sum (s := univ) fun i _ => hr.le S i).trans (hr.sum_le S)
  exact (Nat.add_le_add b (hr.le_infinity S)).trans_lt (Nat.lt_of_succ_le (S.balance inj nz).le)

theorem bound (h : Constraints a q x k d) (ha : Function.Injective a)
    (act : ∃ i, q i ≠ 0) : (∑ i, k i) + d < n :=
  (h.active_bound ha act).trans_le ((card_filter_le _ _).trans_eq (by simp))

end Constraints

end
end Max.Hypotheses.PolyMax.Meridian
