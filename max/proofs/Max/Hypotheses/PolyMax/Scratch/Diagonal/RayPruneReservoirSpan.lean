import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirBasis

/-! # Exact redistribution on at most as many labels as measurements

One common subset represents every label in a finite candidate set.
Every coefficient has absolute value at most one, and the representation
on original labels has no contribution from the auxiliary axes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirSpan

open Finset Matrix RayPruneReservoirBasis
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
  {X : I → D → ℝ} {T : Finset I} {g : D → I ⊕ D} {i : I}

def pool (g : D → I ⊕ D) := univ.filter fun i : I => Sum.inl i ∈ Set.range g

theorem size (g : D → I ⊕ D) : (pool g).card ≤ Fintype.card D := by
  let f : I ↪ I ⊕ D := ⟨Sum.inl,Sum.inl_injective⟩
  rw [← card_map f]
  apply le_trans _ (card_image_le (s := univ) (f := g) |>.trans_eq card_univ)
  apply card_le_card
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
  obtain ⟨b,eq⟩ := (mem_filter.mp hj).2
  exact mem_image.mpr ⟨b,mem_univ _,eq⟩

theorem subset (h : Best X T g) : pool g ⊆ T := by
  intro a ha
  obtain ⟨b,eq⟩ := (mem_filter.mp ha).2
  have ok := h.1 b
  rw [eq] at ok
  exact ok

omit [Fintype I] in
theorem solve (h : Best X T g) (hi : i ∈ T) :
    ∃ b : D → ℝ, (∀ a, |b a| ≤ 1) ∧ (∀ a, pad (g a) ≠ 0 → b a = 0) ∧
      ∀ r, ∑ a, b a * feature X (g a) r = X i r := by
  let A := mat X g
  have nz : A.det ≠ 0 := h.2.1
  let w := A.cramer (X i)
  refine ⟨fun a => w a / A.det,fun a => ?_,fun a live => ?_,fun r => ?_⟩
  · rw [abs_div,div_le_iff₀ (abs_pos.mpr nz),one_mul]
    by_cases zero : w a = 0
    · rw [zero,abs_zero]; exact abs_nonneg _
    exact (RayPruneReservoirBasis.replace h hi a zero).2
  · have zero : w a = 0 := by
      by_contra bad
      exact live (RayPruneReservoirBasis.replace h hi a bad).1
    change w a / A.det = 0
    rw [zero,zero_div]
  have eq := congrFun (A.mulVec_cramer (X i)) r
  change ∑ a, A r a * w a = A.det * X i r at eq
  simp_rw [div_mul_eq_mul_div,mul_comm (w _) (feature _ _ _)]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv]
  change (∑ a, A r a * w a) / A.det = X i r
  rw [eq,mul_comm A.det,mul_div_cancel_right₀ _ nz]

theorem span (h : Best X T g) (hi : i ∈ T) :
    ∃ w : I → ℝ, (∀ a, |w a| ≤ 1) ∧ (∀ a ∉ pool g, w a = 0) ∧
      ∀ r, ∑ a, w a * X a r = X i r := by
  obtain ⟨b,small,empty,eq⟩ := solve h hi
  let f := Function.extend g b 0
  have right (a) : f (g a) = b a := (RayPruneReservoirBasis.injective h).extend_apply b 0 a
  have left (j) (no : j ∉ Set.range g) : f j = 0 :=
    Function.extend_apply' (f := g) b (0 : I ⊕ D → ℝ) j no
  refine ⟨fun a => f (.inl a),fun a => ?_,fun a miss => ?_,fun r => ?_⟩
  · change |f (.inl a)| ≤ 1
    by_cases mem : Sum.inl a ∈ Set.range g
    · obtain ⟨m,hm⟩ := mem
      rw [← hm,right]
      exact small m
    rw [left _ mem,abs_zero]; exact zero_le_one
  · exact left _ (fun mem => miss (mem_filter.mpr ⟨mem_univ _,mem⟩))
  have no (a : D) : f (.inr a) = 0 := by
    by_cases mem : Sum.inr a ∈ Set.range g
    · obtain ⟨m,hm⟩ := mem
      rw [← hm,right]
      exact empty m (by simp [hm,pad])
    exact left _ mem
  have same := Fintype.sum_of_injective g (RayPruneReservoirBasis.injective h)
    (fun a => b a * feature X (g a) r) (fun j => f j * feature X j r)
    (fun j miss => by rw [left _ miss,zero_mul]) (fun a => by rw [right])
  rw [eq,Fintype.sum_sum_type] at same
  simp only [no,zero_mul,sum_const_zero,add_zero] at same
  exact same.symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirSpan
