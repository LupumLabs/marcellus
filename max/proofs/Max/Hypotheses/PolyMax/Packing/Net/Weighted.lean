import Max.Hypotheses.PolyMax.Packing.Net.Deletion

/-! # A weighted dyadic packing bound

A marked point at scale k with a gap up to scale l projects onto a
paired point at scale l−2. At fixed k and l, the projection is injective.
Summing the weights over k costs a geometric factor of at most two.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {S : ℤ → Finset X}

private theorem project (h : Net P S) (l : ℤ) :
    ∃ f : X → X, ∀ x ∈ P, f x ∈ S (l-2) ∧ 2 * dist x (f x) < scale l := by
  classical
  let f (x : X) := if e : x ∈ P then (h.cover (l-2) x e).choose else x
  refine ⟨f, fun x hx => ?_⟩
  rw [show f x = _ from dif_pos hx]
  obtain ⟨m, d⟩ := (h.cover (l-2) x hx).choose_spec
  have e := congrArg scale (show l-2+1+1 = l by omega)
  rw [scale_succ, scale_succ] at e
  exact ⟨m, by linarith⟩

theorem fiber_card (h : Net P S) (B : Finset (ℤ × X)) (k l : ℤ)
    (first : ∀ a ∈ B, a.1 = k)
    (center : ∀ a ∈ B, a.2 ∈ S k)
    (near : ∀ a ∈ B, ∃ y ∈ P, scale l ≤ dist a.2 y ∧ dist a.2 y < 2 * scale l)
    (gap : ∀ a ∈ B, ∀ y ∈ P, dist a.2 y ≤ scale k ∨ scale l ≤ dist a.2 y) :
    B.card ≤ (paired S l).card := by
  obtain ⟨f, hf⟩ := project h l
  have sub (a) (ha : a ∈ B) := h.sub k (center a ha)
  apply card_le_card_of_injOn (fun a => f a.2)
  · intro a ha
    obtain ⟨y, hy, lo, hi⟩ := near a ha
    obtain ⟨fx, dx⟩ := hf a.2 (sub a ha)
    obtain ⟨fy, dy⟩ := hf y hy
    refine mem_paired.mpr ⟨fx, f y, fy, ?_, ?_⟩
    · intro e
      change f a.2 = f y at e
      rw [e] at dx
      linarith [dist_triangle_right a.2 y (f y)]
    · rw [dist_comm] at dx
      linarith [dist_triangle (f a.2) a.2 y, dist_triangle (f a.2) y (f y)]
  · intro a ha b hb e
    change f a.2 = f b.2 at e
    have d := (hf a.2 (sub a ha)).2
    rw [e] at d
    have lt : dist a.2 b.2 < scale l := by
      linarith [(hf b.2 (sub b hb)).2, dist_triangle_right a.2 b.2 (f b.2)]
    have le := (gap a ha b.2 (sub b hb)).resolve_right lt.not_ge
    refine Prod.ext ((first a ha).trans (first b hb).symm) ?_
    exact by_contra fun ne => le.not_gt (h.separated k _ (center a ha) _ (center b hb) ne)

private theorem geom (I : Finset ℤ) (l m : ℤ) (up : ∀ k ∈ I, k ≤ m) :
    (∑ k ∈ I, scale (k-l)) ≤ 2 * scale (m-l) := by
  induction I using Finset.induction_on_max generalizing m with
  | empty =>
    rw [sum_empty]
    exact mul_nonneg (by norm_num) (scale_pos _).le
  | insert k I high ih =>
    rw [sum_insert (fun hk => (high k hk).false)]
    have a := ih (k-1) (fun j hj => by have := high j hj; omega)
    rw [← scale_succ, show k-1-l+1 = k-l by omega] at a
    have b := scale_mono.monotone (sub_le_sub (up k (mem_insert_self _ _)) (le_refl l))
    linarith

private theorem fiber_sum (h : Net P S) (B : Finset (ℤ × X)) (l : ℤ) (w : ℤ × X → ℝ)
    (center : ∀ a ∈ B, a.2 ∈ S a.1)
    (order : ∀ a ∈ B, a.1 ≤ l)
    (cost : ∀ a ∈ B, w a ≤ scale (a.1 - l))
    (near : ∀ a ∈ B, ∃ y ∈ P, scale l ≤ dist a.2 y ∧ dist a.2 y < 2 * scale l)
    (gap : ∀ a ∈ B, ∀ y ∈ P, dist a.2 y ≤ scale a.1 ∨ scale l ≤ dist a.2 y) :
    (∑ a ∈ B, w a) ≤ ((paired S l).card : ℝ) * 2 := by
  let K := B.image Prod.fst
  have up (k) (hk : k ∈ K) : k ≤ l := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    exact order a ha
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := K) (fun _ ha => mem_image_of_mem _ ha)]
  have bound := geom K l l up
  rw [sub_self, show scale 0 = 1 by simp [scale], mul_one] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  let C := B.filter (fun a => a.1 = k)
  have sub (a) (ha : a ∈ C) := (mem_filter.mp ha).1
  have fst (a) (ha : a ∈ C) := (mem_filter.mp ha).2
  have card := fiber_card h C k l fst (fun a ha => fst a ha ▸ center a (sub a ha))
    (fun a ha => near a (sub a ha)) (fun a ha => fst a ha ▸ gap a (sub a ha))
  calc
    (∑ a ∈ C, w a) ≤ ∑ _a ∈ C, scale (k-l) :=
      sum_le_sum fun a ha => fst a ha ▸ cost a (sub a ha)
    _ = (C.card : ℝ) * scale (k-l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (scale_pos _).le

/-- A marked center at scale k can be charged up to 2^(k−l) if the next
occupied distance above scale k is in the dyadic shell at level l. -/
theorem Net.weighted (h : Net P S) (ne : P.Nonempty)
    (A : Finset (ℤ × X)) (level : ℤ × X → ℤ) (w : ℤ × X → ℝ)
    (center : ∀ a ∈ A, a.2 ∈ S a.1)
    (order : ∀ a ∈ A, a.1 ≤ level a)
    (cost : ∀ a ∈ A, w a ≤ scale (a.1 - level a))
    (near : ∀ a ∈ A, ∃ y ∈ P, scale (level a) ≤ dist a.2 y ∧ dist a.2 y < 2 * scale (level a))
    (gap : ∀ a ∈ A, ∀ y ∈ P, dist a.2 y ≤ scale a.1 ∨ scale (level a) ≤ dist a.2 y) :
    (∑ a ∈ A, w a) ≤ 20 * ((P.card : ℝ) - 1) := by
  let I := A.image level
  rw [← sum_fiberwise_of_maps_to (g := level) (t := I) (fun _ ha => mem_image_of_mem _ ha)]
  refine le_trans (b := ∑ l ∈ I, ((paired S l).card : ℝ) * 2) (sum_le_sum fun l _ => ?_) ?_
  · let B := A.filter (fun a => level a = l)
    have sub (a) (ha : a ∈ B) := (mem_filter.mp ha).1
    have eq (a) (ha : a ∈ B) := (mem_filter.mp ha).2
    exact fiber_sum h B l w (fun a ha => center a (sub a ha))
      (fun a ha => eq a ha ▸ order a (sub a ha)) (fun a ha => eq a ha ▸ cost a (sub a ha))
      (fun a ha => eq a ha ▸ near a (sub a ha)) (fun a ha => eq a ha ▸ gap a (sub a ha))
  · rw [← sum_mul]
    linarith [h.sum_paired_le ne I]

end
end Max.Hypotheses.PolyMax.Packing
