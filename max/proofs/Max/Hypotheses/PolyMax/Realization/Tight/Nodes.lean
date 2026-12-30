import Max.Hypotheses.PolyMax.Realization.Modes

/-! # Rational nodes with a prescribed product on two circles

On each meridian start with the two common poles and two rational sites
chosen to give product i. Add conjugate pairs, which preserve this product.
Sharing the poles saves two sites, and only one of the two circles needs
to support the highest degree.
-/

namespace Max.Hypotheses.PolyMax.Realization.Tight

open Modes Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {i j : Fin 3} {d N : ℕ}

private def RationalUnit (u : Space) : Prop :=
  ‖u‖ = 1 ∧ ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = u k

private theorem point_unit (ne : i ≠ j) (t : ℚ) : RationalUnit (point i j t) := by
  refine ⟨unit ne _, fun k => (1+t^2)⁻¹ * ((if k = i then 1-t^2 else 0) +
    (if k = j then 2*t else 0)), fun k => ?_⟩
  simp only [point, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  split_ifs <;> simp_all

private def pole : Space := EuclideanSpace.single 1 1

private def poles : Finset Space := {pole, -pole}

private theorem opposite : pole ≠ -pole := by
  intro h
  have := congrArg (fun x : Space => x 1) h
  norm_num [pole] at this

private theorem two_poles : poles.card = 2 := by simp [poles, opposite]

private theorem on_poles (ax : i = 1 ∨ j = 1) {u : Space} (hu : u ∈ poles) :
    RationalUnit u ∧ OnPlane i j u := by
  have h (a : Fin 3) (hi : a ≠ i) (hj : a ≠ j) : a ≠ 1 := by
    rcases ax with rfl | rfl <;> assumption
  simp only [poles, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨⟨by simp [pole], fun k => if k = 1 then 1 else 0,
      fun k => by by_cases e : k = 1 <;> simp [pole, e]⟩,
      fun a hi hj => by simp [pole, h a hi hj]⟩
  · exact ⟨⟨by simp [pole], fun k => -(if k = 1 then 1 else 0),
      fun k => by by_cases e : k = 1 <;> simp [pole, e]⟩,
      fun a hi hj => by simp [pole, h a hi hj]⟩

private def Rule (i j : Fin 3) (d : ℕ) (s : Finset Space) : Prop :=
  poles ⊆ s ∧ s.card = 2*d ∧ (∀ u ∈ s, RationalUnit u ∧ OnPlane i j u) ∧
    ∏ u ∈ s, coord i j u = Complex.I

private theorem seed (ne : i ≠ j) (ax : i = 1 ∨ j = 1) (a b : ℚ) (ab : a ≠ b)
    (ha : (point i j a 1)^2 ≠ 1) (hb : (point i j b 1)^2 ≠ 1)
    (prod : coord i j (point i j a) * (coord i j (point i j b) *
      (coord i j pole * coord i j (-pole))) = Complex.I) :
    ∃ s, Rule i j 2 s := by
  have off {u : Space} (h : (u 1)^2 ≠ 1) : u ∉ poles := by
    simp only [poles, mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> simp [pole] at h
  have diff : point i j a ≠ point i j b := (point_injective ne).ne (Rat.cast_injective.ne ab)
  have fresh : point i j a ∉ insert (point i j b) poles := by simp [diff, off ha]
  refine ⟨insert (point i j a) (insert (point i j b) poles),
    fun _ h => mem_insert_of_mem (mem_insert_of_mem h), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, card_insert_of_notMem (off hb), two_poles]
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨point_unit ne _, flat _ _ _⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨point_unit ne _, flat _ _ _⟩
    exact on_poles ax hu
  · rw [prod_insert fresh, prod_insert (off hb), poles, prod_pair opposite]
    exact prod

private theorem xy : ∃ s, Rule 0 1 2 s := by
  apply seed (by decide) (Or.inr rfl) (1/2) (1/3) (by norm_num)
  · norm_num [point]
  · norm_num [point]
  · apply Complex.ext <;> norm_num [coord, point, pole]

private theorem yz : ∃ s, Rule 1 2 2 s := by
  have ne : (1 : Fin 3) ≠ 2 := by decide
  apply seed ne (Or.inl rfl) (-1/2) (-1/3) (by norm_num)
  · norm_num [point, ne]
  · norm_num [point, ne]
  · apply Complex.ext <;> norm_num [coord, point, pole, ne, ne.symm]

private theorem fresh_pair (ne : i ≠ j) (s : Finset Space) :
    ∃ t : ℚ, point i j t ∉ s ∧ point i j (-t : ℚ) ∉ s ∧
      point i j t ≠ point i j (-t : ℚ) := by
  have inj : Function.Injective (fun t : ℚ => point i j t) :=
    (point_injective ne).comp Rat.cast_injective
  have avoid := s.finite_toSet.preimage inj.injOn
  obtain ⟨t, ht⟩ := ((avoid.union (avoid.preimage neg_injective.injOn)).union
    (Set.finite_singleton 0)).exists_notMem
  simp only [Set.mem_union, Set.mem_preimage, mem_coe, Set.mem_singleton_iff, not_or] at ht
  exact ⟨t, ht.1.1, ht.1.2, inj.ne (fun h => ht.2 (by linarith))⟩

private theorem extend (ne : i ≠ j) (base : ∃ s, Rule i j 2 s) (hd : 2 ≤ d) :
    ∃ s, Rule i j d s := by
  induction hd with
  | refl => exact base
  | @step d _ ih =>
    obtain ⟨s, sub, card, good, prod⟩ := ih
    obtain ⟨t, ht, hn, diff⟩ := fresh_pair ne s
    have fresh : point i j t ∉ insert (point i j (-t : ℚ)) s :=
      fun h => (mem_insert.mp h).elim diff ht
    refine ⟨insert (point i j t) (insert (point i j (-t : ℚ)) s),
      fun _ h => mem_insert_of_mem (mem_insert_of_mem (sub h)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, card_insert_of_notMem hn, card]
      omega
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨point_unit ne _, flat _ _ _⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨point_unit ne _, flat _ _ _⟩
      exact good u hu
    · have conj_eq : coord i j (point i j (-t : ℚ)) = conj (coord i j (point i j t)) := by
        apply Complex.ext <;> simp [coord, point, ne, ne.symm]
      rw [prod_insert fresh, prod_insert hn, prod, ← mul_assoc, conj_eq,
        coord_mul_conj ne (flat _ _ _) (unit ne _), one_mul]

private def Admissible (u : Space) := RationalUnit u ∧ (u 0 = 0 ∨ u 2 = 0)

private theorem pad {s : Finset Space} (good : ∀ u ∈ s, Admissible u) (size : s.card ≤ N) :
    ∃ t : Finset Space, s ⊆ t ∧ t.card = N ∧ ∀ u ∈ t, Admissible u := by
  induction size with
  | refl => exact ⟨s, Subset.rfl, rfl, good⟩
  | step _ ih =>
    obtain ⟨t, sub, card, all⟩ := ih
    have ne : (0 : Fin 3) ≠ 1 := by decide
    obtain ⟨a, ha, _⟩ := fresh_pair ne t
    refine ⟨insert (point 0 1 a) t, fun _ h => mem_insert_of_mem (sub h),
      by rw [card_insert_of_notMem ha, card], fun u hu => ?_⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨point_unit ne _, Or.inr (flat 0 1 _ 2 (by decide) (by decide))⟩
    exact all u hu

private theorem index_rule {s t : Finset Space} {k : ℕ}
    (e : t ≃ Fin N) (sub : s ⊆ t) (rule : Rule i j d s) (le : k ≤ d) :
    ∃ r : Finset (Fin N), (∀ l ∈ r, OnPlane i j (e.symm l).val) ∧
      (2*k < r.card ∨ (2*k = r.card ∧ ∏ l ∈ r, coord i j (e.symm l).val = Complex.I)) := by
  let f (u : s) := e ⟨u.val, sub u.property⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun x : t => x.val) (e.injective h))
  have eq (u : s) : (e.symm (f u)).val = u.val := by simp [f]
  refine ⟨s.attach.image f, ?_, ?_⟩
  · intro l hl
    obtain ⟨u, _, rfl⟩ := mem_image.mp hl
    rw [eq]
    exact (rule.2.2.1 u u.property).2
  rw [card_image_of_injective _ inj, card_attach, rule.2.1]
  rcases le.eq_or_lt with h | h
  · refine Or.inr ⟨by rw [h], ?_⟩
    rw [prod_image inj.injOn]
    simp_rw [eq]
    rw [prod_attach, rule.2.2.2]
  exact Or.inl (by omega)

/-- A rational unit support with enough samples for every alternating
mode. At a tight degree its circle has exactly the required product. -/
theorem nodes {D N : ℕ} (hd : 3 ≤ D) (size : 4*D ≤ N+4) :
    ∃ p : Fin N → Space, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧
      (∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j) ∧
      ∀ k ∈ Finset.Icc 2 D, ∃ s : Finset (Fin N),
        (∀ l ∈ s, OnPlane (if Even k then 0 else 1) (if Even k then 1 else 2) (p l)) ∧
        (2*k < s.card ∨ (2*k = s.card ∧
          ∏ l ∈ s, coord (if Even k then 0 else 1) (if Even k then 1 else 2) (p l) = Complex.I)) := by
  let evenD := 2 * (D/2)
  let oddD := 2 * ((D-1)/2) + 1
  obtain ⟨a, ha⟩ := extend (by decide) xy (show 2 ≤ evenD by omega)
  obtain ⟨b, hb⟩ := extend (by decide) yz (show 2 ≤ oddD by omega)
  have bound : (a ∪ b).card ≤ N := by
    have common := card_le_card (subset_inter ha.1 hb.1)
    rw [two_poles] at common
    have total := card_union_add_card_inter a b
    rw [ha.2.1, hb.2.1] at total
    omega
  have good (u : Space) (hu : u ∈ a ∪ b) : Admissible u := by
    rcases mem_union.mp hu with h | h
    · obtain ⟨unit, plane⟩ := ha.2.2.1 u h
      exact ⟨unit, Or.inr (plane 2 (by decide) (by decide))⟩
    obtain ⟨unit, plane⟩ := hb.2.2.1 u h
    exact ⟨unit, Or.inl (plane 0 (by decide) (by decide))⟩
  obtain ⟨t, sub, card, all⟩ := pad good bound
  let e : t ≃ Fin N := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans card)
  have each (i) := all _ (e.symm i).property
  choose v hv using fun i => (each i).1.2
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
    fun i => (each i).1.1, fun i => (each i).2, ⟨v, hv⟩, ?_⟩
  intro k hk
  obtain ⟨_, le⟩ := mem_Icc.mp hk
  by_cases even : Even k
  · simp only [if_pos even]
    rw [Nat.even_iff] at even
    exact index_rule e (union_subset_iff.mp sub).1 ha (by omega)
  simp only [if_neg even]
  rw [Nat.even_iff] at even
  exact index_rule e (union_subset_iff.mp sub).2 hb (by omega)

end
end Max.Hypotheses.PolyMax.Realization.Tight
