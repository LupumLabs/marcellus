import Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

/-! # Recovering the linear equations from physical jets

Replace any strengths by a vector with the same row values supported on
at most as many sites as there are rows. If the original vector satisfies
the physical conditions then the replacement still does, by linearity
and the sufficient direction. The active-site bound forces it to vanish.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ}

section

variable {ι : Type} [Fintype ι] {D : Set ℝ} {R : ι → ℝ → ℝ}

/-- Square interpolation in the strengths, dual to interpolation in the rows. -/
theorem Independent.strengths (h : Independent D R) (size : n = Fintype.card ι)
    (inj : Function.Injective a) (inside : ∀ i, a i ∈ D) :
    Function.Bijective (fun p : Fin n → ℝ => fun r => ∑ j, p j * R r (a j)) := by
  let A : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun p r => ∑ j, p j * R r (a j)
    map_add' := by intro p b; ext r; simp [add_mul,sum_add_distrib]
    map_smul' := by intro s p; ext r; simp [mul_assoc,mul_sum] }
  have one : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro p hp
    funext j
    by_contra ne
    exact size.le.not_gt (h a p inj inside ⟨j,ne⟩ fun r => congrFun hp r)
  refine ⟨one,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp one⟩
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,size]

theorem Independent.sparse (h : Independent D R) (inj : Function.Injective a)
    (inside : ∀ i, a i ∈ D) (q : Fin n → ℝ) :
    ∃ p : Fin n → ℝ, (univ.filter fun i => p i ≠ 0).card ≤ Fintype.card ι ∧
      ∀ r, ∑ j, p j * R r (a j) = ∑ j, q j * R r (a j) := by
  rcases le_total n (Fintype.card ι) with small | large
  · exact ⟨q,(card_filter_le _ _).trans (by simpa),fun _ => rfl⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Fintype.card ι)) ≤ Fintype.card (Fin n) by simpa)
  obtain ⟨b,hb⟩ := (h.strengths rfl (inj.comp e.injective) fun i => inside (e i)).2
    (fun r => ∑ j, q j * R r (a j))
  let p := Function.extend e b (0 : Fin n → ℝ)
  have outside (j) (hj : j ∉ univ.image e) : p j = 0 :=
    Function.extend_apply' b _ _ (fun ⟨i,hi⟩ => hj (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  refine ⟨p,?_,fun r => ?_⟩
  · have sub : (univ.filter fun j => p j ≠ 0) ⊆ univ.image e := by
      intro j hj
      exact by_contra fun hne => (mem_filter.mp hj).2 (outside j hne)
    exact (card_le_card sub).trans_eq (by
      rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin])
  · rw [← sum_subset (subset_univ (univ.image e))
      (fun j _ hj => by rw [outside j hj,zero_mul]),sum_image e.injective.injOn]
    simp only [p,e.injective.extend_apply]
    exact congrFun hb r

end

namespace Family

variable {ι : Type} [Fintype ι] (F : Family ι)

/-- The row equations are necessary and sufficient on any number of
distinct sites. The strengths may vanish. -/
theorem constraints_iff (inj : Function.Injective a) (inside : ∀ j, a j ∈ F.domain) :
    Constraints a q F.point F.order F.infinity ↔ ∀ r, ∑ j, q j * F.row r (a j) = 0 := by
  refine ⟨fun h => ?_,F.constraints inside⟩
  obtain ⟨p,size,eq⟩ := Independent.sparse F.independent inj inside q
  have diff : Constraints a (q-p) F.point F.order F.infinity := by
    apply F.constraints inside
    intro r
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]
  have hp : Constraints a p F.point F.order F.infinity := by
    simpa using h.sub_smul diff 1
  have zero (j) : p j = 0 := by
    by_contra ne
    rw [F.card_row,← F.sum_order] at size
    exact size.not_gt (hp.active_bound inj ⟨j,ne⟩)
  intro r
  rw [← eq]
  simp [zero]

end Family

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
