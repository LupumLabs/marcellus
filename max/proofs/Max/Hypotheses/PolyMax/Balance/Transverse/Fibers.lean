import Max.Hypotheses.PolyMax.Balance.Transverse.Tangent

/-! # Counting marked physical fibers

Each parameter gives at most two points. A point in the affine span
occupies a whole fiber by itself, so counting it twice uses no extra
parameter. A singular off-span point is charged to a marked parameter.
-/

namespace Max.Hypotheses.PolyMax.Balance.Transverse

open Electrostatics Five EuclideanGeometry AffineSubspace Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ι → V}
  {x u : V}

private theorem singleton (hu : ∀ i, ⟪x - p i, u⟫ = 1) (inj : Function.Injective (lift p x))
    {y w : V} (mem : y ∈ affineSpan ℝ (Set.range p))
    {c : ℝ} (h : square p w = c • square p y) : y = w := by
  have e : (shift x u w, (1 : ℝ)) = c • (shift x u y, (1 : ℝ)) :=
    inj (by rw [map_smul, expansion hu, expansion hu, h])
  have hc : c = 1 := by simpa using (congrArg Prod.snd e).symm
  rw [hc, one_smul] at h
  have sub : affineSpan ℝ (Set.range p) ≤ perpBisector y w := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_perpBisector_iff_dist_eq'.mpr
      ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (congrFun h i).symm)
  exact left_mem_perpBisector.mp (sub mem)

/-- Count a marked subset `Z` twice, using at most one extra pair
per parameter attained by marks off the affine span. -/
theorem fiber_bound (j : ι) (hu : ∀ i, ⟪x - p i, u⟫ = 1)
    (inj : Function.Injective (lift p x)) {T Z : Finset V} (sub : Z ⊆ T)
    (t : V → ℝ) (U : Finset ℝ)
    (marked : ∀ y ∈ Z, y ∉ affineSpan ℝ (Set.range p) → t y ∈ U)
    (same : ∀ y ∈ T, ∀ w ∈ T, t w = t y → ∃ c : ℝ, square p w = c • square p y) :
    T.card + Z.card ≤ 2 * ((T.image t).card + U.card) := by
  classical
  let A (a : ℝ) := T.filter fun y => t y = a
  let B (a : ℝ) := Z.filter fun y => t y = a
  have both (a : ℝ) (ha : a ∈ T.image t) :
      (A a).card + (B a).card ≤ 2 + (if a ∈ U then 2 else 0) := by
    have pair : (A a).card ≤ 2 := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      obtain ⟨z, hz⟩ := fiber_pair hu inj j y
      refine (card_le_card (show A (t y) ⊆ {y, z} from ?_)).trans card_le_two
      intro w hw
      obtain ⟨hw, ew⟩ := mem_filter.mp hw
      obtain ⟨c, eq⟩ := same y hy w hw ew
      rw [mem_insert, mem_singleton]
      exact hz w c eq
    have le : (B a).card ≤ (A a).card := card_le_card (filter_subset_filter _ sub)
    by_cases markedA : a ∈ U
    · rw [if_pos markedA]
      omega
    rw [if_neg markedA]
    rcases (B a).eq_empty_or_nonempty with e | ⟨y, hy⟩
    · simp [e, pair]
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    have mem : y ∈ affineSpan ℝ (Set.range p) := by
      by_contra off
      exact markedA (ey ▸ marked y hy off)
    have one : (A a).card ≤ 1 := by
      refine (card_le_card (show A a ⊆ {y} from ?_)).trans (card_singleton _).le
      intro w hw
      obtain ⟨hw, ew⟩ := mem_filter.mp hw
      obtain ⟨c, eq⟩ := same y (sub hy) w hw (ew.trans ey.symm)
      exact mem_singleton.mpr (singleton hu inj mem eq).symm
    omega
  have hT : T.card = ∑ a ∈ T.image t, (A a).card :=
    card_eq_sum_card_fiberwise (f := t) fun _ h => mem_image_of_mem t h
  have hZ : Z.card = ∑ a ∈ T.image t, (B a).card :=
    card_eq_sum_card_fiberwise (f := t) fun _ h => mem_image_of_mem t (sub h)
  calc
    _ = ∑ a ∈ T.image t, ((A a).card + (B a).card) := by rw [sum_add_distrib, ← hT, ← hZ]
    _ ≤ ∑ a ∈ T.image t, (2 + (if a ∈ U then 2 else 0)) := sum_le_sum both
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      have inc : ((T.image t).filter fun a => a ∈ U) ⊆ U :=
        fun a h => (mem_filter.mp h).2
      have := card_le_card inc
      omega

end
end Max.Hypotheses.PolyMax.Balance.Transverse
