import Max.Contact.UnilateralWrenchTransfer
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.CrossProduct

/-! The geometry of common-normal contact and dual tests on arbitrary contact wrenches. -/

namespace Max.UnilateralWrenchTransfer

open Matrix TransferRigidMotion
open scoped BigOperators

set_option autoImplicit false

/-- A finite family may have repeated positions. A zero weight omits a source point. -/
theorem mem_convexHull_range_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℚ E]
    (v : ι → E) (q : E) :
    q ∈ convexHull ℚ (Set.range v) ↔
      ∃ c : ι → ℚ, NonnegativeLoad c ∧ ∑ i, c i = 1 ∧ ∑ i, c i • v i = q := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw, hsum, heq⟩
    refine ⟨fun i => if i ∈ s then w i else 0, ?_, by simpa using hsum, ?_⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hw i hi
      · exact le_rfl
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at heq
      simpa only [ite_smul, zero_smul, Finset.sum_ite_mem_eq] using heq
  · rintro ⟨c, hc, hsum, hq⟩
    refine ⟨Finset.univ, c, fun i _ => hc i, hsum, ?_⟩
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ hsum]

/-- The moment of a fixed normal is a linear map of its point of application. -/
def momentMap (n : Vec3 ℚ) : Vec3 ℚ →ₗ[ℚ] Vec3 ℚ := crossProduct.flip n

theorem momentMap_apply (n p : Vec3 ℚ) : momentMap n p = cross p n := rfl

/-- Equality of moments identifies exactly the positions on the same force line. -/
theorem momentMap_eq_iff (n : Vec3 ℚ) (hn : n ≠ 0) (p q : Vec3 ℚ) :
    momentMap n p = momentMap n q ↔ ∃ t : ℚ, p = q + t • n := by
  constructor
  · intro h
    have hz : crossProduct (p - q) n = 0 := by
      change momentMap n (p - q) = 0
      rw [map_sub, h, sub_self]
    have hz' : crossProduct n (p - q) = 0 := by rw [← cross_anticomm, hz, neg_zero]
    have dependent : ¬LinearIndependent ℚ ![n, p - q] :=
      fun independent => (crossProduct_ne_zero_iff_linearIndependent.mpr independent) hz'
    rw [LinearIndependent.pair_iff' hn, not_forall_not] at dependent
    obtain ⟨t, ht⟩ := dependent
    exact ⟨t, by rw [ht, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    rw [map_add, map_smul, show momentMap n n = 0 from cross_self n, smul_zero, add_zero]

def ContactRay.atPoint (n : Vec3 ℚ) (hn : n ≠ 0) (p : Vec3 ℚ) : ContactRay := ⟨p, n, hn⟩

/-- Change the units of a ray amplitude by positively rescaling its normal. -/
def ContactRay.rescale (r : ContactRay) (a : ℚ) (ha : 0 < a) : ContactRay :=
  { r with normal := a • r.normal, normal_ne_zero := smul_ne_zero ha.ne' r.normal_ne_zero }

theorem ContactRay.wrench_rescale (r : ContactRay) (a : ℚ) (ha : 0 < a) (origin : Vec3 ℚ) :
    (r.rescale a ha).wrench origin = a • r.wrench origin := by
  funext probe
  rcases probe with k | k
  · rfl
  · exact congrFun ((crossProduct (r.position - origin)).map_smul a r.normal) k

private theorem positive_smul_mem_iff (C : PointedCone ℚ (Probe → ℚ)) (w : Probe → ℚ)
    (a : ℚ) (ha : 0 < a) : a • w ∈ C ↔ w ∈ C := by
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using
      PointedCone.smul_mem C (inv_nonneg.2 ha.le) h
  · exact PointedCone.smul_mem C ha.le

/-- Independent positive rescalings of all source normals leave the cone unchanged. -/
theorem wrenchCone_rescale {ι : Type*} (origin : Vec3 ℚ) (source : ι → ContactRay)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    wrenchCone origin (fun i => (source i).rescale (a i) (ha i)) = wrenchCone origin source := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ((source i).rescale (a i) (ha i)).wrench origin ∈ wrenchCone origin source
    rw [ContactRay.wrench_rescale]
    exact PointedCone.smul_mem _ (ha i).le (PointedCone.subset_hull (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (positive_smul_mem_iff _ _ (a i) (ha i)).1
    rw [← ContactRay.wrench_rescale _ _ (ha i)]
    exact PointedCone.subset_hull (Set.mem_range_self i)

private theorem common_rows_mulVec {ι : Type*} [Fintype ι] (origin n : Vec3 ℚ) (hn : n ≠ 0)
    (p : ι → Vec3 ℚ) (c : ι → ℚ) :
    wrenchRows origin (fun i => ContactRay.atPoint n hn (p i)) *ᵥ c =
      Sum.elim ((∑ i, c i) • n) (∑ i, c i • momentMap n (p i - origin)) := by
  funext probe
  rcases probe with k | k
  · change (∑ i, n k * c i) = (∑ i, c i) * n k
    rw [← Finset.mul_sum, mul_comm]
  · change (∑ i, momentMap n (p i - origin) k * c i) =
      (∑ i, c i • momentMap n (p i - origin)) k
    simp [Finset.sum_apply, mul_comm]

/-- For a fixed row, the force fixes the weight sum and the torque fixes its projected
barycenter. Both conditions are expressed independently of the common probe origin. -/
theorem common_wrench_eq_iff {ι : Type*} [Fintype ι] (origin n : Vec3 ℚ) (hn : n ≠ 0)
    (p : ι → Vec3 ℚ) (q : Vec3 ℚ) (c : ι → ℚ) :
    wrenchRows origin (fun i => ContactRay.atPoint n hn (p i)) *ᵥ c =
        (ContactRay.atPoint n hn q).wrench origin ↔
      (∑ i, c i) = 1 ∧ (∑ i, c i • momentMap n (p i)) = momentMap n q := by
  have offset :
      (∑ i, c i • momentMap n (p i - origin)) =
        (∑ i, c i • momentMap n (p i)) - (∑ i, c i) • momentMap n origin := by
    simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [common_rows_mulVec, offset]
  change Sum.elim _ _ = Sum.elim n (momentMap n (q - origin)) ↔ _
  rw [map_sub]
  constructor
  · intro h
    have force : (∑ i, c i) • n = n := funext fun k => congrFun h (.inl k)
    have total : (∑ i, c i) = 1 :=
      smul_left_injective ℚ hn (by simpa only [one_smul] using force)
    have torque := funext fun k => congrFun h (.inr k)
    refine ⟨total, ?_⟩
    simpa only [Sum.elim_inr, total, one_smul, sub_left_inj] using torque
  · rintro ⟨total, torque⟩
    simp only [total, one_smul, torque]

/-- The common-normal cone slice is exactly the convex hull of the moment images. -/
theorem common_mem_iff_convexHull {ι : Type*} [Fintype ι] (origin n : Vec3 ℚ) (hn : n ≠ 0)
    (p : ι → Vec3 ℚ) (q : Vec3 ℚ) :
    (ContactRay.atPoint n hn q).wrench origin ∈
        wrenchCone origin (fun i => ContactRay.atPoint n hn (p i)) ↔
      momentMap n q ∈ convexHull ℚ (Set.range fun i => momentMap n (p i)) := by
  simp only [mem_wrenchCone_iff, common_wrench_eq_iff, mem_convexHull_range_iff]

/-- A common-normal target is attainable exactly when its entire line of action
intersects the three-dimensional hull of source positions. -/
theorem common_mem_iff_forceLine_meets_hull {ι : Type*} [Fintype ι] (origin n : Vec3 ℚ)
    (hn : n ≠ 0) (p : ι → Vec3 ℚ) (q : Vec3 ℚ) :
    (ContactRay.atPoint n hn q).wrench origin ∈
        wrenchCone origin (fun i => ContactRay.atPoint n hn (p i)) ↔
      ∃ x ∈ convexHull ℚ (Set.range p), ∃ t : ℚ, q = x + t • n := by
  rw [common_mem_iff_convexHull]
  change momentMap n q ∈ convexHull ℚ (Set.range (momentMap n ∘ p)) ↔ _
  rw [Set.range_comp, ← LinearMap.image_convexHull]
  constructor
  · rintro ⟨x, hx, heq⟩
    exact ⟨x, hx, (momentMap_eq_iff n hn q x).mp heq.symm⟩
  · rintro ⟨x, hx, hq⟩
    exact ⟨x, hx, ((momentMap_eq_iff n hn q x).mpr hq).symm⟩

/-- Collinear oriented normals can have independent positive scales on both layouts. -/
theorem parallel_mem_iff_forceLine_meets_hull {ι : Type*} [Fintype ι] (origin n : Vec3 ℚ)
    (hn : n ≠ 0) (p : ι → Vec3 ℚ) (q : Vec3 ℚ) (a : ι → ℚ) (ha : ∀ i, 0 < a i)
    (b : ℚ) (hb : 0 < b) :
    ((ContactRay.atPoint n hn q).rescale b hb).wrench origin ∈
        wrenchCone origin (fun i => (ContactRay.atPoint n hn (p i)).rescale (a i) (ha i)) ↔
      ∃ x ∈ convexHull ℚ (Set.range p), ∃ t : ℚ, q = x + t • n := by
  rw [wrenchCone_rescale origin (fun i => ContactRay.atPoint n hn (p i)) a ha,
    ContactRay.wrench_rescale, positive_smul_mem_iff _ _ _ hb, common_mem_iff_forceLine_meets_hull]

/-- Nonnegative virtual work on each source generator and strictly negative virtual
work on the target certify that no unilateral scatter can reproduce its wrench. -/
theorem not_mem_wrenchCone_of_separating_twist {ι : Type*} [Fintype ι] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (w twist : Probe → ℚ)
    (sourceWork : ∀ i, 0 ≤ (source i).wrench origin ⬝ᵥ twist) (targetWork : w ⬝ᵥ twist < 0) :
    w ∉ wrenchCone origin source := by
  rintro inside
  obtain ⟨c, hc, rfl⟩ := (mem_wrenchCone_iff origin source w).1 inside
  have hw := transpose_work (wrenchRows origin source) twist c
  have positive : 0 ≤ c ⬝ᵥ ((wrenchRows origin source)ᵀ *ᵥ twist) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sourceWork i)
  exact (not_lt_of_ge (hw ▸ positive)) targetWork

end Max.UnilateralWrenchTransfer
