import Max.Hypotheses.Electrostatics.InvertedSites
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination

/-! # Exceptional equilibria on spanning sites

A second solution with proportional distances forces the sites onto
a sphere. The second point is the inverse of the first in that sphere.
-/

namespace Max.Hypotheses.Electrostatics

open EuclideanGeometry AffineSubspace
open scoped Pointwise

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y c : V}

theorem Center.unique (hc : Center p c) (hy : Center p y)
    (span : affineSpan ℝ (Set.range p) = ⊤) : y = c := by
  have h : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ (y -ᵥ c))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq
      (by simpa only [dist_comm c] using hc j i)
      (by simpa only [dist_comm y] using hy j i)
  rw [← direction_affineSpan, span, direction_top] at h
  exact vsub_eq_zero_iff_eq.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (h (Submodule.mem_top : y -ᵥ c ∈ (⊤ : Submodule ℝ V)))))

private theorem radius_sq {r : ℝ} (hr : 1 - r ≠ 0) (h : y - c = r • (x - c))
    (a : V) (ha : dist y a ^ 2 = r * dist x a ^ 2) :
    dist c a ^ 2 = r * dist x c ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel y c a,
    ← sub_add_sub_cancel x c a, h, norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at ha
  rw [dist_eq_norm, dist_eq_norm]
  apply mul_left_cancel₀ hr
  linear_combination ha

/-- A distance ratio other than one determines the Apollonius sphere.
Full span rules out a ratio of one for distinct points. -/
theorem sphere_of_ratio (span : affineSpan ℝ (Set.range p) = ⊤)
    (away : ∀ i, x ≠ p i) (hy : y ≠ x)
    (ratio : ∀ i j, dist y (p i) / dist x (p i) = dist y (p j) / dist x (p j)) (a : ι) :
    ∃ c, Center p c ∧ y = inversion c (dist c (p a)) x := by
  let r := (dist y (p a) / dist x (p a)) ^ 2
  have scaled (i : ι) : dist y (p i) ^ 2 = r * dist x (p i) ^ 2 := by
    unfold r
    rw [← ratio i a, ← mul_pow, div_mul_cancel₀ _ (dist_ne_zero.mpr (away i))]
  have hr : 1 - r ≠ 0 := by
    intro eq
    have h : affineSpan ℝ (Set.range p) ≤ perpBisector y x := by
      apply affineSpan_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_perpBisector_iff_dist_eq', ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        scaled, ← sub_eq_zero.mp eq, one_mul]
    rw [span] at h
    exact hy (left_mem_perpBisector.mp (h (mem_top ℝ V y)))
  let c := (1 - r)⁻¹ • (y - r • x)
  have h : y - c = r • (x - c) := by
    have hc : (1 - r) • c = y - r • x := smul_inv_smul₀ hr _
    rw [sub_smul, one_smul] at hc
    rw [smul_sub]
    rw [← sub_eq_zero, ← sub_sub_sub_comm, ← hc, sub_self]
  have hx : x ≠ c := by
    intro he
    rw [← he, sub_self, smul_zero] at h
    exact hy (sub_eq_zero.mp h)
  have radius (i : ι) := radius_sq hr h (p i) (scaled i)
  refine ⟨c, fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((radius i).trans (radius j).symm), ?_⟩
  have inv := inversion_vsub_center c (dist c (p a)) x
  rw [vsub_eq_sub, vsub_eq_sub, div_pow, radius, mul_div_cancel_right₀ _
    (pow_ne_zero _ (dist_ne_zero.mpr hx))] at inv
  exact sub_left_injective (h.trans inv.symm)

variable [Fintype ι] [Nontrivial ι]

/-- Inversion preserves the exceptional locus for any cospherical support.
By convention the center itself is fixed. -/
theorem Exceptional.inverse (hx : Exceptional p q x) (hp : Function.Injective p)
    (hc : Center p c) (a : ι) : Exceptional p q (inversion c (dist c (p a)) x) := by
  by_cases h : x = c
  · simpa [← h] using hx
  let R := dist c (p a)
  have hr : R ≠ 0 := dist_ne_zero.mpr (hc.away hp a)
  have fixed (i : ι) : inversion c R (p i) = p i :=
    inversion_of_mem_sphere (show dist (p i) c = R by rw [dist_comm]; exact hc i a)
  have away (i : ι) : inversion c R x ≠ p i := by
    rw [← fixed i]
    exact (inversion_injective c hr).ne (hx.1.1 i)
  have formula (i : ι) :
      dist (inversion c R x) (p i) / dist x (p i) = R ^ 2 / (dist x c * R) := by
    have hd := dist_inversion_inversion h (hc.away hp i).symm R
    rw [fixed, dist_comm (p i) c, hc i a] at hd
    rw [hd, mul_div_cancel_right₀ _ (dist_ne_zero.mpr (hx.1.1 i))]
  exact hx.of_ratio away (fun i j => (formula i).trans (formula j).symm)

theorem Exceptional.second_iff (hx : Exceptional p q x) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {a : ι}
    (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i))
    (span : affineSpan ℝ (Set.range p) = ⊤) (hy : y ≠ x) :
    Exceptional p q y ↔ ∃ c, Center p c ∧ y = inversion c (dist c (p a)) x := by
  constructor
  · intro he
    apply sphere_of_ratio span hx.1.1 hy _ a
    exact (inverted_center_iff hx.1.1 hy).mp ((hx.iff_center hp hq ind hy).mp he)
  · rintro ⟨c, hc, rfl⟩
    exact hx.inverse hp hc a

/-- An exact two-point description. The set collapses to one point
when x is the center or lies on the sphere. -/
theorem Exceptional.eq_pair (hx : Exceptional p q x) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {a : ι}
    (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i))
    (span : affineSpan ℝ (Set.range p) = ⊤) (hc : Center p c) :
    {y | Exceptional p q y} = {x, inversion c (dist c (p a)) x} := by
  ext y
  change Exceptional p q y ↔ y = x ∨ y = inversion c (dist c (p a)) x
  constructor
  · intro he
    by_cases h : y = x
    · exact Or.inl h
    obtain ⟨u, hu, eq⟩ := (hx.second_iff hp hq ind span h).mp he
    rw [hc.unique hu span] at eq
    exact Or.inr eq
  · rintro (rfl | rfl)
    · exact hx
    · exact hx.inverse hp hc a

variable [FiniteDimensional ℝ V]

/-- A spanning family of at most d+2 distinct points has at most one
site outside an affine basis. -/
theorem exists_independent_deletion (hp : Function.Injective p)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (size : Fintype.card ι ≤ Module.finrank ℝ V + 2) :
    ∃ a : ι, AffineIndependent ℝ (fun i : {i // i ≠ a} => p i) := by
  classical
  obtain ⟨s, sub, hs, ind⟩ := exists_affineIndependent ℝ V (Set.range p)
  let f : {i // p i ∈ s} ↪ s := ⟨fun i => ⟨p i, i.property⟩,
    fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))⟩
  have basis := ind.comp_embedding f
  have range : Set.range (Subtype.val ∘ f) = s := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro hu
      obtain ⟨i, rfl⟩ := sub hu
      exact ⟨⟨i, hu⟩, rfl⟩
  have card := basis.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
    (by rw [range, hs, span])
  have small : Fintype.card {i // p i ∉ s} ≤ 1 := by
    rw [Fintype.card_subtype_compl (fun i => p i ∈ s), card]
    omega
  have covered : ∃ a, ∀ i, i ≠ a → p i ∈ s := by
    by_cases all : ∀ i, p i ∈ s
    · exact ⟨Classical.arbitrary ι, fun i _ => all i⟩
    push Not at all
    obtain ⟨a, ha⟩ := all
    exact ⟨a, fun i hi => by_contra fun h =>
      hi (congrArg Subtype.val (Fintype.card_le_one_iff.mp small ⟨i, h⟩ ⟨a, ha⟩))⟩
  obtain ⟨a, ha⟩ := covered
  let e : {i // i ≠ a} ↪ s := ⟨fun i => ⟨p i, ha i i.property⟩,
    fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))⟩
  exact ⟨a, ind.comp_embedding e⟩

/-- In three dimensions this applies to every spanning configuration
of four or five sites, without a genericity or nondegeneracy assumption. -/
theorem exceptional_encard_le_two (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (size : Fintype.card ι ≤ Module.finrank ℝ V + 2) :
    {x | Exceptional p q x}.encard ≤ 2 := by
  obtain ⟨a, ind⟩ := exists_independent_deletion hp span size
  rcases Set.eq_empty_or_nonempty {x | Exceptional p q x} with empty | ⟨x, hx⟩
  · simp [empty]
  change Exceptional p q x at hx
  by_cases sphere : ∃ c, Center p c
  · obtain ⟨c, hc⟩ := sphere
    rw [hx.eq_pair hp hq ind span hc]
    exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
  have only : {y | Exceptional p q y} ⊆ {x} := by
    intro y hy
    by_contra h
    obtain ⟨c, hc, _⟩ := (hx.second_iff hp hq ind span h).mp hy
    exact sphere ⟨c, hc⟩
  exact (Set.encard_mono only).trans (by rw [Set.encard_singleton]; norm_num)

end Max.Hypotheses.Electrostatics
