import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Balance.Profile
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card

/-! # One opposing charge and exceptional equilibria

For any number of sites with one charge of opposite sign, the full
exceptional locus is empty or a single distance fiber. In three
dimensions noncollinear sites give at most two such points, hence at
most two equilibria outside the affine span. No regularity or isolation
hypothesis is imposed.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics EuclideanGeometry AffineSubspace
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y : V} {j : ι}

/-- Off the affine span, the field equation forces the total
inverse-cube weight to vanish, regardless of signs. -/
theorem exceptional_of_off_span (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p)) :
    Exceptional p q x := by
  refine ⟨hx, ?_⟩
  by_contra ne
  let m := ∑ i, weight p q x i
  change m ≠ 0 at ne
  let w (i : ι) := m⁻¹ * weight p q x i
  have mass : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ne
  have h := affineCombination_mem_affineSpan mass p
  rw [Finset.affineCombination_eq_linear_combination _ _ _ mass] at h
  have eq : m • x = ∑ i, weight p q x i • p i :=
    sub_eq_zero.mp ((field_eq p q x).symm.trans hx.2)
  simp only [w, mul_smul, ← Finset.smul_sum, ← eq, inv_smul_smul₀ ne] at h
  exact off h

/-- Once an exceptional point exists, all other exceptional points
are determined exactly by its distances. -/
theorem exceptional_iff_dist [Nontrivial ι] (hp : Function.Injective p)
    (hq : ∀ i, i ≠ j → q i * q j < 0) (hx : Exceptional p q x) :
    Exceptional p q y ↔ ∀ i, dist x (p i) = dist y (p i) := by
  refine ⟨fun hy => dist_eq hp hq hx hy, fun eq => ?_⟩
  rw [exceptional_iff]
  refine ⟨fun i => dist_ne_zero.mp (by rw [← eq]; exact dist_ne_zero.mpr (hx.1.1 i)), ?_⟩
  have h : weight p q y = weight p q x := by ext i; simp [weight, eq i]
  rw [h]
  exact ((exceptional_iff p q x).mp hx).2

/-- A spanning support leaves at most one exceptional point. -/
theorem subsingleton [Nontrivial ι] (hp : Function.Injective p)
    (hq : ∀ i, i ≠ j → q i * q j < 0) (span : affineSpan ℝ (Set.range p) = ⊤) :
    {x | Exceptional p q x}.Subsingleton := by
  intro x hx y hy
  have h : affineSpan ℝ (Set.range p) ≤ perpBisector x y := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_perpBisector_iff_dist_eq'.mpr (dist_eq hp hq hx hy i)
  rw [span] at h
  exact left_mem_perpBisector.mp (h (mem_top ℝ V x))

private theorem orthogonal [Nontrivial ι] (hp : Function.Injective p)
    (hq : ∀ i, i ≠ j → q i * q j < 0) :
    vectorSpan ℝ {x | Exceptional p q x} ≤ (vectorSpan ℝ (Set.range p))ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ (x -ᵥ y))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (inner_vsub_vsub_of_dist_eq_of_dist_eq (dist_eq hp hq hy hx k) (dist_eq hp hq hy hx i))
  exact (Submodule.mem_orthogonal _ _).mpr fun _ hu =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hu)

/-- A support of codimension at most one gives at most two points. -/
theorem encard_le_two_of_rank [Nontrivial ι] [FiniteDimensional ℝ V]
    (hp : Function.Injective p) (hq : ∀ i, i ≠ j → q i * q j < 0)
    (rank : Module.finrank ℝ V ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1) :
    {x | Exceptional p q x}.encard ≤ 2 := by
  have line : Collinear ℝ {x | Exceptional p q x} := by
    apply collinear_iff_finrank_le_one.mpr
    refine (Submodule.finrank_mono (orthogonal hp hq)).trans ?_
    have := (vectorSpan ℝ (Set.range p)).finrank_add_finrank_orthogonal
    omega
  rcases Set.subsingleton_or_nontrivial {x | Exceptional p q x} with small | ⟨x, hx, y, hy, ne⟩
  · exact (Set.encard_le_one_iff_subsingleton.mpr small).trans (by norm_num)
  let s : Sphere V := ⟨p j, dist x (p j)⟩
  have hs : x ∈ s := mem_sphere.mpr rfl
  have sub : {x | Exceptional p q x} ⊆ {x, s.secondInter x (y -ᵥ x)} := by
    intro z hz
    exact (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hs
      (line.mem_affineSpan_of_mem_of_ne hx hy hz ne)).mpr
      (mem_sphere.mpr (dist_eq hp hq hx hz j).symm)
  exact (Set.encard_mono sub).trans
    ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))

section Three

variable {p : ι → Space}

/-- Every noncollinear three-dimensional configuration with a single
opposing charge has at most two exceptional equilibria. -/
theorem encard_le_two (hp : Function.Injective p) (hq : ∀ i, i ≠ j → q i * q j < 0)
    (nc : ¬ Collinear ℝ (Set.range p)) :
    {x | Exceptional p q x}.encard ≤ 2 := by
  haveI : Nontrivial ι := by
    by_contra h
    haveI := not_nontrivial_iff_subsingleton.mp h
    exact nc ((collinear_singleton ℝ (p j)).subset
      (by rintro _ ⟨i, rfl⟩; simp [Subsingleton.elim i j]))
  apply encard_le_two_of_rank hp hq
  have h := mt collinear_iff_finrank_le_one.mpr nc
  rw [show Module.finrank ℝ Space = 3 by simp [Space]]
  omega

/-- In particular the entire off-plane locus has cardinality at most two. -/
theorem off_span_le_two (hp : Function.Injective p) (hq : ∀ i, i ≠ j → q i * q j < 0)
    (nc : ¬ Collinear ℝ (Set.range p)) :
    {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 2 := by
  refine (Set.encard_mono ?_).trans (encard_le_two hp hq nc)
  exact fun _ h => exceptional_of_off_span h.1 h.2

end Three
end
end Max.Hypotheses.PolyMax.Balance
