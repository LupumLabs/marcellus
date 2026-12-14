import Max.Hypotheses.Electrostatics.SphericalIncidence
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! # Which plane sections can support a varying weight ratio?

On a sphere in dimension three the surviving sites of a boundary
contact exhaust a plane section. Their limiting weights w form an
affine relation. Some complex cube roots of qᵢ²wᵢ must sum to zero.
This last test depends only on the charges inside the section.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem AffineSubspace EuclideanGeometry Filter Topology Module

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {c : V}

/-- A full plane section passing a necessary charge test. The radicals
are complex and need not describe physical distances. -/
structure ChargedSection (p : ι → V) (q : ι → ℝ) (A : Finset ι) : Prop where
  four : 4 ≤ A.card
  outside : A.card + 2 ≤ Fintype.card ι
  proper : affineSpan ℝ (p '' (A : Set ι)) ≠ ⊤
  closed : ∀ i, p i ∈ affineSpan ℝ (p '' (A : Set ι)) → i ∈ A
  balance : ∃ w ∈ relations p, (∀ i, w i ≠ 0 ↔ i ∈ A) ∧
    ∃ z : ι → ℂ, (∀ i, z i ^ 3 = (q i : ℂ) ^ 2 * w i) ∧ ∑ i, z i = 0

namespace ChargedSection

omit [Fintype ι] in
/-- Three distinct spherical sites determine any proper affine subspace
containing them in dimension three. -/
theorem plane_eq [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (hp : Function.Injective p) (hc : Center p c) {A : Finset ι} (many : 2 < A.card)
    {P : AffineSubspace ℝ V} (proper : P ≠ ⊤) (sub : p '' (A : Set ι) ⊆ P) :
    affineSpan ℝ (p '' (A : Set ι)) = P := by
  obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := Finset.two_lt_card.mp many
  have sphere : Cospherical (p '' (A : Set ι)) := by
    refine ⟨c, dist c (p i), ?_⟩
    rintro _ ⟨l, _, rfl⟩
    rw [dist_comm, hc l i]
  have ai := sphere.affineIndependent_of_mem_of_ne (Set.mem_image_of_mem p hi)
    (Set.mem_image_of_mem p hj) (Set.mem_image_of_mem p hk) (hp.ne ij) (hp.ne ik) (hp.ne jk)
  have tri : Set.range ![p i, p j, p k] ⊆ p '' (A : Set ι) := by
    simp [Set.insert_subset_iff, Set.mem_image_of_mem p hi, Set.mem_image_of_mem p hj,
      Set.mem_image_of_mem p hk]
  have ne : (P : Set V).Nonempty := ⟨_, sub (Set.mem_image_of_mem _ hi)⟩
  have lt : P.direction < ⊤ := lt_top_iff_ne_top.mpr
    ((direction_eq_top_iff_of_nonempty ne).not.mpr proper)
  have high := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top, dim] at high
  have low := Submodule.finrank_mono (direction_le (affineSpan_le.mpr (tri.trans sub)))
  rw [direction_affineSpan, ai.finrank_vectorSpan (Fintype.card_fin 3)] at low
  apply le_antisymm (affineSpan_le.mpr sub)
  rw [← ai.affineSpan_eq_of_le_of_card_eq_finrank_add_one (affineSpan_le.mpr (tri.trans sub))
    (by rw [Fintype.card_fin]; omega)]
  exact affineSpan_mono ℝ tri

private theorem value {a t : ι → ℂ} (sol : Solution (relations p) a t) :
    ∑ i, a i * t i = 0 := by
  refine Eq.trans ?_ (sol.grad _ sol.mem)
  apply Finset.sum_congr rfl
  intro i _
  rw [cube]
  field_simp [sol.ne]

/-- The denominator survives, even when the initial compactness
argument controls only the relative rate of its root. -/
theorem separate_on [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0) (hc : Center p c) {i j : ι}
    {S : Set V} (ex : ∀ x ∈ S, Exceptional p q x)
    {L : Submodule ℂ (ι → ℂ)} (subspace : ∀ x ∈ S, (fun i => (weight p q x i : ℂ)) ∈ L)
    (inf : ((fun x => weight p q x i / weight p q x j) '' S).Infinite) :
    ∃ A, ChargedSection p q A ∧ j ∈ A ∧ i ∉ A ∧
      ∃ w ∈ L, ∀ k, w k ≠ 0 ↔ k ∈ A := by
  classical
  have zero (x) (hx : x ∈ S) :
      Exceptional p q x ∧ Kelvin.potential p q x = 0 := by
    have hx := ex x hx
    refine ⟨hx, ?_⟩
    rw [← Kelvin.second_moment hx c]
    simp only [dist_comm _ c, hc _ j, ← Finset.mul_sum, hx.2, mul_zero]
  obtain ⟨a, ha, cubes, vary⟩ := lift_ratios_in hq zero subspace inf
  obtain ⟨t, s, sol, mem, lim, nz, hi, inj, ratio⟩ := ratio_boundary vary
  let D : Contact (relations p) (relations p) a := ⟨t, s, sol, fun n => (sol n).mem, lim, nz, i, j, inj⟩
  let restricted : Contact (relations p) L a := ⟨t, s, sol, mem, lim, nz, i, j, inj⟩
  let A := Finset.univ.filter fun k => s k ≠ 0
  have support (k) : k ∈ A ↔ s k ≠ 0 := by simp [A]
  have four : 4 ≤ A.card := by
    have h : 4 ≤ (Finset.univ.filter fun k => cube s k ≠ 0).card :=
      support_four hp D.cube_mem D.cube_ne
    simpa [A] using h
  have closed (k) (hk : p k ∈ affineSpan ℝ (p '' (A : Set ι))) : k ∈ A := by
    apply (support k).mpr
    intro z
    refine gradient_separation_of_ratios hc (ha k) sol (J := (A : Set ι)) ?_ hk
    intro l hl
    have h := (lim.apply_nhds k).div (lim.apply_nhds l) ((support l).mp hl)
    rw [z, zero_div] at h
    exact h
  have coe : (A : Set ι) = {k | s k ≠ 0} := Set.ext support
  have miss := gradient_separation hc ha sol lim hi ratio
  rw [← coe] at miss
  have sub := subset_affineSpan ℝ (insert (p j) (p '' (A : Set ι)))
  have eq := plane_eq dim hp hc (A := A) (by omega)
    (P := affineSpan ℝ (insert (p j) (p '' (A : Set ι))))
    (fun h => miss (h.symm ▸ mem_top ℝ V _)) ((Set.subset_insert ..).trans sub)
  refine ⟨A, ⟨four, ?_, ?_, closed, ?_⟩, closed j (eq.symm ▸ sub (Set.mem_insert ..)),
    fun h => (support i).mp h hi, cube s, restricted.cube_mem, fun k => by simp [support]⟩
  · have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => s k = 0)
    have two : 1 < (zeros s).card := D.large ha (mem_zeros.mpr hi)
    rw [Finset.card_univ] at total
    unfold zeros at two
    simp only [A, ne_eq]
    omega
  · rw [eq]
    exact fun h => miss (h.symm ▸ mem_top ℝ V _)
  · refine ⟨cube s, D.cube_mem, fun k => by simp [support], fun k => a k * s k, ?_, ?_⟩
    · intro k
      rw [mul_pow, cubes, cube]
    have h := tendsto_finsetSum Finset.univ fun k _ => (lim.apply_nhds k).const_mul (a k)
    simp only [value (sol _)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

theorem separate [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0) (hc : Center p c) {i j : ι}
    (inf : ((fun x => weight p q x i / weight p q x j) '' {x | Exceptional p q x}).Infinite) :
    ∃ A, ChargedSection p q A ∧ j ∈ A ∧ i ∉ A := by
  obtain ⟨A, hA, hj, hi, _⟩ := separate_on dim hp hq hc (fun _ h => h) (L := ⊤)
    (fun _ _ => Submodule.mem_top) inf
  exact ⟨A, hA, hj, hi⟩

end ChargedSection
end Max.Hypotheses.Electrostatics
