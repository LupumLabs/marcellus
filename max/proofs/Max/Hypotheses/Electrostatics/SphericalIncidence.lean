import Max.Hypotheses.Electrostatics.PlaneGradient
import Max.Hypotheses.Electrostatics.SevenIncidence

/-! # A necessary incidence for exceptional sets on cospherical supports

Take distinct sites on a common sphere and fixed nonzero real charges.
A weight ratio taking infinitely many values at exceptional points
separates its denominator site from its numerator site. The former belongs to a quartet whose affine span
excludes the latter. In dimension three this gives a plane through the
four sites. The number of charges is unrestricted.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {c : V}

/-- The ratio direction matters. The limiting root of the denominator
site may itself vanish, so its membership needs the relative rate. -/
theorem separating_four (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0)
    (hc : Center p c) {i j : ι}
    (inf : ((fun x => weight p q x i / weight p q x j) '' {x | Exceptional p q x}).Infinite) :
    ∃ A : Finset ι, A.card = 4 ∧ j ∈ A ∧ p i ∉ affineSpan ℝ (p '' (A : Set ι)) := by
  classical
  have zero (x) (hx : x ∈ {x | Exceptional p q x}) :
      Exceptional p q x ∧ Kelvin.potential p q x = 0 := by
    change Exceptional p q x at hx
    refine ⟨hx, ?_⟩
    rw [← Kelvin.second_moment hx c]
    simp only [dist_comm _ c, hc _ j, ← Finset.mul_sum, hx.2, mul_zero]
  obtain ⟨a, ha, vary⟩ := lift_ratios hq zero inf
  obtain ⟨t, s, sol, mem, lim, nz, hi, inj, ratio⟩ := ratio_boundary vary
  let C : Contact (relations p) (relations p) a :=
    ⟨t, s, sol, mem, lim, nz, i, j, inj⟩
  let B := Finset.univ.filter fun k => s k ≠ 0
  have four : 4 ≤ B.card := by
    have h : 4 ≤ (Finset.univ.filter fun k => cube s k ≠ 0).card :=
      support_four hp C.cube_mem C.cube_ne
    simpa [B] using h
  have hj : ({j} : Finset ι) ⊆ insert j B := by simp
  obtain ⟨A, sub, incl, card⟩ := Finset.exists_subsuperset_card_eq hj
    (by simp : ({j} : Finset ι).card ≤ 4)
    (four.trans (Finset.card_le_card (Finset.subset_insert _ _)))
  refine ⟨A, card, Finset.singleton_subset_iff.mp sub, ?_⟩
  intro h
  apply gradient_separation hc ha sol lim hi ratio
  refine affineSpan_mono ℝ ?_ h
  rintro _ ⟨k, hk, rfl⟩
  rcases Finset.mem_insert.mp (incl hk) with rfl | hB
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨k, (Finset.mem_filter.mp hB).2, rfl⟩

/-- In three dimensions, one site on no coplanar quartet suffices for
finiteness. No general position assumption on the remaining sites is needed. -/
theorem finite_of_spanning_quartets (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hc : Center p c) (j : ι)
    (full : ∀ A : Finset ι, A.card = 4 → j ∈ A → affineSpan ℝ (p '' (A : Set ι)) = ⊤) :
    Set.Finite {x | Exceptional p q x} := by
  by_contra inf
  obtain ⟨i, hi⟩ := infinite_ratio hq span (fun _ hx => hx) inf j
  obtain ⟨A, card, hj, miss⟩ := separating_four hp hq hc hi
  rw [full A card hj] at miss
  exact miss (AffineSubspace.mem_top ℝ V _)

end Max.Hypotheses.Electrostatics
