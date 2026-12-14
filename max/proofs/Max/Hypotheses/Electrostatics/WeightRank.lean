import Max.Hypotheses.Electrostatics.CriticalValues
import Max.Hypotheses.Electrostatics.SevenPhysical
import Max.Hypotheses.Electrostatics.WeightLine

/-! # Infinite nonzero exceptional levels need three independent weight vectors

Assume full affine span and nonzero charges. The potential is linear
on exceptional weights. On any two-dimensional subspace its nonzero
fibers are at most affine lines.
Only finitely many such fibers occur, and each has finite physical lift.
-/

namespace Max.Hypotheses.Electrostatics

open Module SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ}

/-- Infinitely many exceptional points with weights in a projective
line force infinitely many of them to have zero potential. -/
theorem finite_nonzero_of_weight_plane (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) {W : Submodule ℝ (ι → ℝ)}
    (rank : finrank ℝ W ≤ 2) :
    Set.Finite {x | Exceptional p q x ∧ Kelvin.potential p q x ≠ 0 ∧ weight p q x ∈ W} := by
  let S := {x | Exceptional p q x ∧ Kelvin.potential p q x ≠ 0 ∧ weight p q x ∈ W}
  suffices ¬ S.Infinite from by simpa using this
  intro inf
  obtain ⟨C, many⟩ := infinite_equilibrium_level (p := p) (q := q)
    (fun _ hx => hx.1.1) inf
  obtain ⟨x, ⟨ex, nz, mem⟩, val⟩ := many.nonempty
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ i, dist (p i) 0 ^ 2 * w i
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have level {y} (ey : Exceptional p q y) : f (weight p q y) = Kelvin.potential p q y :=
    Kelvin.second_moment ey 0
  let L := W ⊓ f.ker
  have lt : L < W := lt_of_le_not_ge inf_le_left fun h =>
    nz ((level ex).symm.trans (LinearMap.mem_ker.mp (h mem).2))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp (show finrank ℝ L ≤ 1 by omega)
  apply many
  apply (finite_weight_line hq span (weight p q x) v.val).subset
  rintro y ⟨⟨ey, _, my⟩, cy⟩
  have m : weight p q y - weight p q x ∈ L := by
    refine ⟨W.sub_mem my mem, LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub, level ex, level ey, cy, val, sub_self]
  obtain ⟨t, ht⟩ := hv ⟨_, m⟩
  refine ⟨ey.1.1, t, ?_⟩
  rw [show t • v.val = weight p q y - weight p q x from congrArg Subtype.val ht, add_sub_cancel]

/-- In dimension d, a spanning support with at most d+3 sites has
only finitely many exceptional points at nonzero potential in total. -/
theorem finite_nonzero_of_card_le [FiniteDimensional ℝ V]
    (size : Fintype.card ι ≤ finrank ℝ V + 3) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    Set.Finite {x | Exceptional p q x ∧ Kelvin.potential p q x ≠ 0} := by
  obtain ⟨_, i, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  have rank := (moments p).finrank_range_add_finrank_ker
  rw [range_moments span i, finrank_top, finrank_prod, finrank_self, finrank_pi] at rank
  apply (finite_nonzero_of_weight_plane hq span (W := LinearMap.ker (moments p)) (by omega)).subset
  exact fun _ hx => ⟨hx.1, hx.2, mem_moments.mpr ((exceptional_iff ..).mp hx.1).2⟩

end Max.Hypotheses.Electrostatics
