import Max.Hypotheses.PolyMax.Balance.Five.Profiles
import Max.Hypotheses.PolyMax.Balance.Five.Interpolation

/-! # Counting exceptional points of weight rank at most two

Work with a set of exceptional equilibria containing one isolated point
outside the affine span. Normalized squared distances lie in a space
of dimension at most one plus the ambient dimension. Too many distinct
parameters force a full family of profiles into this space by interpolation.
Each parameter has at most two realizations.
-/

namespace Max.Hypotheses.PolyMax.Balance.Five

open Electrostatics Module Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {x : V} {S : Set V}

/-- An isolated off-span exceptional point forces the displacement matrix to be
surjective. Hence with at most two more sites than dimensions, the rank
hypothesis is automatic for every subset of the exceptional locus. -/
theorem rank_of_card (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) (ex : ∀ y ∈ S, Exceptional p q y) :
    finrank ℝ (Submodule.span ℝ (weight p q '' S)) ≤ 2 := by
  have sub : Submodule.span ℝ (weight p q '' S) ≤ LinearMap.ker (combine p x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact combine_zero (ex y hy) x
  obtain ⟨u, hu⟩ := normal off
  have surj := combine_surjective (p := p) (x := x) fun _ h => kernel_zero hx hu iso h
  have dim := (combine p x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_pi] at dim
  exact (Submodule.finrank_mono sub).trans (by omega)

private theorem card_of_weight_rank [Nonempty ι] (hq : ∀ i, q i ≠ 0)
    (ex : ∀ y ∈ S, Exceptional p q y) (mem : x ∈ S) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (rank : finrank ℝ (Submodule.span ℝ (weight p q '' S)) ≤ 2)
    (T : Finset V) (sub : (T : Set V) ⊆ S) : T.card ≤ 2 * (finrank ℝ V + 1) := by
  classical
  let j := Classical.arbitrary ι
  obtain ⟨u, hu⟩ := normal off
  obtain ⟨s, t, d, pos, nd, eq, alt⟩ := parameters hq j ex mem rank
  let W := LinearMap.range (lift p x)
  have dim : finrank ℝ W ≤ finrank ℝ V + 1 := by
    simpa [W, finrank_prod] using (lift p x).finrank_range_le
  have count : (T.image t).card ≤ finrank ℝ V + 1 := by
    rcases alt with same | ⟨fixed, ne, rel⟩
    · have single : T.image t ⊆ ({0} : Finset ℝ) := by
        intro r hr
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_singleton.mpr (same y (sub hy))
      exact (Finset.card_le_card single).trans (by simp)
    by_contra! lt
    have rows : ∀ r ∈ T.image t, PowerKernel.row (2 / 3) (square p x) s r ∈ W := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      have h := square_mem hu y
      rw [eq y (sub hy)] at h
      simpa only [inv_smul_smul₀ (nd y (sub hy))] using W.smul_mem (d y)⁻¹ h
    have positive : ∀ r ∈ T.image t, ∀ i, 0 < 1 + r * s i := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      exact pos y (sub hy)
    apply ne
    apply slope_zero hq (ex x mem) hu iso fixed rel
    intro a
    exact PowerKernel.mem_of_many (by norm_num : (0 : ℝ) < 2 / 3)
      (d := square p x) (fun i => pow_ne_zero 2 (dist_ne_zero.mpr ((ex x mem).1.1 i)))
      positive rows (dim.trans_lt lt) (PowerKernel.value (2 / 3) a)
  have fiber (r : ℝ) (hr : r ∈ T.image t) : (T.filter fun w => t w = r).card ≤ 2 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨z, hz⟩ := fiber_pair hu (lift_injective (ex x mem) hu iso) j y
    have pair : (T.filter fun w => t w = t y) ⊆ ({y, z} : Finset V) := by
      intro w hw
      obtain ⟨hw, ew⟩ := Finset.mem_filter.mp hw
      rw [Finset.mem_insert, Finset.mem_singleton]
      apply hz w (d w / d y)
      rw [eq w (sub hw), eq y (sub hy), ew, smul_smul, div_mul_cancel₀ _ (nd y (sub hy))]
    exact (Finset.card_le_card pair).trans Finset.card_le_two
  rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := T.image t) (f := t)
    (fun y hy => Finset.mem_image_of_mem t hy)]
  refine (Finset.sum_le_sum fiber).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ count

/-- An isolated off-span point controls *all* exceptional points in any
family of weight rank at most two containing it. The other points need
not be regular or off the affine span. -/
theorem encard_of_weight_rank (hq : ∀ i, q i ≠ 0)
    (ex : ∀ y ∈ S, Exceptional p q y) (mem : x ∈ S) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (rank : finrank ℝ (Submodule.span ℝ (weight p q '' S)) ≤ 2) :
    S.encard ≤ ↑(2 * (finrank ℝ V + 1)) := by
  rcases isEmpty_or_nonempty ι with empty | ne
  · haveI : Subsingleton V := by
      constructor
      intro y z
      obtain ⟨u, hu⟩ := normal off
      exact sub_eq_zero.mp (kernel_zero (ex x mem) hu iso
        (v := y - z) (c := 0) (Subsingleton.elim _ _))
    exact (Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton).trans (by
      exact_mod_cast (show 1 ≤ 2 * (finrank ℝ V + 1) by omega))
  have bound := card_of_weight_rank hq ex mem off iso rank
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T, sub, size⟩ := Set.Infinite.exists_subset_card_eq inf (2 * (finrank ℝ V + 1) + 1)
    exact (Nat.not_succ_le_self _) (size.symm.le.trans (bound T sub))
  rw [fin.encard_eq_coe_toFinset_card]
  exact_mod_cast bound fin.toFinset (by simp)

end
end Max.Hypotheses.PolyMax.Balance.Five
