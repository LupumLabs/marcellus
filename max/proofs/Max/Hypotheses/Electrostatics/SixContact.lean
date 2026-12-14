import Max.Hypotheses.Electrostatics.SevenIncidence
import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # Two disappearing coordinates determine the charge ratio

The gradient equation at a boundary pair forces proportional coordinates
on the whole weight space. Cubing the limiting two-term equation removes
the choices of cube roots. For six distinct sites with active charges,
every contact in the zero-potential system with a vanishing coordinate
has exactly two.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Topology

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W L : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

namespace Contact

variable (C : Contact W L a) {i j : ι}

private theorem pair_zero (ha : ∀ k, a k ≠ 0) (hi : C.s i = 0)
    (only : ∀ k, C.s k = 0 → k = i ∨ k = j)
    {w : ι → ℂ} (hw : w ∈ W) (hz : w j = 0) : w i = 0 := by
  by_contra ne
  obtain ⟨k, hk, hki, hkw⟩ := C.no_isolate ha (mem_zeros.mpr hi) hw ne
  exact hkw (((only k (mem_zeros.mp hk)).resolve_left hki) ▸ hz)

private theorem pair_limit (ij : i ≠ j) (hi : C.s i = 0)
    (only : ∀ k, C.s k = 0 → k = i ∨ k = j)
    {w : ι → ℂ} (hw : w ∈ W) :
    Tendsto (fun n => C.t n i ^ 2 * (a j * w j / C.t n j ^ 2)) atTop (𝓝 (-(a i * w i))) := by
  classical
  let S := (Finset.univ.erase i).erase j
  have term (k) (hk : k ∈ S) :
      Tendsto (fun n => C.t n i ^ 2 * (a k * w k / C.t n k ^ 2)) atTop (𝓝 0) := by
    have nk : C.s k ≠ 0 := by
      intro h
      rcases only k h with rfl | rfl <;> simp [S] at hk
    have z := tendsto_pi_nhds.mp C.lim i
    rw [hi] at z
    simpa using (z.pow 2).mul (tendsto_const_nhds (x := a k * w k) |>.div
      ((tendsto_pi_nhds.mp C.lim k).pow 2) (pow_ne_zero 2 nk))
  have h := tendsto_finsetSum S term
  simp only [Finset.sum_const_zero] at h
  apply (show Tendsto _ atTop (𝓝 (-(a i * w i))) from
    (sub_zero (-(a i * w i))) ▸ tendsto_const_nhds.sub h).congr'
  refine Eventually.of_forall fun n => ?_
  have grad := (C.sol n).grad w hw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [ij.symm])] at grad
  have eq := congrArg (fun z => C.t n i ^ 2 * z) grad
  simp only [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 ((C.sol n).ne i)), mul_zero] at eq
  simp only [← Finset.mul_sum]
  unfold S
  linear_combination -eq

/-- The coefficients in this linear law are cubes of the coefficients
of the gradient equation. For physical weights they are charge squares. -/
theorem pair_law (ha : ∀ k, a k ≠ 0) (ij : i ≠ j) (hi : C.s i = 0) (hj : C.s j = 0)
    (only : ∀ k, C.s k = 0 → k = i ∨ k = j)
    {w : ι → ℂ} (hw : w ∈ W) : a i ^ 3 * w i + a j ^ 3 * w j = 0 := by
  by_cases wi : w i = 0
  · have wj := C.pair_zero ha hj (fun k h => (only k h).symm) hw wi
    simp [wi, wj]
  have cross (n) : w j * C.t n i ^ 3 = C.t n j ^ 3 * w i := by
    have h := C.pair_zero ha hi only
      (W.sub_mem (W.smul_mem (w j) (C.sol n).mem) (W.smul_mem (cube (C.t n) j) hw))
      (by simp [mul_comm])
    exact sub_eq_zero.mp h
  have cubed (n) : (C.t n i ^ 2 * (a j * w j / C.t n j ^ 2)) ^ 3 =
      a j ^ 3 * w j * w i ^ 2 := by
    field_simp [(C.sol n).ne]
    linear_combination a j ^ 3 * w j * (w j * C.t n i ^ 3 + C.t n j ^ 3 * w i) * cross n
  have h := (C.pair_limit ij hi only hw).pow 3
  simp only [cubed] at h
  have eq := tendsto_nhds_unique h tendsto_const_nhds
  apply mul_left_cancel₀ (pow_ne_zero 2 wi)
  linear_combination -eq

end Contact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ}

private theorem active_cubes (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧ (∀ i, a i ^ 3 = (q i : ℂ) ^ 2) ∧
      Many (relations p) (relations p) a := by
  obtain ⟨_, k, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨j, hj⟩ := infinite_ratio hq span (fun _ hx => hx.1) inf k
  obtain ⟨a, ha, cubes, vary⟩ := lift_charged_ratios hq (fun _ h => h) hj
  exact ⟨a, ha, cubes, j, k, vary⟩

/-- A contact at any site yields a partner and a relation supported
exactly on the other four sites. -/
theorem six_contact (size : Fintype.card ι = 6) (hp : Function.Injective p)
    (hq : ∀ k, q k ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}) (i : ι) :
    ∃ j ≠ i, (∀ w ∈ relations p, (q i : ℂ) ^ 2 * w i + (q j : ℂ) ^ 2 * w j = 0) ∧
      ∃ w ∈ relations p, ∀ k, w k = 0 ↔ k = i ∨ k = j := by
  classical
  obtain ⟨a, ha, cubes, many⟩ := active_cubes hq span inf
  obtain ⟨C, hi⟩ := contact many i
  obtain ⟨j, hj, ji, _⟩ := C.no_isolate ha hi (C.sol 0).mem
    (fun h => (C.sol 0).ne i (cube_zero.mp h))
  have pair : ({i, j} : Finset ι) = zeros C.s := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    rw [Finset.card_pair ji.symm]
    have four := support_four hp C.cube_mem C.cube_ne
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k => cube C.s k = 0)
    rw [Finset.card_univ, size] at total
    unfold zeros
    simp only [ne_eq, cube_zero] at four total
    omega
  have iff (k) : C.s k = 0 ↔ k = i ∨ k = j := by
    rw [← mem_zeros, ← pair, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨j, ji, ?_, cube C.s, C.cube_mem, fun k => cube_zero.trans (iff k)⟩
  intro w hw
  rw [← cubes, ← cubes]
  exact C.pair_law ha ji.symm (mem_zeros.mp hi) (mem_zeros.mp hj) (fun k => (iff k).mp) hw

end Max.Hypotheses.Electrostatics.SevenSystem
