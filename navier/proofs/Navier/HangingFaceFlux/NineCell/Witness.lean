import Navier.HangingFaceFlux.NineCell.Modes

/-! N4 on the exact rational model. `xWitness` is the RT₀ field with `x` component `x`, `1`,
`4 − 2x` on the three columns, an analogue extruded in `z` of the planar witness
`RT0BudgetWitness.field`.
Results: `inner_xWitness_weak`, `normSq_xWitness`, `inner_xWitness`, `score_eq`, and the
obstruction `no_relative_certificate`. -/

namespace Navier.HangingFaceFlux.NineCell

/-- Normals of the RT₀ field with `x` component `x`, `1`, `4 − 2x` on the three columns and no
other component. -/
def xWitness : Field :=
  ![![0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]]

def xWitnessMu : Fin 46 → ℚ := ![
  5/24, 5/24, 5/24, 5/24, 7/48, 1/4, 7/48, 1/4, 7/48, 1/4, 7/48, 1/4, 1/12, 1/6, 0, 0, 0, 0,
  -7/48, -7/48, 13/48, -1/4, -1/4, 7/48, -7/48, 13/48, 1/4, -1/4, -7/48, 7/48, 13/48, -1/4, 1/4,
  7/48, 7/48, 13/48, 1/4, 1/4, -7/48, -1/4, -7/48, -1/4, -7/48, -1/4, -7/48, -1/4]

theorem xWitness_cert : ∀ K f, massCoeff xWitness K f =
    (∑ i, xWitnessMu (weakIndex i) • Row.coeff (weakKernelRows i)) K f := by
  decide +kernel

/-- `inner xWitness v = 0` for every `v ∈ weakKernel`. -/
theorem inner_xWitness_weak {v : Field} (hv : v ∈ weakKernel) : inner xWitness v = 0 := by
  rw [weakKernel_eq, LinearMap.mem_ker, funext_iff] at hv
  exact inner_eq_zero_of_cert _ _ _ (fun _ _ => True) (fun K f _ => xWitness_cert K f)
    (fun _ _ h => absurd trivial h) hv

theorem normSq_xWitness : normSq xWitness = 1 := by decide +kernel

/-- Dense mass coefficients of the witness, times `48`. -/
def xWitnessWeights : Field :=
  ![![8, 16, 0, 0, 0, 0], ![3, 3, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![3, 3, 0, 0, 0, 0],
    ![2, 1, 0, 0, 0, 0], ![3, 3, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![3, 3, 0, 0, 0, 0],
    ![2, 1, 0, 0, 0, 0]]

theorem massCoeff_xWitness : massCoeff xWitness = fun K f => xWitnessWeights K f / 48 := by
  decide +kernel

/-- `48 * inner xWitness d` is the sum of `xWitnessWeights K f * d K f`. -/
theorem inner_xWitness (d : Field) :
    48 * inner xWitness d = ∑ K, ∑ f, xWitnessWeights K f * d K f := by
  rw [inner_eq_pair, massCoeff_xWitness, pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- `2 a ⟨d, w⟩ − a² ‖w‖² = 2 a ⟨w, d⟩ − a²` for `w = xWitness`. -/
theorem score_eq (a : ℚ) (d : Field) :
    2 * a * inner d xWitness - a ^ 2 * normSq xWitness = 2 * a * inner xWitness d - a ^ 2 := by
  rw [normSq_xWitness, inner_comm]; ring

theorem gapCost_pos : ∀ m, 0 < gapCost m := by decide +kernel

theorem pattern_amplitude : ∀ m m' : Fin 3,
    (∑ b, ∑ c, pattern m' b c * pattern m b c) / 4 = (Pi.single m 1 : Fin 3 → ℚ) m' := by
  decide +kernel

theorem gapForm_single : ∀ m, gapForm (Pi.single m 1) = gapCost m := by decide +kernel

/-- For `m : Fin 3`, a field `g` with `inner g k = 0` for every `k ∈ weakKernel`, and
`c ∈ nativeKernel`: `gap m ∈ weakKernel`, `0 < gapCost m`, `gapCost m ≤ normSq (gap m - c)`, and
`2 * inner (gap m - c) g - normSq g ≤ 0`. -/
theorem no_relative_certificate (m : Fin 3) {g : Field}
    (hg : ∀ k ∈ weakKernel, inner g k = 0) {c : Field} (hc : c ∈ nativeKernel) :
    gap m ∈ weakKernel ∧ 0 < gapCost m ∧ gapCost m ≤ normSq (gap m - c) ∧
      2 * inner (gap m - c) g - normSq g ≤ 0 := by
  have hk : gap m - c ∈ weakKernel :=
    Submodule.sub_mem _ (gap_mem m) (nativeKernel_le_weakKernel hc)
  refine ⟨gap_mem m, gapCost_pos m, ?_, ?_⟩
  · have h := (gapForm_le_normSq hk).2
    have hamp : amplitude (gap m - c) = Pi.single m 1 := by
      funext m'
      have hd : ∀ b c', defect (gap m - c) b c' = pattern m b c' := fun b c' => by
        rw [defect_sub, defect_gap, show defect c b c' = 0 from sub_eq_zero.mpr
          ((Submodule.mem_inf.mp hc).1.2 b c'), sub_zero]
      simp only [amplitude, hd]
      exact pattern_amplitude m m'
    rw [hamp, gapForm_single] at h
    exact h
  · rw [inner_comm, hg _ hk]; nlinarith [normSq_nonneg g]

end Navier.HangingFaceFlux.NineCell
