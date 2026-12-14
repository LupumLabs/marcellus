import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Bridge

/-! Exact finite scalar and tensor recovery, with a nonzero upper-half trace replay. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery

open Polynomial PhysicalRTk RectangularSweep RectangularSweep.Reflection RectangularSweep.NativeComparison

noncomputable section

def spike (i j : ℕ) : ℝ := if j = i then 1 else 0

private theorem spike_terminal {i n : ℕ} (h : i < n) : terminalZeros n (spike i) := by
  simp [terminalZeros, spike, h.ne', show n + 1 ≠ i by omega]

private theorem recover_spike {i n : ℕ} (h : i < n) (L : ℝ) :
    recover L n (spike i) = rescale L (primitiveMode i) := by
  rw [recover_summation_by_parts, (spike_terminal h).1, (spike_terminal h).2]
  simp only [mul_zero, C_0, zero_mul, add_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h)]
  · simp [spike]
  · intro j _ hj
    simp [spike, hj]

private theorem primitive_one_three_quarters {L : ℝ} (hL : 0 < L) :
    (rescale L (primitiveMode 1)).eval (L * (3/4)) = 9/16 := by
  have hq : (primitiveMode 1).eval (3/4) = 9/16 := by
    norm_num [primitiveMode, previous, legendre, shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  rw [rescale, eval_comp, eval_mul, eval_C, eval_X,
    show L⁻¹ * (L * (3/4)) = (algebraMap ℚ ℝ) (3/4) by field_simp; norm_num,
    eval_map_apply, hq]
  norm_num

/-- The normal sample at zero and the first tangential sample give a nonzero trace on
the upper half at the physical point `(1,3/4)`. -/
def spikeState (k : ℕ) : State :=
  recoveredState ((k : ℝ)^2) (k + 1) (spike 0) (spike 0) (spike 1)

theorem spikeState_upper {k : ℕ} (hk : 0 < k) :
    ((spikeState k) 0).val ⟨1, 3/4⟩ = -9/16 := by
  let D := (k : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have he := ((traces_iff_terminal_zeros hD (k+1) (spike 0)).mpr
    (spike_terminal (by omega))).1
  change (affine (recover D (k+1) (spike 0)) (-D) D).eval 1 *
    (affine (recover D (k+1) (spike 1)) D 0).eval (3/4) = _
  rw [affine_eval, affine_eval, mul_one, neg_add_cancel, add_zero, he,
    recover_spike (by omega : 1 < k+1), primitive_one_three_quarters hD]
  norm_num [spike]

/-- Replacing the upper-left cell by zero loses the upper hanging trace equation. -/
theorem missing_upper_not_glued {k : ℕ} (hk : 0 < k) :
    Function.update (spikeState k) (4 : Cell) 0 ∉ Glued := by
  intro hg
  have h := hg (1/2) (by constructor <;> norm_num) 10
  let u := Function.update (spikeState k) (4 : Cell) 0
  change (u 0).val ⟨1, 1/2+(1/2)/2⟩ - (u 4).val ⟨1, 1/2+(1/2)/2⟩ = 0 at h
  dsimp only [u] at h
  rw [Function.update_of_ne (by decide : (0 : Cell) ≠ 4), Function.update_self,
    show (1/2 : ℝ)+(1/2)/2 = 3/4 by norm_num, spikeState_upper hk] at h
  norm_num at h

theorem replay_8_12_24 (k : ℕ) (hk : k = 8 ∨ k = 12 ∨ k = 24) :
    field (spikeState k) ∈ nativeTensor k ∧ ((spikeState k) 0).val ⟨1, 3/4⟩ = -9/16 ∧
    Function.update (spikeState k) (4 : Cell) 0 ∉ Glued := by
  have hp : 0 < k := by omega
  exact ⟨recovered_native hp (spike_terminal (by omega)) (spike_terminal (by omega))
    (spike_terminal (by omega)) rfl (by norm_num [spike]), spikeState_upper hp, missing_upper_not_glued hp⟩

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery
