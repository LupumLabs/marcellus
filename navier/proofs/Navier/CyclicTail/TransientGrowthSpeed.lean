import Navier.CyclicTail.TransientGrowthScan
import Navier.CyclicTail.DriftSupport
import Navier.CyclicTail.Rayleigh

/-! One application of the full projected generator to the integer witness. -/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open Rayleigh (radius velocity dot)
open Rayleigh.Speed
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "w" => Rayleigh.witness

private theorem active (k : Wave) : tail k ↔ 2 < radius k := by
  simp only [tail, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, radius, lt_max_iff]
  rfl

private theorem incoming_pair (k : Wave) (hk : tail k) (j : Fin 3) (s : Bool) (v : Vec) :
    ⟪block k j s (w (neighbor k j s)), v⟫_ℝ =
      3 * ⟪waveVec (incoming k j s), project k v⟫_ℝ := by
  let l := neighbor k j s
  have eq : waveVec (incoming k j s) =
      ((sign s : ℝ) * k (j+1)) • waveVec (velocity l) +
        ((velocity l j : ℤ) : ℝ) • EuclideanSpace.single (j+1) 1 := by
    ext i
    by_cases hi : i = j+1 <;> simp [incoming, waveVec, l, hi]
  rw [eq, block_inner, project_of_transverse (Rayleigh.witness_transverse l)]
  change edge k j s (project k v) ((weight l : ℝ) • waveVec (velocity l)) = _
  by_cases hl : tail l
  · have hw : (weight l : ℝ) ≠ 0 := by
      have h₉ : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight hl
      linarith
    rw [edge, if_pos ⟨hk, hl⟩, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, real_inner_smul_right,
      real_inner_comm (project k v), div_eq_iff hw]
    simp only [PiLp.smul_apply, smul_eq_mul, waveVec, l]
    ring
  · have hz : velocity l = 0 := if_neg fun h => hl ((active l).mpr (by omega))
    have hv : waveVec (velocity l) = 0 := by ext i; simp [hz, waveVec]
    rw [edge, if_neg (fun h => hl h.2), hv, hz]
    simp

private theorem drift_at (k : Wave) (hk : tail k) :
    drift w k = (3 : ℝ) • project k (waveVec (residual k)) := by
  have eq : waveVec (residual k) = waveVec (raw k) - (remove k : ℝ) • waveVec k := by
    ext i
    simp [Rayleigh.Speed.residual, waveVec]
  have sum : waveVec (raw k) = ∑ j, ∑ s, waveVec (incoming k j s) := by
    ext i
    simp [raw, Fin.sum_univ_three, waveVec]
  apply ext_inner_right ℝ
  intro v
  simp only [drift_action, sum_inner, incoming_pair k hk, real_inner_smul_left,
    project_inner, eq, inner_sub_left, ← project_inner k ((remove k : ℝ) • waveVec k),
    project_longitudinal, inner_zero_left, sub_zero, sum, Finset.mul_sum]

private theorem off_halo {k : Wave} (hk : k ∉ halo) : drift w k = 0 := by
  have hn (j : Fin 3) (s : Bool) : velocity (neighbor k j s) = 0 := by
    refine if_neg fun h => hk (mem_halo ?_)
    have h₆ := h.2
    have step (i : Fin 3) : (k i).natAbs ≤ 7 := by
      have u : (neighbor k j s i).natAbs ≤ 6 := by
        unfold radius at h₆
        fin_cases i <;> simp <;> omega
      cases s <;> simp only [neighbor, sign] at u <;> split_ifs at u <;> omega
    exact max_le (step 0) (max_le (step 1) (step 2))
  have hw (j : Fin 3) (s : Bool) : w (neighbor k j s) = 0 := by
    let l := neighbor k j s
    change (weight l : ℝ) • waveVec (velocity l) = 0
    ext i
    simp [waveVec, l, hn]
  simp [drift_action, hw, block, project]

private theorem row_bound (k : Wave) : ‖drift w k‖ ^ 2 ≤ 9 * (row k : ℝ) := by
  by_cases h : tail k
  · rw [drift_at k h, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      row, if_pos ((active k).mp h)]
    have eq : ‖waveVec (residual k)‖ ^ 2 = (dot (residual k) (residual k) : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [waveVec, dot, Fin.sum_univ_three, sq]
    rw [← eq, show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_project_le _ _) 2)
      (by norm_num)
  · simp [drift_action, block, h, row, mt (active k).mpr h]

theorem drift_speed : ‖drift w‖ ^ 2 ≤ 9 * 350640766464 := by
  rw [← (realization.parseval (drift w)).tsum_eq, tsum_eq_sum (s := halo)
    (fun k hk => by change ‖drift w k‖ ^ 2 = 0; simp [off_halo hk])]
  refine (Finset.sum_le_sum (fun k _ => row_bound k)).trans ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, total]
  norm_num

theorem energy : ⟪atAmplitude 20 w, w⟫_ℝ = -104239963674 := by
  simp only [atAmplitude, drift, add_apply, id_apply, smul_apply, sub_apply,
    inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    Rayleigh.mass, Rayleigh.pairing]
  norm_num

theorem speed : ‖atAmplitude 20 w‖ ^ 2 ≤ 32146899044886 := by
  have d : ⟪w, drift w⟫_ℝ = -843881291352 := by
    rw [real_inner_comm, drift, sub_apply, inner_sub_left, id_apply,
      Rayleigh.pairing, real_inner_self_eq_norm_sq, Rayleigh.mass]
    norm_num
  change ‖w + (20 / 6 : ℝ) • drift w‖ ^ 2 ≤ _
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    Rayleigh.mass, d]
  linarith only [drift_speed]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.speed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.speed
