import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.LocalControls.Admissibility

/-! # Physical depth-one controls for local remeshing

All pairings and losses are measured in the fixed overlay's Lebesgue L² product.
The two ring histories have the same geometry and different incoming fields. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.LocalControls

open scoped BigOperators

noncomputable section

private def turnCell : Cell ≃ Cell where
  toFun c := (c.2,c.1.rev)
  invFun c := (c.2.rev,c.1)
  left_inv c := by simp
  right_inv c := by simp

private theorem turn_pairing (q r : Edges) :
    inner ℝ (realize (turn q)) (realize (turn r)) = inner ℝ (realize q) (realize r) := by
  rw [physical_pairing,physical_pairing]
  calc
    _ = ∑ c : Cell, (1/4 : ℝ) * cellPair (faces q (turnCell c)) (faces r (turnCell c)) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ _
      simp [cellPair,faces,turn,turnCell,Fin.rev_castSucc,Fin.rev_succ]
      ring
    _ = _ := Fintype.sum_equiv turnCell _ _ fun _ => rfl

private theorem turn_bottom (v : Coordinates) :
    turn (bottomEdges v) = curl (layoutNodes .right v) := by
  rw [bottomEdges,turn_curl]
  congr 1
  funext i j
  simp [layoutNodes,turnNodes,unturnNodes]

/-- Rotation of the physical pairing gives the exact bottom-layout Gram rows. -/
theorem bottom_gram (v w : Coordinates) :
    inner ℝ (realize (bottomEdges v)) (realize (bottomEdges w)) =
      ((16*v 0+3*v 3)*w 0 + (16*v 1-2*v 3)*w 1 + (16*v 2-2*v 3)*w 2 +
        (3*v 0-2*v 1-2*v 2+16*v 3)*w 3) / 6 := by
  have h := right_gram v w
  rw [fieldMap_apply .right v,fieldMap_apply .right w,← turn_bottom v,← turn_bottom w,turn_pairing] at h
  linarith only [h]

private theorem bottom_norm (v : Coordinates) : ‖realize (bottomEdges v)‖ ^ 2 =
    ((16*v 0+3*v 3)*v 0 + (16*v 1-2*v 3)*v 1 + (16*v 2-2*v 3)*v 2 +
      (3*v 0-2*v 1-2*v 2+16*v 3)*v 3) / 6 := by
  simpa only [real_inner_self_eq_norm_sq] using bottom_gram v v

private theorem bottom_smul (a : ℝ) (v : Coordinates) :
    bottomEdges (a • v) = a • bottomEdges v := by
  apply realize_injective
  rw [map_smul]
  change fieldMap .bottom (a • v) = a • fieldMap .bottom v
  exact map_smul _ _ _

private theorem ring_coordinates (a s : ℝ) :
    (a • (![1,0,0,s] : Coordinates)) = ![a,0,0,a*s] := by
  funext i
  fin_cases i <;> simp [Matrix.cons_val,Pi.smul_apply,smul_eq_mul]

private theorem bubble_coordinates (a b : ℝ) :
    (a • (![1,b,0,0] : Coordinates)) = ![a,a*b,0,0] := by
  funext i
  fin_cases i <;> simp [Matrix.cons_val,Pi.smul_apply,smul_eq_mul]

private theorem norm_scale (a : ℝ) (q : Edges) :
    ‖realize (a • q)‖ ^ 2 = a^2 * ‖realize q‖ ^ 2 := by
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

private theorem pair_scale (a b : ℝ) (q r : Edges) :
    inner ℝ (realize (a • q)) (realize (b • r)) = a*b*inner ℝ (realize q) (realize r) := by
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,mul_assoc]

/-- Squared physical change accumulated along the two edits. -/
def squaredChange (p q r : Edges) : ℝ :=
  ‖realize p - realize q‖ ^ 2 + ‖realize q - realize r‖ ^ 2

private theorem squaredChange_scale (a : ℝ) (p q r : Edges) :
    squaredChange (a • p) (a • q) (a • r) = a^2 * squaredChange p q r := by
  simp only [squaredChange,map_smul,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def center : Edges := bottomEdges ![1,0,0,0]

theorem center_norm : ‖realize center‖ ^ 2 = 8 / 3 := by
  simp [center,bottom_norm,Matrix.cons_val]
  norm_num

def reversalRaw : Edges := bottomEdges ![1,0,0,-6]

theorem reversal_raw_energy : ‖realize reversalRaw‖ ^ 2 = 278 / 3 := by
  simp [reversalRaw,bottom_norm,Matrix.cons_val]
  norm_num

theorem reversal_raw_pairing : inner ℝ (realize reversalRaw) (realize center) = -1 / 3 := by
  simp [reversalRaw,center,bottom_gram,Matrix.cons_val]
  norm_num

theorem reversal_raw_change : squaredChange reversalRaw center center = 96 := by
  simp [squaredChange,norm_sub_sq_real,reversal_raw_energy,reversal_raw_pairing,center_norm]
  norm_num

def reversalScale : ℝ := (Real.sqrt (278/3))⁻¹
def reversalStart : Edges := reversalScale • reversalRaw
def reversalFinish : Edges := reversalScale • center

private theorem reversalScale_sq : reversalScale ^ 2 = (278/3 : ℝ)⁻¹ := by
  rw [reversalScale,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 278/3)]

/-- Two admissible local-ring edits on one overlay reverse the normalized self observation. -/
theorem ring_reversal :
    ClosedRun .ring bottomMask rightChildMask lowerLeft reversalStart reversalFinish reversalFinish ∧
    ‖realize reversalStart‖ ^ 2 = 1 ∧
    inner ℝ (realize reversalStart) (realize reversalFinish) = -1 / 278 ∧
    ‖realize reversalFinish‖ ^ 2 = 4 / 139 ∧
    squaredChange reversalStart reversalFinish reversalFinish = 144 / 139 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [reversalStart,reversalFinish,reversalRaw,center,← bottom_smul,ring_coordinates,
      mul_zero] using ring_closed reversalScale (reversalScale * (-6))
  · rw [reversalStart,norm_scale,reversalScale_sq,reversal_raw_energy]
    norm_num
  · rw [reversalStart,reversalFinish,pair_scale,← pow_two,reversalScale_sq,reversal_raw_pairing]
    norm_num
  · rw [reversalFinish,norm_scale,reversalScale_sq,center_norm]
    norm_num
  · rw [reversalStart,reversalFinish,squaredChange_scale,reversalScale_sq,reversal_raw_change]
    norm_num

def expansionStart : Edges := bottomEdges ![3,0,0,-1]
def expansionFinish : Edges := bottomEdges ![3,0,0,0]

theorem expansion_raw_energy : ‖realize expansionStart‖ ^ 2 = 71/3 := by
  simp [expansionStart,bottom_norm,Matrix.cons_val]
  norm_num

theorem expansion_finish_energy : ‖realize expansionFinish‖ ^ 2 = 24 := by
  simp [expansionFinish,bottom_norm,Matrix.cons_val]
  norm_num

theorem expansion_raw_pairing : inner ℝ (realize expansionStart) (realize expansionFinish) = 45/2 := by
  simp [expansionStart,expansionFinish,bottom_gram,Matrix.cons_val]
  norm_num

/-- A separate admissible history on the same two layouts increases the physical norm. -/
theorem ring_expansion :
    ClosedRun .ring bottomMask rightChildMask lowerLeft expansionStart expansionFinish expansionFinish ∧
    ‖realize expansionStart‖ ^ 2 = 71/3 ∧ ‖realize expansionFinish‖ ^ 2 = 24 ∧
    squaredChange expansionStart expansionFinish expansionFinish = 8/3 ∧
    ‖realize expansionStart‖ < ‖realize expansionFinish‖ := by
  refine ⟨ring_closed 3 (-1),expansion_raw_energy,expansion_finish_energy,?_,?_⟩
  · simp [squaredChange,norm_sub_sq_real,expansion_raw_energy,expansion_finish_energy,expansion_raw_pairing]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    show ‖realize expansionStart‖ ^ 2 < ‖realize expansionFinish‖ ^ 2
    rw [expansion_raw_energy,expansion_finish_energy]
    norm_num

def parentRaw : Edges := bottomEdges ![1,2,0,0]
def parentProbeRaw : Edges := bottomEdges ![-1,1,0,0]

theorem parent_raw_energy : ‖realize parentRaw‖ ^ 2 = 40/3 := by
  simp [parentRaw,bottom_norm,Matrix.cons_val]
  norm_num

theorem parent_probe_energy : ‖realize parentProbeRaw‖ ^ 2 = 16/3 := by
  simp [parentProbeRaw,bottom_norm,Matrix.cons_val]
  norm_num

theorem parent_raw_observations :
    inner ℝ (realize parentRaw) (realize parentProbeRaw) = 8/3 ∧
    inner ℝ (realize center) (realize parentProbeRaw) = -8/3 := by
  simp [parentRaw,parentProbeRaw,center,bottom_gram,Matrix.cons_val]
  norm_num

theorem parent_raw_change : squaredChange parentRaw center center = 32/3 := by
  have pair : inner ℝ (realize parentRaw) (realize center) = 8/3 := by
    simp [parentRaw,center,bottom_gram,Matrix.cons_val]
    norm_num
  simp [squaredChange,norm_sub_sq_real,parent_raw_energy,center_norm,pair]
  norm_num

def parentScale : ℝ := (Real.sqrt (40/3))⁻¹
def probeScale : ℝ := (Real.sqrt (16/3))⁻¹
def parentStart : Edges := parentScale • parentRaw
def parentFinish : Edges := parentScale • center
def parentProbe : Edges := probeScale • parentProbeRaw

private theorem parentScale_sq : parentScale ^ 2 = (40/3 : ℝ)⁻¹ := by
  rw [parentScale,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40/3)]

private theorem probeScale_sq : probeScale ^ 2 = (16/3 : ℝ)⁻¹ := by
  rw [probeScale,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16/3)]

private theorem parent_probe_scale : parentScale * probeScale * (8/3) = 1 / Real.sqrt 10 := by
  have h : Real.sqrt (40/3) * Real.sqrt (16/3) = (8/3) * Real.sqrt 10 := by
    calc
      _ = Real.sqrt ((40/3)*(16/3)) := (Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 40/3) _).symm
      _ = Real.sqrt ((8/3)^2 * 10) := by norm_num
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8/3)]
  have h₁ := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 40/3)).ne'
  have h₂ := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 16/3)).ne'
  have h₃ := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 10)).ne'
  unfold parentScale probeScale
  calc
    _ = (8/3) / (Real.sqrt (40/3) * Real.sqrt (16/3)) := by field_simp [h₁,h₂]
    _ = _ := by rw [h]; field_simp [h₃]

/-- A fixed distinct probe reverses in the parent-only contract. -/
theorem parent_distinct_probe_reversal :
    ClosedRun .parent leftChildMask coarseMask lowerLeft parentStart parentFinish parentFinish ∧
    ‖realize parentStart‖ ^ 2 = 1 ∧ ‖realize parentProbe‖ ^ 2 = 1 ∧
    inner ℝ (realize parentStart) (realize parentProbe) = 1 / Real.sqrt 10 ∧
    inner ℝ (realize parentFinish) (realize parentProbe) = -(1 / Real.sqrt 10) ∧
    ‖realize parentFinish‖ ^ 2 = 1/5 ∧ squaredChange parentStart parentFinish parentFinish = 4/5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [parentStart,parentFinish,parentRaw,center,← bottom_smul,bubble_coordinates,mul_zero]
      using parent_closed parentScale (parentScale * 2)
  · rw [parentStart,norm_scale,parentScale_sq,parent_raw_energy]; norm_num
  · rw [parentProbe,norm_scale,probeScale_sq,parent_probe_energy]; norm_num
  · rw [parentStart,parentProbe,pair_scale,parent_raw_observations.1,parent_probe_scale]
  · rw [parentFinish,parentProbe,pair_scale,parent_raw_observations.2,neg_div,mul_neg,parent_probe_scale]
  · rw [parentFinish,norm_scale,parentScale_sq,center_norm]; norm_num
  · rw [parentStart,parentFinish,squaredChange_scale,parentScale_sq,parent_raw_change]; norm_num

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.LocalControls
