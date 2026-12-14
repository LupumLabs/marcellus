import Mhd.Frontiers.RankOneKypSparsePremiumWitness

/-! Quantitative failure of additivity at the isolated algebraic benchmark.
These are infima over the block-diagonal tangent variables. No nonlinear
comparison, attainment of the mixed infimum, or SDP duality theorem is used. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier driftAt penalty multiplier_pos penalty_psd drift_symm)

open Matrix RankOneKypCollisionBase RankOneKypGrowthData RankOneKypJointDual
open RankOneKypJointDualData RankOneKypRecoveryBounds
open RankOneKypWitness (posDef_of_entry_error)

noncomputable section

/-- Physical tangent costs. The image of blockWeight is the full space of symmetric
matrices supported on (0,3) and (1,2). The shift n is in the original coordinates. -/
def tangentCosts (r : Root) (d e n : ℝ) : Set ℝ :=
  {z | ∃ X ∈ Set.range blockWeight, (X - (e • penalty r + n • 1)).PosSemidef ∧
    (X + d • driftAt r - (e • penalty r + n • 1)).PosSemidef ∧
    trace (multiplier r * X) - 96*r.W^2*d = z}

def price (r : Root) (d e n : ℝ) : ℝ := sInf (tangentCosts r d e n)

private theorem pair {A B : Mat4} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  simpa using trace_pairing_ge (m := 0) (X := A) (by simpa using hA) hB

private theorem upper_error {A B : Mat4} (ha : A.IsSymm) (hb : B.IsSymm)
    (he : ∀ i j, |A i j - B i j| ≤ 1/50000) :
    (A - B + (1/10000 : ℝ) • 1).PosSemidef := by
  apply PosDef.posSemidef
  apply posDef_of_entry_error (A := (1/10000 : ℝ) • 1) (ε := 1/50000)
    ((ha.sub hb).add (isSymm_one.smul _))
  · rw [← sub_smul]
    exact PosDef.one.smul (by norm_num)
  intro i j
  rw [Matrix.add_apply, Matrix.sub_apply, sub_add_eq_sub_sub_swap]
  simpa [abs_sub_comm (B i j) (A i j)] using he i j

private theorem weight_box (r : Root) :
    |weights r 0 - 341602/1000| ≤ 1/1000 ∧ |weights r 1 - 330733/1000| ≤ 1/1000 ∧
    |weights r 2 - 186905/1000| ≤ 1/1000 ∧ |weights r 3 - 129570/1000| ≤ 1/1000 ∧
    |weights r 4 + 84681/1000| ≤ 1/1000 ∧ |weights r 5 + 16230/1000| ≤ 1/1000 := by
  have h (i : Fin 6) : |weights r i - physicalWeightCenter i| ≤ 1/1000 :=
    physical_weights_bounds r i
  have h₄ : physicalWeightCenter 4 = -84681/1000 := rfl
  have h₅ : physicalWeightCenter 5 = -16230/1000 := rfl
  have a := h 4
  have b := h 5
  rw [h₄] at a
  rw [h₅] at b
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [physicalWeightCenter] using h 0
  · simpa [physicalWeightCenter] using h 1
  · simpa [physicalWeightCenter, cons_val_two] using h 2
  · simpa [physicalWeightCenter, cons_val_three] using h 3
  · norm_num at a ⊢
    exact a
  · norm_num at b ⊢
    exact b

set_option maxHeartbeats 700000 in
theorem penalty_pairing (r : Root) : 3003.28 ≤ trace ((multiplier r + adjustment) * penalty r) := by
  have hp := upper_error (isHermitian_iff_isSymm.mp (penalty_psd r).isHermitian)
    (show penaltyCenter.IsSymm by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j => by rw [abs_sub_comm]; exact (entry_enclosures r i j).1)
  have h := pair (adjusted_pd r).posSemidef hp
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_sub,
    trace_smul, smul_eq_mul] at h
  apply le_trans _ (show trace ((multiplier r + adjustment) * penaltyCenter) -
      1/10000*trace (multiplier r + adjustment) ≤
        trace ((multiplier r + adjustment) * penalty r) by linarith only [h])
  rw [Matrix.add_mul, trace_add, trace_add, multiplier, trace_blockWeight]
  obtain ⟨a,b,c,d,e,f⟩ := weight_box r
  norm_num [trace, blockWeight, adjustment, penaltyCenter, vecMul, dotProduct,
    Fin.sum_univ_four, cons_val_two, cons_val_three]
  linarith only [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp c).1,(abs_le.mp d).1,
    (abs_le.mp e).2,(abs_le.mp f).2]

theorem speed_pairing (r : Root) : trace (split * driftAt r) ≤ -379.29 := by
  have hp := upper_error (show speedCenter.IsSymm by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (drift_symm r) (fun i j => (entry_enclosures r i j).2)
  have h := pair split_pd.posSemidef hp
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_sub,
    trace_smul, smul_eq_mul] at h
  apply le_trans (show trace (split * driftAt r) ≤
      trace (split * speedCenter) + 1/10000 * trace split by linarith only [h])
  norm_num [trace, split, speedCenter, vecMul, dotProduct, Fin.sum_univ_four,
    cons_val_two, cons_val_three]

theorem mixed_pairing (r : Root) : trace (multiplier r * mixed) < 3262.87 := by
  obtain ⟨a,b,c,d,e,f⟩ := weight_box r
  rw [multiplier, trace_blockWeight]
  norm_num [mixed, cons_val_two, cons_val_three]
  linarith only [(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp c).2,(abs_le.mp d).2,
    (abs_le.mp e).1,(abs_le.mp f).2]

private theorem unshift {A : Mat4} {c : ℝ} (hc : 0 ≤ c)
    (h : (A - c • 1).PosDef) : A.PosSemidef := by
  simpa using h.posSemidef.add (PosSemidef.one.smul hc)

theorem mixed_feasible (r : Root) :
    (mixed - penalty r).PosSemidef ∧ (mixed + driftAt r - penalty r).PosSemidef :=
  ⟨unshift (by norm_num) (mixed_lower r), unshift (by norm_num) (mixed_upper r)⟩

theorem pencil_axis_lower (r : Root) : 3003.28 ≤ price r 0 1 0 := by
  obtain ⟨h,_⟩ := mixed_feasible r
  apply le_csInf
  · exact ⟨_,mixed,mixed_block,by simpa using h,by simpa using h,rfl⟩
  rintro z ⟨X,hX,hp,_,rfl⟩
  simp only [one_smul, zero_smul, add_zero] at hp
  have h₁ := pair (adjusted_pd r).posSemidef hp
  rw [Matrix.mul_sub, trace_sub, Matrix.add_mul, trace_add, adjustment_vanishes hX] at h₁
  linarith only [h₁, penalty_pairing r]

theorem speed_axis_lower (r : Root) : 379.29 - 96*r.W^2 ≤ price r 1 0 0 := by
  obtain ⟨h,g⟩ := mixed_feasible r
  apply le_csInf
  · exact ⟨_,mixed,mixed_block,by simpa using h.add (penalty_psd r),
      by simpa using g.add (penalty_psd r),rfl⟩
  rintro z ⟨X,_,hp,hq,rfl⟩
  simp only [one_smul, zero_smul, add_zero, sub_zero] at hp hq
  have h₁ := pair (split_complement_pd r).posSemidef hp
  have h₂ := pair split_pd.posSemidef hq
  rw [Matrix.sub_mul, trace_sub] at h₁
  rw [Matrix.mul_add, trace_add] at h₂
  linarith only [h₁, h₂, speed_pairing r]

theorem mixed_upper_cost (r : Root) : price r 1 1 0 < 3262.87 - 96*r.W^2 := by
  obtain ⟨h,g⟩ := mixed_feasible r
  have hmem : trace (multiplier r * mixed) - 96*r.W^2*1 ∈ tangentCosts r 1 1 0 :=
    ⟨mixed,mixed_block,by simpa using h,by simpa using g,rfl⟩
  have hb : BddBelow (tangentCosts r 1 1 0) := by
    refine ⟨-96*r.W^2,?_⟩
    rintro z ⟨X,_,hp,_,rfl⟩
    simp only [one_smul, zero_smul, add_zero] at hp
    have hx : X.PosSemidef := by simpa using hp.add (penalty_psd r)
    linarith only [pair (multiplier_pos r).posSemidef hx]
  exact (csInf_le hb hmem).trans_lt (by linarith only [mixed_pairing r])

/-- A strict gap in unnormalized direction units, at every isolated root. -/
theorem nonadditivity (r : Root) :
    price r 1 1 0 + 119.7 < price r 1 0 0 + price r 0 1 0 := by
  linarith only [mixed_upper_cost r, pencil_axis_lower r, speed_axis_lower r]

end
end Mhd.RankOneKypSparsePremium
