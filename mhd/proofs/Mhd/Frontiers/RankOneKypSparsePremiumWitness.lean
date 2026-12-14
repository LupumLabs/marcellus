import Mhd.Frontiers.RankOneKypSparsePremiumData

/-! Rational primal and dual certificates for the three benchmark directions.
All perturbations of the rational centers are accounted for before applying
Sylvester's criterion. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier driftAt penalty penalty_psd drift_symm)

open Matrix RankOneKypCollisionBase RankOneKypGrowthData RankOneKypJointDual
open RankOneKypJointDualData RankOneKypRecoveryBounds
open RankOneKypWitness (posDef_of_positive_minors posDef_of_entry_error
  leadingMinor2 leadingMinor3 leadingMinor4 minor2)

noncomputable section

/-- The mixed witness, in the original index order. -/
def mixed : Mat4 :=
  !![2.735944, 0, 0, -0.831004; 0, 1.500736, 0.035065, 0;
     0, 0.035065, 5.960921, 0; -0.831004, 0, 0, 5.000939]

/-- The penalty multiplier adjustment vanishes on every allowed primal block. -/
def adjustment : Mat4 :=
  !![0, 176, 210.8239, 0; 176, 0, 0, 150.9277;
     210.8239, 0, 0, -110.1447; 0, 150.9277, -110.1447, 0]

/-- A rational approximation to the upper-endpoint speed multiplier. -/
def split : Mat4 :=
  !![0.4929, 0, 0, 7.624; 0, 0.2454, 6.5278, 0;
     0, 6.5278, 186.2474, 0; 7.624, 0, 0, 122.2453]

private theorem cons_five {α : Type*} (x : α) (u : Fin 5 → α) :
    vecCons x u 5 = u 4 := rfl

theorem mixed_block : mixed ∈ Set.range blockWeight := by
  refine ⟨![2.735944, 1.500736, 5.960921, 5.000939, -1.662008, 0.070130], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blockWeight, mixed, cons_val_two, cons_val_three, cons_val_four, cons_five]

theorem adjustment_vanishes {X : Mat4} (hX : X ∈ Set.range blockWeight) :
    trace (adjustment * X) = 0 := by
  obtain ⟨a,rfl⟩ := hX
  rw [trace_mul_comm, trace_blockWeight]
  norm_num [adjustment, cons_val_two, cons_val_three]

private theorem mixed_symm : mixed.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem multiplier_symm (r : Root) : (multiplier r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem split_symm : split.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem adjustment_symm : adjustment.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

local macro "verify_minors" : tactic => `(tactic|
  (apply posDef_of_positive_minors
   · ext i j
     fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
       Matrix.add_apply, mixed, speedCenter, penaltyCenter, blockWeight, physicalWeightCenter,
       adjustment, split, cons_val_two, cons_val_three, cons_val_four, cons_five, Fin.ext_iff] <;> norm_num
   all_goals norm_num [leadingMinor4, leadingMinor3, leadingMinor2, minor2,
     Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
     mixed, speedCenter, penaltyCenter, blockWeight, physicalWeightCenter, adjustment, split,
     cons_val_two, cons_val_three, cons_val_four, cons_five, Fin.ext_iff]))

theorem split_pd : split.PosDef := by verify_minors

set_option maxHeartbeats 1000000 in
theorem split_complement_pd (r : Root) : (multiplier r - split).PosDef := by
  apply posDef_of_entry_error (A := blockWeight physicalWeightCenter - split)
    (ε := 1/1000) ((multiplier_symm r).sub split_symm)
  · verify_minors
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_cancel_right]
    exact multiplier_enclosure r i j

set_option maxHeartbeats 1000000 in
theorem adjusted_pd (r : Root) : (multiplier r + adjustment).PosDef := by
  apply posDef_of_entry_error (A := blockWeight physicalWeightCenter + adjustment)
    (ε := 1/1000) ((multiplier_symm r).add adjustment_symm)
  · verify_minors
  · intro i j
    rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_right_eq_sub]
    exact multiplier_enclosure r i j

private theorem penalty_symm (r : Root) : (penalty r).IsSymm :=
  isHermitian_iff_isSymm.mp (penalty_psd r).isHermitian

set_option maxHeartbeats 1000000 in
theorem mixed_lower (r : Root) :
    (mixed - penalty r - (1/100 : ℝ) • 1).PosDef := by
  apply posDef_of_entry_error (A := mixed - penaltyCenter - (1/100 : ℝ) • 1)
    (ε := 1/50000) ((mixed_symm.sub (penalty_symm r)).sub (isSymm_one.smul _))
  · verify_minors
  · intro i j
    simp only [Matrix.sub_apply, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    exact (entry_enclosures r i j).1

set_option maxHeartbeats 1000000 in
theorem mixed_upper (r : Root) :
    (mixed + driftAt r - penalty r - (1/10 : ℝ) • 1).PosDef := by
  apply posDef_of_entry_error (A := mixed + speedCenter - penaltyCenter - (1/10 : ℝ) • 1)
    (ε := 1/25000) (((mixed_symm.add (drift_symm r)).sub (penalty_symm r)).sub
      (isSymm_one.smul _))
  · verify_minors
  · intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, sub_sub_sub_cancel_right]
    rw [show mixed i j + speedCenter i j - penaltyCenter i j -
        (mixed i j + driftAt r i j - penalty r i j) =
        (speedCenter i j - driftAt r i j) - (penaltyCenter i j - penalty r i j) by ring]
    exact (abs_sub _ _).trans (by linarith only [(entry_enclosures r i j).1,
      (entry_enclosures r i j).2])

end
end Mhd.RankOneKypSparsePremium
