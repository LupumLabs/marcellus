import Max.Contact.ContactHeatBatchReset

/-! # Exact controls for averaging reset batches -/

namespace Max.ContactHeatBatchReset.Controls

open ContactHeatReset

set_option autoImplicit false

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private def rows : Partition (Fin 4) (Fin 2) where
  group := ![0, 0, 1, 1]
  onto := by
    intro a
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

private def cols : Partition (Fin 4) (Fin 2) where
  group := ![0, 1, 0, 1]
  onto := by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem unit_compatible : Compatible rows cols (fun _ => 1) := by
  intro a b
  simp only [overlapMass, Partition.groupSum, Finset.sum_filter, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> norm_num [rows, cols]

/-- Different capacitor sizes can pass the exact all-voltage criterion. -/
theorem unequal_capacities_batch :
    let c : Fin 4 → ℝ := ![2, 6, 1, 3]
    ∀ v, rows.reset c (cols.reset c v) = (fun _ => ContactHeatRC.mean c v) ∧
      cols.reset c (rows.reset c v) = (fun _ => ContactHeatRC.mean c v) := by
  dsimp only
  have hPos (i : Fin 4) : 0 < (![2, 6, 1, 3] : Fin 4 → ℝ) i := by
    fin_cases i <;> norm_num
  apply (both_orders_eq_joint_iff rows cols _ hPos).mpr
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [rows, cols, overlapMass, Partition.groupSum, Finset.sum_filter, Fin.sum_univ_four]

/-- One unequal entry makes both orders differ from joint equilibration. -/
theorem nonfactoring_overlap :
    let c : Fin 4 → ℝ := ![2, 1, 1, 1]
    let v : Fin 4 → ℝ := ![1, 0, 0, 0]
    ¬ Compatible rows cols c ∧ rows.reset c (cols.reset c v) 1 = 4/9 ∧
      cols.reset c (rows.reset c v) 1 = 1/3 ∧ ContactHeatRC.mean c v = 2/5 := by
  dsimp only
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have bad := h 0 0
    norm_num [rows, cols, overlapMass, Partition.groupSum, Finset.sum_filter, Fin.sum_univ_four] at bad
  all_goals norm_num [rows, cols, Partition.reset, Partition.groupMean, Partition.groupSum,
    ContactHeatRC.mean, Finset.sum_filter, Fin.sum_univ_four]

/-- Both orders yield the same zero state and total loss. The row reset loses
two units when it runs first and zero when it runs second. -/
theorem row_loss_depends_on_order :
    let c : Fin 4 → ℝ := fun _ => 1
    let v : Fin 4 → ℝ := ![1, -1, -1, 1]
    Compatible rows cols c ∧
    rows.reset c (cols.reset c v) = 0 ∧ cols.reset c (rows.reset c v) = 0 ∧
    energyDrop c v (rows.reset c v) = 2 ∧
    energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) = 0 ∧
    energyDrop c v (cols.reset c (rows.reset c v)) = 2 ∧
    energyDrop c v (rows.reset c (cols.reset c v)) = 2 := by
  dsimp only
  have hr : rows.reset (fun _ => 1) (![1, -1, -1, 1] : Fin 4 → ℝ) = 0 := by
    funext i
    fin_cases i <;>
      norm_num [rows, Partition.reset, Partition.groupMean, Partition.groupSum, Finset.sum_filter,
        Fin.sum_univ_four]
  have hc : cols.reset (fun _ => 1) (![1, -1, -1, 1] : Fin 4 → ℝ) = 0 := by
    funext i
    fin_cases i <;>
      norm_num [cols, Partition.reset, Partition.groupMean, Partition.groupSum, Finset.sum_filter,
        Fin.sum_univ_four]
  simp only [hr, hc]
  have hZero (p : Partition (Fin 4) (Fin 2)) : p.reset (fun _ => 1) 0 = 0 := by
    funext i
    simp [Partition.reset, Partition.groupMean, Partition.groupSum]
  rw [hZero rows, hZero cols]
  refine ⟨unit_compatible, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [energyDrop, storedEnergy, Fin.sum_univ_four]

/-- Each stage loses two units in either order when the common discarded
direction vanishes, even though neither first reset fixes the prestate. -/
theorem row_loss_independent_example :
    let c : Fin 4 → ℝ := fun _ => 1
    let v : Fin 4 → ℝ := ![2, 0, 0, -2]
    energyDrop c v (rows.reset c v) = 2 ∧
    energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) = 2 ∧
    energyDrop c v (cols.reset c v) = 2 ∧
    energyDrop c (rows.reset c v) (cols.reset c (rows.reset c v)) = 2 := by
  dsimp only
  let v : Fin 4 → ℝ := ![2, 0, 0, -2]
  let c : Fin 4 → ℝ := fun _ => 1
  change energyDrop c v (rows.reset c v) = 2 ∧
    energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) = 2 ∧
    energyDrop c v (cols.reset c v) = 2 ∧
    energyDrop c (rows.reset c v) (cols.reset c (rows.reset c v)) = 2
  have hr : rows.reset c v = ![1, 1, -1, -1] := by
    funext i
    simp only [Partition.reset, Partition.groupMean, Partition.groupSum, Finset.sum_filter,
      Fin.sum_univ_four]
    fin_cases i <;> norm_num [rows, v, c]
  have hc : cols.reset c v = ![1, -1, 1, -1] := by
    funext i
    simp only [Partition.reset, Partition.groupMean, Partition.groupSum, Finset.sum_filter,
      Fin.sum_univ_four]
    fin_cases i <;> norm_num [cols, v, c]
  have hj := (both_orders_eq_joint_iff rows cols c (fun _ => by norm_num [c])).mpr
    unit_compatible v
  rw [hj.1, hj.2, hr, hc]
  norm_num [energyDrop, storedEnergy, ContactHeatRC.mean, v, c, Fin.sum_univ_four]

end

end Max.ContactHeatBatchReset.Controls
