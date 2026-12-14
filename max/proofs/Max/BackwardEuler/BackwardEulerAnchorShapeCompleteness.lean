import Max.BackwardEuler.BackwardEulerAnchorCapture

/-! The extracted anchor shape checks accept the bounded mathematical profile. -/

namespace Max.BackwardEulerAnchorShapeCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open Max.BackwardEulerAnchorCapture (AnchorShape)
open Max.BackwardEulerWindowGrouped (Checked below_slice)

set_option autoImplicit false

private theorem ordered_degrees_complete {degrees : Slice U64}
    (positive : ∀ i : Fin degrees.val.length, 0 < degrees.val[i.val].val)
    (ordered : StrictMono (fun i : Fin degrees.val.length => degrees.val[i.val].val)) :
    anchors.check_anchor_shape_loop degrees degrees.len 0#usize 0#u64 = ok (.Ok ()) := by
  let body (q : Usize × U64) := anchors.check_anchor_shape_loop.body degrees degrees.len q.1 q.2
  let inv (q : Usize × U64) :=
    ∀ i : Fin degrees.val.length, q.1.val ≤ i.val → q.2.val < degrees.val[i.val].val
  have runs : loop body (0#usize, 0#u64) ⦃ v => v = (.Ok () : Checked Unit) ⦄ := by
    apply loop.spec_decr_nat (fun q : Usize × U64 => degrees.val.length - q.1.val) inv
    · rintro ⟨k, prior⟩ ih
      by_cases inside : k.val < degrees.val.length
      · let j : Fin degrees.val.length := ⟨k.val, inside⟩
        obtain ⟨d, read, atSlot⟩ := spec_imp_exists (Slice.index_usize_spec degrees k inside)
        have degreeOrder : ¬ d ≤ prior := by
          change ¬ d.val ≤ prior.val
          rw [atSlot]
          exact Nat.not_le_of_lt (ih j le_rfl)
        have incrementFits : k.val + 1 ≤ Usize.max :=
          (Nat.succ_le_of_lt inside).trans degrees.length_ineq
        obtain ⟨next, inc, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) incrementFits)
        have nextIndex : next.val = k.val + 1 := nextValue
        simp only [body, anchors.check_anchor_shape_loop.body, if_pos ((below_slice degrees k).mpr inside),
          read, bind_tc_ok, if_neg degreeOrder, inc, WP.spec_ok]
        refine ⟨?_, by omega⟩
        intro i hi
        change next.val ≤ i.val at hi
        rw [atSlot]
        exact ordered (show j < i from by change k.val < i.val; omega)
      · simp only [body, anchors.check_anchor_shape_loop.body,
          if_neg ((below_slice degrees k).not.mpr inside), WP.spec_ok]
    · intro i _
      exact positive i
  obtain ⟨_, run, rfl⟩ := spec_imp_exists runs
  exact run

/-- The bounded profile supplies every native dimension and ordering check. -/
theorem check_anchor_shape_complete {cert : anchors.AnchorCertificate} (shape : AnchorShape cert) :
    anchors.check_anchor_shape cert = ok (.Ok ()) := by
  let degreeCount := cert.degrees.len
  let nodeCount := cert.nodes.len
  have degreeValue : degreeCount.val = cert.degrees.val.length := by simp [degreeCount]
  have nodeValue : nodeCount.val = cert.nodes.val.length := by simp [nodeCount]
  have maxDegreeValue : MAX_ANCHOR_DEGREES.val = 32 := by
    simp [MAX_ANCHOR_DEGREES, MaxBackwardEulerWindowSource.euler_word.MAX_DIMENSION]
  have degreeCap : degreeCount.val ≤ 32 := degreeValue ▸ shape.moments_bound
  have nodeCap : nodeCount.val ≤ 64 := by
    have supportCap := shape.support_bound
    omega
  have indexCap : 64 * 33 ≤ Usize.max := by scalar_tac
  have fits64 : 64 ≤ Usize.max := (by decide : 64 ≤ 64 * 33).trans indexCap
  have fits33 : 33 ≤ Usize.max := (by decide : 33 ≤ 64 * 33).trans indexCap
  have maxNodesFits : 2 * MAX_ANCHOR_DEGREES.val ≤ Usize.max := by
    simpa only [maxDegreeValue] using fits64
  obtain ⟨maxNodes, capRun, capValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := MAX_ANCHOR_DEGREES) maxNodesFits)
  have maxNodesRun : MAX_ANCHOR_NODES = ok maxNodes := by
    simpa only [MAX_ANCHOR_NODES] using capRun
  have maxNodesValue : maxNodes.val = 64 := by
    rw [capValue, maxDegreeValue]
    rfl
  have degreeLimit : ¬ degreeCount > MAX_ANCHOR_DEGREES := by
    change ¬ MAX_ANCHOR_DEGREES.val < degreeCount.val
    rw [maxDegreeValue]
    exact Nat.not_lt_of_ge degreeCap
  have nodeLimit : ¬ nodeCount > maxNodes := by
    change ¬ maxNodes.val < nodeCount.val
    rw [maxNodesValue]
    exact Nat.not_lt_of_ge nodeCap
  have degreePos : 0 < degreeCount.val := degreeValue ▸ shape.moments_pos
  have nodePos : 0 < nodeCount.val := nodeValue ▸ shape.nodes_pos
  have degreeNonzero : degreeCount ≠ 0#usize := fun h =>
    degreePos.ne' (congrArg (fun n : Usize => n.val) h)
  have nodeNonzero : nodeCount ≠ 0#usize := fun h =>
    nodePos.ne' (congrArg (fun n : Usize => n.val) h)
  have twiceFits : 2 * degreeCount.val ≤ Usize.max :=
    (Nat.mul_le_mul_left 2 degreeCap).trans fits64
  obtain ⟨twice, twiceRun, twiceValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := degreeCount) twiceFits)
  have supportLimit : ¬ nodeCount > twice := by
    change ¬ twice.val < nodeCount.val
    rw [twiceValue, nodeValue, degreeValue]
    exact Nat.not_lt_of_ge shape.support_bound
  have widthFits : degreeCount.val + 1 ≤ Usize.max :=
    (Nat.succ_le_succ degreeCap).trans fits33
  obtain ⟨width, widthRun, widthResult⟩ := spec_imp_exists
    (Usize.add_spec (x := degreeCount) (y := 1#usize) widthFits)
  have widthValue : width.val = degreeCount.val + 1 := widthResult
  have widthCap : width.val ≤ 33 := widthValue ▸ Nat.succ_le_succ degreeCap
  have rectFits : nodeCount.val * width.val ≤ Usize.max :=
    (Nat.mul_le_mul nodeCap widthCap).trans indexCap
  obtain ⟨rectangular, rectRun, rectValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := nodeCount) (y := width) rectFits)
  have sqFits : width.val * width.val ≤ Usize.max :=
    (Nat.mul_le_mul (widthCap.trans (by decide : 33 ≤ 64)) widthCap).trans indexCap
  obtain ⟨square, sqRun, sqValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := width) (y := width) sqFits)
  have mixLength : cert.mix.len = rectangular := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, rectValue, nodeValue, widthValue, degreeValue]
    exact shape.mix_length)
  have fitLength : cert.fitted.len = square := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, sqValue, widthValue, degreeValue, ← pow_two]
    exact shape.fitted_length)
  have inverseLength : cert.inverse.len = square := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, sqValue, widthValue, degreeValue, ← pow_two]
    exact shape.inverse_length)
  dsimp only [degreeCount, nodeCount] at degreeLimit nodeLimit degreeNonzero nodeNonzero
  dsimp only [degreeCount, nodeCount] at twiceRun supportLimit widthRun rectRun
  simp only [anchors.check_anchor_shape, if_neg degreeLimit, maxNodesRun, bind_tc_ok, if_neg nodeLimit,
    if_neg (not_lt_of_ge shape.precision_bound), if_neg (not_lt_of_ge shape.taylor_bound),
    if_neg degreeNonzero, if_neg nodeNonzero, twiceRun, if_neg supportLimit, widthRun, rectRun,
    bne_iff_ne, if_neg (not_not_intro mixLength), sqRun, if_neg (not_not_intro fitLength),
    if_neg (not_not_intro inverseLength)]
  exact ordered_degrees_complete shape.positive_degrees shape.ordered_degrees

end Max.BackwardEulerAnchorShapeCompleteness
