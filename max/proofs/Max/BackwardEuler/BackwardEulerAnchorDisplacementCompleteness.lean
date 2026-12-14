import Max.BackwardEuler.BackwardEulerAnchorDisplacementChecks
import Max.BackwardEuler.BackwardEulerAnchorPowerCompleteness

/-! # The exact rational value of native directed displacement totals -/

namespace Max.BackwardEulerAnchorDisplacementCompleteness

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerAnchorChecks
open Max.BackwardEulerAnchorPowerCompleteness
open Max.SwitchedQuadraticReadCapture (index_of_ok)
open scoped BigOperators

set_option autoImplicit false

private def directedSquare (c : anchors.AnchorCertificate)
    (lo hi : Fin (degreeCount c) → Fin (nodeCount c) → Fraction) (k i : ℕ) : ℚ :=
  if h : i < degreeCount c then
    (endpointError (fittedAt c (i + 1) k)
      (weightedEndpoint (fun j => mixAt c j.val k) (lo ⟨i, h⟩))
      (weightedEndpoint (fun j => mixAt c j.val k) (hi ⟨i, h⟩))) ^ 2
  else 0

private theorem coordinate_matches {c : anchors.AnchorCertificate}
    {nodes : Fin (nodeCount c) → Fraction}
    {lo hi : Fin (degreeCount c) → Fin (nodeCount c) → Fraction}
    (nodeReads : ∀ j, ∃ r, c.nodes.val[j.val]? = some r ∧ Fraction.new r = ok (some (nodes j)))
    (powerRuns : ∀ i j, power_bounds (nodes j) (c.degrees.val[i.val]'i.isLt) c.precision =
      ok (some (lo i j, hi i j)))
    {coordinate : Usize} (inside : coordinate.val < degreeCount c) {d : U64} {bounds : Bounds}
    (degreeRead : c.degrees.index_usize coordinate = ok d)
    (nodeRun : anchors.node_bounds c d = ok (.Ok bounds)) :
    CoordinateErrorRelation c (directedSquare c lo hi) Eq coordinate bounds := by
  intro k _ lower upper fit sq mixedRun fitValid fitEq sqRun
  let i : Fin (degreeCount c) := ⟨coordinate.val, inside⟩
  have degreeEq : c.degrees.val[i.val]'i.isLt = d :=
    Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans (index_of_ok degreeRead))
  have slots (j : Fin (nodeCount c)) : bounds.val[j.val]? = some (lo i j, hi i j) ∧
      fractionValid (lo i j) ∧ fractionValid (hi i j) := by
    obtain ⟨p, slot, r, x, read, decodeRun, powerRun⟩ := node_bounds_run_spec nodeRun j.val j.isLt
    obtain ⟨r', read', decode'⟩ := nodeReads j
    have rawEq := Option.some.inj (read.symm.trans read')
    subst r'
    have nodeEq : x = nodes j := by
      rw [decode'] at decodeRun
      exact (Option.some.inj (Result.ok.inj decodeRun)).symm
    have expected := powerRuns i j
    rw [degreeEq, ← nodeEq] at expected
    rw [expected] at powerRun
    have pairEq := Option.some.inj (Result.ok.inj powerRun)
    obtain ⟨valid, _⟩ := new_spec decode'
    obtain ⟨vl, vh, _, _⟩ := power_bounds_spec valid (powerRuns i j)
    exact ⟨slot.trans (congrArg some pairEq.symm), vl, vh⟩
  have validNodes : arrayPrefix bounds (nodeCount c) (fun _ p => fractionValid p.1 ∧ fractionValid p.2) := by
    intro j hj
    exact ⟨(lo i ⟨j, hj⟩, hi i ⟨j, hj⟩), slots ⟨j, hj⟩⟩
  obtain ⟨vl, vh, lowerEq, upperEq⟩ := mixed_bounds_values validNodes mixedRun
  have endpoints (j : Fin (nodeCount c)) : boundsAt bounds j.val = (lo i j, hi i j) := by
    simp only [boundsAt, (slots j).1, Option.getD_some]
  simp only [endpoints] at lowerEq upperEq
  obtain ⟨valid, square⟩ := coordinate_error_squared_exact fitValid vl vh sqRun
  refine ⟨valid, ?_⟩
  rw [square, fitEq, lowerEq, upperEq, directedSquare, dif_pos inside]
  rfl

/-- Every populated column of a successful native displacement accumulation has
the exact sum of squared worst endpoint errors for the captured powers. -/
theorem displacement_totals_value {c : anchors.AnchorCertificate}
    {nodes : Fin (nodeCount c) → Fraction}
    {lo hi : Fin (degreeCount c) → Fin (nodeCount c) → Fraction}
    (nodeReads : ∀ j, ∃ r, c.nodes.val[j.val]? = some r ∧ Fraction.new r = ok (some (nodes j)))
    (powerRuns : ∀ i j, power_bounds (nodes j) (c.degrees.val[i.val]'i.isLt) c.precision =
      ok (some (lo i j, hi i j)))
    {out : Std.Array Fraction 33#usize}
    (totalsRun : anchors.displacement_totals c = ok (.Ok out))
    (k : Fin (width c)) {e : Fraction} (slot : out.val[k.val]? = some e) :
    fractionValid e ∧ fractionValue e = ∑ i : Fin (degreeCount c),
      (endpointError ((decoded c).fitted i.succ k)
        (weightedEndpoint (fun j => (decoded c).mix j k) (lo i))
        (weightedEndpoint (fun j => (decoded c).mix j k) (hi i))) ^ 2 := by
  have totals := displacement_totals_fold (square := directedSquare c lo hi) (rel := Eq)
    rfl (fun a b => congrArg₂ (· + ·) a b)
    (fun _ inside _ _ read run => coordinate_matches nodeReads powerRuns inside read run)
    totalsRun k.val k.isLt e slot
  refine ⟨totals.1, totals.2.symm.trans ?_⟩
  rw [← Fin.sum_univ_eq_sum_range (directedSquare c lo hi k.val) (degreeCount c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directedSquare, dif_pos i.isLt]
  rfl

/-- info: 'Max.BackwardEulerAnchorDisplacementCompleteness.displacement_totals_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displacement_totals_value

end Max.BackwardEulerAnchorDisplacementCompleteness
