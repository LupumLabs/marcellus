import Max.BackwardEuler.BackwardEulerAnchorWidthCompleteness
import Max.BackwardEuler.BackwardEulerWindowGroupedChecks
import Max.BackwardEuler.BackwardEulerWindowTaylor

/-! Sufficient rational bounds for the extracted anchor support scan. -/

namespace Max.BackwardEulerAnchorSupportCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorWidthCompleteness
open Max.BackwardEulerWindowGrouped (Checked below_slice ratioAt ratioAt_read)
open Max.BackwardEulerWindowTaylor (taylor_lower_spec)

set_option autoImplicit false

/-- The numerator and denominator after cancelling the input GCD. -/
def reducedNode (input : Ratio) : Fraction :=
  let g := Nat.gcd input.numerator.val input.denominator.val
  ⟨U128.ofNatCore (input.numerator.val / g)
      ((Nat.div_le_self _ _).trans_lt input.numerator.hBounds),
    U128.ofNatCore (input.denominator.val / g)
      ((Nat.div_le_self _ _).trans_lt input.denominator.hBounds)⟩

/-- Ratio decoding is total for a positive denominator and returns the reduced words. -/
theorem new_eq_reducedNode {input : Ratio} (positive : 0 < input.denominator.val) :
    Fraction.new input = ok (some (reducedNode input)) := by
  have nonzero : input.denominator ≠ 0#u128 := fun h => positive.ne' (by simp [h])
  obtain ⟨g, gRun, gValue⟩ := gcd_spec input.numerator input.denominator
  have gPos : 0 < g.val := gValue ▸ Nat.gcd_pos_of_pos_right _ positive
  obtain ⟨n, nRun, nValue⟩ := spec_imp_exists (U128.div_spec input.numerator gPos.ne')
  obtain ⟨d, dRun, dValue⟩ := spec_imp_exists (U128.div_spec input.denominator gPos.ne')
  have hn : n = (reducedNode input).numerator := UScalar.eq_of_val_eq
    (by simpa only [reducedNode, U128.ofNatCore_val_eq, gValue] using nValue)
  have hd : d = (reducedNode input).denominator := UScalar.eq_of_val_eq
    (by simpa only [reducedNode, U128.ofNatCore_val_eq, gValue] using dValue)
  simp only [Fraction.new, if_neg nonzero, gRun, nRun, dRun, bind_tc_ok, hn, hd]

/-- Decoding a valid input produces coprime words. -/
theorem reducedNode_coprime {input : Ratio} (positive : 0 < input.denominator.val) :
    Nat.Coprime (reducedNode input).numerator.val (reducedNode input).denominator.val := by
  simpa only [reducedNode, U128.ofNatCore_val_eq] using
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right input.numerator.val positive)

/-- Input order and exact support bounds for the node scan. -/
structure SupportFits (nodes : Slice Ratio) (lower : Fraction) : Prop where
  denominators : ∀ j : Fin nodes.val.length, 0 < nodes.val[j.val].denominator.val
  ordered : StrictMono (fun j : Fin nodes.val.length => ratioAt nodes j.val)
  positive : ∀ j : Fin nodes.val.length, 0 < ratioAt nodes j.val
  upper : ∀ j : Fin nodes.val.length, ratioAt nodes j.val ≤ 1
  product : ∀ j : Fin nodes.val.length, 1 ≤ ratioAt nodes j.val * fractionValue lower

/-- The reciprocal of a positive fraction fits in the original word width. -/
private theorem reciprocal_available {lower : Fraction}
    (lowerValid : fractionValid lower) (lowerPositive : 0 < fractionValue lower) :
    ∃ cutoff, Fraction.div ⟨1#u128, 1#u128⟩ lower = ok (some cutoff) ∧
      fractionValid cutoff ∧ fractionValue cutoff = 1 / fractionValue lower := by
  have nonzero : lower.numerator ≠ 0#u128 := by
    intro h
    simp [fractionValue, h] at lowerPositive
  let reciprocal : Fraction := ⟨lower.denominator, lower.numerator⟩
  have reciprocalValid : fractionValid reciprocal := Nat.pos_of_ne_zero fun h =>
    nonzero (UScalar.eq_of_val_eq h)
  have oneValid : fractionValid (⟨1#u128, 1#u128⟩ : Fraction) := by simp [fractionValid]
  have fits : MulFits ⟨1#u128, 1#u128⟩ reciprocal := by
    simpa [MulFits, reciprocal, U128.max_eq] using
      And.intro (U128.le_max lower.denominator) (U128.le_max lower.numerator)
  obtain ⟨cutoff, mulRun⟩ := (mul_success_iff oneValid reciprocalValid).mpr fits
  have divRun : Fraction.div ⟨1#u128, 1#u128⟩ lower = ok (some cutoff) := by
    simpa only [Fraction.div, Fraction.is_zero, bind_tc_ok, nonzero, decide_false,
      Bool.false_eq_true, if_false, reciprocal] using mulRun
  obtain ⟨cutoffValid, value⟩ := div_spec oneValid lowerValid divRun
  exact ⟨cutoff, divRun, cutoffValid, by simpa [fractionValue] using value⟩

private theorem support_loop_success {nodes : Slice Ratio} {cutoff lower one previous : Fraction}
    (cutoffValid : fractionValid cutoff) (cutoffValue : fractionValue cutoff = 1 / fractionValue lower)
    (lowerPositive : 0 < fractionValue lower) (oneValid : fractionValid one) (oneValue : fractionValue one = 1)
    (previousValid : fractionValid previous) (previousValue : fractionValue previous = 0)
    (fits : SupportFits nodes lower) :
    anchors.check_support_nodes_loop cutoff nodes one previous 0#usize = ok (.Ok ()) := by
  let body (q : Fraction × Usize) := anchors.check_support_nodes_loop.body cutoff nodes one q.1 q.2
  let inv (q : Fraction × Usize) :=
    fractionValid q.1 ∧
      ∀ j : Fin nodes.val.length, q.2.val ≤ j.val → fractionValue q.1 < ratioAt nodes j.val
  have runs : loop body (previous, 0#usize) ⦃ v => v = (.Ok () : Checked Unit) ⦄ := by
    apply loop.spec_decr_nat (fun q : Fraction × Usize => nodes.val.length - q.2.val) inv
    · rintro ⟨prior, k⟩ ⟨priorValid, priorLess⟩
      by_cases inside : k.val < nodes.val.length
      · let j : Fin nodes.val.length := ⟨k.val, inside⟩
        obtain ⟨r, read, atSlot⟩ := spec_imp_exists (Slice.index_usize_spec nodes k inside)
        let node := reducedNode r
        have newRun : Fraction.new r = ok (some node) :=
          new_eq_reducedNode (atSlot ▸ fits.denominators j)
        obtain ⟨nodeValid, decodedValue⟩ := new_spec newRun
        have nodeValue : fractionValue node = ratioAt nodes j.val :=
          decodedValue.trans (ratioAt_read read).symm
        have ordered : Fraction.lt prior node = ok true := by
          rw [lt_eq_decide priorValid nodeValid, nodeValue, decide_eq_true (priorLess j le_rfl)]
        have upper : Fraction.le node one = ok true := by
          rw [le_eq_decide nodeValid oneValid, nodeValue, oneValue, decide_eq_true (fits.upper j)]
        have lowerBound : Fraction.le cutoff node = ok true := by
          have bound : 1 / fractionValue lower ≤ ratioAt nodes j.val :=
            (div_le_iff₀ lowerPositive).mpr (fits.product j)
          rw [le_eq_decide cutoffValid nodeValid, cutoffValue, nodeValue, decide_eq_true bound]
        have incFits : k.val + 1 ≤ Usize.max :=
          (Nat.succ_le_of_lt inside).trans nodes.length_ineq
        obtain ⟨next, inc, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) incFits)
        have nextIndex : next.val = k.val + 1 := by simpa using nextValue
        simp only [body, anchors.check_support_nodes_loop.body, if_pos ((below_slice nodes k).mpr inside),
          read, newRun, ordered, upper, lowerBound, inc, bind_tc_ok, if_true, WP.spec_ok]
        refine ⟨⟨nodeValid, ?_⟩, ?_⟩
        · intro i hi
          change next.val ≤ i.val at hi
          rw [nodeValue]
          exact fits.ordered (show j < i from by change k.val < i.val; omega)
        · omega
      · simp only [body, anchors.check_support_nodes_loop.body,
          if_neg ((below_slice nodes k).not.mpr inside), WP.spec_ok]
    · refine ⟨previousValid, ?_⟩
      intro j _
      rw [previousValue]
      exact fits.positive j
  obtain ⟨result, run, rfl⟩ := spec_imp_exists runs
  exact run

/-- The support scan accepts every table meeting the exact bounds for the positive lower estimate. -/
theorem check_support_nodes_success {cutoff lower : Fraction} {cert : anchors.AnchorCertificate}
    (cutoffValid : fractionValid cutoff) (cutoffValue : fractionValue cutoff = 1 / fractionValue lower)
    (lowerPositive : 0 < fractionValue lower) (fits : SupportFits cert.nodes lower) :
    anchors.check_support_nodes cutoff cert = ok (.Ok ()) := by
  let one : Fraction := ⟨1#u128, 1#u128⟩
  let zero : Fraction := ⟨0#u128, 1#u128⟩
  have oneRun : Fraction.whole 1#u128 = ok one := rfl
  have zeroRun : Fraction.whole 0#u128 = ok zero := rfl
  obtain ⟨oneValid, oneValue⟩ := whole_spec oneRun
  obtain ⟨zeroValid, zeroValue⟩ := whole_spec zeroRun
  simp only [anchors.check_support_nodes, oneRun, zeroRun, bind_tc_ok]
  exact support_loop_success cutoffValid cutoffValue lowerPositive oneValid (by simpa using oneValue)
    zeroValid (by simpa using zeroValue) fits

/-- A successful Taylor lower bound and a supported table give a successful support check. -/
theorem check_support_success {span lower : Fraction} {cert : anchors.AnchorCertificate}
    (spanValid : fractionValid span) (taylorRun : taylor_lower span cert.taylor_order = ok (some lower))
    (fits : SupportFits cert.nodes lower) : anchors.check_support span cert = ok (.Ok ()) := by
  obtain ⟨lowerValid, lowerPositive, _⟩ := taylor_lower_spec spanValid taylorRun
  have positive : 0 < fractionValue lower := by exact_mod_cast lowerPositive
  obtain ⟨cutoff, cutoffRun, cutoffValid, cutoffValue⟩ := reciprocal_available lowerValid positive
  have oneRun : Fraction.whole 1#u128 = ok ⟨1#u128, 1#u128⟩ := rfl
  simp only [anchors.check_support, taylorRun, oneRun, cutoffRun, bind_tc_ok]
  exact check_support_nodes_success cutoffValid cutoffValue positive fits

end Max.BackwardEulerAnchorSupportCompleteness
