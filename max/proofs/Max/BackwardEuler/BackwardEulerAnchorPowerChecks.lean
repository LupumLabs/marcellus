import Max.BackwardEuler.BackwardEulerAnchorDataChecks
import Max.BackwardEuler.BackwardEulerAnchorArithmetic

/-! # Native power enclosures and coordinate error bounds -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (ratioAt below_slice next_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff index_of_ok)
open scoped BigOperators

set_option autoImplicit false

abbrev Bounds := Std.Array (Fraction × Fraction) 64#usize

def Encloses (p : Fraction × Fraction) (x : ℚ) : Prop :=
  fractionValid p.1 ∧ fractionValid p.2 ∧ fractionValue p.1 ≤ x ∧ x ≤ fractionValue p.2

def nodeEnclosures (c : anchors.AnchorCertificate) (d : ℕ) (bounds : Bounds) : Prop :=
  arrayPrefix bounds (nodeCount c) (fun j p => Encloses p (nodeAt c j ^ d))

variable {c : anchors.AnchorCertificate}

/-- Each native node slot retains the power run for its exact decoded input. -/
theorem node_bounds_run_spec {d : U64} {bounds : Bounds}
    (run : anchors.node_bounds c d = ok (.Ok bounds)) :
    arrayPrefix bounds (nodeCount c) (fun j p => ∃ r x,
      c.nodes.val[j]? = some r ∧ Fraction.new r = ok (some x) ∧
        power_bounds x d c.precision = ok (some p)) := by
  unfold anchors.node_bounds at run
  obtain ⟨zero, _, run⟩ := bind_ok_iff.mp run
  unfold anchors.node_bounds_loop at run
  refine scan_values _ (fun q : Bounds × Usize => q.2.val) Prod.fst (nodeCount c)
    (fun len a => arrayPrefix a len (fun j p => ∃ r x, c.nodes.val[j]? = some r ∧
      Fraction.new r = ok (some x) ∧ power_bounds x d c.precision = ok (some p))) ?_ ?_
    (by simp) (by simp [arrayPrefix]) run
  · rintro ⟨prev, j⟩ flow inside ih step passed
    simp only [anchors.node_bounds_loop.body, if_pos ((below_slice c.nodes j).mpr inside)] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    anchor_some step x xr passed
    anchor_some step pair pr passed
    obtain ⟨updated, write, step⟩ := bind_ok_iff.mp step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    refine ⟨_, rfl, next_value inc, ?_⟩
    change arrayPrefix updated next.val _
    rw [next_value inc]
    exact ih.extend write ⟨r, x, index_of_ok read, xr, pr⟩
  · rintro ⟨prev, j⟩ outside
    simp only [anchors.node_bounds_loop.body, if_neg ((below_slice c.nodes j).not.mpr (Nat.not_lt.mpr outside))]

theorem node_bounds_spec {d : U64} {bounds : Bounds}
    (run : anchors.node_bounds c d = ok (.Ok bounds)) : nodeEnclosures c d.val bounds := by
  intro j hj
  obtain ⟨p, slot, r, x, read, decodedRun, powerRun⟩ := node_bounds_run_spec run j hj
  obtain ⟨valid, value⟩ := new_spec decodedRun
  have nodeEq : fractionValue x = nodeAt c j := by simpa [nodeAt, ratioAt, read] using value
  exact ⟨p, slot, by simpa only [Encloses, nodeEq] using power_bounds_spec valid powerRun⟩

def mixedMoment (c : anchors.AnchorCertificate) (anchor d len : ℕ) : ℚ :=
  ∑ j ∈ Finset.range len, mixAt c j anchor * nodeAt c j ^ d

/-- Prefix sums use the populated native slots. -/
def boundsAt (bounds : Bounds) (j : ℕ) : Fraction × Fraction :=
  bounds.val[j]?.getD (⟨0#u128, 1#u128⟩, ⟨0#u128, 1#u128⟩)

private def mixedEndpointSum (c : anchors.AnchorCertificate) (anchor : ℕ)
    (endpoint : ℕ → Fraction) (len : ℕ) : ℚ :=
  ∑ j ∈ Finset.range len, mixAt c j anchor * fractionValue (endpoint j)

/-- Native mixing returns exact rational sums of the stored endpoints. -/
theorem mixed_bounds_values {anchor : Usize} {bounds : Bounds} {lo hi : Fraction}
    (nodes : arrayPrefix bounds (nodeCount c) (fun _ p => fractionValid p.1 ∧ fractionValid p.2))
    (run : anchors.mixed_bounds c anchor bounds = ok (.Ok (lo, hi))) :
    fractionValid lo ∧ fractionValid hi ∧
      fractionValue lo = ∑ j : Fin (nodeCount c), mixAt c j.val anchor.val * fractionValue (boundsAt bounds j.val).1 ∧
      fractionValue hi = ∑ j : Fin (nodeCount c), mixAt c j.val anchor.val * fractionValue (boundsAt bounds j.val).2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mixAt c j anchor.val * fractionValue (boundsAt bounds j).1),
    Fin.sum_univ_eq_sum_range (fun j => mixAt c j anchor.val * fractionValue (boundsAt bounds j).2)]
  unfold anchors.mixed_bounds at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨zero, zr, run⟩ := bind_ok_iff.mp run
  unfold anchors.mixed_bounds_loop at run
  refine scan_values _ (fun q : Fraction × Fraction × Usize => q.2.2.val)
    (fun q => (q.1, q.2.1)) (nodeCount c) (fun n p => fractionValid p.1 ∧ fractionValid p.2 ∧
      fractionValue p.1 = mixedEndpointSum c anchor.val (fun j => (boundsAt bounds j).1) n ∧
      fractionValue p.2 = mixedEndpointSum c anchor.val (fun j => (boundsAt bounds j).2) n)
    ?_ ?_ (by simp) ?_ run
  · rintro ⟨prevL, prevH, j⟩ flow inside ⟨vpl, vph, bpl, bph⟩ step passed
    simp only [anchors.mixed_bounds_loop.body, if_pos ((below_slice c.nodes j).mpr inside)] at step
    obtain ⟨off, mul, step⟩ := bind_ok_iff.mp step
    obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    anchor_some step wt wr passed
    obtain ⟨⟨lp, hp⟩, pairRead, step⟩ := bind_ok_iff.mp step
    anchor_some step lw lwr passed
    anchor_some step hw hwr passed
    anchor_some step ls lsr passed
    anchor_some step hs hsr passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨vw, ew⟩ := new_spec wr
    obtain ⟨vlp, vhp⟩ := nodes.read inside pairRead
    obtain ⟨vlw, elw⟩ := mul_spec vw vlp lwr
    obtain ⟨vhw, ehw⟩ := mul_spec vw vhp hwr
    obtain ⟨vls, els⟩ := add_spec vpl vlw lsr
    obtain ⟨vhs, ehs⟩ := add_spec vph vhw hsr
    have value : fractionValue wt = mixAt c j.val anchor.val :=
      ew.trans (mixAt_read (width_value widthRun) mul add read).symm
    have pair : boundsAt bounds j.val = (lp, hp) := by simp [boundsAt, array_read pairRead]
    refine ⟨_, rfl, next_value inc, vls, vhs, ?_, ?_⟩
    · change fractionValue ls = mixedEndpointSum c anchor.val (fun j => (boundsAt bounds j).1) next.val
      simp only [els, elw, bpl, value, next_value inc, mixedEndpointSum, Finset.sum_range_succ, pair]
    · change fractionValue hs = mixedEndpointSum c anchor.val (fun j => (boundsAt bounds j).2) next.val
      simp only [ehs, ehw, bph, value, next_value inc, mixedEndpointSum, Finset.sum_range_succ, pair]
  · rintro ⟨prevL, prevH, j⟩ outside
    simp only [anchors.mixed_bounds_loop.body, if_neg ((below_slice c.nodes j).not.mpr (Nat.not_lt.mpr outside))]
  · obtain ⟨valid, valEq⟩ := whole_spec zr
    simp [mixedEndpointSum, valid, valEq]

theorem mixed_bounds_spec {anchor : Usize} {d : ℕ} {bounds : Bounds} {lo hi : Fraction}
    (nodes : nodeEnclosures c d bounds)
    (run : anchors.mixed_bounds c anchor bounds = ok (.Ok (lo, hi))) :
    Encloses (lo, hi) (mixedMoment c anchor.val d (nodeCount c)) := by
  have validNodes : arrayPrefix bounds (nodeCount c) (fun _ p => fractionValid p.1 ∧ fractionValid p.2) := by
    intro j hj
    obtain ⟨p, slot, vl, vh, _, _⟩ := nodes j hj
    exact ⟨p, slot, vl, vh⟩
  obtain ⟨vl, vh, lower, upper⟩ := mixed_bounds_values validNodes run
  have moment : (∑ j : Fin (nodeCount c), mixAt c j.val anchor.val * nodeAt c j.val ^ d) =
      mixedMoment c anchor.val d (nodeCount c) :=
    Fin.sum_univ_eq_sum_range (fun j => mixAt c j anchor.val * nodeAt c j ^ d) (nodeCount c)
  have nodeBound (j : Fin (nodeCount c)) :
      Encloses (boundsAt bounds j.val) (nodeAt c j.val ^ d) := by
    obtain ⟨p, slot, encloses⟩ := nodes j.val j.isLt
    simpa [boundsAt, slot] using encloses
  refine ⟨vl, vh, ?_, ?_⟩
  · rw [lower, ← moment]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (nodeBound j).2.2.1 (mixAt_nonneg _ _ _)
  · rw [upper, ← moment]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (nodeBound j).2.2.2 (mixAt_nonneg _ _ _)

theorem coordinate_error_squared_exact {fit : SignedFraction} {lo hi out : Fraction}
    (vf : signedValid fit) (vl : fractionValid lo) (vh : fractionValid hi)
    (run : anchors.coordinate_error_squared fit lo hi = ok (some out)) :
    fractionValid out ∧ fractionValue out =
      (max |signedValue fit - fractionValue lo| |fractionValue hi - signedValue fit|) ^ 2 := by
  unfold anchors.coordinate_error_squared at run
  obtain ⟨sl, slr, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | fl, flr, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨sh, shr, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | hf, hfr, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨l, lr, run⟩ := bind_ok_iff.mp run
  obtain ⟨h, hr, run⟩ := bind_ok_iff.mp run
  obtain ⟨b, br, run⟩ := bind_ok_iff.mp run
  obtain ⟨worst, select, run⟩ := bind_ok_iff.mp run
  obtain ⟨vsl, esl⟩ := signed_from_unsigned_spec vl slr
  obtain ⟨vsh, esh⟩ := signed_from_unsigned_spec vh shr
  obtain ⟨vfl, efl⟩ := signed_sub_spec vf vsl flr
  obtain ⟨vhf, ehf⟩ := signed_sub_spec vsh vf hfr
  obtain ⟨vl', el⟩ := signed_abs_spec vfl lr
  obtain ⟨vh', eh⟩ := signed_abs_spec vhf hr
  have order := lt_spec vl' vh' br
  have selectSpec : fractionValid worst ∧ fractionValue worst = max (fractionValue l) (fractionValue h) := by
    cases b
    · cases select
      exact ⟨vl', (max_eq_left (le_of_not_gt fun lt => Bool.false_ne_true (order.mpr lt))).symm⟩
    · cases select
      exact ⟨vh', (max_eq_right (order.mp rfl).le).symm⟩
  obtain ⟨valid, value⟩ := mul_spec selectSpec.1 selectSpec.1 run
  refine ⟨valid, ?_⟩
  rw [value, ← pow_two, selectSpec.2, el, eh, efl, esl, ehf, esh]

theorem coordinate_error_squared_spec {fit : SignedFraction} {lo hi out : Fraction} {x : ℚ}
    (vf : signedValid fit) (bounded : Encloses (lo, hi) x)
    (run : anchors.coordinate_error_squared fit lo hi = ok (some out)) :
    fractionValid out ∧ (signedValue fit - x) ^ 2 ≤ fractionValue out := by
  obtain ⟨vl, vh, lower, upper⟩ := bounded
  obtain ⟨valid, value⟩ := coordinate_error_squared_exact vf vl vh run
  let worst := max |signedValue fit - fractionValue lo| |fractionValue hi - signedValue fit|
  have above : signedValue fit - x ≤ worst :=
    (sub_le_sub_left lower _).trans ((le_abs_self _).trans (le_max_left _ _))
  have below : x - signedValue fit ≤ worst :=
    (sub_le_sub_right upper _).trans ((le_abs_self _).trans (le_max_right _ _))
  have absBound := abs_le.mpr (And.intro (by linarith only [below] : -worst ≤ signedValue fit - x) above)
  refine ⟨valid, ?_⟩
  rw [value]
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))).mpr absBound

end Max.BackwardEulerAnchorChecks
