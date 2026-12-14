import Max.BackwardEuler.BackwardEulerWindowCapture
import Max.BackwardEuler.BackwardEulerWindowGroupedChecks
import Max.BackwardEuler.BackwardEulerWindowTaylor
import Max.BackwardEuler.BackwardEulerMomentAnchors

/-! # Support and stage binding for native Euler anchor replay -/

namespace Max.BackwardEulerAnchorCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowCapture (passed_stage)
open Max.BackwardEulerWindowGrouped (accepted below_slice Checked checked_degree_table loop_scan next_value passed_test
  ratioAt ratioAt_read scalar_mul_value succeeded)
open Max.BackwardEulerWindowTaylor (taylor_lower_spec taylor_lower_value)
open Max.LossRelative (taylorLower)
open Max.GuardFaceEulerWordCapture (passed_guard)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false

/-- The support cap counts distinct table slots relative to the submitted
degree count. The packed lengths fix the matrix strides. -/
structure AnchorShape (cert : anchors.AnchorCertificate) : Prop where
  moments_pos : 0 < cert.degrees.val.length
  nodes_pos : 0 < cert.nodes.val.length
  moments_bound : cert.degrees.val.length ≤ 32
  support_bound : cert.nodes.val.length ≤ 2 * cert.degrees.val.length
  precision_bound : cert.precision ≤ MAX_ANCHOR_PRECISION
  taylor_bound : cert.taylor_order ≤ MAX_TAYLOR_ORDER
  mix_length : cert.mix.val.length = cert.nodes.val.length * (cert.degrees.val.length + 1)
  fitted_length : cert.fitted.val.length = (cert.degrees.val.length + 1) ^ 2
  inverse_length : cert.inverse.val.length = (cert.degrees.val.length + 1) ^ 2
  positive_degrees : ∀ i : Fin cert.degrees.val.length, 0 < (cert.degrees.val[i.val]).val
  ordered_degrees : StrictMono (fun i : Fin cert.degrees.val.length => (cert.degrees.val[i.val]).val)

/-- The native profile guard establishes the per-record `2m` support bound. -/
theorem check_anchor_shape_spec {cert : anchors.AnchorCertificate}
    (run : anchors.check_anchor_shape cert = ok (.Ok ())) : AnchorShape cert := by
  unfold anchors.check_anchor_shape at run
  obtain ⟨degrees, run⟩ := passed_guard run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨precision, run⟩ := passed_guard run
  obtain ⟨order, run⟩ := passed_guard run
  obtain ⟨degreePos, run⟩ := passed_guard run
  obtain ⟨nodePos, run⟩ := passed_guard run
  obtain ⟨twice, times, run⟩ := bind_ok_iff.mp run
  obtain ⟨nodes, run⟩ := passed_guard run
  obtain ⟨width, add, run⟩ := bind_ok_iff.mp run
  obtain ⟨rectangular, rectMul, run⟩ := bind_ok_iff.mp run
  obtain ⟨mixLength, run⟩ := passed_guard run
  obtain ⟨square, sqMul, run⟩ := bind_ok_iff.mp run
  obtain ⟨fitLength, run⟩ := passed_guard run
  obtain ⟨inverseLength, orderedRun⟩ := passed_guard run
  have widthValue := next_value add
  have twiceValue := scalar_mul_value times
  have rectValue := scalar_mul_value rectMul
  have sqValue := scalar_mul_value sqMul
  have maxDegrees : MAX_ANCHOR_DEGREES.val = 32 := by
    simp [MAX_ANCHOR_DEGREES, MaxBackwardEulerWindowSource.euler_word.MAX_DIMENSION]
  have mixLen : cert.mix.val.length = rectangular.val := by simpa using mixLength
  have fittedLen : cert.fitted.val.length = square.val := by simpa using fitLength
  have invLen : cert.inverse.val.length = square.val := by simpa using inverseLength
  have ⟨positive, ordered⟩ := checked_degree_table
    (show grouped.check_group_shape_loop cert.degrees cert.degrees.len 0#usize 0#u64 = ok (.Ok ())
      from orderedRun)
  refine ⟨?_, ?_, ?_, ?_, le_of_not_gt precision, le_of_not_gt order, ?_, ?_, ?_, positive, ordered⟩
  · exact Nat.pos_of_ne_zero (fun h => degreePos (UScalar.eq_of_val_eq h))
  · exact Nat.pos_of_ne_zero (fun h => nodePos (UScalar.eq_of_val_eq h))
  · simpa only [maxDegrees, Slice.len_val] using
      (show (cert.degrees.len : Usize).val ≤ MAX_ANCHOR_DEGREES.val from le_of_not_gt degrees)
  · have bound : (cert.nodes.len : Usize).val ≤ twice.val := le_of_not_gt nodes
    simpa [twiceValue, Slice.len_val] using bound
  · simpa only [rectValue, widthValue, Slice.len_val] using mixLen
  · simpa only [sqValue, widthValue, Slice.len_val, pow_two] using fittedLen
  · simpa only [sqValue, widthValue, Slice.len_val, pow_two] using invLen

/-- Success in the squared route records the radius used in both checks. -/
def SquaredAnchorChecks (gamma : Fraction) (cert : anchors.AnchorCertificate) : Prop :=
  ∃ squared, fractionValid squared ∧ fractionValue squared = ratioValue cert.radius ^ 2 ∧
    anchors.check_facets gamma squared cert = ok (.Ok ()) ∧
    anchors.check_displacements squared cert = ok (.Ok ())

/-- One of the native checks for the fitted columns and masses succeeded. -/
inductive AnchorChecks (gamma : Fraction) (cert : anchors.AnchorCertificate) : Prop
  | exact (fit : anchors.check_zero_error cert = ok (.Ok ()))
      (mass : anchors.check_fitted_masses gamma cert = ok (.Ok ()))
  | linear (one : cert.degrees.val.length = 1) (radius : Fraction)
      (valid : fractionValid radius) (value : fractionValue radius = ratioValue cert.radius)
      (facets : anchors.check_linear_facets gamma radius cert = ok (.Ok ()))
      (displacements : anchors.check_linear_displacements radius cert = ok (.Ok ()))
  | squared (stages : SquaredAnchorChecks gamma cert)

/-- All three routes check the same support, mixing matrix and fitted inverse. -/
structure AnchorStages (gamma span : Fraction) (cert : anchors.AnchorCertificate) : Prop where
  radius_pos : 0 < ratioValue cert.radius
  support : anchors.check_support span cert = ok (.Ok ())
  mixing : anchors.check_mixing cert = ok (.Ok ())
  inverse : anchors.check_inverse cert = ok (.Ok ())
  checks : AnchorChecks gamma cert

private theorem check_support_and_mixing_stages {span : Fraction} {cert : anchors.AnchorCertificate}
    (run : anchors.check_anchor_support_and_mixing span cert = ok (.Ok ())) :
    anchors.check_support span cert = ok (.Ok ()) ∧ anchors.check_mixing cert = ok (.Ok ()) := by
  unfold anchors.check_anchor_support_and_mixing at run
  obtain ⟨⟨⟩, support, run⟩ := passed_stage run (fun _ => rfl)
  exact ⟨support, run⟩

private theorem passed_inverse {cert : anchors.AnchorCertificate} {squareFits : Bool}
    {next : Result (Checked Unit)}
    (run : (do
      let inverse ← anchors.check_inverse cert
      match inverse with
      | .Ok _ => next
      | .Err error =>
        let error ← anchors.radius_refusal squareFits error
        ok (.Err error)) = ok (.Ok ())) :
    anchors.check_inverse cert = ok (.Ok ()) ∧ next = ok (.Ok ()) := by
  obtain ⟨checked | _, inverseRun, run⟩ := bind_ok_iff.mp run
  · cases checked
    exact ⟨inverseRun, run⟩
  · obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
    cases run

private theorem geometry_probe_spec {gamma radius : Fraction} {cert : anchors.AnchorCertificate}
    (valid : fractionValid radius) (value : fractionValue radius = ratioValue cert.radius)
    (run : anchors.check_geometry_probe gamma radius cert = ok true) : AnchorChecks gamma cert := by
  let linear : Result Bool :=
    if cert.degrees.len = 1#usize then do
      let facets ← anchors.check_linear_facets gamma radius cert
      match facets with
      | .Ok _ =>
        let displacements ← anchors.check_linear_displacements radius cert
        match displacements with
        | .Ok _ => ok true
        | .Err _ => ok false
      | .Err _ => ok false
    else ok false
  have fromLinear (checked : linear = ok true) : AnchorChecks gamma cert := by
    by_cases one : cert.degrees.len = 1#usize
    · simp only [linear, if_pos one] at checked
      obtain ⟨facets | _, facetRun, checked⟩ := bind_ok_iff.mp checked
      · cases facets
        obtain ⟨displaced | _, displaceRun, checked⟩ := bind_ok_iff.mp checked
        · have count : cert.degrees.val.length = 1 := by
            change cert.degrees.len.val = (1#usize : Usize).val
            exact congrArg UScalar.val one
          exact .linear count radius valid value facetRun (by cases displaced; exact displaceRun)
        · cases checked
      · cases checked
    · simp only [linear, if_neg one, Result.ok.injEq, Bool.false_eq_true] at checked
  unfold anchors.check_geometry_probe at run
  obtain ⟨fit | _, fitRun, run⟩ := bind_ok_iff.mp run
  · cases fit
    obtain ⟨mass | _, massRun, run⟩ := bind_ok_iff.mp run
    · exact .exact fitRun (by cases mass; exact massRun)
    · exact fromLinear run
  · exact fromLinear run

private theorem squared_geometry_spec {gamma radius : Fraction} {cert : anchors.AnchorCertificate}
    (valid : fractionValid radius) (value : fractionValue radius = ratioValue cert.radius)
    (run : anchors.check_squared_geometry gamma radius cert = ok (.Ok ())) :
    SquaredAnchorChecks gamma cert := by
  unfold anchors.check_squared_geometry at run
  obtain ⟨_ | squared, squareRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨⟨⟩, facetsRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨squareValid, squareValue⟩ := mul_spec valid valid squareRun
  exact ⟨squared, squareValid, by rw [squareValue, value, pow_two], facetsRun, run⟩

/-- A successful native replay exposes the stages that established its law. -/
theorem anchor_stages_of_check {gamma span : Fraction} {cert : anchors.AnchorCertificate}
    (run : anchors.check_anchors gamma span cert = ok (.Ok ())) :
    AnchorStages gamma span cert := by
  unfold anchors.check_anchors at run
  obtain ⟨⟨⟩, _, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨_ | radius, radiusRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨notZero, run⟩ := passed_guard run
  obtain ⟨squareFits, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨checked | error, dataRun, run⟩ := bind_ok_iff.mp run
  swap
  · obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
    cases run
  cases checked
  obtain ⟨supportRun, mixRun⟩ := check_support_and_mixing_stages dataRun
  have ⟨valid, radiusValue⟩ := new_spec radiusRun
  have zeroFalse : zero = false := by
    cases zero
    · rfl
    · exact (notZero rfl).elim
  rw [zeroFalse] at zeroRun
  have positive := fractionValue_pos_of_is_zero_false valid zeroRun
  cases squareFits
  · simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨geometry, geometryRun, run⟩ := bind_ok_iff.mp run
    cases geometry
    · cases run
    · exact ⟨radiusValue ▸ positive, supportRun, mixRun, (passed_inverse run).1,
        geometry_probe_spec valid radiusValue geometryRun⟩
  · simp only [if_true] at run
    obtain ⟨inverseRun, run⟩ := passed_inverse run
    refine ⟨radiusValue ▸ positive, supportRun, mixRun, inverseRun, ?_⟩
    obtain ⟨squared | _, squaredRun, run⟩ := bind_ok_iff.mp run
    · cases squared
      exact .squared (squared_geometry_spec valid radiusValue squaredRun)
    · obtain ⟨geometry, geometryRun, run⟩ := bind_ok_iff.mp run
      cases geometry
      · cases run
      · exact geometry_probe_spec valid radiusValue geometryRun

/-- The native table has distinct nodes and a common physical support bound. -/
structure AnchorSupport (cert : anchors.AnchorCertificate) (span : Fraction) : Prop where
  ordered : StrictMono (fun j : Fin cert.nodes.val.length => ratioAt cert.nodes j.val)
  positive : ∀ j : Fin cert.nodes.val.length, 0 < ratioAt cert.nodes j.val
  upper : ∀ j : Fin cert.nodes.val.length, ratioAt cert.nodes j.val ≤ 1
  deadline : ∀ j : Fin cert.nodes.val.length,
    Real.exp (-(fractionValue span : ℝ)) ≤ (ratioAt cert.nodes j.val : ℝ)

/-- The table used in the mathematical certificate has the same rational nodes. -/
def AnchorSupport.table {cert : anchors.AnchorCertificate} {span : Fraction}
    (h : AnchorSupport cert span) : Max.BackwardEulerMomentAnchors.NodeTable cert.nodes.val.length 0 where
  node j := ratioAt cert.nodes j.val
  ordered := h.ordered
  base_nonneg := le_rfl
  support j := ⟨(h.positive j).le, h.upper j⟩

private theorem accepted_guard {S : Type} {b : Bool} {good : Result (ControlFlow S (Checked Unit))}
    {flow : ControlFlow S (Checked Unit)} (passes : accepted succeeded flow)
    (run : (if b then good else ok (done (.Err .InvalidCertificate))) = ok flow) :
    b = true ∧ good = ok flow := by
  refine passed_test ?_ run
  intro reject
  cases reject
  exact passes.elim

private theorem check_support_loop_spec {nodes : Slice Ratio} {cutoff one previous : Fraction}
    (cutoffValid : fractionValid cutoff) (oneValid : fractionValid one) (oneValue : fractionValue one = 1)
    (previousValid : fractionValid previous)
    (run : anchors.check_support_nodes_loop cutoff nodes one previous 0#usize = ok (.Ok ())) :
    (∀ j < nodes.val.length, 0 < ratioAt nodes j ∧ ratioAt nodes j ≤ 1 ∧
      fractionValue cutoff ≤ ratioAt nodes j) ∧
    (∀ j < nodes.val.length, ∀ i < j, ratioAt nodes i < ratioAt nodes j) := by
  unfold anchors.check_support_nodes_loop at run
  let good (j : ℕ) := 0 < ratioAt nodes j ∧ ratioAt nodes j ≤ 1 ∧
    fractionValue cutoff ≤ ratioAt nodes j
  let inv (q : Fraction × Usize) := fractionValid q.1 ∧
    (∀ j < q.2.val, good j ∧ ratioAt nodes j ≤ fractionValue q.1) ∧
    (∀ j < q.2.val, ∀ i < j, ratioAt nodes i < ratioAt nodes j)
  let post (_ : Checked Unit) := (∀ j < nodes.val.length, good j) ∧
    (∀ j < nodes.val.length, ∀ i < j, ratioAt nodes i < ratioAt nodes j)
  change post (.Ok ())
  refine loop_scan _ (fun q => q.2.val) nodes.val.length inv succeeded post (fun _ => .Ok ())
    ?_ ?_ ?_ (by simp) (by simp [inv, previousValid]) run trivial
  · rintro ⟨prior, k⟩ flow inside ih step passes
    have inSlice := (below_slice nodes k).mpr inside
    simp only [anchors.check_support_nodes_loop.body, if_pos inSlice] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | value, valueRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨ordered, orderedRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨yes, step⟩ := accepted_guard passes step
    obtain ⟨leOne, leOneRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨leOneTrue, step⟩ := accepted_guard passes step
    obtain ⟨inSupport, inSupportRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨inSupportTrue, step⟩ := accepted_guard passes step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨valid, valueEq⟩ := new_spec valueRun
    have atSlot := valueEq.trans (ratioAt_read read).symm
    have strict := (lt_spec ih.1 valid orderedRun).mp yes
    have positive := (fractionValue_nonneg prior).trans_lt strict
    have upper := (le_spec valid oneValid leOneRun).mp leOneTrue
    have lower := (le_spec cutoffValid valid inSupportRun).mp inSupportTrue
    have advance := next_value inc
    have current : good k.val := by
      simpa only [good, atSlot, oneValue] using And.intro positive (And.intro upper lower)
    refine ⟨_, rfl, advance, valid, ?_, ?_⟩
    · intro j hj
      change j < next.val at hj
      by_cases earlier : j < k.val
      · exact ⟨(ih.2.1 j earlier).1, (ih.2.1 j earlier).2.trans strict.le⟩
      · have eq : j = k.val := by omega
        exact ⟨eq ▸ current, by rw [eq, ← atSlot]⟩
    · intro j hj i hi
      change j < next.val at hj
      by_cases earlier : j < k.val
      · exact ih.2.2 j earlier i hi
      · have eq : j = k.val := by omega
        have bound := (ih.2.1 i (eq ▸ hi)).2.trans_lt strict
        simpa only [eq, atSlot] using bound
  · rintro ⟨prior, k⟩ last
    have outside := (below_slice nodes k).not.mpr (Nat.not_lt.mpr last)
    simp only [anchors.check_support_nodes_loop.body, if_neg outside]
  · rintro ⟨prior, k⟩ last ih
    exact ⟨fun j hj => (ih.2.1 j (last ▸ hj)).1, fun j hj i hi => ih.2.2 j (last ▸ hj) i hi⟩

private theorem check_support_stages {span : Fraction} {cert : anchors.AnchorCertificate}
    (spanValid : fractionValid span) (run : anchors.check_support span cert = ok (.Ok ())) :
    ∃ lower, taylor_lower span cert.taylor_order = ok (some lower) ∧
      (∀ j < cert.nodes.val.length, 0 < ratioAt cert.nodes j ∧ ratioAt cert.nodes j ≤ 1 ∧
        1 ≤ ratioAt cert.nodes j * fractionValue lower) ∧
      (∀ j < cert.nodes.val.length, ∀ i < j, ratioAt cert.nodes i < ratioAt cert.nodes j) := by
  unfold anchors.check_support at run
  obtain ⟨_ | lower, taylorRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨dividend, dividendRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | cutoff, cutoffRun, run⟩ := bind_ok_iff.mp run
  · cases run
  unfold anchors.check_support_nodes at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨previous, previousRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨lowerValid, lowerPositive, _⟩ := taylor_lower_spec spanValid taylorRun
  have positive : 0 < fractionValue lower := by exact_mod_cast lowerPositive
  obtain ⟨dividendValid, dividendValue⟩ := whole_spec dividendRun
  have dividendEq : fractionValue dividend = 1 := by simpa using dividendValue
  obtain ⟨oneValid, oneValue⟩ := whole_spec oneRun
  have oneEq : fractionValue one = 1 := by simpa using oneValue
  obtain ⟨previousValid, _⟩ := whole_spec previousRun
  obtain ⟨cutoffValid, cutoffValue⟩ := div_spec dividendValid lowerValid cutoffRun
  obtain ⟨each, ordered⟩ := check_support_loop_spec cutoffValid oneValid oneEq previousValid run
  refine ⟨lower, taylorRun, ?_, ordered⟩
  intro j hj
  obtain ⟨nodePositive, upper, bound⟩ := each j hj
  refine ⟨nodePositive, upper, (div_le_iff₀ positive).mp ?_⟩
  simpa only [cutoffValue, dividendEq] using bound

/-- Every replayed node meets the exact truncated support test. -/
theorem check_support_taylor {span : Fraction} {cert : anchors.AnchorCertificate}
    (spanValid : fractionValid span) (run : anchors.check_support span cert = ok (.Ok ()))
    (j : Fin cert.nodes.val.length) :
    1 ≤ (ratioAt cert.nodes j.val : ℝ) * taylorLower cert.taylor_order.val (fractionValue span) := by
  obtain ⟨lower, taylorRun, each, _⟩ := check_support_stages spanValid run
  rw [← (taylor_lower_value spanValid taylorRun).2]
  exact_mod_cast (each j.val j.isLt).2.2

theorem check_support_spec {span : Fraction} {cert : anchors.AnchorCertificate}
    (spanValid : fractionValid span) (run : anchors.check_support span cert = ok (.Ok ())) :
    AnchorSupport cert span := by
  obtain ⟨lower, taylorRun, each, ordered⟩ := check_support_stages spanValid run
  obtain ⟨_, _, taylorBound⟩ := taylor_lower_spec spanValid taylorRun
  refine ⟨fun i j lt => ordered j.val j.isLt i.val lt, fun j => (each j.val j.isLt).1,
    fun j => (each j.val j.isLt).2.1, ?_⟩
  intro j
  obtain ⟨positive, _, product⟩ := each j.val j.isLt
  have nonneg : 0 ≤ (ratioAt cert.nodes j.val : ℝ) := by exact_mod_cast positive.le
  have productLower : (1 : ℝ) ≤ (ratioAt cert.nodes j.val : ℝ) * (fractionValue lower : ℝ) := by
    exact_mod_cast product
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact productLower.trans (mul_le_mul_of_nonneg_left taylorBound nonneg)

/-- info: 'Max.BackwardEulerAnchorCapture.check_anchor_shape_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_anchor_shape_spec

/-- info: 'Max.BackwardEulerAnchorCapture.anchor_stages_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchor_stages_of_check

/-- info: 'Max.BackwardEulerAnchorCapture.check_support_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_support_spec

end Max.BackwardEulerAnchorCapture
