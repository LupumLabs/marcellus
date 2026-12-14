import Max.BackwardEuler.BackwardEulerStretch
import Max.BackwardEuler.BackwardEulerAnchorSoundness

/-! # Singleton obstruction for the captured least-significant-bit replay -/

namespace Max.BackwardEulerStretch

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerAnchorCapture
open Max.BackwardEulerAnchorChecks
open Max.BackwardEulerAnchorSoundness
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowGrouped (below_slice next_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false

private theorem native_power_den_dvd {x lo hi : Fraction} {d : U64} {p : U32}
    (valid : fractionValid x) (run : power_bounds x d p = ok (some (lo, hi)))
    (single : fractionValue lo = fractionValue hi) :
    (fractionValue x).den ^ d.val ∣ 2 ^ p.val := by
  obtain ⟨_, _, lower, upper⟩ := power_bounds_spec valid run
  have value : fractionValue x ^ d.val = fractionValue lo :=
    le_antisymm (upper.trans_eq single.symm) lower
  rw [← Rat.den_pow, value]
  by_cases large : MAX_ANCHOR_PRECISION < p
  · simp [power_bounds, large] at run
  simp only [power_bounds, if_neg large, Fraction.as_ratio, bind_tc_ok] at run
  by_cases outside : x.denominator < x.numerator
  · simp only [if_pos outside] at run
    cases run
  have precision : p.val ≤ 63 := by
    simpa [UScalar.le_equiv, MAX_ANCHOR_PRECISION] using le_of_not_gt large
  have shiftBound : p.val < 128 := by omega
  obtain ⟨grid, shift, gridShift, _⟩ := spec_imp_exists (U128.ShiftLeft_spec (1#u128) p shiftBound)
  have fits : 2 ^ p.val < U128.size := by
    rw [U128.size, U128.numBits, UScalarTy.U128_numBits_eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) shiftBound
  have gridValue : grid.val = 2 ^ p.val := by
    simpa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits] using gridShift
  simp only [if_neg outside, shift, bind_tc_ok, lift] at run
  cases scaling : U128.checked_mul x.numerator grid with
  | none => simp [scaling] at run
  | some scaled =>
    simp only [scaling] at run
    obtain ⟨_ | baseHi, _, run⟩ := bind_ok_iff.mp run
    · cases run
    obtain ⟨baseLo, _, run⟩ := bind_ok_iff.mp run
    obtain ⟨_ | power, _, run⟩ := bind_ok_iff.mp run
    · cases run
    obtain ⟨_ | lower, lowerRun, run⟩ := bind_ok_iff.mp run
    · cases run
    obtain ⟨_ | upper, _, run⟩ := bind_ok_iff.mp run
    · cases run
    cases run
    rw [(new_spec lowerRun).2, ← gridValue]
    change (((power.lower.val : ℚ) / grid.val).den ∣ grid.val)
    exact Int.natCast_dvd_natCast.mp (by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using
        Rat.den_dvd (power.lower.val : ℤ) (grid.val : ℤ))

private def nativeWidth (bounds : Bounds) (j : ℕ) : ℚ :=
  fractionValue (boundsAt bounds j).2 - fractionValue (boundsAt bounds j).1

private theorem check_zero_column_widths {c : anchors.AnchorCertificate}
    {i : Usize} {d : ℕ} {bounds : Bounds} (nodes : nodeEnclosures c d bounds)
    (run : anchors.check_zero_coordinate_error c i bounds = ok (.Ok ())) :
    ∀ j < width c, ∑ k : Fin (nodeCount c), mixAt c k.val j * nativeWidth bounds k.val = 0 := by
  have validNodes : arrayPrefix bounds (nodeCount c) (fun _ p => fractionValid p.1 ∧ fractionValid p.2) := by
    intro k inside
    obtain ⟨p, slot, lo, hi, _⟩ := nodes k inside
    exact ⟨p, slot, lo, hi⟩
  unfold anchors.check_zero_coordinate_error at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  unfold anchors.check_zero_coordinate_error_loop at run
  have hw := width_value widthRun
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro anchor flow inside step passed
    have slotInside : anchor < w := show anchor.val < w.val from hw ▸ inside
    simp only [anchors.check_zero_coordinate_error_loop.body, if_pos slotInside] at step
    anchor_ok step pair mixedRun passed
    obtain ⟨lower, upper⟩ := pair
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    anchor_some step fitted fitRun passed
    obtain ⟨_, unsignedLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, sameLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨_, unsignedHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, sameHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨vl, vh, loSum, hiSum⟩ := mixed_bounds_values validNodes mixedRun
    have lowerEq := (signed_same_spec sameLo).trans (signed_from_unsigned_spec vl unsignedLo).2
    have upperEq := (signed_same_spec sameHi).trans (signed_from_unsigned_spec vh unsignedHi).2
    refine ⟨next, rfl, next_value inc, ?_⟩
    simp only [nativeWidth, mul_sub, Finset.sum_sub_distrib, ← hiSum, ← loSum,
      ← lowerEq, ← upperEq, sub_self]
  · intro anchor outside
    have stop : ¬ anchor < w := show ¬ anchor.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_zero_coordinate_error_loop.body, if_neg stop]

private theorem check_zero_coordinate_grid {c : anchors.AnchorCertificate} {i : Usize}
    (used : ∀ k : Fin (nodeCount c), 0 < ∑ j : Fin (width c), mixAt c k.val j.val)
    (run : anchors.check_zero_coordinate c i = ok (.Ok ())) :
    ∀ k : Fin (nodeCount c), (node c k).den ^ degreeAt c i.val ∣ 2 ^ c.precision.val := by
  unfold anchors.check_zero_coordinate at run
  obtain ⟨d, read, run⟩ := bind_ok_iff.mp run
  obtain ⟨bounds | _, boundsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  have nodes := node_bounds_spec boundsRun
  have nonnegWidth (k : Fin (nodeCount c)) : 0 ≤ nativeWidth bounds k.val := by
    obtain ⟨pair, slot, _, _, lo, hi⟩ := nodes k.val k.isLt
    simpa only [nativeWidth, boundsAt, slot, Option.getD_some] using sub_nonneg.mpr (lo.trans hi)
  intro k
  obtain ⟨j, _, pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => mixAt_nonneg c k.val j.val)).mp (used k)
  have widths := check_zero_column_widths nodes run j.val j.isLt
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (mixAt_nonneg c k.val j.val) (nonnegWidth k))).mp widths k (Finset.mem_univ _)
  have collapsed := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')
  obtain ⟨pair, slot, raw, x, readNode, newRun, powerRun⟩ :=
    node_bounds_run_spec boundsRun k.val k.isLt
  obtain ⟨valid, value⟩ := new_spec newRun
  have nodeEq : fractionValue x = node c k := by
    simpa only [node, nodeAt, Max.BackwardEulerWindowGrouped.ratioAt, readNode, Option.map_some,
      Option.getD_some] using value
  have single : fractionValue pair.1 = fractionValue pair.2 := by
    simpa only [nativeWidth, boundsAt, slot, Option.getD_some] using collapsed.symm
  simpa only [nodeEq, degreeAt_read read] using native_power_den_dvd valid powerRun single

/-- Zero error in the actual checker forces a dyadic denominator at every
used physical power, independently of the mathematical powering model. -/
theorem native_zero_error_grid {c : anchors.AnchorCertificate}
    (mixing : anchors.check_mixing c = ok (.Ok ()))
    (run : anchors.check_zero_error c = ok (.Ok ())) :
    ∀ i < degreeCount c, ∀ k : Fin (nodeCount c),
      (node c k).den ^ degreeAt c i ∣ 2 ^ c.precision.val := by
  have used := (check_mixing_spec mixing).2.2
  unfold anchors.check_zero_error anchors.check_zero_error_loop at run
  refine scan_all _ (degreeCount c) _ ?_ ?_ run
  · intro coordinate flow inside step passed
    simp only [anchors.check_zero_error_loop.body,
      if_pos ((below_slice c.degrees coordinate).mpr inside)] at step
    anchor_ok step checked exactRun passed
    cases checked
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    exact ⟨next, rfl, next_value inc, check_zero_coordinate_grid used exactRun⟩
  · intro coordinate outside
    simp only [anchors.check_zero_error_loop.body,
      if_neg ((below_slice c.degrees coordinate).not.mpr (Nat.not_lt.mpr outside))]

/-- Native admission and a successful zero-error check with the stretched
cubic moment rows imply the full singleton precision floor. -/
theorem native_precision_le_of_zero_error {q : ℕ} {c : anchors.AnchorCertificate}
    {gamma span : Fraction} (gammaValid : fractionValid gamma) (spanValid : fractionValid span)
    (shape : anchors.check_anchor_shape c = ok (.Ok ()))
    (accepted : anchors.check_anchors gamma span c = ok (.Ok ()))
    (exactRun : anchors.check_zero_error c = ok (.Ok ()))
    (three : 3 ≤ degreeCount c) (d1 : degreeAt c 0 = 2 ^ q)
    (d2 : degreeAt c 1 = 2 ^ q * 2) (d3 : degreeAt c 2 = 2 ^ q * 3)
    (scale : fractionValue gamma = 7 / (11 * (2 : ℚ) ^ q)) :
    (q + 1) * (2 ^ q * 3) ≤ c.precision.val := by
  have checked := check_anchors_spec gammaValid spanValid shape accepted
  let t := checked.support.table
  let w := (decoded c).mass t (degree c) (Max.BackwardEulerAnchorChecks.target gamma c)
  have moment (i : Fin (degreeCount c)) (j : Fin 3) (eq : degreeAt c i.val = degrees q j) :
      (∑ k, w k * (t.node k ^ (2 ^ q)) ^ (j.val + 1)) = target j := by
    have h : degrees q j = 2 ^ q * (j.val + 1) := by fin_cases j <;> simp [degrees]
    rw [target_eq_euler q j]
    simpa only [w, Max.BackwardEulerAnchorChecks.target, degree, eq, scale, h, pow_mul] using
      checked.exactLaw.moments i
  have mass (k : Fin (nodeCount c)) : 0 ≤ w k := (checked.exactLaw.mass_pos k).le
  have m1 := moment ⟨0, by omega⟩ 0 (by simpa [degrees] using d1)
  have m2 := moment ⟨1, by omega⟩ 1 (by simpa [degrees] using d2)
  have m3 := moment ⟨2, by omega⟩ 2 (by simpa [degrees] using d3)
  obtain ⟨k, lt, large⟩ := exists_nonunit_large_of_moments (t := t) (q := q) mass
    (by simpa [target] using m1) (by simpa [target] using m2) (by simpa [target] using m3)
  have grid := native_zero_error_grid (anchor_stages_of_check accepted).mixing exactRun 2 (by omega) k
  rw [d3] at grid
  change (t.node k).den ^ (2 ^ q * 3) ∣ 2 ^ c.precision.val at grid
  obtain ⟨h, _, den⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((dvd_pow_self (t.node k).den (by positivity : 2 ^ q * 3 ≠ 0)).trans grid)
  have fits : h * (2 ^ q * 3) ≤ c.precision.val := by
    rwa [den, ← pow_mul, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at grid
  exact precision_le_of_large_grid_node (t.node_nonneg k) lt large ⟨h, den, fits⟩

/-- At `q ≥ 3`, a record accepted under the native cap cannot pass the
zero-error check. It can still pass the squared geometry check. -/
theorem native_no_zero_error_at_cap {q : ℕ} {c : anchors.AnchorCertificate}
    {gamma span : Fraction} (gammaValid : fractionValid gamma) (spanValid : fractionValid span)
    (shape : anchors.check_anchor_shape c = ok (.Ok ()))
    (accepted : anchors.check_anchors gamma span c = ok (.Ok ()))
    (three : 3 ≤ degreeCount c) (d1 : degreeAt c 0 = 2 ^ q)
    (d2 : degreeAt c 1 = 2 ^ q * 2) (d3 : degreeAt c 2 = 2 ^ q * 3)
    (scale : fractionValue gamma = 7 / (11 * (2 : ℚ) ^ q)) (stretch : 3 ≤ q) :
    anchors.check_zero_error c ≠ ok (.Ok ()) := by
  intro exactRun
  have cap : c.precision.val ≤ 63 := by
    simpa [UScalar.le_equiv, MAX_ANCHOR_PRECISION] using (check_anchor_shape_spec shape).precision_bound
  exact (precision_floor_exceeds_cap stretch).not_ge
    ((native_precision_le_of_zero_error gammaValid spanValid shape accepted exactRun three d1 d2 d3 scale).trans cap)

-- These enclosure algorithms round in different orders.
#guard match power_bounds (⟨5#u128, 8#u128⟩ : Fraction) 6#u64 3#u32 with
  | .ok (some (lower, upper)) =>
    lower.numerator == 0#u128 && lower.denominator == 1#u128 &&
      upper.numerator == 1#u128 && upper.denominator == 8#u128
  | _ => false

#guard
  let box := Max.BackwardEulerMomentEnclosure.power 3 (5 / 8 : ℚ)
    (by norm_num) (by norm_num) 6
  decide (box.lower = 0 ∧ box.upper = 1 / 4)

-- Individual nonunit boxes can still be singleton at the first excluded stretch.
#guard match power_bounds (⟨3#u128, 4#u128⟩ : Fraction) 24#u64 63#u32 with
  | .ok (some (lower, upper)) =>
    lower.numerator == 282429536481#u128 && lower.denominator == 281474976710656#u128 &&
      upper.numerator == lower.numerator && upper.denominator == lower.denominator
  | _ => false

/-- info: 'Max.BackwardEulerStretch.native_zero_error_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_zero_error_grid

/-- info: 'Max.BackwardEulerStretch.native_precision_le_of_zero_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_precision_le_of_zero_error

/-- info: 'Max.BackwardEulerStretch.native_no_zero_error_at_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_no_zero_error_at_cap

end Max.BackwardEulerStretch
