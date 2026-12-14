import Navier.XPatchPressureScanCapture.Funs
import Navier.XPatchPressureScanCapture.RealIntervals
import Navier.Stokes3DyadicProductCapture.WordOrder
import Navier.XPatchPressureStencilCapture.Integer

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureScanCapture
open cartesian.grid3 (Axis3)
open cartesian.stokes3.certificate.dyadic (Enclosure)
open cartesian.stokes3.certificate.patch_pressure
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierStokes3DyadicShiftCapture
  (NormalizedWord value shift_enclosure_spec value_of_shift shift_preserves_normalization)
open NavierStokes3DyadicProductCapture
  (NormalizedEndpoints Contains min_returns max_returns multiply_enclosure_outward)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private abbrev FixedDyadic := cartesian.stokes3.certificate.dyadic.Dyadic

private theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let returned ← call; next returned) = ok out) :
    ∃ returned, call = ok returned ∧ next returned = ok out := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok returned => exact ⟨returned, rfl, actual⟩

private theorem word_exact (integer : Int) (out : I128)
    (actual : IScalar.tryMk .I128 integer = ok out) : out.val = integer := by
  have property := IScalar.tryMk_eq .I128 integer
  rw [actual] at property
  exact property.1

private theorem abs_sound (x out : FixedDyadic) (normal : NormalizedWord x.mantissa x.exponent)
    (actual : cartesian.stokes3.certificate.dyadic.Dyadic.absolute x = ok out) :
    NormalizedWord out.mantissa out.exponent ∧ value out = |value x| := by
  unfold cartesian.stokes3.certificate.dyadic.Dyadic.absolute at actual
  obtain ⟨mantissa, called, tail⟩ :=
    bind_ok (NavierXPatchPressureScanCapture.core.num.I128.abs x.mantissa) _ _ actual
  have same := Result.ok.inj tail
  subst out
  change IScalar.tryMk .I128 (Int.ofNat x.mantissa.val.natAbs) = ok mantissa at called
  have mantissaExact := word_exact _ _ called
  have magnitude : mantissa.val.natAbs = x.mantissa.val.natAbs := by rw [mantissaExact]; rfl
  have zero : mantissa.val = 0 ↔ x.mantissa.val = 0 := by omega
  constructor
  · change NormalizedWord mantissa x.exponent
    simpa only [NormalizedWord, magnitude, zero] using normal
  · have castExact : (mantissa.val : ℚ) = |(x.mantissa.val : ℚ)| := by
      have absExact : Int.ofNat x.mantissa.val.natAbs = |x.mantissa.val| := Int.natCast_natAbs _
      rw [mantissaExact, absExact, Int.cast_abs]
    change (mantissa.val : ℚ) * (2 : ℚ) ^ x.exponent.val =
      |(x.mantissa.val : ℚ) * (2 : ℚ) ^ x.exponent.val|
    rw [castExact, abs_mul, abs_of_pos (zpow_pos (by decide : (0 : ℚ) < 2) x.exponent.val)]

private theorem magnitude_sound (x : Enclosure) (out : FixedDyadic) (normal : NormalizedEndpoints x)
    (actual : Enclosure.magnitude_upper x = ok out) :
    NormalizedWord out.mantissa out.exponent ∧ value out = max |value x.lo| |value x.hi| := by
  unfold Enclosure.magnitude_upper at actual
  obtain ⟨a, first, tail⟩ := bind_ok (cartesian.stokes3.certificate.dyadic.Dyadic.absolute x.lo) _ _ actual
  obtain ⟨b, second, compared⟩ := bind_ok (cartesian.stokes3.certificate.dyadic.Dyadic.absolute x.hi) _ _ tail
  obtain ⟨na, va⟩ := abs_sound _ _ normal.1 first
  obtain ⟨nb, vb⟩ := abs_sound _ _ normal.2 second
  obtain ⟨d, dCall, nd, vd⟩ := max_returns a b na nb
  have same : d = out := Result.ok.inj (dCall.symm.trans compared)
  subst d
  exact ⟨nd, by rw [vd, va, vb]⟩

/-- The emitted square increment uses the greater absolute endpoint. -/
theorem add_square_upper {sum x out : Enclosure} {total z : ℝ}
    (prior : SumUpper sum total) (xr : RepresentsReal x z)
    (actual : add_square sum x = ok (.Ok out)) :
    SumUpper out (total + z ^ 2) := by
  unfold add_square at actual
  obtain ⟨magnitude, magnitudeCall, tail⟩ :=
    bind_ok (Enclosure.magnitude_upper x) _ _ actual
  let point : Enclosure := ⟨magnitude, magnitude⟩
  have pointCall : Enclosure.point magnitude = ok point := rfl
  simp only [pointCall, bind_tc_ok] at tail
  obtain ⟨status, squareCall, tail⟩ := bind_ok (Enclosure.multiply point point) _ _ tail
  cases status with
  | Err reason => cases tail
  | Ok square =>
    obtain ⟨normal, exactMagnitude⟩ := magnitude_sound x magnitude xr.1 magnitudeCall
    have pn : NormalizedEndpoints point := ⟨normal, normal⟩
    have pc : Contains point (value magnitude) := ⟨le_rfl, le_rfl⟩
    obtain ⟨sn, sc⟩ := multiply_enclosure_outward pn pn pc pc squareCall
    have lo : |value x.lo| ≤ value magnitude := by rw [exactMagnitude]; exact le_max_left _ _
    have hi : |value x.hi| ≤ value magnitude := by rw [exactMagnitude]; exact le_max_right _ _
    have alo : |(value x.lo : ℝ)| ≤ (value magnitude : ℝ) := by exact_mod_cast lo
    have ahi : |(value x.hi : ℝ)| ≤ (value magnitude : ℝ) := by exact_mod_cast hi
    have absBound : |z| ≤ (value magnitude : ℝ) :=
      abs_le.mpr ⟨(neg_le_neg alo).trans ((neg_abs_le _).trans xr.2.1),
        xr.2.2.trans ((le_abs_self _).trans ahi)⟩
    have p2 : z ^ 2 ≤ (value magnitude : ℝ) ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) absBound 2
    have squareUpper : z ^ 2 ≤ (value square.hi : ℝ) := by
      have ceiling := (contains_cast sc).2
      simp only [Rat.cast_mul] at ceiling
      exact p2.trans (by simpa only [pow_two] using ceiling)
    exact sum_upper prior ⟨sn, le_trans sc.1 sc.2, squareUpper⟩ tail

private theorem hull_exact (x y : Enclosure) (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) :
    ∃ out, Enclosure.hull x y = ok out ∧ NormalizedEndpoints out ∧
      value out.lo = min (value x.lo) (value y.lo) ∧
      value out.hi = max (value x.hi) (value y.hi) := by
  obtain ⟨lo, lc, ln, lv⟩ := min_returns x.lo y.lo xn.1 yn.1
  obtain ⟨hi, hc, hn, hv⟩ := max_returns x.hi y.hi xn.2 yn.2
  change core.cmp.Ord.min.trait_default cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd
    x.lo y.lo = ok lo at lc
  change NavierXPatchPressureScanCapture.core.cmp.Ord.max.default
    cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd x.hi y.hi = ok hi at hc
  refine ⟨⟨lo, hi⟩, ?_, ⟨ln, hn⟩, lv, hv⟩
  unfold Enclosure.hull
  rw [lc, bind_tc_ok, hc, bind_tc_ok]

private theorem widen_small (word : I64) :
    (core.convert.num.FromI128I64.from word).val.natAbs < 2 ^ 120 := by
  rw [core.convert.num.FromI128I64.from_val_eq]
  scalar_tac

theorem table_weight_exact (row : PatchWeight3) (axis : Axis3) (cell : Usize) (out : Enclosure)
    (actual : table_weight row axis cell = ok (.Ok out)) :
    NormalizedEndpoints out ∧ value out.lo = (row.lower.val : ℚ) / 2 ^ 48 ∧
      value out.hi = (row.upper.val : ℚ) / 2 ^ 48 := by
  let low := core.convert.num.FromI128I64.from row.lower
  let high := core.convert.num.FromI128I64.from row.upper
  have lowVal : low.val = row.lower.val := core.convert.num.FromI128I64.from_val_eq _
  have highVal : high.val = row.upper.val := core.convert.num.FromI128I64.from_val_eq _
  unfold table_weight at actual
  simp only [PatchWeight3.lower_q48, PatchWeight3.upper_q48, bind_tc_ok] at actual
  by_cases swapped : row.upper < row.lower
  · simp [swapped] at actual
  · have order : (row.lower.val : ℚ) ≤ (row.upper.val : ℚ) := by
      exact_mod_cast (show row.lower.val ≤ row.upper.val from le_of_not_gt swapped)
    obtain ⟨a, aCall, an, al, ah⟩ :=
      Navier.XPatchPressureStencilCapture.Integer.enclosure_integer_exact low (widen_small row.lower)
    obtain ⟨b, bCall, bn, bl, bh⟩ :=
      Navier.XPatchPressureStencilCapture.Integer.enclosure_integer_exact high (widen_small row.upper)
    obtain ⟨hull, hullCall, hn, hullLo, hullHi⟩ := hull_exact a b an bn
    have elo : value hull.lo = (row.lower.val : ℚ) := by
      rw [hullLo, al, bl, lowVal, highVal, min_eq_left order]
    have ehi : value hull.hi = (row.upper.val : ℚ) := by
      rw [hullHi, ah, bh, lowVal, highVal, max_eq_right order]
    have castLo : (lift (core.convert.num.FromI128I64.from row.lower) : Result I128) = ok low := rfl
    have castHi : (lift (core.convert.num.FromI128I64.from row.upper) : Result I128) = ok high := rfl
    simp only [if_neg swapped, castLo, castHi, bind_tc_ok, aCall, bCall, hullCall,
      core.result.Result.Insts.CoreOpsTry.branch] at actual
    obtain ⟨status, shiftCall, tail⟩ := bind_ok (Enclosure.shifted hull (-48)#i32) _ _ actual
    have shiftCalled : Enclosure.shifted hull (-48)#i32 = ok (.Ok out) := by
      cases status with
      | Err reason => cases tail
      | Ok enclosure =>
        have same : enclosure = out := core.result.Result.Ok.inj (Result.ok.inj tail)
        simpa only [same] using shiftCall
    obtain ⟨result, got, correct⟩ := shift_enclosure_spec hull (-48)#i32
    change NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.capture_roots.shift_enclosure
      hull (-48)#i32 = ok (.Ok out) at shiftCalled
    rw [shiftCalled] at got
    cases got
    have norm := shift_preserves_normalization shiftCalled hn.1 hn.2
    have shift_val : ((-48)#i32).val = -48 := by decide
    have power : (2 : ℚ) ^ (48 : ℤ) = (2 : ℚ) ^ (48 : Nat) := by norm_num
    refine ⟨norm, ?_, ?_⟩
    · rw [value_of_shift correct.1, elo, shift_val, zpow_neg, power, div_eq_mul_inv]
    · rw [value_of_shift correct.2, ehi, shift_val, zpow_neg, power, div_eq_mul_inv]

theorem table_weight_real (row : PatchWeight3) (axis : Axis3) (cell : Usize) (out : Enclosure)
    {z : ℝ} (contains : Navier.PeriodicPatchTractionSource.Term.Q48Contains row z)
    (actual : table_weight row axis cell = ok (.Ok out)) : RepresentsReal out z := by
  obtain ⟨normal, lo, hi⟩ := table_weight_exact row axis cell out actual
  refine ⟨normal, ?_⟩
  simpa [ContainsReal, lo, hi, Navier.PeriodicPatchTractionSource.Term.Q48Contains] using contains

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.add_square_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.add_square_upper

/-- info: 'Navier.XPatchPressureScanCapture.table_weight_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.table_weight_real
