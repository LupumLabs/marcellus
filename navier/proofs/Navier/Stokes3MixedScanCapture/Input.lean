import Navier.Stokes3MixedScanCapture.Lattice
import Navier.Stokes3RowFrequencyCapture.Frequency
import Navier.Stokes3Analytic.Observation.MixedScan

/-! Checked result of the mixed input predicate before allocation and shifted-output lookup. -/

open Aeneas Aeneas.Std WP Result
open NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedScanCapture

open Navier.Stokes3Analytic.Reference.Supplier (IntMatrix Positive)
open Navier.Stokes3Analytic.Observation.MixedScan (radiusLower radiusUnit piUnit)

set_option autoImplicit false

private abbrev FrequencyFrame :=
  NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame

private def frequencyFrame (f : kernel.Frame) : FrequencyFrame :=
  ⟨f.scale, f.period, f.half, f.adjugate, f.determinant, f.axis, f.component, f.support,
    f.values, f.sinc, f.extent, f.viscous, f.decay⟩

private theorem frequency_eq (f : kernel.Frame) (j : Array I64 3#usize) :
    kernel.frequency f j =
      NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
        (frequencyFrame f) j := rfl

private theorem squared_eq : kernel.squared =
    NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row.kernel.squared := rfl

private theorem root_floor_eq : kernel.root_floor =
    NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor := rfl

private abbrev scale48 : I128 := 281474976710656#i128
private abbrev scale32 : I128 := 4294967296#i128
private abbrev cutoff : I128 := 85899345920#i128

private theorem lower_radius_returns (period : I64) (piLo root : I128)
    (p0 : 0 < period.val) (pBound : period.val ≤ 2^40) (pi0 : 0 ≤ piLo.val)
    (piBound : piLo.val ≤ 4 * piUnit) (root0 : 0 ≤ root.val) (rootBound : root.val ≤ 2^53) :
    mixed.lower_radius period piLo root ⦃ out => out.val = radiusLower period.val piLo.val root.val ⦄ := by
  let p := core.convert.num.FromI128I64.from period
  have pVal : p.val = period.val := core.convert.num.FromI128I64.from_val_eq _
  have oneCall : kernel.ONE = ok scale48 := by unfold kernel.ONE kernel.FRACTION; rfl
  have hden : |p.val * scale48.val| ≤ 2 ^ 88 := by
    rw [pVal, abs_of_nonneg (Int.mul_nonneg p0.le (by decide))]
    exact (Int.mul_le_mul_of_nonneg_right pBound (by decide : 0 ≤ scale48.val)).trans_eq (by decide)
  obtain ⟨den, denCall, denVal⟩ := multiply_word p scale48 hden (by decide)
  have den0 : 0 < den.val := by rw [denVal, pVal]; exact Int.mul_pos p0 (by decide)
  have doubleCap : |(2#i128).val * piLo.val| ≤ 8 * piUnit := by
    rw [abs_of_nonneg (Int.mul_nonneg (by decide) pi0)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left piBound (by decide : 0 ≤ (2#i128).val)) (by decide)
  obtain ⟨twice, twiceCall, twiceVal⟩ := multiply_word 2#i128 piLo doubleCap (by decide)
  have hnum : |twice.val * root.val| ≤ (8 * piUnit) * 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg root0]
    exact Int.mul_le_mul (twiceVal ▸ doubleCap) rootBound root0 (by decide)
  obtain ⟨num, numCall, numVal⟩ := multiply_word twice root hnum (by decide)
  obtain ⟨q, divCall, divVal⟩ := IScalar.div_spec (x := num) (y := den) den0.ne' (by omega)
  simp only [mixed.lower_radius, lift, bind_tc_ok, oneCall,
    show core.convert.num.FromI128I64.from period * scale48 = ok den from denCall,
    twiceCall, numCall, divCall, spec_ok]
  rw [divVal, numVal, twiceVal, denVal, pVal]
  rfl

/-- The extracted prefix gives the mathematical floor word and selects exactly the admitted inputs.
The frame equalities with the original matrix are supplied by its caller. -/
theorem mixed_input_root_returns (frame : kernel.Frame) (piLo : I128) (j : Array I64 3#usize)
    (det0 : 0 < frame.determinant.val)
    (adjCap : ∀ r i, |adjugate frame.adjugate r i| ≤ 2^40)
    (modeCap : ∀ i, |mode j i| ≤ 2^12)
    (reach : Fin 3 → Int) (scale0 : ∀ i, 0 < (word frame.scale i).val)
    (inside : ∀ i, |mode j i| ≤ reach i)
    (scaleCap : ∀ i, (word frame.scale i).val * reach i ≤ 2^20)
    (p0 : 0 < frame.period.val) (pBound : frame.period.val ≤ 2^40)
    (pi0 : 0 ≤ piLo.val) (piBound : piLo.val ≤ 4 * piUnit) :
    ∃ root : I128,
      0 ≤ root.val ∧
      root.val ^ 2 ≤ (∑ i, ((word frame.scale i).val * mode j i)^2) * radiusUnit ^ 2 ∧
      (∑ i, ((word frame.scale i).val * mode j i)^2) * radiusUnit ^ 2 < (root.val + 1)^2 ∧
      mixed.mixed_input_root frame piLo j =
        ok (if Positive (mode j) ∧
          (∀ r, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode j) r) ∧
          radiusLower frame.period.val piLo.val root.val < 20 * radiusUnit then some root else none) := by
  classical
  obtain ⟨g, norm, shifted, root, gCall, _, normCall, normVal, norm0, normCap,
    shiftCall, _, rootCall, root0, rootLo, rootHi⟩ :=
    Navier.Stokes3RowFrequencyCapture.frame_frequency_root_returns (frequencyFrame frame) j reach
      scale0 inside scaleCap
  have normEq : norm.val = ∑ i, ((word frame.scale i).val * mode j i)^2 := normVal
  have gridEq : radiusUnit ^ 2 = (2 : Int) ^ 64 := by decide
  rw [normEq] at rootLo rootHi
  refine ⟨root, root0, by rw [gridEq]; exact rootLo, by rw [gridEq]; exact rootHi, ?_⟩
  have productLimit := lt_of_le_of_lt rootLo
    (show (∑ i, ((word frame.scale i).val * mode j i) ^ 2) * (2 : Int)^64 < (2^53 : Int)^2 from by
      rw [← normEq]
      norm_num at normCap ⊢
      omega)
  have rootBound : root.val ≤ 2^53 := by
    by_contra! large
    exact productLimit.not_ge (pow_le_pow_left₀ (by decide : (0 : Int) ≤ 2^53) large.le 2)
  obtain ⟨on, onCall, onIff⟩ := spec_imp_exists (on_lattice_returns frame j det0 adjCap modeCap)
  obtain ⟨lo, loCall, loVal⟩ := spec_imp_exists
    (lower_radius_returns frame.period piLo root p0 pBound pi0 piBound root0 rootBound)
  have radiusUnitCall : mixed.RADIUS_ONE = ok scale32 := by
    unfold mixed.RADIUS_ONE mixed.RADIUS_BITS
    rfl
  have cutoffCall : mixed.INPUT_CUTOFF * scale32 = ok cutoff := by
    unfold mixed.INPUT_CUTOFF
    rfl
  have decidePositive :
      (if word j 0 > 0#i64 then ok true
        else if word j 0 = 0#i64 then
          if word j 1 > 0#i64 then ok true
          else if word j 1 = 0#i64 then ok (word j 2 > 0#i64) else ok false
        else ok false) = ok (decide (Positive (mode j))) := by
    simp only [Positive, mode]
    by_cases x : (word j 0).val > 0
    · simp [x, show (0#i64) < word j 0 from x]
    by_cases x0 : (word j 0).val = 0
    · have xEq : word j 0 = 0#i64 := IScalar.eq_of_val_eq x0
      by_cases y : (word j 1).val > 0
      · simp [xEq, y, show (0#i64) < word j 1 from y]
      by_cases y0 : (word j 1).val = 0
      · have yEq : word j 1 = 0#i64 := IScalar.eq_of_val_eq y0
        simp [xEq, yEq]
      · have yNe : word j 1 ≠ 0#i64 := fun eq => y0 (congrArg IScalar.val eq)
        simp [xEq, y, y0, yNe, show ¬ (0#i64) < word j 1 from y]
    · have xNe : word j 0 ≠ 0#i64 := fun eq => x0 (congrArg IScalar.val eq)
      simp [x, x0, xNe, show ¬ (0#i64) < word j 0 from x]
  have near : (¬ lo ≥ cutoff) ↔ radiusLower frame.period.val piLo.val root.val < 20 * radiusUnit := by
    change (¬ cutoff.val ≤ lo.val) ↔ _
    rw [loVal, not_le]
    rfl
  rw [mixed.mixed_input_root]
  simp only [index_word j 0#usize 0 rfl, index_word j 1#usize 1 rfl, index_word j 2#usize 2 rfl,
    bind_tc_ok, decidePositive]
  by_cases pos : Positive (mode j)
  · simp only [pos, decide_true, if_true, onCall, true_and]
    cases on with
    | false => simp [show ¬ (∀ r, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode j) r) from
        fun all => Bool.noConfusion (onIff.mpr all)]
    | true =>
      have all := onIff.mp rfl
      simp only [if_true, frequency_eq, gCall, bind_tc_ok, squared_eq, normCall, shiftCall,
        root_floor_eq, rootCall, loCall, radiusUnitCall, cutoffCall]
      have all_true : (∀ r, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode j) r) ↔ True :=
        iff_true_intro all
      simp only [all_true, true_and]
      by_cases keep : radiusLower frame.period.val piLo.val root.val < 20 * radiusUnit
      · simp only [if_neg (near.mpr keep), if_pos keep]
      · have skip : lo ≥ cutoff := by by_contra! no; exact keep (near.mp (not_le.mpr no))
        simp only [if_pos skip, if_neg keep]
  · simp only [pos, decide_false, Bool.false_eq_true, if_false, false_and]

end NavierStokes3MixedScanCapture

/-- info: 'NavierStokes3MixedScanCapture.mixed_input_root_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedScanCapture.mixed_input_root_returns
