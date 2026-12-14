import Navier.Stokes3MixedAppendCapture.Words
import Navier.Stokes3RowWeightProof.Weight

open Aeneas Aeneas.Std WP Result
open NavierStokes3MixedAppendCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedAppendCapture

open NavierStokes3MixedScanCapture (word mode adjugate)
open Navier.Stokes3Analytic.Observation.MixedScan (radiusLower radiusUnit piUnit)
open Navier.Stokes3Analytic.Reference.Supplier (Positive)

set_option autoImplicit false
set_option maxHeartbeats 450000

def scanFrame (f : kernel.Frame) :
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame :=
  ⟨f.scale, f.period, f.half, f.adjugate, f.determinant, f.axis, f.component, f.support,
    f.values, f.sinc, f.extent, f.viscous, f.decay⟩

private theorem input_root_same (f : kernel.Frame) (pi : I128) (j : Frequency) :
    mixed.mixed_input_root f pi j =
      NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.mixed_input_root
        (scanFrame f) pi j := by
  unfold mixed.mixed_input_root mixed.lower_radius
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.mixed_input_root
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.lower_radius
  unfold kernel.on_lattice kernel.on_lattice_loop0 kernel.on_lattice_loop0.body kernel.on_lattice_loop0_loop0 kernel.on_lattice_loop0_loop0.body
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.on_lattice
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.on_lattice_loop0
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.on_lattice_loop0.body
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.on_lattice_loop0_loop0
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.on_lattice_loop0_loop0.body
  unfold kernel.frequency kernel.squared
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.squared
  unfold kernel.root_floor kernel.root_floor_loop kernel.root_floor_loop.body
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor_loop
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor_loop.body
  unfold kernel.ONE kernel.FRACTION
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.ONE
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.kernel.FRACTION
  unfold mixed.RADIUS_ONE mixed.RADIUS_BITS mixed.INPUT_CUTOFF
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.RADIUS_ONE
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.RADIUS_BITS
    NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row.mixed.INPUT_CUTOFF
  cases f
  rfl

/-- The re-emitted prefix makes exactly the checked selection and returns a bounded root. -/
theorem prepared_root (frame : kernel.Frame) (piLo : I128) (j : Frequency)
    (det0 : 0 < frame.determinant.val)
    (adjCap : ∀ r i, |adjugate frame.adjugate r i| ≤ 2^40)
    (modeCap : ∀ i, |mode j i| ≤ 2^12)
    (reach : Fin 3 → Int) (scale0 : ∀ i, 0 < (word frame.scale i).val)
    (inside : ∀ i, |mode j i| ≤ reach i)
    (scaleCap : ∀ i, (word frame.scale i).val * reach i ≤ 2^20)
    (p0 : 0 < frame.period.val) (pBound : frame.period.val ≤ 2^40)
    (pi0 : 0 ≤ piLo.val) (piBound : piLo.val ≤ 4 * piUnit) :
    ∃ root : I128, 0 ≤ root.val ∧ root.val < 2^53 ∧
      root.val ^ 2 ≤ (∑ i, ((word frame.scale i).val * mode j i)^2) * radiusUnit ^ 2 ∧
      (∑ i, ((word frame.scale i).val * mode j i)^2) * radiusUnit ^ 2 < (root.val + 1)^2 ∧
      mixed.mixed_input_root frame piLo j =
        ok (if Positive (mode j) ∧
          (∀ r, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode j) r) ∧
          radiusLower frame.period.val piLo.val root.val < 20 * radiusUnit then some root else none) := by
  obtain ⟨root, nonneg, lo, hi, call⟩ :=
    NavierStokes3MixedScanCapture.mixed_input_root_returns (scanFrame frame) piLo j det0
      adjCap modeCap reach scale0 inside scaleCap p0 pBound pi0 piBound
  have lo' : root.val ^ 2 ≤ (∑ i, ((word frame.scale i).val * mode j i)^2) * radiusUnit ^ 2 := lo
  have waves : ∀ i, |(word frame.scale i).val * mode j i| ≤ 2^20 := by
    intro i
    rw [abs_mul, abs_of_pos (scale0 i)]
    exact (mul_le_mul_of_nonneg_left (inside i) (scale0 i).le).trans (scaleCap i)
  have normCap : ∑ i, ((word frame.scale i).val * mode j i)^2 < (2: Int)^42 := by
    have component i : ((word frame.scale i).val * mode j i)^2 ≤ (2: Int)^40 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (waves i) 2
      simpa only [sq_abs, show (2^20 : Int)^2 = 2^40 by decide] using h
    rw [Fin.sum_univ_three]
    have a := component 0
    have b := component 1
    have c := component 2
    norm_num at a b c ⊢
    omega
  have rootCap : root.val < (2: Int)^53 := by
    have bound := lt_of_le_of_lt lo' (Int.mul_lt_mul_of_pos_right normCap (by decide : 0 < radiusUnit ^ 2))
    have eq : (2 : Int)^42 * radiusUnit ^ 2 = (2^53)^2 := by decide
    rw [eq] at bound
    by_contra! large
    exact bound.not_ge (pow_le_pow_left₀ (by decide : (0: Int) ≤ 2^53) large 2)
  exact ⟨root, nonneg, rootCap, lo, hi, (input_root_same frame piLo j).trans call⟩

open NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row.kernel
  renaming FRACTION -> weightFraction, ONE -> weightOne, WEIGHT_ORDER -> weightOrder,
    WEIGHT_REACH -> weightReach, least -> weightLeast, ceil_div -> weightCeil,
    decay_fixed_loop.body -> weightBody, decay_fixed_loop -> weightLoop,
    decay_fixed -> weightFixed, floor_div -> weightFloor, weight_from_root -> weightRoot

theorem weight_same : kernel.weight_from_root = weightRoot := by
  funext root period decay
  unfold kernel.weight_from_root weightRoot kernel.floor_div weightFloor
  unfold kernel.decay_fixed weightFixed kernel.WEIGHT_REACH weightReach
  unfold kernel.least weightLeast kernel.ONE weightOne kernel.ceil_div weightCeil
  unfold kernel.decay_fixed_loop weightLoop kernel.decay_fixed_loop.body weightBody
  unfold kernel.WEIGHT_ORDER weightOrder kernel.FRACTION weightFraction
  unfold NavierStokes3MixedAppendCapture.I128.Insts.CoreConvertFromU64.from
    NavierStokes3RowFrequencyCapture.I128.Insts.CoreConvertFromU64.from
  rfl

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.prepared_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.prepared_root

/-- info: 'NavierStokes3MixedAppendCapture.weight_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.weight_same
