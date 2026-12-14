import Navier.Semantics.FreeSurfaceFiniteFootprint
import Navier.Semantics.FreeSurfacePhaseEnclosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! On a rectangle centred at `c` with half-widths `w > 0` (radians), the
mean of a paired wave is its value at `c` times `sinc (k₀ w₀) sinc (k₁ w₁)`. Products reduce to
the difference and sum wavevectors; slope fields of a finite family are finite sums over mode
pairs. `turnPoint` converts turn words to horizontal coordinates in radians. For a
wavevector, `angle_turnPoint` identifies the phase at those coordinates with `dotAngle`. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
  FreeSurfaceFiniteFootprint
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-! ### One axis -/

theorem cosWindow_center (n : ℤ) (c : ℝ) {w : ℝ} (hw : 0 < w) :
    cosWindow n (c - w) (c + w) = Real.cos (n * c) * Real.sinc (n * w) := by
  by_cases hn : n = 0
  · subst hn
    simp [cosWindow_zero (by linarith : c - w < c + w)]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hnw : (n : ℝ) * w ≠ 0 := mul_ne_zero hn' hw.ne'
    have hs : Real.sin (n * (c + w)) - Real.sin (n * (c - w)) =
        2 * Real.cos (n * c) * Real.sin (n * w) := by
      rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
      ring
    have hw0 : w ≠ 0 := hw.ne'
    rw [cosWindow_nonzero n hn, Real.sinc_of_ne_zero hnw, hs, show c + w - (c - w) = 2 * w by ring]
    field_simp

theorem sinWindow_center (n : ℤ) (c : ℝ) {w : ℝ} (hw : 0 < w) :
    sinWindow n (c - w) (c + w) = Real.sin (n * c) * Real.sinc (n * w) := by
  by_cases hn : n = 0
  · subst hn
    simp [sinWindow_zero]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hnw : (n : ℝ) * w ≠ 0 := mul_ne_zero hn' hw.ne'
    have hc : Real.cos (n * (c - w)) - Real.cos (n * (c + w)) =
        2 * Real.sin (n * c) * Real.sin (n * w) := by
      rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
      ring
    have hw0 : w ≠ 0 := hw.ne'
    rw [sinWindow_nonzero n hn, Real.sinc_of_ne_zero hnw, hc, show c + w - (c - w) = 2 * w by ring]
    field_simp

/-! ### Centred rectangles -/

/-- `[c - w, c + w]` in each axis, radians. -/
def centred (c w : Horizontal) (hw : ∀ i, 0 < w i) : Rectangle where
  lower := c - w
  upper := c + w
  positive i := by
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [hw i]

/-- `sinc (k₀ w₀) sinc (k₁ w₁)`; equal to one at `k = 0`. -/
def windowFactor (k : Wavevector) (w : Horizontal) : ℝ :=
  Real.sinc ((k 0 : ℝ) * w 0) * Real.sinc ((k 1 : ℝ) * w 1)

theorem windowFactor_zero (w : Horizontal) : windowFactor 0 w = 1 := by
  simp [windowFactor]

theorem windowFactor_neg (k : Wavevector) (w : Horizontal) :
    windowFactor (-k) w = windowFactor k w := by
  simp [windowFactor, neg_mul, Real.sinc_neg]

theorem abs_windowFactor_le (k : Wavevector) (w : Horizontal) : |windowFactor k w| ≤ 1 := by
  rw [windowFactor, abs_mul]
  exact mul_le_one₀ (Real.abs_sinc_le_one _) (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem mean_cos_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector) :
    (centred c w hw).mean (fun x => Real.cos (angle k x)) =
      windowFactor k w * Real.cos (angle k c) := by
  rw [mean_cos]
  simp only [centred, Pi.sub_apply, Pi.add_apply]
  rw [cosWindow_center _ _ (hw 0), cosWindow_center _ _ (hw 1), sinWindow_center _ _ (hw 0),
    sinWindow_center _ _ (hw 1)]
  simp only [windowFactor, angle, Real.cos_add]
  ring

theorem mean_sin_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector) :
    (centred c w hw).mean (fun x => Real.sin (angle k x)) =
      windowFactor k w * Real.sin (angle k c) := by
  rw [mean_sin]
  simp only [centred, Pi.sub_apply, Pi.add_apply]
  rw [cosWindow_center _ _ (hw 0), cosWindow_center _ _ (hw 1), sinWindow_center _ _ (hw 0),
    sinWindow_center _ _ (hw 1)]
  simp only [windowFactor, angle, Real.sin_add]
  ring

/-- The footprint moment on a centred rectangle is the window factor times the quadrature at
the centre. -/
theorem moment_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector) :
    moment (centred c w hw) k = windowFactor k w • quadrature k c := by
  have hc := mean_cos_centred c w hw k
  have hs := mean_sin_centred c w hw k
  rw [mean_cos] at hc
  rw [mean_sin] at hs
  ext i
  fin_cases i
  · simp only [moment, quadrature, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [hc]
    ring
  · simp only [moment, quadrature, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hs]
    ring

/-- (a) The window mean of a paired wave is the window factor times its centre value. -/
theorem mean_height_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector)
    (a : PhaseVector) :
    (centred c w hw).mean (height k a) = windowFactor k w * height k a c := by
  rw [mean_height, heightFunctional, innerSL_apply_apply, moment_centred, real_inner_smul_left]
  rfl

theorem mean_slope_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector)
    (a : PhaseVector) (d : Horizontal) :
    (centred c w hw).mean (slope k a d) = windowFactor k w * slope k a d c := by
  rw [mean_slope, slopeFunctional_apply, heightFunctional, innerSL_apply_apply, moment_centred,
    real_inner_smul_left, slope_eq_height]
  change _ * (windowFactor k w * height k (rotate a) c) = _
  ring

/-! ### Wrapping and turn words

`Rectangle` does not wrap. A torus window is represented by the real rectangle centred at any
lift of its centre; integrands with integer wavevectors are `2π`-periodic, and the centred
formula depends on the lift only through `cos` and `sin` of `angle k c`. -/

theorem angle_lift (k : Wavevector) (c : Horizontal) (m : Fin 2 → ℤ) :
    angle k (fun i => c i + 2 * Real.pi * m i) =
      angle k c + ((k 0 * m 0 + k 1 * m 1 : ℤ) : ℝ) * (2 * Real.pi) := by
  simp only [angle]
  push_cast
  ring

theorem height_lift (k : Wavevector) (a : PhaseVector) (c : Horizontal) (m : Fin 2 → ℤ) :
    height k a (fun i => c i + 2 * Real.pi * m i) = height k a c := by
  rw [height_apply, height_apply, angle_lift, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem mean_height_lift (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector)
    (a : PhaseVector) (m : Fin 2 → ℤ) :
    (centred (fun i => c i + 2 * Real.pi * m i) w hw).mean (height k a) =
      (centred c w hw).mean (height k a) := by
  rw [mean_height_centred, mean_height_centred, height_lift]

/-- Turn words at `2⁻⁶⁴` turns, as radians. -/
def turnPoint (x : Fin 2 → ℕ) : Horizontal := fun i => 2 * Real.pi * (x i : ℝ) / 2 ^ 64

/-- Half of a span of `s` turn units, as radians. -/
def turnHalfWidth (s : Fin 2 → ℕ) : Horizontal := fun i => Real.pi * (s i : ℝ) / 2 ^ 64

theorem turnHalfWidth_pos {s : Fin 2 → ℕ} (hs : ∀ i, 0 < s i) (i : Fin 2) :
    0 < turnHalfWidth s i := by
  have := hs i
  unfold turnHalfWidth
  positivity

/-- With `λ = s / 2^64` turns the factor is `sinc (π k₀ λ₀) sinc (π k₁ λ₁)`. -/
theorem windowFactor_turn (k : Wavevector) (s : Fin 2 → ℕ) :
    windowFactor k (turnHalfWidth s) =
      Real.sinc (Real.pi * (k 0 * ((s 0 : ℝ) / 2 ^ 64))) *
        Real.sinc (Real.pi * (k 1 * ((s 1 : ℝ) / 2 ^ 64))) := by
  simp only [windowFactor, turnHalfWidth]
  ring_nf

/-- The angle at a turn point is `dotAngle`. -/
theorem angle_turnPoint (k : Wavevector) (x : Fin 2 → ℕ) :
    angle k (turnPoint x) = FreeSurfacePhaseGeometry.dotAngle (k 0) (k 1) (x 0) (x 1) := by
  simp only [angle, turnPoint, FreeSurfacePhaseGeometry.dotAngle]
  norm_num [Navier.FreeSurface.PhaseModel.period]
  ring

section Evaluator

open Aeneas Aeneas.Std Navier.FreeSurface

def modeVector (mode : Array Std.I32 2#usize) : Wavevector :=
  fun i => (PhaseSource.arrayWord mode i).val

def coordinateWords (coordinates : Array PhaseSource.Coordinate 2#usize) : Fin 2 → ℕ :=
  fun i => (PhaseSource.arrayWord coordinates i).word.val

/-- Given the phase evaluator's enclosure, its intervals bracket `√2 (cos, sin)`
of the lattice angle at the turn point. -/
theorem evaluator_centre (mode : Array Std.I32 2#usize)
    (coordinates : Array PhaseSource.Coordinate 2#usize) (returned : PhaseSource.Enclosure)
    (h : FreeSurfacePhaseEnclosure.Bounds mode coordinates returned) :
    FreeSurfacePhaseEnclosure.Contains returned.cosine
        (Real.sqrt 2 * Real.cos (angle (modeVector mode) (turnPoint (coordinateWords coordinates)))) ∧
      FreeSurfacePhaseEnclosure.Contains returned.sine
        (Real.sqrt 2 * Real.sin (angle (modeVector mode) (turnPoint (coordinateWords coordinates)))) := by
  rw [angle_turnPoint]
  exact ⟨h.cosine, h.sine⟩

end Evaluator

/-! ### Centre pad: the dropped half unit -/

/-- A centre moved by at most `π / 2^64` per axis (half a turn unit) moves the lattice angle by at
most `(|k₀| + |k₁|) π / 2^64`; `centre_pad` carries this to `cos` and `sin`. -/
theorem centre_shift_le (k : Wavevector) (c c' : Horizontal)
    (h0 : |c 0 - c' 0| ≤ Real.pi / 2 ^ 64) (h1 : |c 1 - c' 1| ≤ Real.pi / 2 ^ 64) :
    |angle k c - angle k c'| ≤ (|(k 0 : ℝ)| + |(k 1 : ℝ)|) * (Real.pi / 2 ^ 64) := by
  have e : angle k c - angle k c' = (k 0 : ℝ) * (c 0 - c' 0) + (k 1 : ℝ) * (c 1 - c' 1) := by
    simp only [angle]
    ring
  rw [e]
  calc _ ≤ |(k 0 : ℝ) * (c 0 - c' 0)| + |(k 1 : ℝ) * (c 1 - c' 1)| := abs_add_le _ _
    _ = |(k 0 : ℝ)| * |c 0 - c' 0| + |(k 1 : ℝ)| * |c 1 - c' 1| := by rw [abs_mul, abs_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))

/-- `centre_pad`: for `|k₀| + |k₁| ≤ 16` the half-unit drop costs at most `2⁻⁴⁸` in `cos` and
`sin`, the form of the `near` premise of `PhaseNormalization.normalized_encloses`; the angle moves
by at most `16 π / 2^64` (`centre_shift_le`). -/
theorem centre_pad (k : Wavevector) (c c' : Horizontal) (hk : |(k 0 : ℝ)| + |(k 1 : ℝ)| ≤ 16)
    (h0 : |c 0 - c' 0| ≤ Real.pi / 2 ^ 64) (h1 : |c 1 - c' 1| ≤ Real.pi / 2 ^ 64) :
    |Real.cos (angle k c) - Real.cos (angle k c')| ≤ 1 / 2 ^ 48 ∧
      |Real.sin (angle k c) - Real.sin (angle k c')| ≤ 1 / 2 ^ 48 := by
  have hθ := centre_shift_le k c c' h0 h1
  have hb : (|(k 0 : ℝ)| + |(k 1 : ℝ)|) * (Real.pi / 2 ^ 64) ≤ 1 / 2 ^ 48 := by
    have hp : 0 ≤ Real.pi / 2 ^ 64 := by positivity
    calc _ ≤ 16 * (Real.pi / 2 ^ 64) := mul_le_mul_of_nonneg_right hk hp
      _ ≤ 16 * (4 / 2 ^ 64) := by
        have := Real.pi_lt_four
        gcongr
      _ ≤ 1 / 2 ^ 48 := by norm_num
  exact ⟨(Real.abs_cos_sub_cos_le _ _).trans (hθ.trans hb),
    (Real.abs_sin_sub_sin_le _ _).trans (hθ.trans hb)⟩

/-! ### Products by sum and difference wavevectors -/

/-- `p₀ cos θ + p₁ sin θ` at `θ = angle k x`, without the `√2`. -/
def wave (k : Wavevector) (p : PhaseVector) (x : Horizontal) : ℝ :=
  p 0 * Real.cos (angle k x) + p 1 * Real.sin (angle k x)

/-- Amplitude of the difference wave in `height k a * height l b`. -/
def diffPair (a b : PhaseVector) : PhaseVector :=
  WithLp.toLp 2 ![a 0 * b 0 + a 1 * b 1, a 1 * b 0 - a 0 * b 1]

/-- Amplitude of the sum wave in `height k a * height l b`. -/
def sumPair (a b : PhaseVector) : PhaseVector :=
  WithLp.toLp 2 ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0]

theorem wave_continuous (k : Wavevector) (p : PhaseVector) : Continuous (wave k p) := by
  unfold wave angle
  fun_prop

theorem height_eq_wave (k : Wavevector) (a : PhaseVector) (x : Horizontal) :
    height k a x = Real.sqrt 2 * wave k a x := by
  rw [height_apply, wave]

theorem angle_sub (k l : Wavevector) (x : Horizontal) :
    angle (k - l) x = angle k x - angle l x := by
  simp only [angle, Pi.sub_apply]
  push_cast
  ring

theorem angle_add (k l : Wavevector) (x : Horizontal) :
    angle (k + l) x = angle k x + angle l x := by
  simp only [angle, Pi.add_apply]
  push_cast
  ring

/-- (b) Product to sum. -/
theorem height_mul_height (k l : Wavevector) (a b : PhaseVector) (x : Horizontal) :
    height k a x * height l b x = wave (k - l) (diffPair a b) x + wave (k + l) (sumPair a b) x := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [height_eq_wave, wave, diffPair, sumPair, angle_sub, angle_add, Real.cos_sub,
    Real.sin_sub, Real.cos_add, Real.sin_add, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination
    (a 0 * Real.cos (angle k x) + a 1 * Real.sin (angle k x)) *
      (b 0 * Real.cos (angle l x) + b 1 * Real.sin (angle l x)) * h2

theorem mean_wave_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k : Wavevector)
    (p : PhaseVector) :
    (centred c w hw).mean (wave k p) = windowFactor k w * wave k p c := by
  have e : wave k p = (p 0) • (fun x => Real.cos (angle k x)) +
      (p 1) • (fun x => Real.sin (angle k x)) := by
    funext x
    simp [wave]
  have hc : Continuous ((p 0) • fun x => Real.cos (angle k x)) := by
    change Continuous (fun x => p 0 * Real.cos (angle k x))
    unfold angle
    fun_prop
  have hs : Continuous ((p 1) • fun x => Real.sin (angle k x)) := by
    change Continuous (fun x => p 1 * Real.sin (angle k x))
    unfold angle
    fun_prop
  conv_lhs => rw [e, Rectangle.mean_add _ hc hs, Rectangle.mean_smul, Rectangle.mean_smul,
    mean_cos_centred, mean_sin_centred]
  simp only [wave]
  ring

/-- (b) The window mean of a product of two paired waves: two single-wave means, at `k - l`
and `k + l`. -/
theorem mean_height_mul_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k l : Wavevector)
    (a b : PhaseVector) :
    (centred c w hw).mean (fun x => height k a x * height l b x) =
      windowFactor (k - l) w * wave (k - l) (diffPair a b) c +
        windowFactor (k + l) w * wave (k + l) (sumPair a b) c := by
  have e : (fun x => height k a x * height l b x) =
      wave (k - l) (diffPair a b) + wave (k + l) (sumPair a b) := by
    funext x
    exact height_mul_height k l a b x
  rw [e, Rectangle.mean_add _ (wave_continuous _ _) (wave_continuous _ _), mean_wave_centred,
    mean_wave_centred]

/-- Mask-free pair entry: the window mean of `slope k a d * slope l b d`. -/
def pairMoment (c w : Horizontal) (k l : Wavevector) (a b : PhaseVector) (d : Horizontal) : ℝ :=
  directionFactor k d * directionFactor l d *
    (windowFactor (k - l) w * wave (k - l) (diffPair (rotate a) (rotate b)) c +
      windowFactor (k + l) w * wave (k + l) (sumPair (rotate a) (rotate b)) c)

theorem mean_slope_mul_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (k l : Wavevector)
    (a b : PhaseVector) (d : Horizontal) :
    (centred c w hw).mean (fun x => slope k a d x * slope l b d x) = pairMoment c w k l a b d := by
  have e : (fun x => slope k a d x * slope l b d x) =
      (directionFactor k d * directionFactor l d) •
        (fun x => height k (rotate a) x * height l (rotate b) x) := by
    funext x
    simp only [slope_eq_height, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, Rectangle.mean_smul, mean_height_mul_centred, pairMoment]

/-! ### Finite catalogues: the four raw moments -/

section Catalogue

variable {ι : Type*} (κ : ι → Wavevector) (a : ι → PhaseVector) (d : Horizontal)

/-- The slope field of the modes in `P`. -/
def field (P : Finset ι) (x : Horizontal) : ℝ := ∑ i ∈ P, slope (κ i) (a i) d x

theorem field_continuous (P : Finset ι) : Continuous (field κ a d P) :=
  continuous_finsetSum _ fun _ _ => slope_continuous _ _ _

theorem mean_field (R : Rectangle) (P : Finset ι) :
    R.mean (field κ a d P) = ∑ i ∈ P, R.mean (slope (κ i) (a i) d) :=
  R.mean_sum P _ fun _ _ => slope_continuous _ _ _

/-- The mask enters only as which pairs are summed. -/
theorem mean_field_mul (R : Rectangle) (P Q : Finset ι) :
    R.mean (fun x => field κ a d P x * field κ a d Q x) =
      ∑ i ∈ P, ∑ j ∈ Q, R.mean (fun x => slope (κ i) (a i) d x * slope (κ j) (a j) d x) := by
  have e : (fun x => field κ a d P x * field κ a d Q x) =
      fun x => ∑ i ∈ P, ∑ j ∈ Q, slope (κ i) (a i) d x * slope (κ j) (a j) d x := by
    funext x
    simp only [field, Finset.sum_mul_sum]
  rw [e, R.mean_sum P (fun i x => ∑ j ∈ Q, slope (κ i) (a i) d x * slope (κ j) (a j) d x)
    fun _ _ => continuous_finsetSum _ fun _ _ =>
      (slope_continuous _ _ _).mul (slope_continuous _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact R.mean_sum Q (fun j x => slope (κ i) (a i) d x * slope (κ j) (a j) d x)
    fun _ _ => (slope_continuous _ _ _).mul (slope_continuous _ _ _)

theorem mean_field_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (P : Finset ι) :
    (centred c w hw).mean (field κ a d P) =
      ∑ i ∈ P, windowFactor (κ i) w * slope (κ i) (a i) d c := by
  rw [mean_field]
  exact Finset.sum_congr rfl fun i _ => mean_slope_centred c w hw _ _ _

theorem mean_field_mul_centred (c w : Horizontal) (hw : ∀ i, 0 < w i) (P Q : Finset ι) :
    (centred c w hw).mean (fun x => field κ a d P x * field κ a d Q x) =
      ∑ i ∈ P, ∑ j ∈ Q, pairMoment c w (κ i) (κ j) (a i) (a j) d := by
  rw [mean_field_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mean_slope_mul_centred c w hw _ _ _ _ _

end Catalogue

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.cosWindow_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.cosWindow_center

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinWindow_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinWindow_center

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.abs_windowFactor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.abs_windowFactor_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_cos_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_cos_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_sin_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_sin_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.moment_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.moment_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_height_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_height_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_slope_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_slope_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.angle_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.angle_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.height_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.height_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_height_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_height_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.turnHalfWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.turnHalfWidth_pos

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.windowFactor_turn

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.angle_turnPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.angle_turnPoint

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.evaluator_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.evaluator_centre

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.centre_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.centre_shift_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.centre_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.centre_pad

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.wave_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.wave_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.height_eq_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.height_eq_wave

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.angle_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.angle_sub

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.angle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.angle_add

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.height_mul_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.height_mul_height

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_wave_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_wave_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_height_mul_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_height_mul_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_slope_mul_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_slope_mul_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.field_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.field_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_field

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_field_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_field_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_field_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_field_centred

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mean_field_mul_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mean_field_mul_centred
