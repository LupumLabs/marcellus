import Navier.HangingFaceFluxSource.Kernel
import Navier.HangingFaceFlux.Analytic

/-! The decoded pressure box and its two oriented subface readouts. -/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource

open Navier.HangingFaceFlux NavierHangingFaceFluxSource

private def ContainsScaled (d : ℝ) (words : I64 × I64) (p : ℝ) : Prop :=
  (words.1.val : ℝ) ≤ d * p ∧ d * p ≤ (words.2.val : ℝ)

/-- The five trusted pressure intervals enclose the means with common divisor
`d`. This premise does not require independent pressure errors. -/
def PressureBox (d : ℝ) (words : FiveMeans (I64 × I64)) (p : FiveMeans ℝ) : Prop :=
  ContainsScaled d words.coarse p.coarse ∧ ContainsScaled d words.lower p.lower ∧
    ContainsScaled d words.upper p.upper ∧ ContainsScaled d words.nextLower p.nextLower ∧
    ContainsScaled d words.nextUpper p.nextUpper

private def reflect {α : Type} (p : FiveMeans α) : FiveMeans α :=
  ⟨p.coarse, p.upper, p.lower, p.nextUpper, p.nextLower⟩

private theorem reflect_box {d : ℝ} {words : FiveMeans (I64 × I64)} {p : FiveMeans ℝ}
    (enclosed : PressureBox d words p) : PressureBox d (reflect words) (reflect p) := by
  obtain ⟨c, l, u, fl, fu⟩ := enclosed
  exact ⟨c, u, l, fu, fl⟩

private theorem reflected_numerator (p : FiveMeans ℝ) :
    upperNumerator (reflect p) = lowerNumerator p := by
  simp only [upperNumerator, lowerNumerator, reflect]
  ring

private theorem upper_values_enclose {d : ℝ} {words : FiveMeans (I64 × I64)} {p : FiveMeans ℝ}
    (enclosed : PressureBox d words p) {q : I128 × I128}
    (lo : q.1.val = upperWord words.coarse.1.val words.lower.2.val words.upper.1.val
      words.nextLower.1.val words.nextUpper.2.val)
    (hi : q.2.val = upperWord words.coarse.2.val words.lower.1.val words.upper.2.val
      words.nextLower.2.val words.nextUpper.1.val) :
    (q.1.val : ℝ) ≤ d * upperNumerator p ∧ d * upperNumerator p ≤ (q.2.val : ℝ) := by
  obtain ⟨⟨cLo, cHi⟩, ⟨lLo, lHi⟩, ⟨uLo, uHi⟩, ⟨flLo, flHi⟩, ⟨fuLo, fuHi⟩⟩ := enclosed
  rw [lo, hi]
  simp only [upperWord, upperNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  constructor
  · linear_combination 4 * cLo + 5 * lHi + 3 * uLo + 3 * flLo + 5 * fuHi
  · linear_combination 4 * cHi + 5 * lLo + 3 * uHi + 3 * flHi + 5 * fuLo

/-- The upper native word endpoints enclose the scaled analytic numerator. -/
theorem upper_decoded_range (d : ℝ) (words : FiveMeans (I64 × I64)) (p : FiveMeans ℝ)
    (enclosed : PressureBox d words p) :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      (q.1.val : ℝ) ≤ d * upperNumerator p ∧ d * upperNumerator p ≤ (q.2.val : ℝ) ⦄ := by
  apply WP.spec_mono (upper_range_spec words.coarse words.lower words.upper words.nextLower words.nextUpper)
  intro q h
  exact upper_values_enclose enclosed h.1 h.2

/-- The lower native word endpoints enclose the scaled analytic numerator. -/
theorem lower_decoded_range (d : ℝ) (words : FiveMeans (I64 × I64)) (p : FiveMeans ℝ)
    (enclosed : PressureBox d words p) :
    leaf.lower_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      (q.1.val : ℝ) ≤ d * lowerNumerator p ∧ d * lowerNumerator p ≤ (q.2.val : ℝ) ⦄ := by
  apply WP.spec_mono (lower_range_spec words.coarse words.lower words.upper words.nextLower words.nextUpper)
  intro q h
  have bounds := upper_values_enclose (reflect_box enclosed) h.1 h.2
  rwa [reflected_numerator] at bounds

/-- Convert the integer numerator interval to the normalized pressure readout.
The common positive denominator is `8 * d`. -/
theorem decoded_interval {lo hi : ℤ} {d numerator : ℝ} (positive : 0 < d)
    (enclosed : (lo : ℝ) ≤ d * numerator ∧ d * numerator ≤ (hi : ℝ)) :
    (lo : ℝ) / (8 * d) ≤ numerator / 8 ∧ numerator / 8 ≤ (hi : ℝ) / (8 * d) := by
  have scaled : 0 < 8 * d := mul_pos (by norm_num) positive
  have eight : (0 : ℝ) < 8 := by norm_num
  constructor
  · apply (div_le_div_iff₀ scaled eight).2
    linear_combination 8 * enclosed.1
  · apply (div_le_div_iff₀ eight scaled).2
    linear_combination 8 * enclosed.2

/-- Interpret the generated native verdict for every readout inside the
enclosure. The unresolved verdict makes no strict sign claim. -/
def SignSound (value : ℝ) : leaf.HangingFaceFluxSign → Prop
  | .Positive => 0 < value
  | .Negative => value < 0
  | .ExactZero => value = 0
  | .Unresolved => True

theorem decoded_sign (q : I128 × I128) {d numerator : ℝ} (positive : 0 < d)
    (enclosed : (q.1.val : ℝ) ≤ d * numerator ∧ d * numerator ≤ (q.2.val : ℝ)) :
    leaf.interval_sign q ⦃ sign => SignSound numerator sign ⦄ := by
  apply WP.spec_mono (interval_sign_spec q.1 q.2)
  intro sign classified
  cases sign
  · have negative : (q.2.val : ℝ) < 0 := by
      exact_mod_cast classified.2
    have scaled := lt_of_le_of_lt enclosed.2 negative
    change numerator < 0
    by_contra! opposite
    exact (not_lt_of_ge (mul_nonneg positive.le opposite)) scaled
  · have nonzero : 0 < (q.1.val : ℝ) := by
      exact_mod_cast classified
    have scaled := lt_of_lt_of_le nonzero enclosed.1
    change 0 < numerator
    by_contra! opposite
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos positive.le opposite)) scaled
  · obtain ⟨loZero, hiZero⟩ := classified
    have above : 0 ≤ d * numerator := by
      simpa only [loZero, Int.cast_zero] using enclosed.1
    have below : d * numerator ≤ 0 := by
      simpa only [hiZero, Int.cast_zero] using enclosed.2
    have zero := le_antisymm below above
    exact (mul_eq_zero.mp zero).resolve_left positive.ne'
  · trivial

private theorem physical_interval (q : I128 × I128) {d h κ numerator flux : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (readout : κ / (8*h) * numerator = flux)
    (enclosed : (q.1.val : ℝ) ≤ d * numerator ∧ d * numerator ≤ (q.2.val : ℝ)) :
    κ/h * ((q.1.val : ℝ) / (8*d)) ≤ flux ∧ flux ≤ κ/h * ((q.2.val : ℝ) / (8*d)) := by
  have bounds := decoded_interval hd enclosed
  have physical : κ/h * (numerator / 8) = flux := by
    rw [← readout]
    ring
  rw [← physical]
  exact ⟨mul_le_mul_of_nonneg_left bounds.1 (div_pos hκ hh).le,
    mul_le_mul_of_nonneg_left bounds.2 (div_pos hκ hh).le⟩

/-- For a quadratic pressure whose five true square averages are enclosed,
the native upper endpoints bound the physical average on the upper subface. -/
theorem upper_physical_range (words : FiveMeans (I64 × I64)) (p : Pressure)
    {d h κ : ℝ} (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hp : p.degreeLETwo)
    (enclosed : PressureBox d words (trueSquareMeans p h)) :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ/h * ((q.1.val : ℝ) / (8*d)) ≤ p.faceMean κ 0 h ∧
      p.faceMean κ 0 h ≤ κ/h * ((q.2.val : ℝ) / (8*d)) ⦄ :=
  WP.spec_mono (upper_decoded_range d words _ enclosed) fun q bounds =>
    physical_interval q hd hh hκ (upper_readout_eq_faceMean p hp hh κ) bounds

/-- The lower endpoint kernel bounds the separate lower physical average. -/
theorem lower_physical_range (words : FiveMeans (I64 × I64)) (p : Pressure)
    {d h κ : ℝ} (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hp : p.degreeLETwo)
    (enclosed : PressureBox d words (trueSquareMeans p h)) :
    leaf.lower_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ/h * ((q.1.val : ℝ) / (8*d)) ≤ p.faceMean κ (-h) 0 ∧
      p.faceMean κ (-h) 0 ≤ κ/h * ((q.2.val : ℝ) / (8*d)) ⦄ :=
  WP.spec_mono (lower_decoded_range d words _ enclosed) fun q bounds =>
    physical_interval q hd hh hκ (lower_readout_eq_faceMean p hp hh κ) bounds

private theorem rescale_sign {value scale : ℝ} {sign : leaf.HangingFaceFluxSign}
    (positive : 0 < scale) (sound : SignSound value sign) : SignSound (scale * value) sign := by
  cases sign
  · exact mul_neg_of_pos_of_neg positive sound
  · exact mul_pos positive sound
  · change value = 0 at sound
    change scale * value = 0
    rw [sound, mul_zero]
  · trivial

/-- The translated upper endpoint and sign calls certify the physical sign
under the declared quadratic and pressure-box assumptions. -/
theorem upper_physical_sign (words : FiveMeans (I64 × I64)) (p : Pressure)
    {d h κ : ℝ} (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hp : p.degreeLETwo)
    (enclosed : PressureBox d words (trueSquareMeans p h)) :
    (do
      let q ← leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      leaf.interval_sign q) ⦃ sign => SignSound (p.faceMean κ 0 h) sign ⦄ := by
  apply WP.spec_bind (upper_decoded_range d words _ enclosed)
  intro q bounds
  apply WP.spec_mono (decoded_sign q hd bounds)
  intro sign sound
  rw [← upper_readout_eq_faceMean p hp hh κ]
  exact rescale_sign (positive_readout_scale hh hκ) sound

/-- The corresponding translated lower calls certify the lower physical sign. -/
theorem lower_physical_sign (words : FiveMeans (I64 × I64)) (p : Pressure)
    {d h κ : ℝ} (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hp : p.degreeLETwo)
    (enclosed : PressureBox d words (trueSquareMeans p h)) :
    (do
      let q ← leaf.lower_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      leaf.interval_sign q) ⦃ sign => SignSound (p.faceMean κ (-h) 0) sign ⦄ := by
  apply WP.spec_bind (lower_decoded_range d words _ enclosed)
  intro q bounds
  apply WP.spec_mono (decoded_sign q hd bounds)
  intro sign sound
  rw [← lower_readout_eq_faceMean p hp hh κ]
  exact rescale_sign (positive_readout_scale hh hκ) sound

end Navier.HangingFaceFluxSource
