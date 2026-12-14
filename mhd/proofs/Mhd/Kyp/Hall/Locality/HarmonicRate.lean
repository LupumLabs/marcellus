import Mhd.Kyp.Hall.Locality.FrequencyScale
import Mhd.Kyp.Hall.Locality.SharpRate

/-!
# A moving rotation on the contrast-independent mode

In terms of v = s/√21 the two test parameters and the resulting
obstruction have rational coefficients. On the full frequency range
0 < s ≤ 1, consecutive powers of v decrease by at least a factor of four.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle

namespace Harmonic

private def time (v : ℝ) := 3*v*(1-5*v/2+17*v^2/8)
private def mix (v : ℝ) := 3*v*(1+5*v/2-7*v^2/8-15*v^3)

private def lower (v : ℝ) :=
  let h := 21*v^2
  1-h/8+247*h^2/6272+25*21^3*v^5/10976-h^3/16

private theorem obstruction {v : ℝ} (hv : 0 < v) (hu : v ≤ 1/4) :
    let h := 21*v^2
    let t := time v
    let z := mix v
    let q := 1-t
    16*(147/32)*(lower v)^2*(q*(h-z+t)^2+(q*z-t)^2) <
      15*h*(h*(1+q)-7/5*(t^2+q*z^2)) := by
  have mono (k : ℕ) : v^k*v ≤ v^k/4 := by
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hv.le k)]
  dsimp only [time,mix,lower]
  linarith only [mono 10,mono 11,mono 12,mono 13,mono 14,mono 15,mono 16,mono 17,
    mono 18,mono 19,mono 20,mono 21,mono 22,mono 23,mono 24,mono 25,pow_pos hv 26]

/-- The free temporal frequency contributes an odd power of the positive
singular value. Only live symmetry of the physical storage is needed. -/
theorem rate_bound {m : ℕ} [NeZero (2*m)] {c l s : ℝ} {B : Storage m}
    (hw : Weak c l B) (hs : LiveSymm B) (hl : 0 < l) {f : Field m}
    (hf : f ≠ 0) (hp : 0 < s) (hu : s ≤ 1)
    (he : C (C f) = (-s^2) • f) (hm : H c f = s^2 • f) :
    Real.sqrt (147/32) * (1-s^2/8+247*s^4/6272+25*Real.sqrt 21*s^5/10976-s^6/16) <
      l*s^2 := by
  let v := Modal.param s
  obtain ⟨hv,hv₀⟩ := Modal.param_bounds hp hu
  have hv' : v ≤ 1/4 := hv₀.trans (by norm_num)
  have ht : time v ≤ 1 := by
    unfold time
    linarith only [hv',mul_le_mul_of_nonneg_left hv' (sq_nonneg v),sq_nonneg v]
  have hq : 0 ≤ 1-time v := sub_nonneg.mpr ht
  have es : s^2 = 21*v^2 := Modal.param_sq s
  have hb := hw.harmonic_bound hs hf (sq_pos_of_pos hp) he hm (time v) (mix v) ht
  rw [es] at hb
  have e : 1-s^2/8+247*s^4/6272+25*Real.sqrt 21*s^5/10976-s^6/16 = lower v := by
    unfold lower
    rw [mul_assoc 25,Modal.param_fifth,show s^4 = (s^2)^2 by ring,show s^6 = (s^2)^3 by ring,es,← mul_assoc 25]
    norm_num [v]
  rw [e,es]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by norm_num)]
  by_contra! bad
  have e' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bad
    (show (0:ℝ) ≤ 16 by norm_num))
    (show 0 ≤ (1-time v)*(21*v^2-mix v+time v)^2+((1-time v)*mix v-time v)^2 by positivity)
  exact (obstruction hv hv').not_ge (hb.trans (by linarith only [e']))

end Harmonic
end
end Mhd.Kyp.Hall.Model.Cycle
