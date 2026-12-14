import Navier.FreeSurfaceResponse.ExposureMoments.SincSound
import Navier.Semantics.FreeSurfaceExposureMomentsContraction

/-! Soundness of `centre.rs` and `space.rs`: on the window centred at the exact centre
`2π (origin + span / 2) / 2^64` with half-widths `π span / 2^64`, `space_mean b` encloses the
window mean of the unit slope shape `φ_b = √2 (rotate e_p) · (cos, sin)(κ_i · x)` and
`space_pair a b` that of `φ_a φ_b`, at Q48. The evaluator reads the centre with the half unit
dropped; for `|k₀| + |k₁| ≤ 16` that moves `cos` and `sin` by at most `16 π / 2^64 < 2⁻⁴⁸`,
inside the one-unit pad of `normalized` and the two-unit pad `√2 2⁻⁴⁸ ≤ 2 · 2⁻⁴⁸` of `padded`. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.Semantics.FreeSurfaceHorizontalRealization
open Navier.Semantics.FreeSurfaceFiniteFootprint (cosWindow sinWindow)
open Navier.Semantics.FreeSurfaceExposureMoments (centred windowFactor wave diffPair sumPair
  mean_height_centred mean_height_mul_centred)

set_option autoImplicit false

noncomputable section

/-! ### The exact window -/

/-- `2π (origin + span / 2) / 2^64` per axis. -/
def exactCentre (R : Rectangle) : Horizontal :=
  ![2 * Real.pi * ((R.origin.1 : ℝ) + R.span.1 / 2) / 2 ^ 64,
    2 * Real.pi * ((R.origin.2 : ℝ) + R.span.2 / 2) / 2 ^ 64]

/-- `π span / 2^64` per axis. -/
def halfWidth (R : Rectangle) : Horizontal :=
  ![Real.pi * R.span.1 / 2 ^ 64, Real.pi * R.span.2 / 2 ^ 64]

theorem halfWidth_pos (R : Rectangle) (i : Fin 2) : 0 < halfWidth R i := by
  have h1 : (1 : ℝ) ≤ R.span.1 := by exact_mod_cast R.span_pos.1
  have h2 : (1 : ℝ) ≤ R.span.2 := by exact_mod_cast R.span_pos.2
  fin_cases i <;> simp [halfWidth] <;> positivity

/-- The real rectangle of the acquisition window (a lift of the torus window). -/
def windowOf (R : Rectangle) : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle :=
  centred (exactCentre R) (halfWidth R) (halfWidth_pos R)

def toWave (k : ℤ × ℤ) : Wavevector := ![k.1, k.2]

/-- `φ_b`: `-√2 sin` for `p = 0`, `√2 cos` for `p = 1`, of `κ_i · x`. -/
def shape (b : Fin 6) : Horizontal → ℝ :=
  height (toWave (WAVES (modeOf b)))
    (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit (phaseOf b)))

theorem angle_toWave (k : ℤ × ℤ) (x : Horizontal) : angle (toWave k) x = k.1 * x 0 + k.2 * x 1 := by
  simp [angle, toWave]

theorem windowFactor_toWave (R : Rectangle) (k : ℤ × ℤ) :
    windowFactor (toWave k) (halfWidth R) =
      Real.sinc (k.1 * (Real.pi * R.span.1 / 2 ^ 64)) * Real.sinc (k.2 * (Real.pi * R.span.2 / 2 ^ 64)) := by
  simp [windowFactor, toWave, halfWidth]

/-! ### Centre pad -/

theorem centre_angle (R : Rectangle) (k : ℤ × ℤ) :
    ∃ N : ℤ, ∃ δ : ℝ, angle (toWave k) (exactCentre R) = latticeAngle k (centre R) + δ + N * (2 * Real.pi) ∧
      |δ| ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (Real.pi / 2 ^ 64) := by
  have axis (o s : ℕ) : ∃ m : ℕ, ∃ e : ℝ, ((o : ℝ) + s / 2) = (((o + (s >>> 1)) % TURN : ℕ) : ℝ) + e +
      (m : ℝ) * 2 ^ 64 ∧ 0 ≤ e ∧ e ≤ 1 / 2 := by
    refine ⟨(o + (s >>> 1)) / TURN, ((s % 2 : ℕ) : ℝ) / 2, ?_, by positivity, ?_⟩
    · have h1 := Nat.mod_add_div (o + (s >>> 1)) TURN
      have h2 := Nat.div_add_mod s 2
      have hs : s >>> 1 = s / 2 := by rw [Nat.shiftRight_eq_div_pow]
      rw [hs] at h1 ⊢
      have e1 : (((o + s / 2) % TURN : ℕ) : ℝ) + (TURN : ℝ) * (((o + s / 2) / TURN : ℕ) : ℝ) =
          (o : ℝ) + ((s / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have e2 : 2 * ((s / 2 : ℕ) : ℝ) + ((s % 2 : ℕ) : ℝ) = s := by exact_mod_cast h2
      have hT : (TURN : ℝ) = 2 ^ 64 := by norm_num [TURN]
      rw [hT] at e1
      linarith
    · have : s % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt s (by norm_num))
      have : ((s % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
  obtain ⟨m1, e1, h1, e10, e11⟩ := axis R.origin.1 R.span.1
  obtain ⟨m2, e2, h2, e20, e21⟩ := axis R.origin.2 R.span.2
  refine ⟨k.1 * m1 + k.2 * m2, 2 * Real.pi * (k.1 * e1 + k.2 * e2) / 2 ^ 64, ?_, ?_⟩
  · have hP : ((Navier.FreeSurface.PhaseModel.period : ℕ) : ℝ) = 2 ^ 64 := by
      norm_num [Navier.FreeSurface.PhaseModel.period]
    simp only [angle_toWave, exactCentre, latticeAngle, centre,
      Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hP]
    push_cast at h1 h2 ⊢
    linear_combination (2 * Real.pi * k.1 / 2 ^ 64) * h1 + (2 * Real.pi * k.2 / 2 ^ 64) * h2
  · have hp : 0 ≤ Real.pi := Real.pi_pos.le
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have t : |(k.1 : ℝ) * e1 + k.2 * e2| ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (1 / 2) := by
      calc _ ≤ |(k.1 : ℝ) * e1| + |(k.2 : ℝ) * e2| := abs_add_le _ _
        _ = |(k.1 : ℝ)| * e1 + |(k.2 : ℝ)| * e2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg e10, abs_of_nonneg e20]
        _ ≤ _ := by nlinarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
    rw [div_le_iff₀ (by positivity)]
    calc 2 * Real.pi * |(k.1 : ℝ) * e1 + k.2 * e2| ≤
        2 * Real.pi * ((|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (1 / 2)) := by gcongr
      _ = _ := by field_simp

/-- The dropped half unit moves `cos` and `sin` by at most `16 π / 2^64` for `|k₀| + |k₁| ≤ 16`. -/
theorem centre_pad_words (R : Rectangle) {k : ℤ × ℤ} (hk : |k.1| + |k.2| ≤ 16) :
    |Real.cos (angle (toWave k) (exactCentre R)) - Real.cos (latticeAngle k (centre R))| ≤
        16 * Real.pi / 2 ^ 64 ∧
      |Real.sin (angle (toWave k) (exactCentre R)) - Real.sin (latticeAngle k (centre R))| ≤
        16 * Real.pi / 2 ^ 64 := by
  obtain ⟨N, δ, he, hδ⟩ := centre_angle R k
  have hk' : |(k.1 : ℝ)| + |(k.2 : ℝ)| ≤ 16 := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast hk
  have b : |δ| ≤ 16 * Real.pi / 2 ^ 64 := by
    refine hδ.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)
  rw [he, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine ⟨(Real.abs_cos_sub_cos_le _ _).trans ?_, (Real.abs_sin_sub_sin_le _ _).trans ?_⟩ <;>
    · rw [add_sub_cancel_left]
      exact b

theorem pad_small : 16 * Real.pi / 2 ^ 64 ≤ 1 / 2 ^ 48 := by
  have := Real.pi_lt_four
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Phases -/

/-- `unit_phase k` encloses `(cos, sin)` of `k` at the exact centre, at Q48. -/
theorem unit_phase_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    {k : ℤ × ℤ} (hk : |k.1| + |k.2| ≤ 16) :
    InWords 48 (unit_phase evaluate k (centre R)).1 (Real.cos (angle (toWave k) (exactCentre R))) ∧
      InWords 48 (unit_phase evaluate k (centre R)).2 (Real.sin (angle (toWave k) (exactCentre R))) := by
  unfold unit_phase
  split_ifs with h0
  · have hz : angle (toWave k) (exactCentre R) = 0 := by rw [angle_toWave, h0.1, h0.2]; simp
    rw [hz, Real.cos_zero, Real.sin_zero]
    exact ⟨⟨by norm_num [PHASE_ONE], by norm_num [PHASE_ONE]⟩, zero_words 48⟩
  · have pad := centre_pad_words R hk
    exact ⟨normalized_words (hev.cosine k (centre R)) (pad.1.trans pad_small) (Real.abs_cos_le_one _),
      normalized_words (hev.sine k (centre R)) (pad.2.trans pad_small) (Real.abs_sin_le_one _)⟩

theorem padded_words {x : Interval} {v w : ℝ} (hx : InWords 48 x v) (near : |w - v| ≤ 2 / 2 ^ 48) :
    InWords 48 (padded x) w := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  have n := abs_le.mp near
  have hP : (0 : ℝ) < 2 ^ 48 := by positivity
  refine inWords_of_scaled ?_ ?_ <;> simp only [padded, SCALED_PAD] <;> push_cast
  · have := mul_le_mul_of_nonneg_right n.1 hP.le
    rw [show -(2 / 2 ^ 48 : ℝ) * 2 ^ 48 = -2 by norm_num] at this
    nlinarith
  · have := mul_le_mul_of_nonneg_right n.2 hP.le
    rw [show (2 / 2 ^ 48 : ℝ) * 2 ^ 48 = 2 by norm_num] at this
    nlinarith

/-- `scaled_phase k` encloses `√2 (cos, sin)` of `k` at the exact centre, at Q48. -/
theorem scaled_phase_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    {k : ℤ × ℤ} (hk : |k.1| + |k.2| ≤ 16) :
    InWords 48 (scaled_phase evaluate k (centre R)).1
        (Real.sqrt 2 * Real.cos (angle (toWave k) (exactCentre R))) ∧
      InWords 48 (scaled_phase evaluate k (centre R)).2
        (Real.sqrt 2 * Real.sin (angle (toWave k) (exactCentre R))) := by
  have pad := centre_pad_words R hk
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have scale (u v : ℝ) (h : |u - v| ≤ 16 * Real.pi / 2 ^ 64) :
      |Real.sqrt 2 * u - Real.sqrt 2 * v| ≤ 2 / 2 ^ 48 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |u - v| ≤ 2 * (1 / 2 ^ 48) :=
          mul_le_mul hs (h.trans pad_small) (abs_nonneg _) (by norm_num)
      _ = 2 / 2 ^ 48 := by ring
  exact ⟨padded_words (hev.cosine k (centre R)) (scale _ _ pad.1),
    padded_words (hev.sine k (centre R)) (scale _ _ pad.2)⟩

/-! ### Tables -/

theorem wave_bounded (i j : Fin 3) :
    |(wave_sub (WAVES i) (WAVES j)).1| + |(wave_sub (WAVES i) (WAVES j)).2| ≤ 16 ∧
      |(wave_add (WAVES i) (WAVES j)).1| + |(wave_add (WAVES i) (WAVES j)).2| ≤ 16 := by
  fin_cases i <;> fin_cases j <;> simp [WAVES, wave_sub, wave_add]

theorem waves_bounded (i : Fin 3) : |(WAVES i).1| + |(WAVES i).2| ≤ 16 := by
  fin_cases i <;> simp [WAVES]

/-- `weighted k` encloses `w(k) (cos, sin)(k · c)` at Q48. -/
theorem weighted_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    {k : ℤ × ℤ} (hk : |k.1| + |k.2| ≤ 16) :
    InWords 48 (weighted evaluate k R.span (centre R)).1
        (windowFactor (toWave k) (halfWidth R) * Real.cos (angle (toWave k) (exactCentre R))) ∧
      InWords 48 (weighted evaluate k R.span (centre R)).2
        (windowFactor (toWave k) (halfWidth R) * Real.sin (angle (toWave k) (exactCentre R))) := by
  have w := window_words hev k R.span_pos.1 R.span_pos.2
  rw [← windowFactor_toWave] at w
  have u := unit_phase_words hev R hk
  exact ⟨product_words_words (p₁ := 62) (p₂ := 48) (by rfl) w u.1,
    product_words_words (p₁ := 62) (p₂ := 48) (by rfl) w u.2⟩

/-- `space_mean b` encloses the window mean of `φ_b`. -/
theorem space_mean_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    (b : Fin 6) : InWords 48 (space_mean evaluate R b) ((windowOf R).mean (shape b)) := by
  rw [windowOf, shape, mean_height_centred]
  have w := window_words hev (WAVES (modeOf b)) R.span_pos.1 R.span_pos.2
  rw [← windowFactor_toWave] at w
  have sp := scaled_phase_words hev R (waves_bounded (modeOf b))
  unfold space_mean
  rw [height_apply]
  set W := windowFactor (toWave (WAVES (modeOf b))) (halfWidth R)
  set θ := angle (toWave (WAVES (modeOf b))) (exactCentre R)
  split_ifs with hp
  · have e : (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit (phaseOf b))) 0 = 0 ∧
        (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit (phaseOf b))) 1 = -1 := by
      rw [hp]
      simp [rotate, Navier.Semantics.FreeSurfaceExposureMoments.unit]
    rw [e.1, e.2]
    have := scaled_words (product_words_words (p₁ := 62) (p₂ := 48) (q := 48) (s := SINC_BITS)
      (by rfl) w sp.2) (-1)
    rw [show W * (Real.sqrt 2 * (0 * Real.cos θ + -1 * Real.sin θ)) =
      ((-1 : ℤ) : ℝ) * (W * (Real.sqrt 2 * Real.sin θ)) by push_cast; ring]
    exact this
  · have hp1 : phaseOf b = 1 := by
      ext
      have h1 := (phaseOf b).isLt
      have h2 : (phaseOf b).val ≠ 0 := fun h => hp (Fin.ext h)
      simp only [Fin.val_one]
      omega
    have e : (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit (phaseOf b))) 0 = 1 ∧
        (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit (phaseOf b))) 1 = 0 := by
      rw [hp1]
      simp [rotate, Navier.Semantics.FreeSurfaceExposureMoments.unit]
    rw [e.1, e.2]
    have := product_words_words (p₁ := 62) (p₂ := 48) (q := 48) (s := SINC_BITS) (by rfl) w sp.1
    rw [show W * (Real.sqrt 2 * (1 * Real.cos θ + 0 * Real.sin θ)) = W * (Real.sqrt 2 * Real.cos θ) by
      ring]
    exact this

/-- The diffPair and sumPair coefficients of rotated unit vectors are the integer `minus`,
`plus` of `pair_entry`. -/
theorem rotated_pairs (p q : Fin 2) :
    let a := rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit p)
    let b := rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit q)
    let A := ROTATED p
    let B := ROTATED q
    diffPair a b 0 = ((A.1 * B.1 + A.2 * B.2 : ℤ) : ℝ) ∧ diffPair a b 1 = ((A.2 * B.1 - A.1 * B.2 : ℤ) : ℝ) ∧
      sumPair a b 0 = ((A.1 * B.1 - A.2 * B.2 : ℤ) : ℝ) ∧ sumPair a b 1 = ((A.1 * B.2 + A.2 * B.1 : ℤ) : ℝ) := by
  fin_cases p <;> fin_cases q <;>
    simp [diffPair, sumPair, rotate, ROTATED, Navier.Semantics.FreeSurfaceExposureMoments.unit]

theorem toWave_sub (k l : ℤ × ℤ) : toWave k - toWave l = toWave (wave_sub k l) := by
  ext i
  fin_cases i <;> simp [toWave, wave_sub]

theorem toWave_add (k l : ℤ × ℤ) : toWave k + toWave l = toWave (wave_add k l) := by
  ext i
  fin_cases i <;> simp [toWave, wave_add]

/-- The ordered pair entry encloses the window mean of `φ_(2i+p) φ_(2j+q)`. -/
theorem ordered_pair_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    (i j : Fin 3) (p q : Fin 2) :
    InWords 48 (ordered_pair evaluate R i j p q)
      ((windowOf R).mean (fun x =>
        height (toWave (WAVES i)) (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit p)) x *
        height (toWave (WAVES j)) (rotate (Navier.Semantics.FreeSurfaceExposureMoments.unit q)) x)) := by
  rw [windowOf, mean_height_mul_centred, toWave_sub, toWave_add]
  have hb := wave_bounded i j
  have m := weighted_words hev R hb.1
  have pl := weighted_words hev R hb.2
  obtain ⟨d0, d1, s0, s1⟩ := rotated_pairs p q
  unfold ordered_pair pair_entry
  simp only [Navier.Semantics.FreeSurfaceExposureMoments.wave]
  rw [d0, d1, s0, s1]
  have e := sum_words
    (sum_words (scaled_words m.1 ((ROTATED p).1 * (ROTATED q).1 + (ROTATED p).2 * (ROTATED q).2))
      (scaled_words m.2 ((ROTATED p).2 * (ROTATED q).1 - (ROTATED p).1 * (ROTATED q).2)))
    (sum_words (scaled_words pl.1 ((ROTATED p).1 * (ROTATED q).1 - (ROTATED p).2 * (ROTATED q).2))
      (scaled_words pl.2 ((ROTATED p).1 * (ROTATED q).2 + (ROTATED p).2 * (ROTATED q).1)))
  convert e using 1
  ring

/-- `Fin 6` index of mode `i` and phase `p`. -/
def basisIndex (i : Fin 3) (p : Fin 2) : Fin 6 := ⟨2 * i.val + p.val, by omega⟩

theorem basisIndex_parts (b : Fin 6) : basisIndex (modeOf b) (phaseOf b) = b := by
  ext
  simp [basisIndex, modeOf, phaseOf]
  omega

/-- `space_pair a b` encloses the window mean of `φ_a φ_b`, in either order of the loop. -/
theorem space_pair_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (R : Rectangle)
    (a b : Fin 6) :
    InWords 48 (space_pair evaluate R a b) ((windowOf R).mean (fun x => shape a x * shape b x)) := by
  unfold space_pair
  split_ifs
  · exact ordered_pair_words hev R (modeOf a) (modeOf b) (phaseOf a) (phaseOf b)
  · have h := ordered_pair_words hev R (modeOf b) (modeOf a) (phaseOf b) (phaseOf a)
    have e : (fun x => shape a x * shape b x) = fun x => shape b x * shape a x := by
      funext x
      ring
    rw [e]
    exact h

end

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.halfWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.halfWidth_pos

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.angle_toWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.angle_toWave

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.windowFactor_toWave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.windowFactor_toWave

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.centre_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.centre_angle

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.centre_pad_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.centre_pad_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.pad_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.pad_small

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.unit_phase_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.unit_phase_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.padded_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.padded_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.scaled_phase_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.scaled_phase_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.wave_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.wave_bounded

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.waves_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.waves_bounded

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.weighted_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.weighted_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.space_mean_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.space_mean_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.rotated_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.rotated_pairs

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.toWave_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.toWave_sub

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.toWave_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.toWave_add

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ordered_pair_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ordered_pair_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.basisIndex_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.basisIndex_parts

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.space_pair_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.space_pair_words
