import Max.Hypotheses.PolyMax.Annulus.Duo.Near

/-! # Near balance up to equal strengths

A margin replaces the factor of two between the strengths. It bounds from
below the sum of the distance ratio and the relative sign. For like signs
that sum is at least two. For opposite signs it is the excess of the ratio
over one. The point is located in units of its distance to the stronger
source, and the cubic weights are compared without a gap between them.
For opposite signs without a margin, that distance times the excess still
bounds the separation of the two sources.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

variable {ca cb ε μ : ℝ} {u v : Space}

namespace Poised

variable (h : Poised ca cb u v ε)

include h

/-- The ratio of the cubic weights is the inverse of the distance ratio at
a zero, up to the relative sign. -/
theorem weights :
    |polarity (like ca cb) - ca * ‖v‖^3 / (cb * ‖u‖^3) * ratio ca cb| ≤ 2 * ε := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have nb := h.active
  have pB : 0 < |cb / ‖v‖^3| := abs_pos.mpr (div_ne_zero h.active (pow_pos pb 3).ne')
  have e : polarity (like ca cb) * (cb / ‖v‖^3) - ca / ‖u‖^3 * ratio ca cb =
      cb / ‖v‖^3 * (polarity (like ca cb) - ca * ‖v‖^3 / (cb * ‖u‖^3) * ratio ca cb) := by
    field_simp
  have c := h.cubes
  rw [e, abs_mul, mul_comm (2 * ε)] at c
  exact le_of_mul_le_mul_left c pB

/-- The inverse-cube weight of the stronger source is at most slightly larger. -/
theorem slopes (strong : |cb| ≤ |ca|) : |ca| / ‖u‖^3 ≤ (1 + 2 * ε) * (|cb| / ‖v‖^3) := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have hρ := ratio_one h.active strong
  let A := ca / ‖u‖^3
  let B := cb / ‖v‖^3
  have absA : |A| = |ca| / ‖u‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pa 3)]
  have absB : |B| = |cb| / ‖v‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pb 3)]
  have c : |polarity (like ca cb) * B - A * ratio ca cb| ≤ 2 * ε * |B| := h.cubes
  have t := abs_sub_abs_le_abs_sub (A * ratio ca cb) (polarity (like ca cb) * B)
  rw [abs_sub_comm (A * ratio ca cb), abs_mul, abs_mul (polarity (like ca cb)), abs_polarity,
    one_mul, abs_of_pos (by linarith only [hρ] : 0 < ratio ca cb)] at t
  have grow : |A| ≤ |A| * ratio ca cb := le_mul_of_one_le_right (abs_nonneg _) hρ
  rw [← absA, ← absB]
  linarith only [t, c, grow]

/-- With a margin μ the multiple of the cubic weights, averaged with the
identity, is at most 1 - μ/4 + ε in absolute value. The bound is below one
only when ε is below a quarter of the margin. That is not assumed here.
`Peer.step_deriv` supplies it. -/
theorem rate (strong : |cb| ≤ |ca|) (pos : 0 ≤ μ) (unit : μ ≤ 1)
    (margin : μ ≤ ratio ca cb + polarity (like ca cb)) :
    |1 - ca * ‖v‖^3 / (cb * ‖u‖^3)| ≤ 2 - μ/2 + 2 * ε := by
  have he := h.nonneg
  let ρ := ratio ca cb
  let σ := polarity (like ca cb)
  let k := ca * ‖v‖^3 / (cb * ‖u‖^3)
  have hρ : 1 ≤ ρ := ratio_one h.active strong
  have pρ : 0 < ρ := by linarith only [hρ]
  have lo : -(2 * ε) ≤ σ - k * ρ := (abs_le.mp h.weights).1
  have hi : σ - k * ρ ≤ 2 * ε := (abs_le.mp h.weights).2
  have s₁ : -1 ≤ σ := (abs_le.mp (abs_polarity (like ca cb)).le).1
  have s₂ : σ ≤ 1 := (abs_le.mp (abs_polarity (like ca cb)).le).2
  change |1 - k| ≤ 2 - μ/2 + 2 * ε
  rw [abs_le]
  constructor
  · rcases le_or_gt k 0 with neg | posk
    · linarith only [neg, unit, he]
    · have grow : k ≤ k * ρ := le_mul_of_one_le_right posk.le hρ
      linarith only [grow, lo, s₂, unit]
  · have key : (μ/2 - 1 - 2 * ε) * ρ ≤ k * ρ := by
      have p₁ : 0 ≤ ε * (ρ - 1) := mul_nonneg he (sub_nonneg.mpr hρ)
      have p₂ : 0 ≤ μ * (1 + σ) := mul_nonneg pos (by linarith only [s₁])
      have p₃ : 0 ≤ (ρ + σ - μ) * (1 - μ/2) :=
        mul_nonneg (sub_nonneg.mpr margin) (by linarith only [unit])
      have p₄ : 0 ≤ μ * (1 - μ) := mul_nonneg pos (sub_nonneg.mpr unit)
      linarith only [hi, p₁, p₂, p₃, p₄]
    linarith only [le_of_mul_le_mul_right key pρ]

/-- With a margin μ the point lies near the axial zero for the relative
sign, in units of its distance to the stronger source. -/
theorem near (strong : |cb| ≤ |ca|) (pos : 0 < μ) (fine : 40 * ε ≤ μ)
    (margin : μ ≤ ratio ca cb + polarity (like ca cb)) :
    ‖u - (ratio ca cb / (ratio ca cb + polarity (like ca cb))) • (u - v)‖ ≤
      7/2 * (ε / μ) * ‖u‖ := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have he := h.nonneg
  let ρ := ratio ca cb
  let σ := polarity (like ca cb)
  have hρ : 1 ≤ ρ := ratio_one h.active strong
  have pρ : 0 < ρ := by linarith only [hρ]
  have hγ : 0 < ρ + σ := pos.trans_le margin
  let A := ca / ‖u‖^3
  let B := cb / ‖v‖^3
  have absA : |A| = |ca| / ‖u‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pa 3)]
  have pB : 0 < |B| := abs_pos.mpr (div_ne_zero h.active (pow_pos pb 3).ne')
  have cubes : |σ * B - A * ρ| ≤ 2 * ε * |B| := h.cubes
  have unit : |σ * B| = |B| := by
    rw [abs_mul, abs_polarity, one_mul]
  have wa : ρ * |A| ≤ (1 + 2 * ε) * |B| := by
    have t := abs_sub_abs_le_abs_sub (A * ρ) (σ * B)
    rw [abs_sub_comm (A * ρ), unit, abs_mul, abs_of_pos pρ] at t
    linarith only [t, cubes]
  have low : (ρ + σ - 2 * ε) * |B| ≤ ρ * |A + B| := by
    have e : ρ * (A + B) = (ρ + σ) * B - (σ * B - A * ρ) := by ring
    have t := abs_sub_abs_le_abs_sub ((ρ + σ) * B) (σ * B - A * ρ)
    rw [← e, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos pρ] at t
    linarith only [t, cubes]
  have field : ‖A • u + B • v‖ ≤ ε * (|A| * ‖u‖) := by
    have e : |ca| / ‖u‖^2 = |A| * ‖u‖ := by
      rw [absA]
      field_simp
    rw [← e]
    exact h.cancel
  have total : |A + B| * ‖u - (ρ / (ρ + σ)) • (u - v)‖ ≤
      ε * (|A| * ‖u‖) + |σ * B - A * ρ| / (ρ + σ) * ‖u - v‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, solve hγ.ne' u v]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hγ]
    exact add_le_add field le_rfl
  have reach : ρ / (ρ + σ) * ‖u - v‖ ≤ ‖u‖ + ‖u - (ρ / (ρ + σ)) • (u - v)‖ := by
    have t := norm_sub_le u (u - (ρ / (ρ + σ)) • (u - v))
    rwa [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos pρ hγ)] at t
  change ‖u - (ρ / (ρ + σ)) • (u - v)‖ ≤ 7/2 * (ε / μ) * ‖u‖
  set N := ‖u - (ρ / (ρ + σ)) • (u - v)‖
  have hN : 0 ≤ N := norm_nonneg _
  have scaled : |B| * ((ρ + σ - 2 * ε) * N) ≤
      |B| * (ε * (1 + 2 * ε) * ‖u‖ + 2 * ε * (‖u‖ + N)) := by
    calc
      _ = (ρ + σ - 2 * ε) * |B| * N := by ring
      _ ≤ ρ * |A + B| * N := mul_le_mul_of_nonneg_right low hN
      _ = ρ * (|A + B| * N) := by ring
      _ ≤ ρ * (ε * (|A| * ‖u‖) + |σ * B - A * ρ| / (ρ + σ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left total pρ.le
      _ = ε * (ρ * |A|) * ‖u‖ + |σ * B - A * ρ| * (ρ / (ρ + σ) * ‖u - v‖) := by
        field_simp
      _ ≤ ε * ((1 + 2 * ε) * |B|) * ‖u‖ + 2 * ε * |B| * (‖u‖ + N) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wa he) pa.le)
          (mul_le_mul cubes reach (by positivity) (by positivity))
      _ = _ := by ring
  have core := le_of_mul_le_mul_left scaled pB
  have p₁ : 0 ≤ (ρ + σ - μ) * N := mul_nonneg (sub_nonneg.mpr margin) hN
  have p₂ : 0 ≤ (μ - 40 * ε) * N := mul_nonneg (sub_nonneg.mpr fine) hN
  have p₃ : 0 ≤ (1/100 - ε) * (ε * ‖u‖) :=
    mul_nonneg (sub_nonneg.mpr h.small) (mul_nonneg he pa.le)
  have p₄ : 0 ≤ ε * ‖u‖ := mul_nonneg he pa.le
  rw [show 7/2 * (ε / μ) * ‖u‖ = 7/2 * ε * ‖u‖ / μ by ring, le_div_iff₀ pos]
  linarith only [core, p₁, p₂, p₃, p₄]

/-- For opposite signs the two sources are close together in units of the
distance to the stronger one, up to the excess of the distance ratio over one. -/
theorem escape (strong : |cb| ≤ |ca|) (differ : ca * cb < 0) :
    ‖u - v‖ ≤ (ratio ca cb - 1 + 3 * ε) * ‖u‖ := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have he := h.nonneg
  have small := h.small
  have hρ : 1 ≤ ratio ca cb := ratio_one h.active strong
  have pρ : 0 < ratio ca cb := by linarith only [hρ]
  have opp : polarity (like ca cb) = -1 := by
    rw [show like ca cb = false from decide_eq_false (not_lt.mpr differ.le)]
    simp [polarity]
  have al : ‖u + (-1 * (‖u‖ / ‖v‖)) • v‖ ≤ 2 * ε * ‖u‖ := opp ▸ h.aligned
  have lo : -(ε * (ratio ca cb * ‖v‖)^2) ≤ (ratio ca cb * ‖v‖)^2 - ‖u‖^2 :=
    (abs_le.mp h.squares).1
  have hi : (ratio ca cb * ‖v‖)^2 - ‖u‖^2 ≤ ε * (ratio ca cb * ‖v‖)^2 :=
    (abs_le.mp h.squares).2
  have one : 0 < 1 - ε := by linarith only [small]
  have up : ‖v‖ ≤ (1 + ε) * ‖u‖ := by
    by_contra neg
    have sq : ((1 + ε) * ‖u‖)^2 < ‖v‖^2 :=
      pow_lt_pow_left₀ (not_le.mp neg) (by positivity) two_ne_zero
    have grow : ‖v‖^2 ≤ (ratio ca cb * ‖v‖)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hρ)
    have a₁ := mul_lt_mul_of_pos_left sq one
    have a₂ := mul_le_mul_of_nonneg_left grow one.le
    have c : 1 ≤ (1 - ε) * (1 + ε)^2 := by
      linarith only [mul_nonneg he (sub_nonneg.mpr small),
        mul_nonneg (mul_nonneg he he) (sub_nonneg.mpr small), he]
    have a₃ : ‖u‖^2 ≤ (1 - ε) * ((1 + ε) * ‖u‖)^2 :=
      (le_mul_of_one_le_left (sq_nonneg _) c).trans_eq (by ring)
    linarith only [a₁, a₂, a₃, hi]
  have down : (2 - ratio ca cb - ε) * ‖u‖ ≤ ‖v‖ := by
    by_contra neg
    have lt := not_le.mp neg
    have c0 : 0 < 2 - ratio ca cb - ε := by
      by_contra n0
      have neg' := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n0) pa.le
      linarith only [neg', lt, pb]
    have sq : ‖v‖^2 < ((2 - ratio ca cb - ε) * ‖u‖)^2 := pow_lt_pow_left₀ lt pb.le two_ne_zero
    have rc : ratio ca cb * (2 - ratio ca cb - ε) ≤ 1 - ε := by
      linarith only [mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hρ),
        mul_nonneg he (sub_nonneg.mpr hρ)]
    have sq' : (ratio ca cb * (2 - ratio ca cb - ε))^2 ≤ (1 - ε)^2 :=
      pow_le_pow_left₀ (mul_nonneg pρ.le c0.le) rc 2
    have top : (1 + ε) * (1 - ε)^2 ≤ 1 := by
      linarith only [mul_nonneg (mul_nonneg he he) one.le, he]
    have a₁ : (1 + ε) * (ratio ca cb^2 * ‖v‖^2) <
        (1 + ε) * (ratio ca cb^2 * ((2 - ratio ca cb - ε) * ‖u‖)^2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left sq (pow_pos pρ 2)) (by linarith only [he])
    have a₂ : (1 + ε) * (ratio ca cb^2 * ((2 - ratio ca cb - ε) * ‖u‖)^2) ≤ ‖u‖^2 := by
      calc
        _ = (1 + ε) * (ratio ca cb * (2 - ratio ca cb - ε))^2 * ‖u‖^2 := by ring
        _ ≤ (1 + ε) * (1 - ε)^2 * ‖u‖^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left sq' (by linarith only [he])) (sq_nonneg _)
        _ ≤ 1 * ‖u‖^2 := mul_le_mul_of_nonneg_right top (sq_nonneg _)
        _ = _ := one_mul _
    linarith only [a₁, a₂, lo]
  have gap : |‖u‖ - ‖v‖| ≤ (ratio ca cb - 1 + ε) * ‖u‖ := by
    rw [abs_le]
    have grow : (1 + ε) * ‖u‖ ≤ (ratio ca cb + ε) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ]) pa.le
    constructor
    · linarith only [up, grow]
    · linarith only [down]
  have tail : ‖(‖u‖ / ‖v‖ - 1) • v‖ = |‖u‖ - ‖v‖| := by
    have e : (‖u‖ / ‖v‖ - 1) * ‖v‖ = ‖u‖ - ‖v‖ := by field_simp
    rw [norm_smul, Real.norm_eq_abs, ← e, abs_mul, abs_of_pos pb]
  rw [show u - v = (u + (-1 * (‖u‖ / ‖v‖)) • v) + (‖u‖ / ‖v‖ - 1) • v by module]
  apply (norm_add_le _ _).trans
  rw [tail]
  linarith only [al, gap]

end Poised

end
end Max.Hypotheses.PolyMax.Annulus.Duo
