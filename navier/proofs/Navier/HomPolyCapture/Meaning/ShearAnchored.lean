import Navier.HomPolyCapture.Meaning.ShearPolarization

/-!
#. Tangent and phase losses of the finite fourth-order score

Here u is the first normal fraction and q the square of the imaginary part
in the chart with second normal i√(1-u). The estimates concern the specified
truncation. Applying them to an optimized support requires remainder bounds.
-/

namespace Navier.HomPolyCapture.Meaning.ShearAnchored

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover Real Set

set_option autoImplicit false
noncomputable section

variable {T ε u q : ℝ}

theorem coupling_box (p : LinearPeak T) :
    coupling T ∈ Ioo (0.5920806 : ℝ) 0.5920813 := by
  obtain ⟨bl, bu⟩ := second_gain_box p
  obtain ⟨ml, mu⟩ := mismatch_box p
  have sl : 0.22269892 ≤ √(secondGain T) := le_sqrt_of_sq_le (by linarith only [bl])
  have su : √(secondGain T) ≤ 0.22269895 :=
    (sqrt_le_left (by norm_num)).mpr (by linarith only [bu])
  have gp : 0 < G T := by linarith only [p.height.1]
  have sp : 0 < √(secondGain T) := by linarith only [sl]
  rw [coupling, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact ⟨by linarith only [ml, mul_le_mul p.height.2.le su sp.le (by norm_num)],
    by linarith only [mu, mul_le_mul p.height.1.le sl (by norm_num) gp.le]⟩

theorem isolated_box (p : LinearPeak T) :
    -isolated T ∈ Ioo (0.131202 : ℝ) 0.131205 := by
  have gp : 0 < G T := by linarith only [p.height.1]
  rw [isolated, ← neg_div, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact ⟨by linarith only [p.loss_box.1, pow_le_pow_left₀ gp.le p.height.2.le 2],
    by linarith only [p.loss_box.2, pow_le_pow_left₀ (by norm_num) p.height.1.le 2]⟩

/-- The radial normalization retains the phase even though the homogeneous
quartic terms are phase independent. -/
def score (T ε u q : ℝ) :=
  ε^2 + 2 * coupling T * ε^3 * (u - 2*q) * √(1-u) +
    ε^4 * (isolated T * u^2 + mixedMoment T * u * (1-u) + secondIsolated T * (1-u)^2 -
      3 * (coupling T)^2 * (u - 2*q)^2 * (1-u))

def anchor (T ε : ℝ) := ε^2 + ε^4 * secondIsolated T

def tilt (T ε : ℝ) := 2 * coupling T * ε^3 + mixingSlope T * ε^4

/-- Normalized loss coefficient, extended through u = 0. -/
def loss (T ε u : ℝ) :=
  2 * coupling T / (1 + √(1-u)) +
    ε * (mixedMoment T - isolated T - secondIsolated T + 3 * (coupling T)^2 * (1-u))

def phase (T ε u q : ℝ) :=
  4 * coupling T * √(1-u) - 12 * ε * (coupling T)^2 * (u-q) * (1-u)

theorem favorable (T ε u : ℝ) :
    score T ε u 0 =
      ε^2 + 2 * coupling T * ε^3 * u * √(1-u) + ε^4 * supportQuartic T 0 u := by
  simp [score, supportQuartic]

theorem factorization (T ε q : ℝ) (hu : u ≤ 1) :
    anchor T ε + tilt T ε * u - score T ε u q =
      ε^3 * (loss T ε u * u^2 + phase T ε u q * q) := by
  unfold anchor tilt score mixingSlope loss phase
  have root : 0 < 1 + √(1-u) := by positivity
  field_simp
  linear_combination -2 * coupling T * ε^3 * u * sq_sqrt (sub_nonneg.mpr hu)

theorem factored (T ε : ℝ) (hu : u ≤ 1) :
    score T ε u 0 = anchor T ε + tilt T ε * u - ε^3 * loss T ε u * u^2 := by
  linarith only [factorization T ε 0 hu]

/-- Rationalizing the square root retains enough of the cubic gain
away from either endpoint to offset the linear change of the quartic. -/
private theorem root_bounds {d : ℝ} (hd : 0 ≤ d) (hu : u ∈ Icc (0 : ℝ) 1) :
    d + d / 4 * u ≤ 2*d / (1 + √(1-u)) ∧
    2*d / (1 + √(1-u)) ≤ 2*d - d * (1-u) := by
  have hp := sqrt_nonneg (1-u)
  have hi : √(1-u) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith only [hu.1])
  have sq := sq_sqrt (sub_nonneg.mpr hu.2)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · have lo : u * (1 + √(1-u)) ≤ 4 * (1 - √(1-u)) := by
      linarith only [sq, sq_nonneg (1 - √(1-u)), mul_le_mul_of_nonneg_left hi hu.1]
    linarith only [mul_le_mul_of_nonneg_left lo hd]
  · have h : 1-u ≤ √(1-u) := by linarith only [sq, mul_le_mul_of_nonneg_left hi hp]
    linarith only [mul_le_mul_of_nonneg_left h hd,
      mul_nonneg hd (mul_nonneg hu.1 hp)]

theorem loss_bounds (p : LinearPeak T) (hu : u ∈ Icc (0 : ℝ) 1) :
    loss T 0.01 u ∈ Icc (0.6176 : ℝ) 1.1992 := by
  obtain ⟨dl, du⟩ := coupling_box p
  obtain ⟨il, iu⟩ := isolated_box p
  obtain ⟨⟨sl, su⟩, ⟨ml, mu⟩⟩ := ShearPolarization.moments p
  have hd := (moment_signs p).2
  obtain ⟨lo, hi⟩ := root_bounds hd.le hu
  have sq := pow_le_pow_left₀ hd.le du.le 2
  have comp : 3 * 0.01 * (coupling T)^2 ≤ coupling T / 4 := by linarith only [sq, dl]
  unfold loss
  constructor
  · linarith only [dl, il, sl, ml, lo, pow_le_pow_left₀ (by norm_num) dl.le 2,
      mul_le_mul_of_nonneg_right comp hu.1]
  · linarith only [du, iu, su, mu, hi, mul_le_mul_of_nonneg_right comp (sub_nonneg.mpr hu.2),
      mul_nonneg hd.le (sub_nonneg.mpr hu.2)]

/-- The worst phase slope occurs at q = 0. At the edge u = 3/4
the cubic contribution is smallest. The increase of u(1-u) towards
the interior is dominated by the increase of the square root. -/
theorem phase_margin (p : LinearPeak T) (he : ε ∈ Icc (0 : ℝ) 0.01)
    (hu : u ∈ Icc (0 : ℝ) (3/4)) (hq : 0 ≤ q) :
    1.1762 ≤ phase T ε u q := by
  obtain ⟨dl, du⟩ := coupling_box p
  have hd := (moment_signs p).2
  have hi : u ≤ 1 := by linarith only [hu.2]
  have hs : 1/2 ≤ √(1-u) := le_sqrt_of_sq_le (by linarith only [hu.2])
  have hb : √(1-u) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith only [hu.1])
  have shape : u * (1-u) ≤ 3/16 + (√(1-u) - 1/2) := by
    linarith only [sq_sqrt (sub_nonneg.mpr hi), sq_nonneg (u - 3/4), hs,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hs)]
  have cost : ε * (coupling T)^2 * ((u-q) * (1-u)) ≤
      0.01 * 0.5920813^2 * (3/16 + (√(1-u) - 1/2)) := by
    have h := he.1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_self u hq) (sub_nonneg.mpr hi)) (by positivity : 0 ≤ ε * (coupling T)^2)).trans ?_
    exact mul_le_mul (mul_le_mul he.2 (pow_le_pow_left₀ hd.le du.le 2) (sq_nonneg _)
      (by norm_num)) shape (mul_nonneg hu.1 (sub_nonneg.mpr hi)) (by norm_num)
  unfold phase
  linarith only [cost, hs, mul_le_mul_of_nonneg_right dl.le (sqrt_nonneg (1-u))]

theorem phase_bound (p : LinearPeak T) (hu : u ∈ Icc (0 : ℝ) (3/4)) (hq : 0 ≤ q) :
    score T 0.01 u q + 1.1762 * (0.01 : ℝ)^3 * q ≤ score T 0.01 u 0 := by
  have hi : u ≤ 1 := by linarith only [hu.2]
  have margin := phase_margin p (show (0.01 : ℝ) ∈ Icc (0 : ℝ) 0.01 by norm_num) hu hq
  linarith only [factorization T 0.01 q hi, factored T 0.01 hi,
    mul_le_mul_of_nonneg_right margin hq]

/-- The constant and linear terms subtracted in the factorization
are the value and the derivative in the first normal fraction. -/
theorem value_slope (T ε : ℝ) :
    score T ε 0 0 = anchor T ε ∧
    HasDerivAt (fun u => score T ε u 0) (tilt T ε) 0 := by
  constructor
  · simp [score, anchor]
  simp_rw [favorable]
  have a := hasDerivAt_id' (0 : ℝ)
  have b := (a.const_sub 1).sqrt (by norm_num)
  have c := (((a.const_mul (2 * coupling T * ε^3)).mul b).const_add (ε^2)).add
    ((support_slope T 0).const_mul (ε^4))
  apply c.congr_deriv
  simp [tilt, mul_comm]

/-- The derivative involves twice the phase argument in the secant loss. -/
theorem phase_derivative (T ε u q : ℝ) :
    HasDerivAt (score T ε u) (-(ε^3 * phase T ε u (2*q))) q := by
  have a := ((hasDerivAt_id' q).const_mul 2).const_sub u
  have b := ((a.const_mul (2 * coupling T * ε^3)).mul_const (√(1-u))).const_add (ε^2)
  have c := (((a.pow 2).const_mul (3 * (coupling T)^2)).mul_const (1-u)).const_sub
    (isolated T * u^2 + mixedMoment T * u * (1-u) + secondIsolated T * (1-u)^2)
  apply (b.add (c.const_mul (ε^4))).congr_deriv
  unfold phase
  ring

theorem phase_derivative_bound (p : LinearPeak T) (he : ε ∈ Icc (0 : ℝ) 0.01)
    (hu : u ∈ Icc (0 : ℝ) (3/4)) (hq : 0 ≤ q) :
    deriv (score T ε u) q ≤ -(1.1762 * ε^3) := by
  rw [(phase_derivative T ε u q).deriv, mul_comm 1.1762]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (phase_margin p he hu
    (show 0 ≤ 2*q by positivity)) (pow_nonneg he.1 3))

/-- The uniform phase margin degenerates at the opposite pole. The
favorable phase still maximizes the finite score on the whole chart. -/
theorem phase_max (p : LinearPeak T) (he : ε ∈ Icc (0 : ℝ) 0.01)
    (hu : u ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) :
    score T ε u q ≤ score T ε u 0 := by
  have hd := (moment_signs p).2
  have hi : √(1-u) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith only [hu.1])
  have h : (u-q) * (1-u) ≤ √(1-u) := by
    have root := sq_sqrt (sub_nonneg.mpr hu.2)
    linarith only [root, mul_le_mul_of_nonneg_left hi (sqrt_nonneg (1-u)),
      mul_le_mul_of_nonneg_right ((sub_le_self u hq).trans hu.2) (sub_nonneg.mpr hu.2)]
  have coef : 12 * ε * (coupling T)^2 ≤ 4 * coupling T := by
    obtain ⟨dl, du⟩ := coupling_box p
    linarith only [mul_le_mul he.2 (pow_le_pow_left₀ hd.le du.le 2) (sq_nonneg _)
      (by norm_num), dl]
  have hem := he.1
  have nonneg : 0 ≤ phase T ε u q := by
    unfold phase
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12 * ε * (coupling T)^2),
      mul_le_mul_of_nonneg_right coef (sqrt_nonneg (1-u))]
  linarith only [factorization T ε q hu.2, factored T ε hu.2,
    mul_nonneg (pow_nonneg hem 3) (mul_nonneg nonneg hq)]

end
end Navier.HomPolyCapture.Meaning.ShearAnchored

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.coupling_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.coupling_box

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.isolated_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.isolated_box

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.favorable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.favorable

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.factorization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.factorization

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.factored' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.factored

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.loss_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.loss_bounds

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.phase_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.phase_margin

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.phase_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.phase_bound

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.value_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.value_slope

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.phase_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.phase_derivative

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.phase_derivative_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.phase_derivative_bound

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.phase_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.phase_max
