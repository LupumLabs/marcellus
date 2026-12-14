import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
#. Cubic selection on two winning planes

The input is the restricted pair of quadratic outputs with real coefficients
α and β. The tilt is the coefficient of ε in the calibrated weight 1 + l ε.
Only the reduced polynomial is optimized here.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def score (d l : ℝ) (A D : ℂ) : ℝ :=
  l * ‖D‖ ^ 2 + 2 * d * (conj A ^ 2 * D).im

/-- The two channels enter the phase-sensitive term with opposite signs. -/
theorem channel_identity (α β l : ℝ) (A D : ℂ) :
    l * ‖D‖ ^ 2 + 2 * (conj A * (Complex.I * α * conj A * D) +
      conj D * (Complex.I * β * A ^ 2)).re = score (β - α) l A D := by
  simp [score, sq, Complex.mul_re, Complex.mul_im]
  ring

def radial (d l r : ℝ) : ℝ := l * r ^ 2 + 2 * d * r * (1 - r ^ 2)

def radius (d l : ℝ) : ℝ :=
  if l < 2 * d then (l + √(l ^ 2 + 12 * d ^ 2)) / (6 * d) else 1

def phi (d l : ℝ) : ℝ := radial d l (radius d l)

variable {d l s : ℝ} {A D : ℂ}

theorem mixed (hd : 0 < d) (hl : l < 2 * d) :
    radius d l ∈ Ioo (0 : ℝ) 1 ∧
    l * radius d l + d = 3 * d * radius d l ^ 2 := by
  have lo := Real.lt_sqrt_of_sq_lt (x := -l) (y := l ^ 2 + 12 * d ^ 2)
    (by nlinarith only [sq_pos_of_pos hd])
  have hi : √(l ^ 2 + 12 * d ^ 2) < 6 * d - l :=
    (Real.sqrt_lt' (by linarith)).mpr (by linarith only [mul_lt_mul_of_pos_left hl hd])
  rw [radius, if_pos hl]
  refine ⟨⟨div_pos (by linarith) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩, ?_⟩
  field_simp
  linarith only [Real.sq_sqrt (show 0 ≤ l ^ 2 + 12 * d ^ 2 by positivity)]

theorem radius_mem (hd : 0 < d) (l : ℝ) : radius d l ∈ Ioc (0 : ℝ) 1 := by
  by_cases hl : l < 2 * d
  · exact Ioo_subset_Ioc_self (mixed hd hl).1
  · simp [radius, hl]

theorem phi_mixed (hd : 0 < d) (hl : l < 2 * d) :
    phi d l = d * radius d l * (1 + radius d l ^ 2) := by
  unfold phi radial
  linear_combination radius d l * (mixed hd hl).2

theorem pure (hl : 2 * d ≤ l) : radius d l = 1 ∧ phi d l = l := by
  simp [phi, radial, radius, not_lt.mpr hl]

/-- Exact radial loss below the transition. -/
theorem mixed_loss (hd : 0 < d) (hl : l < 2 * d) (s : ℝ) :
    radius d l * (phi d l - radial d l s) =
      d * (radius d l - s) ^ 2 * (1 + radius d l ^ 2 + 2 * radius d l * s) := by
  unfold phi radial
  linear_combination (radius d l ^ 2 - s ^ 2) * (mixed hd hl).2

theorem mixed_excess (hd : 0 < d) (hl : l < 2 * d) (h₀ : 0 ≤ l) :
    phi d l - max 0 l = d * (1 - radius d l ^ 2) ^ 2 / radius d l := by
  rw [max_eq_right h₀, eq_div_iff (mixed hd hl).1.1.ne', mul_comm]
  have loss := mixed_loss hd hl 1
  simp only [radial, one_pow, sub_self, mul_zero, mul_one, add_zero] at loss
  rw [loss]
  ring

theorem radial_strict (hd : 0 < d) (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ radius d l) :
    radial d l s < phi d l := by
  rcases lt_or_ge l (2 * d) with hl | hl
  · have hr := (mixed hd hl).1.1
    have hs₀ := hs.1
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hr.le
    rw [mixed_loss hd hl]
    positivity
  · rw [(pure hl).1] at hne
    have lt := lt_of_le_of_ne hs.2 hne
    have hsq : 0 < 1 - s ^ 2 := sub_pos.mpr (by
      simpa using pow_lt_pow_left₀ lt hs.1 (show (2 : ℕ) ≠ 0 by decide))
    have gain : 0 < l - 2 * d * s := by linarith only [hl, mul_lt_mul_of_pos_left lt hd]
    rw [(pure hl).2]
    unfold radial
    linarith only [mul_pos hsq gain]

theorem excess_iff (hd : 0 < d) :
    0 < phi d l - max 0 l ↔ l < 2 * d := by
  rw [sub_pos, max_lt_iff]
  constructor
  · intro h
    exact lt_of_not_ge fun hl => h.2.ne (pure hl).2.symm
  · intro hl
    obtain ⟨lo, hi⟩ := (mixed hd hl).1
    constructor
    · simpa [radial] using radial_strict hd (left_mem_Icc.mpr zero_le_one) lo.ne
    · simpa [radial] using radial_strict hd (right_mem_Icc.mpr zero_le_one) hi.ne'

private theorem phase_norm (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) :
    ‖conj A ^ 2 * D‖ = (1 - ‖D‖ ^ 2) * ‖D‖ := by
  rw [norm_mul, norm_pow, Complex.norm_conj, show ‖A‖ ^ 2 = 1 - ‖D‖ ^ 2 by linarith]

private theorem phase_bound (hd : 0 < d) (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (l : ℝ) :
    score d l A D ≤ radial d l ‖D‖ := by
  have bound := Complex.im_le_norm (conj A ^ 2 * D)
  rw [phase_norm h] at bound
  unfold score radial
  linarith only [mul_le_mul_of_nonneg_left bound hd.le]

private theorem strict_of_radius_ne (hd : 0 < d) (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1)
    (ne : ‖D‖ ≠ radius d l) : score d l A D < phi d l := by
  have hi : ‖D‖ ≤ 1 := by nlinarith only [h, sq_nonneg ‖A‖, sq_nonneg (‖D‖ - 1)]
  exact (phase_bound hd h l).trans_lt (radial_strict hd ⟨norm_nonneg _, hi⟩ ne)

/-- The maximizing invariant is positive imaginary in the mixed regime. -/
theorem winner_iff (hd : 0 < d) (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) :
    score d l A D = phi d l ↔
    ‖D‖ = radius d l ∧ conj A ^ 2 * D = ↑(‖A‖ ^ 2 * ‖D‖) * Complex.I := by
  constructor
  · intro eq
    have hr : ‖D‖ = radius d l :=
      by_contra fun ne => (strict_of_radius_ne hd h ne).ne eq
    have im : (conj A ^ 2 * D).im = ‖A‖ ^ 2 * ‖D‖ := by
      unfold score phi radial at eq
      rw [← hr] at eq
      apply mul_left_cancel₀ hd.ne'
      linear_combination eq / 2 - d * ‖D‖ * h
    have re : (conj A ^ 2 * D).re = 0 := by
      apply Complex.abs_im_eq_norm.mp
      rw [im, abs_of_nonneg (by positivity), norm_mul, norm_pow, Complex.norm_conj]
    refine ⟨hr, Complex.ext ?_ ?_⟩
    · rw [re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    · rw [im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero]
  · rintro ⟨hr, hp⟩
    unfold score phi radial
    rw [← hr, hp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, zero_mul, add_zero]
    linear_combination 2 * d * ‖D‖ * h

/-- A concrete phase choice works on both sides of the transition. -/
theorem witness (hd : 0 < d) (l : ℝ) :
    let A : ℂ := ↑(√(1 - radius d l ^ 2))
    let D : ℂ := ↑(radius d l) * Complex.I
    ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ score d l A D = phi d l := by
  obtain ⟨lo, hi⟩ := radius_mem hd l
  have pos := sub_nonneg.mpr (pow_le_one₀ lo.le hi (n := 2))
  have hn : ‖(↑(radius d l) : ℂ) * Complex.I‖ = radius d l := by
    rw [norm_mul, Complex.norm_I, Complex.norm_of_nonneg lo.le, mul_one]
  dsimp only
  have unit : ‖(↑(√(1 - radius d l ^ 2)) : ℂ)‖ ^ 2 +
      ‖(↑(radius d l) : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [hn, Complex.norm_of_nonneg (sqrt_nonneg _), Real.sq_sqrt pos, sub_add_cancel]
  refine ⟨unit, (winner_iff hd unit).mpr ⟨hn, ?_⟩⟩
  rw [hn, Complex.norm_of_nonneg (sqrt_nonneg _), Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

theorem score_le (hd : 0 < d) (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (l : ℝ) :
    score d l A D ≤ phi d l := by
  by_cases eq : ‖D‖ = radius d l
  · simpa only [eq, phi] using phase_bound hd h l
  · exact (strict_of_radius_ne hd h eq).le

theorem sharp (hd : 0 < d) (l : ℝ) :
    IsGreatest {v : ℝ | ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ score d l A D = v}
      (phi d l) := by
  refine ⟨⟨_, _, witness hd l⟩, ?_⟩
  rintro _ ⟨A, D, h, rfl⟩
  exact score_le hd h l

theorem equal_weight (hd : 0 < d) :
    radius d 0 ^ 2 = 1 / 3 ∧ phi d 0 = 4 * d / (3 * √3) := by
  have hl : 0 < 2 * d := by positivity
  obtain ⟨hr, eq⟩ := mixed hd hl
  have sq : radius d 0 ^ 2 = 1 / 3 := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [eq]
  have r : radius d 0 = 1 / √3 := by
    rw [← Real.sqrt_sq hr.1.le, sq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨sq, ?_⟩
  rw [phi_mixed hd hl, sq, r]
  ring

theorem equal_weight_split (hd : 0 < d) (h : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1)
    (win : score d 0 A D = phi d 0) : ‖A‖ ^ 2 = 2 / 3 ∧ ‖D‖ ^ 2 = 1 / 3 := by
  have split := (equal_weight hd).1
  rw [← ((winner_iff hd h).mp win).1] at split
  exact ⟨by linarith only [h, split], split⟩

/-- Forcing both amplitudes to be real discards every equal-gain winner. -/
theorem phase_deletion (hd : 0 < d) (a b : ℝ) :
    score d 0 a b = 0 ∧ 0 < phi d 0 := by
  constructor
  · simp [score, sq]
  · rw [(equal_weight hd).2]
    positivity

/-- A uniform upper comparison and a single trial per tilt suffice.
The sets E l may contain energies of arbitrary continuations. -/
theorem bounded_tilt {E : ℝ → Set ℝ} {ε K L : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (upper : ∀ l, |l| ≤ L → ∀ v ∈ E l, ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧
      v ≤ ε ^ 2 + ε ^ 3 * score d l A D + K * ε ^ 4)
    (lower : ∀ l, |l| ≤ L →
      let A : ℂ := ↑(√(1 - radius d l ^ 2))
      let D : ℂ := ↑(radius d l) * Complex.I
      ∃ v ∈ E l, ε ^ 2 + ε ^ 3 * score d l A D - K * ε ^ 4 ≤ v)
    (l : ℝ) (hl : |l| ≤ L) :
    |sSup (E l) - ε ^ 2 * max 1 (1 + l * ε) - ε ^ 3 * (phi d l - max 0 l)| ≤ K * ε ^ 4 := by
  have cap : ∀ v ∈ E l, v ≤ ε ^ 2 + ε ^ 3 * phi d l + K * ε ^ 4 := by
    intro v hv
    obtain ⟨A, D, unit, bound⟩ := upper l hl v hv
    exact bound.trans (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (score_le hd unit l) (by positivity)) _) _)
  obtain ⟨v, hv, trial⟩ := lower l hl
  rw [(witness hd l).2] at trial
  have lo := trial.trans (le_csSup (show BddAbove (E l) from ⟨_, cap⟩) hv)
  have hi := csSup_le (show (E l).Nonempty from ⟨v, hv⟩) cap
  have base : max 1 (1 + l * ε) = 1 + max 0 l * ε := by
    rcases le_total 0 l with h | h
    · rw [max_eq_right h, max_eq_right (le_add_of_nonneg_right (mul_nonneg h hε.le))]
    · rw [max_eq_left h, max_eq_left (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg h hε.le)), zero_mul, add_zero]
  rw [base, abs_le]
  constructor <;> linarith only [lo, hi]

/-- The same zero cubic excess allows either sign after a quartic correction. -/
theorem endpoint_control (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    let baseline := ε ^ 2 * max 1 (1 + 2 * d * ε)
    let cubic := ε ^ 2 + ε ^ 3 * phi d (2 * d)
    cubic - ε ^ 4 < baseline ∧ baseline < cubic + ε ^ 4 := by
  have h : 1 ≤ 1 + 2 * d * ε := le_add_of_nonneg_right (by positivity)
  dsimp only
  rw [max_eq_right h, (pure (le_refl (2 * d))).2]
  constructor <;> linarith only [pow_pos hε 4]

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.channel_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.channel_identity

/-- info: 'Navier.Shear.Nonlinear.Crossover.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.sharp

/-- info: 'Navier.Shear.Nonlinear.Crossover.winner_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.winner_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.excess_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.excess_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.equal_weight_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.equal_weight_split

/-- info: 'Navier.Shear.Nonlinear.Crossover.phase_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.phase_deletion

/-- info: 'Navier.Shear.Nonlinear.Crossover.endpoint_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.endpoint_control

/-- info: 'Navier.Shear.Nonlinear.Crossover.bounded_tilt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.bounded_tilt
