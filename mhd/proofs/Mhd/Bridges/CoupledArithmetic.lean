import Mhd.Generated.CoupledArithmetic
import Mhd.NativeCt.NativeCt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact interpretation of the live arithmetic. Scaled enclosures and the FFT remain trusted. -/

namespace Mhd.CoupledArithmetic

open Aeneas.Std Result
open Mhd.Generated.CoupledArithmetic
open Mhd.HallAdjoint.Periodic (Wraps)

set_option autoImplicit false
noncomputable section

def realOps : Scalar ℝ where
  coremarkerCopyInst := BuiltinCopy ℝ
  plus a b := ok (a + b)
  times a b := ok (a * b)
  sum4 a b c d := ok (a + b + c + d)
  difference a b c d := ok (a * b - c * d)

variable {S : Type} (sj sk : Equiv.Perm S)

/-- One cyclic component, including the lower-face offsets and the guide sign. -/
theorem motion_match (hi gj gk : ℝ) (uj uk : S → ℝ) (s : S) :
    motion realOps (hi * gk) (uj s) (uj (sk.symm s)) (hi * gj) (uk s) (uk (sj.symm s)) =
      ok (NativeCt.motionComponent hi gj gk sj sk uj uk s) := by
  simp only [motion, realOps, bind_tc_ok, NativeCt.motionComponent, NativeCt.scale,
    NativeCt.sumBackward, Pi.sub_apply, Result.ok.injEq]
  ring

/-- The coefficients of 1 and J in each block of the product with
    [[u, -i g], [-i g, b - h J]], where J is the transverse quarter turn. -/
def Inverts (u b g h : ℝ) (n : Inverse ℝ) : Prop :=
  0 < n.denominator ∧
  u * n.u_diag + g * n.ub_diag = n.denominator ∧
  -u * n.u_spin + g * n.ub_spin = 0 ∧
  u * n.ub_diag - g * n.b_diag = 0 ∧
  u * n.ub_spin - g * n.b_spin = 0 ∧
  -g * n.u_diag + b * n.ub_diag + h * n.ub_spin = 0 ∧
  g * n.u_spin + b * n.ub_spin - h * n.ub_diag = 0 ∧
  g * n.ub_diag + b * n.b_diag + h * n.b_spin = n.denominator ∧
  g * n.ub_spin + b * n.b_spin - h * n.b_diag = 0

theorem inverse_spec (u b g h : ℝ) (hu : 0 < u) (hb : 0 < b) :
    ∃ n, inverse realOps u b g h = ok n ∧ Inverts u b g h n := by
  simp only [inverse, realOps, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Inverts]
  refine ⟨add_pos_of_pos_of_nonneg (mul_self_pos.mpr
    (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hu hb) (mul_self_nonneg g))))
    (mul_self_nonneg _), ?_⟩
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The positive root for a signed Hall frequency. Reversing helicity negates h. -/
def frequency (a h : ℝ) := (h + Real.sqrt (h ^ 2 + 4 * a ^ 2)) / 2

theorem dispersion (a h : ℝ) :
    let p := frequency a h
    let m := frequency a (-h)
    p ^ 2 - h * p - a ^ 2 = 0 ∧ m ^ 2 + h * m - a ^ 2 = 0 ∧
      p * m = a ^ 2 ∧ p - m = h ∧ 0 ≤ m ∧ 0 ≤ p := by
  have hs := Real.sq_sqrt (show 0 ≤ h ^ 2 + 4 * a ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (h ^ 2 + 4 * a ^ 2)
  simp only [frequency, neg_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a]

/-- The energy-normalized eigenvector used in the oblique wave test. -/
theorem circular_mode (a h : ℝ) (ha : a ≠ 0) :
    let ω := frequency a h
    let u := -a / ω
    0 < ω ∧ ω * u = -a ∧ ω = -a * u + h := by
  obtain ⟨hp, _, prod, _, _, nonneg⟩ := dispersion a h
  have hω : 0 < frequency a h := by
    refine lt_of_le_of_ne nonneg ?_
    intro hz
    rw [← hz, zero_mul] at prod
    exact (sq_pos_of_ne_zero ha).ne prod
  dsimp only
  refine ⟨hω, ?_, ?_⟩
  · field_simp
  · field_simp
    nlinarith

theorem phase_angle (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) ∧
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  constructor <;> field_simp <;> rw [Real.sq_sqrt hp.le]
  ring

/-- Signed quadratures of the implicit midpoint rotation with t = omega * dt / 2. -/
theorem phase (t x y : ℝ) :
    let c := (1 - t ^ 2) / (1 + t ^ 2)
    let s := 2 * t / (1 + t ^ 2)
    let X := c * x + s * y
    let Y := c * y - s * x
    X - x = t * (Y + y) ∧ Y - y = -t * (X + x) ∧ X ^ 2 + Y ^ 2 = x ^ 2 + y ^ 2 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Real and imaginary parts of the reflected midpoint, for a real initial amplitude. -/
def Rotates (d t initial re im : ℝ) : Prop :=
  2 * re / d - initial = initial * Real.cos (2 * Real.arctan t) ∧
  2 * im / d = -initial * Real.sin (2 * Real.arctan t)

/-- On a circular mode the quarter turn acts as -i, with helicity absorbed into h.
The extracted lossless inverse gives the same signed phase on both components. -/
theorem modal_step (a h halfDt : ℝ) (ha : a ≠ 0) :
    let ω := frequency a h
    let r := -a / ω
    let t := halfDt * ω
    ∃ n, inverse realOps 1 1 (halfDt * a) (halfDt * h) = ok n ∧ 0 < n.denominator ∧
      Rotates n.denominator t r (n.u_diag * r + n.ub_spin) (n.u_spin * r + n.ub_diag) ∧
      Rotates n.denominator t 1 (n.b_diag + n.ub_spin * r) (n.ub_diag * r - n.b_spin) := by
  intro ω r t
  obtain ⟨_, hu, hb⟩ := circular_mode a h ha
  change ω * r = -a at hu
  change ω = -a * r + h at hb
  obtain ⟨n, hn, hd, _⟩ := inverse_spec 1 1 (halfDt * a) (halfDt * h) one_pos one_pos
  refine ⟨n, hn, hd, ?_⟩
  have ht : 0 < 1 + t ^ 2 := by positivity
  simp only [Rotates, (phase_angle t).1, (phase_angle t).2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;>
    simp only [inverse, realOps, bind_tc_ok, Result.ok.injEq] at hn <;>
    subst n <;> rw [show h = ω + a * r by linarith, show a = -(ω * r) by linarith] <;>
    unfold t <;> ring

end
end Mhd.CoupledArithmetic
