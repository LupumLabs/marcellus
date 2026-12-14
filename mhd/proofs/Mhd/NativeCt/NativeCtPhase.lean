import Mhd.NativeCt.NativeCt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Periodic characters at native CT locations

The anchor of a mode is its value at the lower vertex. Multiplying by a half-step
phase in each offset direction gives its sample at an edge, face or cell center.
The same convention gives the signed differences and averages at every wrap
and the dephasing of real raw coefficients at self-conjugate bins.
-/

namespace Mhd.NativeCtPhase

open Mhd.HallAdjoint.Periodic (Wraps cartesian)
open Complex (I)
open scoped ComplexConjugate

noncomputable section

private def wave (q : ℝ) : ℂ := Complex.exp (I * (q : ℂ))

private theorem wave_zero : wave 0 = 1 := by simp [wave]

private theorem wave_add (p q : ℝ) : wave (p + q) = wave p * wave q := by
  simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem wave_trig (q : ℝ) :
    wave q = (Real.cos q : ℂ) + (Real.sin q : ℂ) * I := by
  rw [wave, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The phase gained from half a forward step through angle q. -/
def half (q : ℝ) : ℂ := wave (q / 2)

theorem half_ne (q : ℝ) : half q ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem half_zero : half 0 = 1 := by
  rw [half, zero_div, wave_zero]

theorem half_neg_mul (q : ℝ) : half (-q) * half q = 1 := by
  rw [half, half, ← wave_add, neg_div, neg_add_cancel, wave_zero]

theorem half_mul_neg (q : ℝ) : half q * half (-q) = 1 := by
  rw [mul_comm, half_neg_mul]

private theorem wave_eq_half_sq (q : ℝ) : wave q = half q ^ 2 := by
  rw [pow_two, half, ← wave_add]
  congr 1
  ring

private theorem half_sub_neg (q : ℝ) :
    half q - half (-q) = 2 * I * (Real.sin (q / 2) : ℂ) := by
  simp only [half, wave_trig, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem half_add_neg (q : ℝ) :
    half q + half (-q) = 2 * (Real.cos (q / 2) : ℂ) := by
  simp only [half, wave_trig, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem half_forward_sub (q : ℝ) :
    half q ^ 2 - 1 = (2 * I * (Real.sin (q / 2) : ℂ)) * half q := by
  rw [← half_sub_neg, sub_mul, half_neg_mul, pow_two]

theorem half_backward_sub (q : ℝ) :
    half (-q) ^ 2 - 1 = -(2 * I * (Real.sin (q / 2) : ℂ)) * half (-q) := by
  rw [← half_sub_neg, neg_sub, sub_mul, half_mul_neg, pow_two]

theorem half_forward_add (q : ℝ) :
    1 + half q ^ 2 = (2 * (Real.cos (q / 2) : ℂ)) * half q := by
  rw [← half_add_neg, add_mul, half_neg_mul, pow_two, add_comm]

theorem half_backward_add (q : ℝ) :
    1 + half (-q) ^ 2 = (2 * (Real.cos (q / 2) : ℂ)) * half (-q) := by
  rw [← half_add_neg, add_mul, half_mul_neg, pow_two]

theorem half_forward_sub_mul (q : ℝ) :
    (half q ^ 2 - 1) * half (-q) = 2 * I * (Real.sin (q / 2) : ℂ) := by
  rw [half_forward_sub, mul_assoc, half_mul_neg, mul_one]

theorem half_backward_sub_mul (q : ℝ) :
    (half (-q) ^ 2 - 1) * half q = -(2 * I * (Real.sin (q / 2) : ℂ)) := by
  rw [half_backward_sub, mul_assoc, half_neg_mul, mul_one]

theorem half_forward_add_mul (q : ℝ) :
    (1 + half q ^ 2) * half (-q) = 2 * (Real.cos (q / 2) : ℂ) := by
  rw [half_forward_add, mul_assoc, half_mul_neg, mul_one]

theorem half_backward_add_mul (q : ℝ) :
    (1 + half (-q) ^ 2) * half q = 2 * (Real.cos (q / 2) : ℂ) := by
  rw [half_backward_add, mul_assoc, half_neg_mul, mul_one]

private theorem wave_conj (q : ℝ) : conj (wave q) = wave (-q) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem half_conj (q : ℝ) : conj (half q) = half (-q) := by
  rw [half, wave_conj, half, neg_div]

@[simp] theorem half_pi : half Real.pi = I := by
  rw [half, wave, mul_comm I, Complex.ofReal_div, Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

@[simp] theorem half_neg_pi : half (-Real.pi) = -I := by
  rw [← half_conj, half_pi, Complex.conj_I]

/-- Vertex-anchor samples whose three forward shifts act by the full-step phases. -/
structure Character {Site : Type*} (w : Wraps Site) (θ : Fin 3 → ℝ) where
  anchor : Site → ℂ
  anchor_ne : ∀ p, anchor p ≠ 0
  shift_x : ∀ p, anchor (w.x p) = half (θ 0) ^ 2 * anchor p
  shift_y : ∀ p, anchor (w.y p) = half (θ 1) ^ 2 * anchor p
  shift_z : ∀ p, anchor (w.z p) = half (θ 2) ^ 2 * anchor p

variable {Site : Type*} {w : Wraps Site} {θ : Fin 3 → ℝ}

private theorem shift_symm (q : ℝ) {s : Equiv.Perm Site} {a : Site → ℂ}
    (next : ∀ p, a (s p) = half q ^ 2 * a p) (p : Site) :
    a (s.symm p) = half (-q) ^ 2 * a p := by
  have h := next (s.symm p)
  rw [s.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← mul_pow, half_neg_mul, one_pow, one_mul]

theorem Character.shift_x_symm (c : Character w θ) (p : Site) :
    c.anchor (w.x.symm p) = half (-(θ 0)) ^ 2 * c.anchor p :=
  shift_symm (θ 0) c.shift_x p

theorem Character.shift_y_symm (c : Character w θ) (p : Site) :
    c.anchor (w.y.symm p) = half (-(θ 1)) ^ 2 * c.anchor p :=
  shift_symm (θ 1) c.shift_y p

theorem Character.shift_z_symm (c : Character w θ) (p : Site) :
    c.anchor (w.z.symm p) = half (-(θ 2)) ^ 2 * c.anchor p :=
  shift_symm (θ 2) c.shift_z p

/-- Each edge center is translated along its own axis from the anchor. -/
def edgePhase (θ : Fin 3 → ℝ) (j : Fin 3) : ℂ := half (θ j)

/-- Each face center is translated along the two axes tangent to the face. -/
def facePhase (θ : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![half (θ 1) * half (θ 2), half (θ 2) * half (θ 0), half (θ 0) * half (θ 1)]

/-- Each cell center is translated along all three axes. -/
def cellPhase (θ : Fin 3 → ℝ) : ℂ := half (θ 0) * half (θ 1) * half (θ 2)

theorem edgePhase_ne (θ : Fin 3 → ℝ) (j : Fin 3) : edgePhase θ j ≠ 0 :=
  half_ne _

theorem facePhase_ne (θ : Fin 3 → ℝ) (j : Fin 3) : facePhase θ j ≠ 0 := by
  fin_cases j <;> exact mul_ne_zero (half_ne _) (half_ne _)

theorem cellPhase_ne (θ : Fin 3 → ℝ) : cellPhase θ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (half_ne _) (half_ne _)) (half_ne _)

def edgeMode (c : Character w θ) (e : Fin 3 → ℂ) : NativeCt.FieldOf ℂ Site := fun p ↦
  (edgePhase θ 0 * e 0 * c.anchor p, edgePhase θ 1 * e 1 * c.anchor p,
    edgePhase θ 2 * e 2 * c.anchor p)

def faceMode (c : Character w θ) (b : Fin 3 → ℂ) : NativeCt.FieldOf ℂ Site := fun p ↦
  (facePhase θ 0 * b 0 * c.anchor p, facePhase θ 1 * b 1 * c.anchor p,
    facePhase θ 2 * b 2 * c.anchor p)

def cellMode (c : Character w θ) (a : ℂ) (p : Site) : ℂ := cellPhase θ * a * c.anchor p

theorem faceMode_add (c : Character w θ) (u v : Fin 3 → ℂ) :
    faceMode c (u + v) = faceMode c u + faceMode c v := by
  funext p
  simp only [faceMode, Pi.add_apply, Prod.mk_add_mk, mul_add, add_mul]

theorem faceMode_smul (c : Character w θ) (a : ℂ) (u : Fin 3 → ℂ) :
    faceMode c (a • u) = a • faceMode c u := by
  funext p
  simp only [faceMode, Pi.smul_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

@[simp] theorem faceMode_zero (c : Character w θ) : faceMode c 0 = 0 := by
  funext p
  simp [faceMode]

@[simp] theorem cellMode_zero (c : Character w θ) : cellMode c 0 = 0 := by
  funext p
  simp [cellMode]

theorem cellMode_injective [Nonempty Site] (c : Character w θ) : Function.Injective (cellMode c) := by
  intro a b h
  obtain ⟨p⟩ := ‹Nonempty Site›
  exact mul_left_cancel₀ (cellPhase_ne θ) (mul_right_cancel₀ (c.anchor_ne p) (congrFun h p))

/-- Inverting the native phase represents any raw coefficient relative to the anchor. -/
theorem edgeMode_of_raw (c : Character w θ) (raw : Fin 3 → ℂ) (p : Site) :
    edgeMode c (fun j ↦ (edgePhase θ j)⁻¹ * raw j) p =
      (raw 0 * c.anchor p, raw 1 * c.anchor p, raw 2 * c.anchor p) := by
  simp only [edgeMode, mul_inv_cancel_left₀ (edgePhase_ne θ _)]

theorem faceMode_of_raw (c : Character w θ) (raw : Fin 3 → ℂ) (p : Site) :
    faceMode c (fun j ↦ (facePhase θ j)⁻¹ * raw j) p =
      (raw 0 * c.anchor p, raw 1 * c.anchor p, raw 2 * c.anchor p) := by
  simp only [faceMode, mul_inv_cancel_left₀ (facePhase_ne θ _)]

theorem cellMode_of_raw (c : Character w θ) (raw : ℂ) (p : Site) :
    cellMode c ((cellPhase θ)⁻¹ * raw) p = raw * c.anchor p := by
  simp only [cellMode, mul_inv_cancel_left₀ (cellPhase_ne θ)]

/-- One component of the step angle for the signed integer Fourier bin m. -/
def axisAngle (n : ℕ) (m : ℤ) : ℝ := 2 * Real.pi * (m : ℝ) / (n : ℝ)

def gridExtent (nx ny nz : ℕ) : Fin 3 → ℕ := ![nx, ny, nz]

def binAngle (nx ny nz : ℕ) (m : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  axisAngle (gridExtent nx ny nz j) (m j)

private def axisSample {n : ℕ} (m : ℤ) (i : Fin n) : ℂ :=
  wave (axisAngle n m * (i.val : ℝ))

private theorem wave_two_pi_int (m : ℤ) : wave (2 * Real.pi * (m : ℝ)) = 1 := by
  rw [wave]
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

private theorem axis_period {n : ℕ} (hn : 0 < n) (m : ℤ) :
    wave (axisAngle n m * (n : ℝ)) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [axisAngle, div_mul_cancel₀ _ hn', wave_two_pi_int]

private theorem axis_shift {n : ℕ} (m : ℤ) (i : Fin n) :
    axisSample m (finRotate n i) = half (axisAngle n m) ^ 2 * axisSample m i := by
  rw [← wave_eq_half_sq]
  cases n with
  | zero => exact i.elim0
  | succ n =>
    simp only [axisSample, coe_finRotate]
    split
    · rename_i h
      rw [h, Fin.val_last, Nat.cast_zero, mul_zero, wave_zero, ← wave_add]
      rw [show axisAngle n.succ m + axisAngle n.succ m * (n : ℝ) =
          axisAngle n.succ m * (n.succ : ℝ) by push_cast; ring]
      exact (axis_period (Nat.succ_pos n) m).symm
    · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, wave_add]

private def cartesianAnchor {nx ny nz : ℕ} (m : Fin 3 → ℤ)
    (p : Fin nx × Fin ny × Fin nz) : ℂ :=
  axisSample (m 0) p.1 * axisSample (m 1) p.2.1 * axisSample (m 2) p.2.2

/-- The lower-vertex character of each signed bin on the actual Cartesian wraps. -/
def cartesianCharacter (nx ny nz : ℕ) (m : Fin 3 → ℤ) :
    Character (cartesian nx ny nz) (binAngle nx ny nz m) where
  anchor := cartesianAnchor m
  anchor_ne p := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)
  shift_x p := by
    change cartesianAnchor m (finRotate nx p.1, p.2.1, p.2.2) =
      half (axisAngle nx (m 0)) ^ 2 * cartesianAnchor m p
    rw [cartesianAnchor, axis_shift, cartesianAnchor]
    ring
  shift_y p := by
    change cartesianAnchor m (p.1, finRotate ny p.2.1, p.2.2) =
      half (axisAngle ny (m 1)) ^ 2 * cartesianAnchor m p
    rw [cartesianAnchor, axis_shift, cartesianAnchor]
    ring
  shift_z p := by
    change cartesianAnchor m (p.1, p.2.1, finRotate nz p.2.2) =
      half (axisAngle nz (m 2)) ^ 2 * cartesianAnchor m p
    rw [cartesianAnchor, axis_shift, cartesianAnchor]
    ring

theorem cartesianCharacter_anchor (nx ny nz : ℕ) (m : Fin 3 → ℤ)
    (p : Fin nx × Fin ny × Fin nz) :
    (cartesianCharacter nx ny nz m).anchor p =
      Complex.exp (I * ((binAngle nx ny nz m 0 * (p.1.val : ℝ) +
        binAngle nx ny nz m 1 * (p.2.1.val : ℝ) + binAngle nx ny nz m 2 * (p.2.2.val : ℝ) : ℝ) : ℂ)) := by
  change cartesianAnchor m p = wave (axisAngle nx (m 0) * (p.1.val : ℝ) +
    axisAngle ny (m 1) * (p.2.1.val : ℝ) + axisAngle nz (m 2) * (p.2.2.val : ℝ))
  simp only [cartesianAnchor, axisSample, wave_add]

private theorem axisSample_neg {n : ℕ} (m : ℤ) (i : Fin n) :
    axisSample (-m) i = conj (axisSample m i) := by
  rw [axisSample, axisSample, wave_conj]
  simp only [axisAngle, Int.cast_neg, mul_neg, neg_div, neg_mul]

theorem cartesianCharacter_neg (nx ny nz : ℕ) (m : Fin 3 → ℤ)
    (p : Fin nx × Fin ny × Fin nz) :
    (cartesianCharacter nx ny nz (fun j ↦ -m j)).anchor p =
      conj ((cartesianCharacter nx ny nz m).anchor p) := by
  simp only [cartesianCharacter, cartesianAnchor, axisSample_neg, map_mul]

private theorem axisSample_congr {n : ℕ} (m m' : ℤ) (i : Fin n)
    (hm : (n : ℤ) ∣ m' - m) : axisSample m' i = axisSample m i := by
  obtain ⟨k, hk⟩ := hm
  have hbin : m' = m + (n : ℤ) * k := by omega
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hAngle : axisAngle n m' = axisAngle n m + 2 * Real.pi * (k : ℝ) := by
    rw [hbin]
    simp only [axisAngle, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hTurn : (2 * Real.pi * (k : ℝ)) * (i.val : ℝ) =
      2 * Real.pi * ((k * (i.val : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  simp only [axisSample, hAngle, add_mul, wave_add, hTurn, wave_two_pi_int, mul_one]

/-- Changing the representative of a bin leaves its lower-vertex samples unchanged. -/
theorem cartesianCharacter_congr {nx ny nz : ℕ} {m m' : Fin 3 → ℤ}
    (hm : ∀ j, (gridExtent nx ny nz j : ℤ) ∣ m' j - m j) (p : Fin nx × Fin ny × Fin nz) :
    (cartesianCharacter nx ny nz m').anchor p = (cartesianCharacter nx ny nz m).anchor p := by
  simp only [cartesianCharacter, cartesianAnchor,
    axisSample_congr (m 0) (m' 0) p.1 (hm 0), axisSample_congr (m 1) (m' 1) p.2.1 (hm 1),
    axisSample_congr (m 2) (m' 2) p.2.2 (hm 2)]

/-- Opposite bins modulo each grid extent give conjugate lower-vertex samples. -/
theorem cartesianCharacter_conjugate {nx ny nz : ℕ} {m m' : Fin 3 → ℤ}
    (hm : ∀ j, (gridExtent nx ny nz j : ℤ) ∣ m' j + m j) (p : Fin nx × Fin ny × Fin nz) :
    (cartesianCharacter nx ny nz m').anchor p = conj ((cartesianCharacter nx ny nz m).anchor p) := by
  rw [← cartesianCharacter_neg]
  exact cartesianCharacter_congr (fun j ↦ by simpa only [sub_neg_eq_add] using hm j) p

/-- A bin is its own negative modulo the three axis extents. -/
def IsSelfConjugate (nx ny nz : ℕ) (m : Fin 3 → ℤ) : Prop :=
  ∀ j, (gridExtent nx ny nz j : ℤ) ∣ 2 * m j

/-- At a self-conjugate bin, every anchor sample is real. -/
theorem cartesianCharacter_real {nx ny nz : ℕ} {m : Fin 3 → ℤ}
    (hm : IsSelfConjugate nx ny nz m) (p : Fin nx × Fin ny × Fin nz) :
    (((cartesianCharacter nx ny nz m).anchor p).re : ℂ) =
      (cartesianCharacter nx ny nz m).anchor p := by
  apply Complex.conj_eq_iff_re.mp
  exact (cartesianCharacter_conjugate (m := m) (m' := m)
    (fun j ↦ by simpa only [two_mul] using hm j) p).symm

/-- A real raw coefficient gives real samples after removing the native phase. -/
theorem cartesianCharacter_mul_real {nx ny nz : ℕ} {m : Fin 3 → ℤ}
    (hm : IsSelfConjugate nx ny nz m) (raw : ℝ) (p : Fin nx × Fin ny × Fin nz) :
    (raw : ℂ) * (cartesianCharacter nx ny nz m).anchor p =
      ((raw * ((cartesianCharacter nx ny nz m).anchor p).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, cartesianCharacter_real hm p]

end

end Mhd.NativeCtPhase
