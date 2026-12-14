import Mhd.Bridges.HallLayer.Evidence
import Mhd.Hall.Layer.Root

/-!
# Units of the periodic line data

The material has unit `K` and the density components have unit `F`. Each
jump therefore has unit `K * F`. Residual magnitudes are stored after
clearing the common step denominator, in units of F divided by that
denominator.
-/

namespace Mhd.LayerCertificate

open Aeneas.Std (I32)
open Mhd.Generated.HallLayer
open HallLayer

noncomputable section

variable {n : ℕ} {p : Parameters} {x : Fin n → Layer} {s : Fin n → Sample}
  {a : Peaks} {F K : ℝ}

def coefficient (K : ℝ) (x : Fin n → Layer) (i : Fin n) : ℝ :=
  K * (x i).material.val

def component (F : ℝ) (x : Fin n → Layer) (c : Layer → I32) (i : Fin n) : ℝ :=
  F * (c (x i)).val

def decodedMaterial (ny nz : ℕ) (K : ℝ) (x : Fin n → Layer) : Site n ny nz → ℝ :=
  material ny nz (coefficient K x)

def initialField (ny nz : ℕ) (F : ℝ) (x : Fin n → Layer) : NativeHallGuide.Density (Site n ny nz) :=
  field ny nz (component F x Layer.initial_y) (component F x Layer.initial_z)

def trialField (ny nz : ℕ) (F : ℝ) (x : Fin n → Layer) : NativeHallGuide.Density (Site n ny nz) :=
  field ny nz (component F x Layer.trial_y) (component F x Layer.trial_z)

private def rawFlux (c : Layer → I32) (l m r : Layer) : ℤ :=
  m.material.val * ((c r).val - (c l).val)

private def rawBend (c : Layer → I32) (x : Fin n → Layer) (i : Fin n) : ℤ :=
  let prev := (finRotate n).symm
  let next := finRotate n
  rawFlux c (x i) (x (next i)) (x (next (next i))) -
    rawFlux c (x (prev (prev i))) (x (prev i)) (x i)

private def rawJump (c : Layer → I32) (x : Fin n → Layer) (i : Fin n) : ℤ :=
  let prev := (finRotate n).symm
  let next := finRotate n
  rawFlux c (x i) (x (next i)) (x (next (next i))) -
    rawFlux c (x (prev i)) (x i) (x (next i))

private theorem scale_flux (c : Layer → I32) (i : Fin n) :
    HallLayer.flux (coefficient K x) (component F x c) i =
      K * F * (rawFlux c (x ((finRotate n).symm i)) (x i) (x (finRotate n i)) : ℝ) := by
  simp only [HallLayer.flux, coefficient, component, rawFlux, Int.cast_mul, Int.cast_sub]
  ring

private theorem scale_bend (c : Layer → I32) (i : Fin n) :
    bend (coefficient K x) (component F x c) i = K * F * (rawBend c x i : ℝ) := by
  simp only [bend, scale_flux, rawBend, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Int.cast_sub, mul_sub]

private theorem scale_jump (c : Layer → I32) (i : Fin n) (hK : 0 < K) (hF : 0 < F)
    {j bound : ℕ} (hj : (j : ℤ) = |rawJump c x i|) (hle : j ≤ bound) :
    |jump (coefficient K x) (component F x c) i| ≤ K * F * bound := by
  have hs : jump (coefficient K x) (component F x c) i = K * F * (rawJump c x i : ℝ) := by
    simp only [jump, scale_flux, rawJump, Equiv.symm_apply_apply, Int.cast_sub, mul_sub]
  have hv : (j : ℝ) = |(rawJump c x i : ℝ)| := by exact_mod_cast hj
  rw [hs, abs_mul, abs_of_pos (mul_pos hK hF), ← hv]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (mul_pos hK hF).le

theorem Rows.jump_bounds (rows : Rows p x s) (meas : Measured s a) (hF : 0 < F) (hK : 0 < K) :
    (∀ i, |jump (coefficient K x) (component F x Layer.trial_y) i| ≤ K * F * a.y.val) ∧
    (∀ i, |jump (coefficient K x) (component F x Layer.trial_z) i| ≤ K * F * a.z.val) ∧
    (2 < n → ∀ i, |coefficient K x i| ≤ K * a.k.val) := by
  refine ⟨fun i ↦ scale_jump _ i hK hF (rows i).jump_y (meas.y i),
    fun i ↦ scale_jump _ i hK hF (rows i).jump_z (meas.z i), ?_⟩
  intro hn i
  have hv : ((s i).material.val : ℝ) = |((x i).material.val : ℝ)| := by
    exact_mod_cast (rows i).material
  rw [coefficient, abs_mul, abs_of_pos hK, ← hv]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast meas.k hn i) hK.le

private theorem square_abs {v : ℤ} {t : ℕ} (e : (t : ℤ) = |v|) (u : ℝ) :
    (u * (v : ℝ)) ^ 2 = u ^ 2 * (t : ℝ) ^ 2 := by
  have hv : (t : ℝ) = |(v : ℝ)| := by exact_mod_cast e
  rw [hv, sq_abs, mul_pow]

private theorem scale_product {h d g : ℝ} (hg : g = F * p.guide.val)
    (hs : h * K * F / (8 * d ^ 2) = (p.numerator.val : ℝ) / p.denominator.val)
    (v : ℤ) :
    h * g / (8 * d ^ 2) * (K * F * (v : ℝ)) =
      F / p.denominator.val * ((p.numerator.val * p.guide.val * v : ℤ) : ℝ) := by
  rw [hg, Int.cast_mul, Int.cast_mul]
  calc
    _ = F * (h * K * F / (8 * d ^ 2)) * p.guide.val * v := by ring
    _ = _ := by rw [hs]; ring

/-- The unweighted sum on one physical line equals the reported integer
energy times the square of the residual unit. -/
theorem Rows.residual_sq (rows : Rows p x s) (meas : Measured s a)
    {h d g : ℝ} (hq : 0 < p.denominator.val) (hg : g = F * p.guide.val)
    (hs : h * K * F / (8 * d ^ 2) = (p.numerator.val : ℝ) / p.denominator.val) :
    ∑ i, ((component F x Layer.trial_y i - component F x Layer.initial_y i -
      h * g / (8 * d ^ 2) * bend (coefficient K x) (component F x Layer.trial_z) i) ^ 2 +
      (component F x Layer.trial_z i - component F x Layer.initial_z i +
      h * g / (8 * d ^ 2) * bend (coefficient K x) (component F x Layer.trial_y) i) ^ 2) =
      (F / p.denominator.val) ^ 2 * a.sum.val := by
  have hq' : (p.denominator.val : ℝ) ≠ 0 := by positivity
  have hdelta (c c₀ : Layer → I32) (i : Fin n) :
      component F x c i - component F x c₀ i =
        F / p.denominator.val *
          (((p.denominator.val : ℤ) * ((c (x i)).val - (c₀ (x i)).val) : ℤ) : ℝ) := by
    simp only [component, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    field_simp
  rw [meas.sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdelta, hdelta Layer.trial_z, scale_bend, scale_bend, scale_product hg hs,
    scale_product hg hs, ← mul_sub, ← mul_add, ← Int.cast_sub, ← Int.cast_add]
  have ey : ((s i).residual_y.val : ℤ) =
      |(p.denominator.val : ℤ) * ((x i).trial_y.val - (x i).initial_y.val) -
        p.numerator.val * p.guide.val * rawBend Layer.trial_z x i| := (rows i).residual_y
  have ez : ((s i).residual_z.val : ℤ) =
      |(p.denominator.val : ℤ) * ((x i).trial_z.val - (x i).initial_z.val) +
        p.numerator.val * p.guide.val * rawBend Layer.trial_y x i| := (rows i).residual_z
  rw [square_abs ey, square_abs ez, energy, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, mul_add]

end

end Mhd.LayerCertificate
