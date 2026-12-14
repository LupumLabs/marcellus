import Mhd.Frontiers.RankOneKypTraceGap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Module

/-! The quadratic perspective on the terminal rank-one KYP face. -/

namespace Mhd.RankOneKypPerspective

open Matrix

section Perspective

variable {m n : Type*} [Fintype n]

/-- The quadratic perspective with a weight on the column space of `Y`. -/
noncomputable def quadraticPerspective (P : Matrix n n ℝ) (Y : Matrix m n ℝ) (q : ℝ) :
    Matrix m m ℝ :=
  q⁻¹ • (Y * P * Yᵀ)

/-- Exact Jensen gap of the quadratic perspective. The identity only needs nonzero
denominators. Positivity of the gap follows separately from the signs and the weight. -/
theorem quadraticPerspective_jensen_gap (P : Matrix n n ℝ) (Y₀ Y₁ : Matrix m n ℝ)
    (q₀ q₁ θ : ℝ) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    (hq : (1 - θ) * q₀ + θ * q₁ ≠ 0) :
    let q := (1 - θ) * q₀ + θ * q₁
    let D := q₁ • Y₀ - q₀ • Y₁
    (1 - θ) • quadraticPerspective P Y₀ q₀ + θ • quadraticPerspective P Y₁ q₁ -
        quadraticPerspective P ((1 - θ) • Y₀ + θ • Y₁) q =
      (θ * (1 - θ) / (q₀ * q₁ * q)) • (D * P * Dᵀ) := by
  dsimp only
  simp only [quadraticPerspective, transpose_add, transpose_sub, transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul]
  match_scalars <;> field_simp [hq₀, hq₁, hq] <;> ring

/-- Joint convexity in Loewner order for nonnegative weights and positive denominators. -/
theorem quadraticPerspective_jensen_gap_posSemidef [Finite m] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (Y₀ Y₁ : Matrix m n ℝ) {q₀ q₁ θ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ((1 - θ) • quadraticPerspective P Y₀ q₀ + θ • quadraticPerspective P Y₁ q₁ -
      quadraticPerspective P ((1 - θ) • Y₀ + θ • Y₁) ((1 - θ) * q₀ + θ * q₁)).PosSemidef := by
  have hw : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hq : 0 < (1 - θ) * q₀ + θ * q₁ := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ
    · simpa using hq₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hw hq₀.le) (mul_pos hθ hq₁)
  rw [quadraticPerspective_jensen_gap P Y₀ Y₁ q₀ q₁ θ hq₀.ne' hq₁.ne' hq.ne']
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hP.mul_mul_conjTranspose_same (q₁ • Y₀ - q₀ • Y₁)).smul
      (div_nonneg (mul_nonneg hθ₀ hw) (by positivity) :
        0 ≤ θ * (1 - θ) / (q₀ * q₁ * ((1 - θ) * q₀ + θ * q₁)))

end Perspective

/-- At `P = 1` and `q₀ = q₁ = -1`, the midpoint Jensen gap for the scalar endpoints
`0` and `1` is `-1/4`. -/
theorem quadraticPerspective_negative_denominator_counterexample :
    let P : Matrix Unit Unit ℝ := 1
    ¬ ((1 / 2 : ℝ) • quadraticPerspective (m := Unit) P 0 (-1) +
      (1 / 2 : ℝ) • quadraticPerspective P 1 (-1) -
      quadraticPerspective P ((1 / 2 : ℝ) • 1) (-1)).PosSemidef := by
  dsimp only
  intro h
  have hd := h.diag_nonneg (i := ())
  norm_num [quadraticPerspective, mul_apply, transpose_apply, smul_apply] at hd

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The projection onto the lower physical block. -/
def lowerProjector : Mat4 := diagonal ![0, 0, 1, 1]

/-- The constant part of the normalized pencil. -/
noncomputable def J0 : Mat4 := diagonal ![-1, -1, 7 / 5, 7 / 5]

theorem lowerProjector_posSemidef : lowerProjector.PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [cons_val_two, cons_val_three]

/-- The terminal pencil in perspective coordinates, with `r = 1` or `r = ρ`. -/
noncomputable def terminalPencil (Y : Mat4) (a b r q : ℝ) : Mat4 :=
  let S := RankOneKypTraceGap.skew a b
  J0 + (2 * r) • (Y * S - S * Y) - (15 / 4 : ℝ) • quadraticPerspective lowerProjector Y q

/-- Concavity of the terminal pencil when the rotations and endpoint ratio are fixed. -/
theorem terminalPencil_jensen_gap_posSemidef (Y₀ Y₁ : Mat4) (a b r : ℝ) {q₀ q₁ θ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (terminalPencil ((1 - θ) • Y₀ + θ • Y₁) a b r ((1 - θ) * q₀ + θ * q₁) -
      ((1 - θ) • terminalPencil Y₀ a b r q₀ + θ • terminalPencil Y₁ a b r q₁)).PosSemidef := by
  have h := (quadraticPerspective_jensen_gap_posSemidef lowerProjector_posSemidef
    Y₀ Y₁ hq₀ hq₁ hθ₀ hθ₁).smul (show 0 ≤ (15 / 4 : ℝ) by norm_num)
  convert h using 1
  simp only [terminalPencil, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- At fixed rotations and endpoint ratio, interpolation preserves the weighted
average of two certified pencil margins. -/
theorem terminalPencil_interpolate_margin (Y₀ Y₁ : Mat4) (a b r : ℝ) {q₀ q₁ θ μ₀ μ₁ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (h₀ : (terminalPencil Y₀ a b r q₀ - μ₀ • 1).PosSemidef)
    (h₁ : (terminalPencil Y₁ a b r q₁ - μ₁ • 1).PosSemidef) :
    (terminalPencil ((1 - θ) • Y₀ + θ • Y₁) a b r ((1 - θ) * q₀ + θ * q₁) -
      ((1 - θ) * μ₀ + θ * μ₁) • 1).PosSemidef := by
  have hgap := terminalPencil_jensen_gap_posSemidef Y₀ Y₁ a b r hq₀ hq₁ hθ₀ hθ₁
  have hmix := (h₀.smul (sub_nonneg.mpr hθ₁)).add (h₁.smul hθ₀)
  convert hgap.add hmix using 1
  module

/-- With `Y = W(U - 6I/5)` and `q = W²`, the perspective pencil agrees with the
existing normalized pencil at `t = 4/3` and frequency `rW`. -/
theorem terminalPencil_eq_pencil_at_four_thirds (U : Mat4) (a b r : ℝ) {W : ℝ} (hW : W ≠ 0) :
    terminalPencil (W • (U - (6 / 5 : ℝ) • 1)) a b r (W ^ 2) =
      RankOneKypTraceGap.pencil U a b (r * W) (4 / 3) := by
  let Q := U - (6 / 5 : ℝ) • 1
  let S := RankOneKypTraceGap.skew a b
  have hp : quadraticPerspective lowerProjector (W • Q) (W ^ 2) = Q * lowerProjector * Qᵀ := by
    simp only [quadraticPerspective, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    match_scalars
    field_simp [hW]
  have ht : RankOneKypTraceGap.pencil U a b (r * W) (4 / 3) =
      (2 * (r * W)) • (U * S - S * U) + J0 - (15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ) := by
    change _ + J0 - ((15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ) +
      (((4 / 3 : ℝ) - 4 / 3) / (4 / 3)) • (_ : Mat4) +
      (((4 / 3 : ℝ) - 4 / 3) / (4 / 3 - 1)) • (_ : Mat4)) = _
    simp [S]
  change terminalPencil (W • Q) a b r (W ^ 2) = _
  rw [ht, terminalPencil, hp]
  simp only [Q, S, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  module

/-- Coordinate injection from the lower physical block. -/
def lowerInjection : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1]

theorem lowerInjection_mul_transpose : lowerInjection * lowerInjectionᵀ = lowerProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lowerInjection, lowerProjector, mul_apply, Fin.sum_univ_two, diagonal_apply,
      cons_val_two, cons_val_three]

/-- Affine lifted endpoint pencil at fixed `a`, `b` and `r`. -/
noncomputable def terminalLift (Y : Mat4) (a b r q : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  let S := RankOneKypTraceGap.skew a b
  let B := (15 / 4 : ℝ) • (Y * lowerInjection)
  fromBlocks (J0 + (2 * r) • (Y * S - S * Y)) B Bᵀ ((15 / 4 * q) • 1)

/-- The positive lower block of the lift yields the perspective pencil by Schur complement. -/
theorem terminalLift_posSemidef_iff (Y : Mat4) (a b r : ℝ) {q : ℝ} (hq : 0 < q) :
    (terminalLift Y a b r q).PosSemidef ↔ (terminalPencil Y a b r q).PosSemidef := by
  let c : ℝ := 15 / 4
  let D : Matrix (Fin 2) (Fin 2) ℝ := (c * q) • 1
  let H := J0 + (2 * r) • (Y * RankOneKypTraceGap.skew a b - RankOneKypTraceGap.skew a b * Y)
  let B := c • (Y * lowerInjection)
  have hc : 0 < c := by norm_num [c]
  have hd : D.PosDef := by
    have heq : D = diagonal (fun _ : Fin 2 => c * q) := by
      ext i j
      by_cases hij : i = j <;> simp [D, one_apply, hij]
    rw [heq]
    exact PosDef.diagonal fun _ => mul_pos hc hq
  letI : Invertible D := hd.isUnit.invertible
  have hi : D⁻¹ = (c * q)⁻¹ • 1 := by
    simpa only [D, inv_one, Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using
      inv_smul' (1 : Matrix (Fin 2) (Fin 2) ℝ) (Units.mk0 (c * q) (mul_pos hc hq).ne')
        (by simp)
  change (fromBlocks H B Bᵀ D).PosSemidef ↔ (H - c • quadraticPerspective lowerProjector Y q).PosSemidef
  rw [← conjTranspose_eq_transpose_of_trivial B, PosDef.fromBlocks₂₂ H B hd,
    conjTranspose_eq_transpose_of_trivial B]
  have hpen : B * D⁻¹ * Bᵀ = c • quadraticPerspective lowerProjector Y q := by
    rw [hi, ← lowerInjection_mul_transpose]
    simp only [B, transpose_smul, transpose_mul, quadraticPerspective, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    match_scalars
    field_simp [hc.ne', hq.ne']
  rw [hpen]

end Mhd.RankOneKypPerspective
