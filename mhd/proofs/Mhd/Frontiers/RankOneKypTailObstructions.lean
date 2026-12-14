import Mhd.Frontiers.RankOneKypCollisionBase
import Mhd.Frontiers.RankOneKypOuterProjection
import Mathlib.Analysis.Matrix.PosDef

/-! Exact counterexamples to a determinant product test and to an unguarded scale-zero face. -/

namespace Mhd.RankOneKypTailObstructions

open Matrix RankOneKypLowerCertificates ReducedPoint RankOneKypPerspective
open RankOneKypTailBounds RankOneKypTraceGap
open RankOneKypOuterProjection RankOneKypRecoveryArcs

noncomputable section

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- A sub-196 point with four strictly negative block determinants. -/
def productTestPoint : ReducedPoint :=
  ⟨1 / 5, 3557 / 10000, 59 / 1250, -503 / 2500,
    126477 / 100000, 15471 / 10000, 7 / 4, 10001 / 10000⟩

theorem product_test_bounds :
    let p := productTestPoint
    0 < p.W ∧ 1 < p.ρ ∧ p.ρ < 7 / 5 ∧
    p.cost = 1959705951 / 10000000 ∧ p.cost < 196 ∧ 0 < p.rotationGap := by
  norm_num [productTestPoint, cost, rotationGap]

/-- The point satisfies the tightened storage norm cutoff in the parity ordering. -/
theorem product_test_storage_gram :
    let K := storageBlock productTestPoint
    ((9 / 16 : ℝ) • 1 - Kᵀ * K).PosSemidef := by
  let K := storageBlock productTestPoint
  change ((9 / 16 : ℝ) • 1 - Kᵀ * K).PosSemidef
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, storageBlock, productTestPoint, transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        mul_apply, Fin.sum_univ_two, one_apply]
  · intro v
    norm_num [K, storageBlock, productTestPoint, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      transpose_apply, Matrix.sub_apply, Matrix.smul_apply, mul_apply, one_apply]
    nlinarith only [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1),
      sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Each endpoint passes the diagonal and determinant product tests. Both separate
determinants are strictly negative at each endpoint. -/
theorem product_test_endpoints {r : ℝ} (hr : r = 1 ∨ r = productTestPoint.ρ) :
    let p := productTestPoint
    0 < p.p1 r ∧ 0 < p.p2 r ∧ 0 < p.p3 r ∧ 0 < p.p4 r ∧
    p.det14 r < 0 ∧ p.det23 r < 0 ∧ 0 < p.det14 r * p.det23 r := by
  rcases hr with rfl | rfl <;>
    norm_num [productTestPoint, det14, det23, p1, p2, p3, p4, p14, p23]

/-- The reconstructed terminal pencil fails positive semidefiniteness at both endpoints. -/
theorem product_test_fails_endpoint {r : ℝ} (hr : r = 1 ∨ r = productTestPoint.ρ) :
    let p := productTestPoint
    ¬ (pencil (storage p) (p.A / p.W) (p.B / p.W) (r * p.W) (4 / 3)).PosSemidef := by
  dsimp only
  rw [terminal_pencil_eq_blocks productTestPoint (by norm_num [productTestPoint]) r]
  intro hpos
  have hdet := (hpos.submatrix (![0, 3] : Fin 2 → Fin 4)).det_nonneg
  have hn := (product_test_endpoints hr).2.2.2.2.1
  exact hn.not_ge (by simpa [det14, det_fin_two, submatrix, cons_val_two, cons_val_three, sq]
    using hdet)

/-- The terminal pencil in inverse-frequency coordinates `s = 1 / W`. Its formula
also defines the zero-order pencil at `s = 0`. -/
def scalePencil (Y : Mat4) (a b r s : ℝ) : Mat4 :=
  J0 + (2 * r) • (Y * skew a b - skew a b * Y) -
    (15 / 4 * s ^ 2) • (Y * lowerProjector * Yᵀ)

/-- At positive frequency the chart recovers the original terminal pencil. -/
theorem scalePencil_eq_pencil (U : Mat4) (a b r : ℝ) {W : ℝ} (hW : 0 < W) :
    scalePencil (W • (U - (6 / 5 : ℝ) • 1)) a b r (1 / W) =
      pencil U a b (r * W) (4 / 3) := by
  rw [← terminalPencil_eq_pencil_at_four_thirds U a b r hW.ne']
  simp only [scalePencil, terminalPencil, quadraticPerspective, one_div, inv_pow, smul_smul]

/-- The ratio-gap bound after division by the squared inverse frequency. -/
def dividedGap (ρ Z P T : ℝ) : ℝ := 15 / 8 * (ρ * (Z ^ 2 + P ^ 2) + 2 * T ^ 2)

/-- The divided inequality is necessary at every positive scale and has an
expression that remains defined at scale zero. -/
theorem divided_gap_of_outer {p : ReducedPoint} (h : OuterFeasible p) :
    dividedGap p.ρ (Z p) (P p) (T p) ≤ δ p / (t p) ^ 2 := by
  apply (le_div_iff₀ (pow_pos h.t_pos 2)).2
  unfold dividedGap
  linarith only [h.δ_lower]

/-- At positive scale the quotient maintains both the ratio and the original cost. -/
theorem scale_coordinates_of_outer {p : ReducedPoint} (h : OuterFeasible p) :
    let s := t p
    let d := δ p / s ^ 2
    p.ρ = 7 / 5 - d * s ^ 2 ∧ p.cost = 160 * p.ρ * d := by
  have hscale := (pow_pos h.t_pos 2).ne'
  dsimp only
  constructor
  · rw [div_mul_cancel₀ _ hscale, δ]
    ring
  · rw [← mul_div_assoc]
    exact (eq_div_iff hscale).2 h.cost_mul_t_sq

private def scaleZeroStorage : Mat4 :=
  !![0, 1 / 4, 1 / 2, 0; 1 / 4, 0, 0, 1 / 4;
     1 / 2, 0, 0, -1 / 4; 0, 1 / 4, -1 / 4, 0]

private theorem scale_zero_diagonal (r : ℝ) :
    scalePencil scaleZeroStorage 1 1 r 0 =
      diagonal ![r - 1, r - 1, 7 / 5 - r, 7 / 5 - r] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scalePencil, scaleZeroStorage, J0, skew, diagonal_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, mul_apply, Fin.sum_univ_four, cons_val_two,
      cons_val_three] <;> ring

/-- The scale-zero point with `a = b = 1`, `ρ = 7/5`, and `d = J = 0` passes
both endpoint PSD tests and the undivided ratio and cost equations. -/
theorem scale_zero_unguarded :
    let s : ℝ := 0
    let ρ : ℝ := 7 / 5
    let d : ℝ := 0
    let J : ℝ := 0
    let a : ℝ := 1
    let b : ℝ := 1
    (scalePencil scaleZeroStorage a b 1 s).PosSemidef ∧
    (scalePencil scaleZeroStorage a b ρ s).PosSemidef ∧
    s • scaleZeroStorage = 0 ∧ 0 < 1 + 2 * (a ^ 2 + b ^ 2) - 35 * (a ^ 2 - b ^ 2) ^ 2 ∧
    ρ = 7 / 5 - d * s ^ 2 ∧ J = 160 * ρ * d ∧ J < 231 ∧
    d < dividedGap ρ (scaleZeroStorage 0 2) (scaleZeroStorage 1 3) (scaleZeroStorage 2 3) := by
  dsimp only
  rw [scale_zero_diagonal, scale_zero_diagonal]
  refine ⟨PosSemidef.diagonal ?_, PosSemidef.diagonal ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  · intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  · norm_num [dividedGap, scaleZeroStorage, cons_val_two, cons_val_three]

/-- The divided inequality forces a positive collar and a cost above 231 at the
same boundary coordinates. -/
theorem scale_zero_guarded_cost {d J : ℝ}
    (hd : dividedGap (7 / 5) (scaleZeroStorage 0 2) (scaleZeroStorage 1 3) (scaleZeroStorage 2 3) ≤ d)
    (hJ : J = 160 * (7 / 5) * d) : 135 / 128 ≤ d ∧ 945 / 4 ≤ J := by
  norm_num [dividedGap, scaleZeroStorage, cons_val_two, cons_val_three] at hd
  exact ⟨hd, by linarith only [hd, hJ]⟩

/-- Each corner of the rotation rectangle fails the necessary rotation gap,
independently of storage, frequency and ratio. -/
theorem scalar_cell_vertices_infeasible {U : Mat4} {a b W ρ : ℝ}
    (ha : a = 1 / 2 ∨ a = 1) (hb : b = 1 / 10 ∨ b = 2) :
    ¬ TerminalFeasible U a b W ρ := by
  intro h
  have hg := RankOneKypCollisionAnchor.strict_rotation_gap h.symmetric h.pencil_w
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hg

/-- The exact collision makes the interior of the same rotation rectangle
feasible below the target cost. Vertex infeasibility gives no cell exclusion. -/
theorem scalar_cell_interior_feasible :
    ∃ (U : Mat4) (a b W : ℝ), 1 / 2 < a ∧ a < 1 ∧ 1 / 10 < b ∧ b < 2 ∧
      TerminalFeasible U a b W 1 ∧ 64 * W ^ 2 < 231 := by
  let r := RankOneKypCollisionBase.root
  refine ⟨storage r.point, r.A / r.W, r.B / r.W, r.W, ?_, ?_, ?_, ?_, r.terminal_feasible, ?_⟩
  · exact (lt_div_iff₀ r.W_pos).2 (by linarith only [r.A_bounds.1, r.W_bounds.2])
  · exact (div_lt_iff₀ r.W_pos).2 (by linarith only [r.A_bounds.2, r.W_bounds.1])
  · exact (lt_div_iff₀ r.W_pos).2 (by linarith only [r.B_bounds.1, r.W_bounds.2])
  · exact (div_lt_iff₀ r.W_pos).2 (by linarith only [r.B_bounds.2, r.W_bounds.1])
  · have hc := r.cost_bounds.2
    change 32 * r.W ^ 2 * 1 * (7 - 5 * 1) < _ at hc
    linarith only [hc]

end

end Mhd.RankOneKypTailObstructions
