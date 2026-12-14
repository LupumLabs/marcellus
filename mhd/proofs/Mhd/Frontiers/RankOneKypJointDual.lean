import Mhd.Frontiers.RankOneKypJointDualData
import Mhd.Frontiers.RankOneKypJointVariation

/-! A strict supporting dual for the joint first variation at the exact collision. -/

namespace Mhd.RankOneKypJointDual

open Matrix RankOneKypCollisionBase RankOneKypJointVariation RankOneKypLowerCertificates
open RankOneKypJointDualData
open RankOneKypPerspective RankOneKypRecoveryBounds RankOneKypTraceGap RankOneKypWitness
open Filter
open scoped MatrixOrder Topology

noncomputable section

/-- Reconstruct a symmetric weight from its diagonal and doubled off-diagonal coefficients. -/
def blockWeight (l : Fin 6 → ℝ) : Mat4 :=
  !![l 0, 0, 0, l 4 / 2; 0, l 1, l 5 / 2, 0;
     0, l 5 / 2, l 2, 0; l 4 / 2, 0, 0, l 3]

theorem blockWeight_posDef (l : Fin 6 → ℝ) (h₁ : 0 < l 0) (h₂ : 0 < l 1)
    (h₁₄ : 0 < l 0 * l 3 - (l 4 / 2) ^ 2) (h₂₃ : 0 < l 1 * l 2 - (l 5 / 2) ^ 2) :
    (blockWeight l).PosDef := by
  apply posDef_of_positive_minors
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact h₁
  · simpa [leadingMinor2, blockWeight, minor2, cons_val_two, cons_val_three] using mul_pos h₁ h₂
  · simpa [leadingMinor3, blockWeight, minor2, cons_val_two, cons_val_three, pow_two] using
      mul_pos h₁ h₂₃
  · have heq : leadingMinor4 (blockWeight l) =
        (l 0 * l 3 - (l 4 / 2) ^ 2) * (l 1 * l 2 - (l 5 / 2) ^ 2) := by
      simp [leadingMinor4, leadingMinor2, blockWeight, minor2, cons_val_two, cons_val_three]
      ring
    rw [heq]
    exact mul_pos h₁₄ h₂₃

/-- The pointwise first-order certificate. Weight margins and the scalar margin
refer to the objective derivative divided by `128 W`. -/
structure Certificate (Q : Mat4) (A B W : ℝ) where
  lower : Mat4
  upper : Mat4
  ratio : ℝ
  lower_margin : (lower - (1 / 200 : ℝ) • 1).PosSemidef
  upper_margin : (upper - (1 / 200 : ℝ) • 1).PosSemidef
  ratio_margin : 1 / 20 ≤ ratio
  supports : ∀ d : Direction, d.Q.IsSymm →
    normalizedCostVariation W d =
      trace (lower * lowerVariation Q A B W d) +
        trace (upper * upperVariation Q A B W d) + ratio * d.ρ

private theorem trace_mul_nonneg {X Y : Mat4} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ trace (X * Y) := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [trace_mul_cycle, trace_mul_cycle]
  exact (hY.mul_mul_conjTranspose_same T).trace_nonneg

theorem trace_pairing_ge {X Y : Mat4} {m : ℝ}
    (hX : (X - m • 1).PosSemidef) (hY : Y.PosSemidef) :
    m * trace Y ≤ trace (X * Y) := by
  have h := trace_mul_nonneg hX hY
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    smul_eq_mul] at h
  exact sub_nonneg.mp h

/-- A linearly feasible joint direction pays for both pencil traces and for
opening the ratio. -/
theorem Certificate.costVariation_ge {Q : Mat4} {A B W : ℝ} (c : Certificate Q A B W)
    (d : Direction) (hs : d.Q.IsSymm) (hr : 0 ≤ d.ρ)
    (hl : (lowerVariation Q A B W d).PosSemidef)
    (hu : (upperVariation Q A B W d).PosSemidef) :
    (trace (lowerVariation Q A B W d) + trace (upperVariation Q A B W d)) / 200 +
      d.ρ / 20 ≤ normalizedCostVariation W d := by
  rw [c.supports d hs]
  have hw := trace_pairing_ge c.lower_margin hl
  have hv := trace_pairing_ge c.upper_margin hu
  have hρ := mul_le_mul_of_nonneg_right c.ratio_margin hr
  linarith

/-- A feasible direction has zero cost derivative exactly when neither endpoint
nor the ratio has any first-order slack. -/
theorem Certificate.costVariation_eq_zero_iff {Q : Mat4} {A B W : ℝ}
    (c : Certificate Q A B W) (d : Direction) (hs : d.Q.IsSymm) (hr : 0 ≤ d.ρ)
    (hl : (lowerVariation Q A B W d).PosSemidef)
    (hu : (upperVariation Q A B W d).PosSemidef) :
    normalizedCostVariation W d = 0 ↔
      d.ρ = 0 ∧ lowerVariation Q A B W d = 0 ∧ upperVariation Q A B W d = 0 := by
  constructor
  · intro hz
    have h := c.costVariation_ge d hs hr hl hu
    rw [hz] at h
    have h₁ := hl.trace_nonneg
    have h₂ := hu.trace_nonneg
    exact ⟨by linarith, hl.trace_eq_zero_iff.mp (by linarith), hu.trace_eq_zero_iff.mp (by linarith)⟩
  · rintro ⟨hρ, h₁, h₂⟩
    rw [c.supports d hs, hρ, h₁, h₂]
    simp

theorem trace_blockWeight (l : Fin 6 → ℝ) (M : Mat4) :
    trace (blockWeight l * M) =
      l 0 * M 0 0 + l 1 * M 1 1 + l 2 * M 2 2 + l 3 * M 3 3 +
      (l 4 / 2) * (M 0 3 + M 3 0) + (l 5 / 2) * (M 1 2 + M 2 1) := by
  simp [trace, blockWeight, vecMul, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three]
  ring

private theorem stationarity_full (r : Root) (l : Fin 6 → ℝ)
    (hx : -4*r.A*l 0 + 4*r.A*l 1 - 2*r.W*l 5 = 0)
    (hz : (4*r.W - 15/2*r.z)*l 0 - 4*r.W*l 2 + (2*r.B - 15/4*r.y)*l 4 + 2*r.A*l 5 = 0)
    (hw : -(15/2)*r.w*l 1 - 2*r.A*l 4 + (-2*r.B - 15/4*r.y)*l 5 = 0)
    (hy : (-4*r.B - 15/2*r.y)*l 2 + (4*r.B - 15/2*r.y)*l 3 +
      (2*r.W - 15/4*r.z)*l 4 - 15/4*r.w*l 5 = 0)
    (ha : -4*r.x*l 0 + 4*r.x*l 1 - 2*r.w*l 4 + 2*r.z*l 5 = 0)
    (hb : -4*r.y*l 2 + 4*r.y*l 3 + 2*r.z*l 4 - 2*r.w*l 5 = 0)
    (hW : 4*r.z*l 0 - 4*r.z*l 2 + 2*r.y*l 4 - 2*r.x*l 5 = 1)
    (d : Direction) (hs : d.Q.IsSymm) :
    trace (blockWeight l * lowerVariation (centered r.point) r.A r.B r.W d) = d.W := by
  rw [trace_blockWeight, lowerVariation, (centered_symm r.point).eq, hs.eq, centered_eq]
  simp [Root.point, RankOneKypJointVariation.commutator, scaledSkew,
    lowerProjector, mul_apply, vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, cons_val_two, cons_val_three, diagonal_apply,
    hs.apply 0 1, hs.apply 0 2, hs.apply 1 3, hs.apply 2 3]
  linear_combination (d.Q 0 1) * hx + (d.Q 0 2) * hz + (d.Q 1 3) * hw +
    (d.Q 2 3) * hy + d.A * ha + d.B * hb + d.W * hW

private def upperWeight : Mat4 := diagonal ![1 / 100, 1 / 100, 3 / 4, 1 / 2]

private theorem upperWeight_margin : (upperWeight - (1 / 200 : ℝ) • 1).PosSemidef := by
  have h : upperWeight - (1 / 200 : ℝ) • 1 = diagonal ![1 / 200, 1 / 200, 149 / 200, 99 / 200] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upperWeight, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, one_apply,
        cons_val_two, cons_val_three]
  rw [h]
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [cons_val_two, cons_val_three]

private theorem lowerWeight_margin (l : Fin 6 → ℝ)
    (h₁ : 1409 / 1000 < l 0) (h₂ : 1365 / 1000 < l 1) (h₃ : 771 / 1000 < l 2)
    (h₄ : 534 / 1000 < l 3) (h₁₄l : -(350 / 1000) < l 4) (h₁₄h : l 4 < 350 / 1000)
    (h₂₃l : -(68 / 1000) < l 5) (h₂₃h : l 5 < 68 / 1000) :
    (blockWeight l - upperWeight - (1 / 200 : ℝ) • 1).PosSemidef := by
  let m : Fin 6 → ℝ := ![l 0 - 3 / 200, l 1 - 3 / 200, l 2 - 151 / 200, l 3 - 101 / 200, l 4, l 5]
  have hm : blockWeight l - upperWeight - (1 / 200 : ℝ) • 1 = blockWeight m := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [blockWeight, m, upperWeight, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
        one_apply, cons_val_two, cons_val_three] <;> first | rfl | ring
  rw [hm]
  have h0 : 1394 / 1000 < m 0 := by
    change (1394 / 1000 : ℝ) < l 0 - 3 / 200
    linarith
  have h1 : 1350 / 1000 < m 1 := by
    change (1350 / 1000 : ℝ) < l 1 - 3 / 200
    linarith
  have h2 : 16 / 1000 < m 2 := by
    change (16 / 1000 : ℝ) < l 2 - 151 / 200
    linarith
  have h3 : 29 / 1000 < m 3 := by
    change (29 / 1000 : ℝ) < l 3 - 101 / 200
    linarith
  have h4 : |m 4 / 2| ≤ 175 / 1000 := abs_le.mpr ⟨by change -(175 / 1000 : ℝ) ≤ l 4 / 2; linarith,
    by change l 4 / 2 ≤ (175 / 1000 : ℝ); linarith⟩
  have h5 : |m 5 / 2| ≤ 34 / 1000 := abs_le.mpr ⟨by change -(34 / 1000 : ℝ) ≤ l 5 / 2; linarith,
    by change l 5 / 2 ≤ (34 / 1000 : ℝ); linarith⟩
  have h04 := mul_le_mul h0.le h3.le (by norm_num) (by linarith : 0 ≤ m 0)
  have h12 := mul_le_mul h1.le h2.le (by norm_num) (by linarith : 0 ≤ m 1)
  have hsq4 : (m 4 / 2) ^ 2 ≤ (175 / 1000 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : 0 ≤ (175 / 1000 : ℝ))])
  have hsq5 : (m 5 / 2) ^ 2 ≤ (34 / 1000 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : 0 ≤ (34 / 1000 : ℝ))])
  exact (blockWeight_posDef m (by linarith) (by linarith)
    (by nlinarith only [h04, hsq4]) (by nlinarith only [h12, hsq5])).posSemidef

private def ratioWeight (r : Root) : ℝ :=
  -(3 / 4) * r.W - trace (upperWeight * ratioVariation (centered r.point) r.A r.B r.W)

private theorem ratioWeight_ge (r : Root) : 1 / 20 ≤ ratioWeight r := by
  obtain ⟨h₁, h₂, h₃, h₄, _, _⟩ := r.zero_entries
  simp only [ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4, Root.point,
    mul_one] at h₁ h₂ h₃ h₄
  have hpair : trace (upperWeight * ratioVariation (centered r.point) r.A r.B r.W) =
      (1 / 100) * (1 + (15 / 4) * r.z ^ 2) + (1 / 100) * (1 + (15 / 4) * r.w ^ 2) +
      (5 / 4) * (-(7 / 5) + (15 / 4) * r.y ^ 2) := by
    rw [ratioVariation, centered_eq]
    simp [trace, upperWeight, Root.point, RankOneKypJointVariation.commutator,
      scaledSkew, mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three]
    linear_combination h₁ / 100 + h₂ / 100 + (3 / 4) * h₃ + (1 / 2) * h₄
  have hz : |r.z| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [r.z_bounds.1], by linarith [r.z_bounds.2]⟩
  have hw : |r.w| ≤ 1 / 9 := abs_le.mpr ⟨by linarith [r.w_bounds.1], by linarith [r.w_bounds.2]⟩
  have hy : |r.y| ≤ 2 / 9 := abs_le.mpr ⟨by linarith [r.y_bounds.1], by linarith [r.y_bounds.2]⟩
  have hzs : r.z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ))])
  have hws : r.w ^ 2 ≤ (1 / 9 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : 0 ≤ (1 / 9 : ℝ))])
  have hys : r.y ^ 2 ≤ (2 / 9 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : 0 ≤ (2 / 9 : ℝ))])
  unfold ratioWeight
  rw [hpair]
  nlinarith only [r.W_bounds.2, hzs, hws, hys]

private def certificateFromWeights (r : Root) (l : Fin 6 → ℝ)
    (hmargin : (blockWeight l - upperWeight - (1 / 200 : ℝ) • 1).PosSemidef)
    (hstationary : ∀ d : Direction, d.Q.IsSymm →
      trace (blockWeight l * lowerVariation (centered r.point) r.A r.B r.W d) = d.W) :
    Certificate (centered r.point) r.A r.B r.W where
  lower := blockWeight l - upperWeight
  upper := upperWeight
  ratio := ratioWeight r
  lower_margin := hmargin
  upper_margin := upperWeight_margin
  ratio_margin := ratioWeight_ge r
  supports := by
    intro d hs
    rw [normalizedCostVariation, upperVariation, ratioWeight]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, trace_sub, trace_add,
      trace_smul, smul_eq_mul]
    rw [hstationary d hs]
    ring

/-- Exact support at the prescribed algebraic zero-pencil collision. Its
stationarity equations include both rotations and all symmetric storage directions. -/
def atCollision (r : Root) : Certificate (centered r.point) r.A r.B r.W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := combined_bounds r
  obtain ⟨hx, hz, hw, hy, ha, hb, hW⟩ := combined_stationary r
  exact certificateFromWeights r (combined r) (lowerWeight_margin _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
    (stationarity_full r _ hx hz hw hy ha hb hW)

/-- The first-order cone test applies to actual affine perturbations that keep
both terminal pencils PSD for sufficiently small positive parameters. -/
theorem Certificate.affineCostVariation_ge (r : Root) (c : Certificate (centered r.point) r.A r.B r.W)
    (d : Direction) (hs : d.Q.IsSymm) (hr : 0 ≤ d.ρ)
    (hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), (terminalAlong (centered r.point) r.A r.B r.W d 0 s).PosSemidef)
    (hu : ∀ᶠ s in 𝓝[>] (0 : ℝ), (terminalAlong (centered r.point) r.A r.B r.W d d.ρ s).PosSemidef) :
    (trace (lowerVariation (centered r.point) r.A r.B r.W d) +
      trace (upperVariation (centered r.point) r.A r.B r.W d)) / 200 + d.ρ / 20 ≤
      normalizedCostVariation r.W d := by
  have hz (dr : ℝ) : terminalAlong (centered r.point) r.A r.B r.W d dr 0 = 0 := by
    have hU : (6 / 5 : ℝ) • 1 + centered r.point = storage r.point := by
      unfold centered
      abel
    simpa [terminalAlong, hU] using r.pencil_zero
  apply c.costVariation_ge d hs hr
  · apply posSemidef_of_right_derivative (hz 0) _ hl
    intro i j
    simpa using hasDerivAt_terminal (centered r.point) r.A r.B r.W_pos.ne' d 0 i j
  · exact posSemidef_of_right_derivative (hz d.ρ)
      (hasDerivAt_terminal (centered r.point) r.A r.B r.W_pos.ne' d d.ρ) hu

end
end Mhd.RankOneKypJointDual
