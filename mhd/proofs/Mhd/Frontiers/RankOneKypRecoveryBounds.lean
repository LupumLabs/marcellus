import Mhd.Frontiers.RankOneKypPerspective
import Mathlib.Analysis.Matrix.Order

/-! Terminal trace bounds and the cost of restoring the original rank-one KYP pencil. -/

namespace Mhd.RankOneKypRecoveryBounds

open Matrix RankOneKypPerspective RankOneKypTraceGap Unitary
open scoped MatrixOrder

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The frequency-independent positive semidefinite penalty at `t = 4/3`. -/
noncomputable def terminalPenalty (U : Mat4) : Mat4 :=
  let Q := U - (6 / 5 : ℝ) • 1
  (15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ)

/-- The term in the normalized pencil that is linear in frequency. -/
noncomputable def drift (U : Mat4) (a b W : ℝ) : Mat4 :=
  (2 * W) • (U * skew a b - skew a b * U)

theorem pencil_terminal_eq (U : Mat4) (a b W : ℝ) :
    pencil U a b W (4 / 3) = J0 + drift U a b W - terminalPenalty U := by
  change drift U a b W + J0 - (terminalPenalty U +
    (((4 / 3 : ℝ) - 4 / 3) / (4 / 3)) • (_ : Mat4) +
    (((4 / 3 : ℝ) - 4 / 3) / (4 / 3 - 1)) • (_ : Mat4)) = _
  simp [add_comm]

theorem terminalPenalty_posSemidef (U : Mat4) : (terminalPenalty U).PosSemidef := by
  simpa only [terminalPenalty, conjTranspose_eq_transpose_of_trivial] using
    (lowerProjector_posSemidef.mul_mul_conjTranspose_same (U - (6 / 5 : ℝ) • 1)).smul
      (show 0 ≤ (15 / 4 : ℝ) by norm_num)

theorem trace_J0 : J0.trace = 4 / 5 := by
  norm_num [J0, trace, Fin.sum_univ_four, cons_val_two, cons_val_three]

theorem trace_drift (U : Mat4) (a b W : ℝ) : (drift U a b W).trace = 0 := by
  simp [drift, trace_sub, trace_smul, trace_mul_comm U (skew a b)]

theorem trace_pencil_terminal (U : Mat4) (a b W : ℝ) :
    (pencil U a b W (4 / 3)).trace = 4 / 5 - (terminalPenalty U).trace := by
  rw [pencil_terminal_eq, trace_sub, trace_add, trace_J0, trace_drift, add_zero]

/-- Affine interpolation of the frequency at fixed storage. -/
theorem pencil_terminal_frequency_mix (U : Mat4) (a b W V ε : ℝ) :
    pencil U a b ((1 - ε) * W + ε * V) (4 / 3) =
      (1 - ε) • pencil U a b W (4 / 3) + ε • pencil U a b V (4 / 3) := by
  simp only [pencil_terminal_eq, drift]
  module

/-- Moving storage toward the center leaves a positive quadratic remainder for
interpolation weights in `[0, 1]`. -/
theorem pencil_terminal_center_mix (U : Mat4) (a b W ε : ℝ) :
    pencil ((1 - ε) • U + ε • ((6 / 5 : ℝ) • 1)) a b W (4 / 3) =
      (1 - ε) • pencil U a b W (4 / 3) + ε • J0 +
        (ε * (1 - ε)) • terminalPenalty U := by
  let U' := (1 - ε) • U + ε • ((6 / 5 : ℝ) • (1 : Mat4))
  have hQ : U' - (6 / 5 : ℝ) • 1 = (1 - ε) • (U - (6 / 5 : ℝ) • 1) := by
    dsimp only [U']
    module
  have hP : terminalPenalty U' = ((1 - ε) ^ 2) • terminalPenalty U := by
    rw [terminalPenalty, hQ]
    simp only [terminalPenalty, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hD : drift U' a b W = (1 - ε) • drift U a b W := by
    simp only [drift, U', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  change pencil U' a b W (4 / 3) = _
  rw [pencil_terminal_eq, pencil_terminal_eq U, hP, hD]
  module

theorem J0_add_one_posSemidef : (J0 + (1 : Mat4)).PosSemidef := by
  have hJ : J0 + (1 : Mat4) = diagonal ![0, 0, 12 / 5, 12 / 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J0, diagonal_apply, one_apply, cons_val_two, cons_val_three]
  rw [hJ]
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [cons_val_two, cons_val_three]

/-- Increasing frequency by the relative increment `δ` consumes at most
`(11/5)δ` of the terminal margin at a feasible pencil. -/
theorem pencil_terminal_frequency_increase {U : Mat4} {a b W m δ : ℝ}
    (hδ : 0 ≤ δ) (h : (pencil U a b W (4 / 3)).PosSemidef)
    (hm : (pencil U a b W (4 / 3) - m • 1).PosSemidef) :
    (pencil U a b ((1 + δ) * W) (4 / 3) - (m - (11 / 5) * δ) • 1).PosSemidef := by
  have hH := h.add (terminalPenalty_posSemidef U)
  rw [pencil_terminal_eq, sub_add_cancel] at hH
  have hJ : ((11 / 5 : ℝ) • 1 - J0).PosSemidef := by
    have heq : (11 / 5 : ℝ) • 1 - J0 = diagonal (![16 / 5, 16 / 5, 4 / 5, 4 / 5] : Fin 4 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [J0, diagonal_apply, one_apply, cons_val_two, cons_val_three, Matrix.smul_apply]
    rw [heq]
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  have hD : ((11 / 5 : ℝ) • 1 + drift U a b W).PosSemidef := by
    convert hH.add hJ using 1
    abel
  convert hm.add (hD.smul hδ) using 1
  simp only [pencil_terminal_eq, drift]
  module

/-- Each eigenvalue of a positive semidefinite matrix is bounded by its trace. -/
theorem posSemidef_trace_smul_one_sub {A : Mat4} (hA : A.PosSemidef) :
    (A.trace • 1 - A).PosSemidef := by
  let R := conjStarAlgAut ℝ _ hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have hd (i : Fin 4) : d i ≤ A.trace := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simpa using (Finset.single_le_sum
      (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))
  have hD : (A.trace • (1 : Mat4) - diagonal d).PosSemidef := by
    have heq : A.trace • (1 : Mat4) - diagonal d = diagonal (fun i => A.trace - d i) := by
      ext i j
      by_cases hij : i = j <;> simp [one_apply, hij]
    rw [heq]
    exact PosSemidef.diagonal fun i => sub_nonneg.mpr (hd i)
  have hspec : R (diagonal d) = A := by
    simpa [R, d] using hA.isHermitian.spectral_theorem.symm
  have heq : R (A.trace • (1 : Mat4) - diagonal d) = A.trace • 1 - A := by
    rw [map_sub, map_smul, map_one, hspec]
  rw [← heq]
  simpa only [R, conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    hD.mul_mul_conjTranspose_same (↑hA.isHermitian.eigenvectorUnitary : Mat4)

/-- With a scalar upper bound `c I`, a positive semidefinite matrix satisfies `A² ≤ c A`. -/
theorem posSemidef_smul_one_sub_mul_self {A : Mat4} {c : ℝ} (hA : A.PosSemidef)
    (h : (c • 1 - A).PosSemidef) : (c • A - A * A).PosSemidef := by
  have hc : Commute (c • (1 : Mat4) - A) A :=
    ((Commute.one_left A).smul_left c).sub_left (Commute.refl A)
  simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using
    (hc.mul_nonneg h.nonneg hA.nonneg).posSemidef

private def upperProjector : Mat4 := diagonal ![1, 1, 0, 0]

private theorem upperProjector_posSemidef : upperProjector.PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [cons_val_two, cons_val_three]

/-- Dropping the two nonnegative restoration terms preserves feasibility. -/
theorem pencil_terminal_of_posSemidef {U : Mat4} {a b W t : ℝ}
    (ht : 1 < t) (ht' : t ≤ 4 / 3) (h : (pencil U a b W t).PosSemidef) :
    (pencil U a b W (4 / 3)).PosSemidef := by
  let C : Mat4 := 1 - (3 / 2 : ℝ) • U
  have hα := div_nonneg (sub_nonneg.mpr ht') (show 0 ≤ t by linarith)
  have hβ := div_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht.le)
  have hU := (upperProjector_posSemidef.mul_mul_conjTranspose_same U).smul hα
  have hC := (lowerProjector_posSemidef.mul_mul_conjTranspose_same C).smul hβ
  rw [conjTranspose_eq_transpose_of_trivial] at hU hC
  convert (h.add hU).add hC using 1
  rw [pencil_terminal_eq]
  change J0 + drift U a b W - terminalPenalty U =
    drift U a b W + J0 - (terminalPenalty U +
      ((4 / 3 - t) / t) • (U * upperProjector * Uᵀ) +
      ((4 / 3 - t) / (t - 1)) • (C * lowerProjector * Cᵀ)) +
      ((4 / 3 - t) / t) • (U * upperProjector * Uᵀ) +
      ((4 / 3 - t) / (t - 1)) • (C * lowerProjector * Cᵀ)
  abel

private theorem projectors_sum : upperProjector + lowerProjector = (1 : Mat4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperProjector, lowerProjector, diagonal_apply, one_apply, cons_val_two, cons_val_three]

private theorem storage_posSemidef {U : Mat4} (hl : (U - (1 / 2 : ℝ) • 1).PosSemidef) :
    U.PosSemidef := by
  simpa using hl.add (PosSemidef.one.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num) :
    ((1 / 2 : ℝ) • (1 : Mat4)).PosSemidef)

private theorem sq_le_four {A : Mat4} (hl : ((2 : ℝ) • 1 + A).PosSemidef)
    (hu : ((2 : ℝ) • 1 - A).PosSemidef) : ((4 : ℝ) • 1 - A * A).PosSemidef := by
  have hI := (Commute.one_left A).smul_left (2 : ℝ)
  have hc : Commute ((2 : ℝ) • (1 : Mat4) - A) ((2 : ℝ) • 1 + A) :=
    ((Commute.refl ((2 : ℝ) • (1 : Mat4))).sub_left hI.symm).add_right
      (hI.sub_left (Commute.refl A))
  have heq : ((2 : ℝ) • 1 - A) * ((2 : ℝ) • 1 + A) = (4 : ℝ) • 1 - A * A := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  rw [← heq]
  exact (hc.mul_nonneg hu.nonneg hl.nonneg).posSemidef

private theorem projected_sq_le_four {A P : Mat4} (hA : A.IsHermitian)
    (hAA : ((4 : ℝ) • 1 - A * A).PosSemidef) (hP : (1 - P).PosSemidef) :
    ((4 : ℝ) • 1 - A * P * Aᵀ).PosSemidef := by
  have hs := hP.mul_mul_conjTranspose_same A
  rw [hA.eq, Matrix.mul_sub, mul_one, Matrix.sub_mul] at hs
  convert hAA.add hs using 1
  rw [← conjTranspose_eq_transpose_of_trivial, hA.eq]
  abel

/-- Restoring `t = 4/3 - η` consumes at most `96η/5` of the terminal pencil margin
throughout the inclusive storage interval. -/
theorem pencil_restore_margin {U : Mat4} {a b W m η : ℝ}
    (hl : (U - (1 / 2 : ℝ) • 1).PosSemidef) (hu : ((2 : ℝ) • 1 - U).PosSemidef)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 12) (h : (pencil U a b W (4 / 3) - m • 1).PosSemidef) :
    (pencil U a b W (4 / 3 - η) - (m - 96 * η / 5) • 1).PosSemidef := by
  let B := 1 - (3 / 2 : ℝ) • U
  let t := 4 / 3 - η
  let α := η / t
  let β := η / (t - 1)
  have hU := storage_posSemidef hl
  have hUlow : ((2 : ℝ) • 1 + U).PosSemidef :=
    (PosSemidef.one.smul (show 0 ≤ (2 : ℝ) by norm_num)).add hU
  have hBlow : ((2 : ℝ) • 1 + B).PosSemidef := by
    convert hu.smul (show 0 ≤ (3 / 2 : ℝ) by norm_num) using 1
    dsimp only [B]
    module
  have hBhigh : ((2 : ℝ) • 1 - B).PosSemidef := by
    convert PosSemidef.one.add (hU.smul (show 0 ≤ (3 / 2 : ℝ) by norm_num)) using 1
    dsimp only [B]
    module
  have hBsym : B.IsHermitian := isHermitian_one.sub (hU.isHermitian.smul (by rfl))
  have hPtop : (1 - upperProjector).PosSemidef := by
    rw [← projectors_sum, add_sub_cancel_left]
    exact lowerProjector_posSemidef
  have hPbottom : (1 - lowerProjector).PosSemidef := by
    rw [← projectors_sum, add_sub_cancel_right]
    exact upperProjector_posSemidef
  have hUT := projected_sq_le_four hU.isHermitian (sq_le_four hUlow hu) hPtop
  have hBL := projected_sq_le_four hBsym (sq_le_four hBlow hBhigh) hPbottom
  have ht : (5 / 4 : ℝ) ≤ t := by dsimp [t]; linarith only [hη₁]
  have ht₀ : 0 < t := by linarith only [ht]
  have ht₁ : 0 < t - 1 := by linarith only [ht]
  have hα : 0 ≤ α := div_nonneg hη₀ ht₀.le
  have hβ : 0 ≤ β := div_nonneg hη₀ ht₁.le
  have hα' : α ≤ (4 / 5) * η := by
    apply (div_le_iff₀ ht₀).mpr
    nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr ht)]
  have hβ' : β ≤ 4 * η := by
    apply (div_le_iff₀ ht₁).mpr
    nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr ht)]
  have hcost : 0 ≤ 96 * η / 5 - (4 * α + 4 * β) := by linarith only [hα', hβ']
  have hp : pencil U a b W t = pencil U a b W (4 / 3) -
      α • (U * upperProjector * Uᵀ) - β • (B * lowerProjector * Bᵀ) := by
    rw [pencil_terminal_eq]
    change drift U a b W + J0 - (terminalPenalty U +
      ((4 / 3 - t) / t) • (U * upperProjector * Uᵀ) +
      ((4 / 3 - t) / (t - 1)) • (B * lowerProjector * Bᵀ)) = _
    have hη : 4 / 3 - t = η := by dsimp [t]; ring
    rw [hη]
    change drift U a b W + J0 - (terminalPenalty U +
      α • (U * upperProjector * Uᵀ) + β • (B * lowerProjector * Bᵀ)) = _
    abel
  change (pencil U a b W t - (m - 96 * η / 5) • 1).PosSemidef
  rw [hp]
  convert ((h.add (hUT.smul hα)).add (hBL.smul hβ)).add (PosSemidef.one.smul hcost) using 1
  module

end Mhd.RankOneKypRecoveryBounds
