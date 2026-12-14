import Mhd.Frontiers.RankOneKypLowerCertificates
import Mhd.Frontiers.RankOneKypRecoveryBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Module

/-! A same-rotation strict anchor for every feasible finite terminal collision. -/

namespace Mhd.RankOneKypCollisionAnchor

open Matrix RankOneKypTraceGap RankOneKypPerspective
open RankOneKypRecoveryBounds (Mat4)
open scoped MatrixOrder Matrix.Norms.Operator

noncomputable section

private def diff (a b : ℝ) := a ^ 2 - b ^ 2
private def disc (a b : ℝ) := (diff a b) ^ 2 + 2 * (a ^ 2 + b ^ 2) + 1

private theorem disc_pos (a b : ℝ) : 0 < disc a b := by
  unfold disc
  positivity

/-- In the two rotation planes this symmetric matrix is respectively
`+√Δ` and `−√Δ` times the identity. -/
private def K (a b : ℝ) : Mat4 :=
  let d := diff a b
  !![-d - 1, 0, 0, -2 * b; 0, 1 - d, 2 * a, 0; 0, 2 * a, d - 1, 0; -2 * b, 0, 0, d + 1]

private theorem K_symm (a b : ℝ) : (K a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem K_sq (a b : ℝ) : K a b * K a b = disc a b • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, diff, disc, mul_apply, Matrix.smul_apply, smul_eq_mul, one_apply, Fin.ext_iff,
      Fin.sum_univ_four, cons_val_two, cons_val_three] <;> ring

private theorem K_comm (a b : ℝ) : skew a b * K a b = K a b * skew a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, diff, skew, mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three] <;> ring

private theorem rotations_ne_zero {U : Mat4} {a b W : ℝ} (hU : U.IsSymm)
    (hF : (pencil U a b W (4 / 3)).PosSemidef) : a ≠ 0 ∧ b ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, _⟩ := RankOneKypLowerCertificates.diagonals_of_pencil
    (ρ := 1) (r := 1) hU (by norm_num : 1 < (4 / 3 : ℝ)) le_rfl (by simpa using hF)
  simp only [RankOneKypLowerCertificates.ofStorage, RankOneKypLowerCertificates.ReducedPoint.p1,
    RankOneKypLowerCertificates.ReducedPoint.p2, RankOneKypLowerCertificates.ReducedPoint.p3,
    mul_one] at h₁ h₂ h₃
  constructor
  · rintro rfl
    nlinarith only [h₂, sq_nonneg (U 1 3)]
  · rintro rfl
    nlinarith only [h₁, h₂, h₃, sq_nonneg (U 0 2), sq_nonneg (U 1 3), sq_nonneg (U 2 3)]

private theorem physical_form (U : Mat4) (a b W : ℝ) :
    let Q := U - (6 / 5 : ℝ) • 1
    let S := skew a b
    pencil U a b W (4 / 3) = J0 + (2 * W) • (Q * S - S * Q) -
      (15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ) := by
  dsimp only
  change _ = J0 + (2 * W) • _ - RankOneKypRecoveryBounds.terminalPenalty U
  rw [RankOneKypRecoveryBounds.pencil_terminal_eq, RankOneKypRecoveryBounds.drift]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

private theorem trace_commutator {E S : Mat4} (hc : S * E = E * S) (Q : Mat4) :
    (E * (Q * S - S * Q) * E).trace = 0 := by
  have h₁ : E * (Q * S) * E = (E * Q * E) * S := by
    calc E * (Q * S) * E = (E * Q) * (S * E) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]
  have h₂ : E * (S * Q) * E = S * (E * Q * E) := by
    calc E * (S * Q) * E = (E * S) * (Q * E) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, h₁, h₂, trace_mul_comm, sub_self]

private theorem mul_zero_of_trace_sandwich {A E : Mat4} (hA : A.PosSemidef)
    (he : (Eᵀ * A * E).trace = 0) : A * E = 0 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hf : A = Bᵀ * B := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hB
  have hz : ((B * E)ᴴ * (B * E)).trace = 0 := by
    simpa only [hf, conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc]
      using he
  rw [hf, Matrix.mul_assoc, trace_conjTranspose_mul_self_eq_zero_iff.mp hz, Matrix.mul_zero]

private theorem lower_sq : lowerProjector * lowerProjector = lowerProjector := by
  unfold lowerProjector
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num [cons_val_two, cons_val_three]

/-- A nonzero symmetric test commuting with the skew generator must see strictly
positive trace against the constant term of a feasible pencil. -/
private theorem commuting_trace_pos {U E : Mat4} {a b W : ℝ} (hU : U.IsSymm)
    (hb : b ≠ 0) (hF : (pencil U a b W (4 / 3)).PosSemidef)
    (hE : E.IsSymm) (hne : E ≠ 0) (hc : skew a b * E = E * skew a b) :
    0 < (E * J0 * E).trace := by
  let Q := U - (6 / 5 : ℝ) • 1
  let F := pencil U a b W (4 / 3)
  let S := skew a b
  let C := Q * E
  let D := lowerProjector
  have hq : Qᵀ = Q := hU.sub (isSymm_one.smul _)
  have hd : Dᵀ = D := isSymm_diagonal _
  have hs : Eᵀ = E := hE
  have hFform : F = J0 + (2 * W) • (Q * S - S * Q) - (15 / 4 : ℝ) • (Q * D * Q) := by
    have h : F = J0 + (2 * W) • (Q * S - S * Q) - (15 / 4 : ℝ) • (Q * D * Qᵀ) := physical_form U a b W
    rw [hq] at h
    exact h
  have hgram : E * (Q * D * Q) * E = (D * C)ᴴ * (D * C) := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, C, hd, hq, hs,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D, lower_sq]
  have hEF : (E * F * E).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs] using hF.conjTranspose_mul_mul_same E
  have hDC := (posSemidef_conjTranspose_mul_self (D * C)).trace_nonneg
  have htr : (E * F * E).trace = (E * J0 * E).trace - (15 / 4) * ((D * C)ᴴ * (D * C)).trace := by
    rw [hFform, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
      trace_add, trace_smul, trace_smul, trace_commutator hc, hgram]
    simp
  by_contra! hbad
  have hzero : (E * F * E).trace = 0 := by linarith only [htr, hbad, hDC, hEF.trace_nonneg]
  have htest : (E * J0 * E).trace = 0 := by linarith only [htr, hzero, hbad, hDC]
  have hpen : D * C = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by linarith only [htr, hzero, htest])
  -- At zero trace both the pencil and the lower part of Q annihilate the test.
  have hFE : F * E = 0 := mul_zero_of_trace_sandwich hF (by simpa only [hs] using hzero)
  have hC₂ (j : Fin 4) : C 2 j = 0 := by
    simpa [D, lowerProjector, diagonal_mul, cons_val_two] using congrFun (congrFun hpen 2) j
  have hC₃ (j : Fin 4) : C 3 j = 0 := by
    simpa [D, lowerProjector, diagonal_mul, cons_val_three] using congrFun (congrFun hpen 3) j
  have hform : J0 * E + (2 * W) • (C * S - S * C) = 0 := by
    rw [hFform, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul]
      at hFE
    have h₁ : Q * S * E = C * S := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc]
    have h₂ : Q * D * Q * E = Q * (D * C) := by simp only [C, Matrix.mul_assoc]
    have h₃ : S * Q * E = S * C := Matrix.mul_assoc _ _ _
    rw [h₁, h₂, h₃, hpen, Matrix.mul_zero, smul_zero, sub_zero] at hFE
    exact hFE
  -- The last generator row is supported on coordinate 2.
  have hE₃ (j : Fin 4) : E 3 j = 0 := by
    have h := congrFun (congrFun hform 3) j
    change (J0 * E) 3 j + 2 * W * ((C * S) 3 j - (S * C) 3 j) = 0 at h
    rw [show (J0 * E) 3 j = 7 / 5 * E 3 j by simp [J0, diagonal_mul, cons_val_three]] at h
    simp [S, skew, mul_apply, Fin.sum_univ_four,
      cons_val_two, cons_val_three, hC₂, hC₃] at h
    linarith only [h]
  have hE₂ (j : Fin 4) : E 2 j = 0 := by
    have h := congrFun (congrFun hc 3) j
    simp [skew, mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three, hE₃] at h
    exact h.resolve_left hb
  have hJE : J0 * E = -E := by
    ext i j
    fin_cases i <;> norm_num [J0, diagonal_mul, cons_val_two, cons_val_three]
    · change 7 / 5 * E 2 j = - E 2 j
      rw [hE₂]; norm_num
    · change 7 / 5 * E 3 j = - E 3 j
      rw [hE₃]; norm_num
  have hn : ((Eᴴ) * E).trace = 0 := by
    rw [Matrix.mul_assoc, hJE, Matrix.mul_neg, trace_neg, neg_eq_zero] at htest
    simpa only [conjTranspose_eq_transpose_of_trivial, hs] using htest
  exact hne (trace_conjTranspose_mul_self_eq_zero_iff.mp hn)

private theorem spectral_test {U : Mat4} {a b W s : ℝ} (hU : U.IsSymm) (hb : b ≠ 0)
    (hF : (pencil U a b W (4 / 3)).PosSemidef) (hs : s ^ 2 = disc a b) :
    0 < s * (s + 6 * diff a b) := by
  let E : Mat4 := s • 1 + K a b
  have hsym : E.IsSymm := (isSymm_one.smul s).add (K_symm a b)
  have hne : E ≠ 0 := by
    intro hz
    have h := congrFun (congrFun hz 0) 3
    norm_num [E, K, one_apply, Fin.ext_iff, cons_val_three] at h
    exact hb h
  have hc : skew a b * E = E * skew a b := by
    simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, K_comm]
  have hE₂ : E * E = (2 * s) • E := by
    simp only [E, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, K_sq, ← hs]
    module
  have hJ := RankOneKypRecoveryBounds.trace_J0
  have hK : (K a b * J0).trace = 24 / 5 * diff a b := by
    rw [trace_mul_comm]
    simp only [J0, trace, Fin.sum_univ_four]
    norm_num [K, cons_val_two, cons_val_three]
    ring
  have ht := commuting_trace_pos hU hb hF hsym hne hc
  rw [trace_mul_cycle, hE₂, Matrix.smul_mul, trace_smul] at ht
  simp only [E, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
    smul_eq_mul, hJ, hK] at ht
  linarith only [ht]

/-- The two real rotation planes of a feasible collision give the strict polynomial
rotation inequality. Both signs of each physical rotation are allowed. -/
theorem strict_rotation_gap {U : Mat4} {a b W : ℝ} (hU : U.IsSymm)
    (hF : (pencil U a b W (4 / 3)).PosSemidef) :
    35 * (a ^ 2 - b ^ 2) ^ 2 < 2 * (a ^ 2 + b ^ 2) + 1 := by
  let s := Real.sqrt (disc a b)
  have hs : 0 < s := Real.sqrt_pos.mpr (disc_pos a b)
  have hs₂ : s ^ 2 = disc a b := Real.sq_sqrt (disc_pos a b).le
  have hb := (rotations_ne_zero hU hF).2
  have hp := spectral_test hU hb hF hs₂
  have hm := spectral_test hU hb hF (show (-s) ^ 2 = disc a b by rwa [neg_sq])
  have hp' : 0 < s + 6 * diff a b := pos_of_mul_pos_right hp hs.le
  have hm' : 0 < s - 6 * diff a b := pos_of_mul_pos_right
    (show 0 < s * (s - 6 * diff a b) by linarith only [hm]) hs.le
  have hx := mul_pos hp' hm'
  dsimp only [disc, diff] at hs₂ hx
  nlinarith only [hs₂, hx]

/-- Rational solution of the commutator equation for the positive linear anchor. -/
private def anchorP (a b : ℝ) : Mat4 :=
  let D := disc a b
  let x := 3 * (3 * a ^ 2 + b ^ 2 + 1) / (10 * a * D)
  let z := 3 * (2 * a ^ 2 + 2 * b ^ 2 + 1) / (5 * D)
  let w := 3 * (8 * a ^ 2 * b ^ 2 - a ^ 2 - b ^ 2 - 1) / (10 * a * b * D)
  let y := -3 * (a ^ 2 + 3 * b ^ 2 + 1) / (10 * b * D)
  !![0, x, z, 0; x, 0, 0, w; z, 0, 0, y; 0, w, y, 0]

private theorem anchorP_symm (a b : ℝ) : (anchorP a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def linearAnchor (a b : ℝ) : Mat4 :=
  (1 / 5 : ℝ) • 1 + (6 * diff a b / (5 * disc a b)) • K a b

private theorem anchor_identity {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    J0 + (2 : ℝ) • (anchorP a b * skew a b - skew a b * anchorP a b) =
      linearAnchor a b := by
  have hD := (disc_pos a b).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [linearAnchor, K, anchorP, J0, skew, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, mul_apply, Fin.sum_univ_four, diagonal_apply,
      one_apply, Fin.ext_iff, cons_val_two, cons_val_three] <;>
    field_simp [ha, hb, hD] <;> dsimp only [disc, diff] <;> ring

private def eta (a b : ℝ) : ℝ := (disc a b - 36 * (diff a b) ^ 2) / (10 * disc a b)

private theorem eta_le (a b : ℝ) : eta a b ≤ 1 / 10 := by
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 10) (disc_pos a b))).mpr
  nlinarith only [sq_nonneg (diff a b)]

/-- The slack is the Gram square of `I + (6d/Δ)K`, divided by ten. -/
private theorem linearAnchor_margin (a b : ℝ) :
    (linearAnchor a b - eta a b • 1).PosSemidef := by
  let D := disc a b
  let d := diff a b
  let V : Mat4 := 1 + (6 * d / D) • K a b
  have hV : Vᵀ = V := isSymm_one.add ((K_symm a b).smul _)
  have hg := (posSemidef_conjTranspose_mul_self V).smul (show 0 ≤ (1 / 10 : ℝ) by norm_num)
  rw [conjTranspose_eq_transpose_of_trivial, hV] at hg
  convert hg using 1
  simp only [V, d, D, linearAnchor, eta, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, K_sq]
  match_scalars <;> field_simp [(disc_pos a b).ne'] <;> ring

/-- A symmetric matrix is bounded above by its maximum absolute row sum times the identity. -/
private theorem norm_bound (A : Mat4) (hs : A.IsSymm) :
    (‖A‖ • (1 : Mat4) - A).PosSemidef := by
  apply Matrix.le_iff.mp
  rw [← Algebra.algebraMap_eq_smul_one]
  exact le_algebraMap_of_spectrum_le (fun r hr =>
    (Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr))
    (isHermitian_iff_isSymm.mpr hs).isSelfAdjoint

/-- Every feasible finite collision admits a strict anchor with the same rotations
and a larger frequency. The margins apply to the physical storage and pencil. -/
theorem exists_strict_collision_anchor {U : Mat4} {a b W₀ : ℝ} (hU : U.IsSymm) (hW₀ : 0 < W₀)
    (hF : (pencil U a b W₀ (4 / 3)).PosSemidef) :
    ∃ U₁ : Mat4, ∃ W₁ η : ℝ, W₀ < W₁ ∧ 0 < η ∧ η ≤ 1 / 10 ∧ U₁.IsSymm ∧
      (U₁ - (1 / 2 : ℝ) • 1 - (1 / 5 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - U₁ - (3 / 10 : ℝ) • 1).PosDef ∧
      (pencil U₁ a b W₁ (4 / 3) - (η / 2) • 1).PosSemidef := by
  obtain ⟨ha, hb⟩ := rotations_ne_zero hU hF
  let P := anchorP a b
  let N := P * lowerProjector * Pᵀ
  let e := eta a b
  have he : 0 < e := by
    apply div_pos _ (mul_pos (by norm_num) (disc_pos a b))
    dsimp only [disc, diff]
    linarith only [strict_rotation_gap hU hF]
  have hP : P.IsSymm := anchorP_symm a b
  have hproj : ‖lowerProjector‖ ≤ 1 := by
    rw [lowerProjector, linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  have hn : ‖N‖ ≤ ‖P‖ ^ 2 := by
    calc
      ‖N‖ ≤ ‖P * lowerProjector‖ * ‖Pᵀ‖ := norm_mul_le _ _
      _ ≤ (‖P‖ * ‖lowerProjector‖) * ‖P‖ := by
        rw [show Pᵀ = P from hP]
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖P‖ * 1) * ‖P‖ := by gcongr
      _ = _ := by ring
  let q := W₀ ^ 2 + 1 + 4 * ‖P‖ ^ 2 + (15 / 2) * ‖P‖ ^ 2 / e
  let W := Real.sqrt q
  let U₁ : Mat4 := (6 / 5 : ℝ) • 1 + W⁻¹ • P
  have hq : 0 < q := by dsimp [q]; positivity
  have hW : 0 < W := Real.sqrt_pos.mpr hq
  have hW₂ : W ^ 2 = q := Real.sq_sqrt hq.le
  have hq₀ : W₀ < W := by
    apply (Real.lt_sqrt hW₀.le).mpr
    dsimp only [q]
    nlinarith only [sq_nonneg ‖P‖, show 0 ≤ (15 / 2 : ℝ) * ‖P‖ ^ 2 / e by positivity]
  have hqP : 2 * ‖P‖ < W := by
    apply Real.lt_sqrt_of_sq_lt
    dsimp only [q]
    nlinarith only [sq_nonneg W₀, show 0 ≤ (15 / 2 : ℝ) * ‖P‖ ^ 2 / e by positivity]
  have hsmall : 0 < 1 / 2 - W⁻¹ * ‖P‖ := by
    rw [sub_pos, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hW]
    linarith only [hqP]
  have hI : (1 : Mat4).PosDef := PosDef.one
  have hU₁ : U₁.IsSymm := (isSymm_one.smul _).add (hP.smul _)
  refine ⟨U₁, W, e, hq₀, he, eta_le a b, hU₁, ?_, ?_, ?_⟩
  · have hl : (‖P‖ • (1 : Mat4) + P).PosSemidef := by
      simpa only [norm_neg, sub_neg_eq_add] using norm_bound (-P) hP.neg
    convert PosDef.posSemidef_add (hl.smul (inv_nonneg.mpr hW.le)) (hI.smul hsmall) using 1
    dsimp only [U₁]
    module
  · convert PosDef.posSemidef_add ((norm_bound P hP).smul (inv_nonneg.mpr hW.le))
      (hI.smul hsmall) using 1
    dsimp only [U₁]
    module
  · have hN : N.PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        lowerProjector_posSemidef.mul_mul_conjTranspose_same P
    let c := (15 / 4 : ℝ) / q
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hqn : (15 / 2) * ‖N‖ / e ≤ q := by
      calc
        _ ≤ (15 / 2) * ‖P‖ ^ 2 / e := by gcongr
        _ ≤ q := by dsimp only [q]; nlinarith only [sq_nonneg W₀, sq_nonneg ‖P‖]
    have hcn : 0 ≤ e / 2 - c * ‖N‖ := by
      rw [div_le_iff₀ he] at hqn
      rw [sub_nonneg, show c * ‖N‖ = ((15 / 4) * ‖N‖) / q by dsimp [c]; ring,
        div_le_iff₀ hq]
      linarith only [hqn]
    have hpen := ((norm_bound N (isHermitian_iff_isSymm.mp hN.isHermitian)).smul hc).add
      (hI.posSemidef.smul hcn)
    have hlinear : (linearAnchor a b - c • N - (e / 2) • 1).PosSemidef := by
      convert (linearAnchor_margin a b).add hpen using 1
      dsimp only [e]
      module
    have hY : W • (U₁ - (6 / 5 : ℝ) • 1) = P := by
      dsimp only [U₁]
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hW.ne', one_smul]
    have ht := terminalPencil_eq_pencil_at_four_thirds U₁ a b 1 hW.ne'
    rw [hY, one_mul, hW₂] at ht
    rw [← ht]
    have hi : terminalPencil P a b 1 q = linearAnchor a b - c • N := by
      simp only [terminalPencil, mul_one, P, anchor_identity ha hb, quadraticPerspective,
        c, N, smul_smul, div_eq_mul_inv]
    rw [hi]
    exact hlinear

/-- Closed-margin form of the strict anchor, for perspective interpolation. -/
theorem exists_collision_anchor {U : Mat4} {a b W₀ : ℝ} (hU : U.IsSymm) (hW₀ : 0 < W₀)
    (hF : (pencil U a b W₀ (4 / 3)).PosSemidef) :
    ∃ U₁ : Mat4, ∃ W₁ η : ℝ, W₀ ≤ W₁ ∧ 0 < η ∧ η ≤ 1 / 10 ∧ U₁.IsSymm ∧
      (U₁ - (1 / 2 : ℝ) • 1 - (1 / 5 : ℝ) • 1).PosSemidef ∧
      ((2 : ℝ) • 1 - U₁ - (3 / 10 : ℝ) • 1).PosSemidef ∧
      (pencil U₁ a b W₁ (4 / 3) - (η / 2) • 1).PosSemidef := by
  obtain ⟨U₁, W₁, e, hW, he, he', hs, hl, hu, hf⟩ := exists_strict_collision_anchor hU hW₀ hF
  exact ⟨U₁, W₁, e, hW.le, he, he', hs, hl.posSemidef, hu.posSemidef, hf⟩

end
end Mhd.RankOneKypCollisionAnchor
