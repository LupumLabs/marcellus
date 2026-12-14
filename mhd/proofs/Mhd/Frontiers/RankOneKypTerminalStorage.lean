import Mhd.Frontiers.RankOneKypPerspective
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Storage bounds under perspective interpolation on the terminal rank-one KYP face. -/

namespace Mhd.RankOneKypTerminalStorage

open Matrix

/-- The positive frequency associated to the affine interpolation of `W₀²` and `W₁²`. -/
noncomputable def interpolatedFrequency (W₀ W₁ ε : ℝ) : ℝ :=
  Real.sqrt ((1 - ε) * W₀ ^ 2 + ε * W₁ ^ 2)

/-- The recovered storage uses nonnegative weights on the two endpoint matrices and
the center. The anchor receives at least its weight in perspective coordinates. -/
theorem interpolationWeights_nonneg {W₀ W₁ ε : ℝ}
    (hW₀ : 0 < W₀) (hW₁₀ : W₀ ≤ W₁) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let W := interpolatedFrequency W₀ W₁ ε
    let k₀ := (1 - ε) * W₀ / W
    let k₁ := ε * W₁ / W
    let k₂ := 1 - k₀ - k₁
    0 < W ∧ 0 ≤ k₀ ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ ε ≤ k₁ := by
  dsimp only
  let q := (1 - ε) * W₀ ^ 2 + ε * W₁ ^ 2
  let W := interpolatedFrequency W₀ W₁ ε
  have hw : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hW₁ : 0 < W₁ := hW₀.trans_le hW₁₀
  have hsq : W₀ ^ 2 ≤ W₁ ^ 2 := (sq_le_sq₀ hW₀.le hW₁.le).mpr hW₁₀
  have hq₀ : W₀ ^ 2 ≤ q := by
    dsimp [q]
    nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr hsq)]
  have hq₁ : q ≤ W₁ ^ 2 := by
    dsimp [q]
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr hsq)]
  have hW : 0 < W := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hW₀) hq₀)
  have hWA : (1 - ε) * W₀ + ε * W₁ ≤ W := by
    have hv : 0 ≤ ε * (1 - ε) * (W₁ - W₀) ^ 2 := by positivity
    apply Real.le_sqrt_of_sq_le
    change ((1 - ε) * W₀ + ε * W₁) ^ 2 ≤ q
    dsimp [q]
    nlinarith only [hv]
  have hW1 : W ≤ W₁ := (Real.sqrt_le_left hW₁.le).mpr hq₁
  have hsum : (1 - ε) * W₀ / W + ε * W₁ / W ≤ 1 := by
    rw [← add_div, div_le_iff₀ hW, one_mul]
    exact hWA
  exact ⟨hW, div_nonneg (mul_nonneg hw hW₀.le) hW.le, div_nonneg (mul_nonneg hε₀ hW₁.le) hW.le,
    by simpa only [sub_sub] using sub_nonneg.mpr hsum,
    (le_div_iff₀ hW).mpr (mul_le_mul_of_nonneg_left hW1 hε₀)⟩

variable {n : Type*} [DecidableEq n]

/-- The physical storage reconstructed from the interpolated perspective variables. -/
noncomputable def interpolatedStorage (U₀ U₁ : Matrix n n ℝ) (W₀ W₁ ε : ℝ) : Matrix n n ℝ :=
  (6 / 5 : ℝ) • 1 + (interpolatedFrequency W₀ W₁ ε)⁻¹ •
    ((1 - ε) • (W₀ • (U₀ - (6 / 5 : ℝ) • 1)) + ε • (W₁ • (U₁ - (6 / 5 : ℝ) • 1)))

theorem interpolatedStorage_eq_weighted (U₀ U₁ : Matrix n n ℝ) (W₀ W₁ ε : ℝ) :
    let W := interpolatedFrequency W₀ W₁ ε
    let k₀ := (1 - ε) * W₀ / W
    let k₁ := ε * W₁ / W
    let k₂ := 1 - k₀ - k₁
    interpolatedStorage U₀ U₁ W₀ W₁ ε =
      k₀ • U₀ + k₁ • U₁ + k₂ • ((6 / 5 : ℝ) • 1) := by
  dsimp only [interpolatedStorage]
  simp only [div_eq_mul_inv]
  module

/-- A storage-feasible point mixed toward an anchor inherits at least `ε` times
each certified anchor margin in the original physical interval `[I/2, 2I]`. -/
theorem interpolatedStorage_margin [Fintype n] (U₀ U₁ : Matrix n n ℝ)
    {W₀ W₁ ε μL μU : ℝ} (hW₀ : 0 < W₀) (hW₁₀ : W₀ ≤ W₁)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hμL : 0 ≤ μL) (hμU : 0 ≤ μU)
    (hl₀ : (U₀ - (1 / 2 : ℝ) • 1).PosSemidef) (hu₀ : ((2 : ℝ) • 1 - U₀).PosSemidef)
    (hl₁ : (U₁ - (1 / 2 : ℝ) • 1 - μL • 1).PosSemidef)
    (hu₁ : ((2 : ℝ) • 1 - U₁ - μU • 1).PosSemidef) :
    let U := interpolatedStorage U₀ U₁ W₀ W₁ ε
    (U - (1 / 2 : ℝ) • 1 - (ε * μL) • 1).PosSemidef ∧
      ((2 : ℝ) • 1 - U - (ε * μU) • 1).PosSemidef := by
  let W := interpolatedFrequency W₀ W₁ ε
  let k₀ := (1 - ε) * W₀ / W
  let k₁ := ε * W₁ / W
  let k₂ := 1 - k₀ - k₁
  obtain ⟨_, hk₀, hk₁, hk₂, hεk₁⟩ := interpolationWeights_nonneg hW₀ hW₁₀ hε₀ hε₁
  have hg : 0 ≤ k₁ - ε := sub_nonneg.mpr hεk₁
  have hI : (1 : Matrix n n ℝ).PosSemidef := PosSemidef.one
  dsimp only
  rw [interpolatedStorage_eq_weighted]
  change (k₀ • U₀ + k₁ • U₁ + k₂ • ((6 / 5 : ℝ) • 1) - (1 / 2 : ℝ) • 1 -
      (ε * μL) • 1).PosSemidef ∧
    ((2 : ℝ) • 1 - (k₀ • U₀ + k₁ • U₁ + k₂ • ((6 / 5 : ℝ) • 1)) - (ε * μU) • 1).PosSemidef
  have hl := hI.smul (show 0 ≤ k₂ * (7 / 10) + (k₁ - ε) * μL by positivity)
  have hu := hI.smul (show 0 ≤ k₂ * (4 / 5) + (k₁ - ε) * μU by positivity)
  constructor
  · convert ((hl₀.smul hk₀).add (hl₁.smul hk₁)).add hl using 1
    dsimp only [k₂, k₀, k₁]
    module
  · convert ((hu₀.smul hk₀).add (hu₁.smul hk₁)).add hu using 1
    dsimp only [k₂, k₀, k₁]
    module

/-- The affine two-by-two lift of the scalar storage constraint. -/
def storageScalarLift (q h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![q, h; h, 1]

theorem storageScalarLift_posSemidef_iff (q h : ℝ) :
    (storageScalarLift q h).PosSemidef ↔ h ^ 2 ≤ q := by
  have hs : (storageScalarLift q h).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hform (x : Fin 2 → ℝ) :
      star x ⬝ᵥ (storageScalarLift q h *ᵥ x) = (q - h ^ 2) * (x 0) ^ 2 + (h * x 0 + x 1) ^ 2 := by
    simp [storageScalarLift, dotProduct, mulVec, Fin.sum_univ_two, star_trivial]
    ring
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, hs, true_and, hform]
  constructor
  · intro hpos
    have hh := hpos ![1, -h]
    simpa using hh
  · intro hq x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg _)) (sq_nonneg _)

/-- At positive `q`, the storage LMIs are equivalent to the physical storage interval
of `6I/5 + Y/√q`. The reverse direction can choose `h = √q`. -/
theorem exists_storageLift_iff_physical [Fintype n] (Y : Matrix n n ℝ) {q : ℝ} (hq : 0 < q) :
    (∃ h : ℝ, (storageScalarLift q h).PosSemidef ∧
      (Y + ((7 / 10 : ℝ) * h) • 1).PosSemidef ∧ (((4 / 5 : ℝ) * h) • 1 - Y).PosSemidef) ↔
    let U := (6 / 5 : ℝ) • 1 + (Real.sqrt q)⁻¹ • Y
    (U - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((2 : ℝ) • 1 - U).PosSemidef := by
  let W := Real.sqrt q
  let U := (6 / 5 : ℝ) • 1 + W⁻¹ • Y
  have hW : 0 < W := Real.sqrt_pos.mpr hq
  have hI : (1 : Matrix n n ℝ).PosSemidef := PosSemidef.one
  have hL : W⁻¹ • (Y + ((7 / 10 : ℝ) * W) • 1) = U - (1 / 2 : ℝ) • 1 := by
    dsimp only [U]
    match_scalars <;> field_simp [hW.ne']
    norm_num
  have hU : W⁻¹ • (((4 / 5 : ℝ) * W) • 1 - Y) = (2 : ℝ) • 1 - U := by
    dsimp only [U]
    match_scalars <;> field_simp [hW.ne']
    norm_num
  change _ ↔ (U - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((2 : ℝ) • 1 - U).PosSemidef
  rw [← hL, ← hU]
  constructor
  · rintro ⟨h, hs, hl, hu⟩
    have hm : 0 ≤ W - h := sub_nonneg.mpr
      (Real.le_sqrt_of_sq_le ((storageScalarLift_posSemidef_iff q h).mp hs))
    constructor
    · apply PosSemidef.smul _ (inv_nonneg.mpr hW.le)
      convert hl.add (hI.smul (show 0 ≤ (7 / 10 : ℝ) * (W - h) by positivity)) using 1
      module
    · apply PosSemidef.smul _ (inv_nonneg.mpr hW.le)
      convert hu.add (hI.smul (show 0 ≤ (4 / 5 : ℝ) * (W - h) by positivity)) using 1
      module
  · rintro ⟨hl, hu⟩
    refine ⟨W, (storageScalarLift_posSemidef_iff q W).mpr (Real.sq_sqrt hq.le).le, ?_, ?_⟩
    · simpa only [smul_smul, mul_inv_cancel₀ hW.ne', one_smul] using hl.smul hW.le
    · simpa only [smul_smul, mul_inv_cancel₀ hW.ne', one_smul] using hu.smul hW.le

section ExactLift

open RankOneKypPerspective
open scoped MatrixOrder

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Joint feasibility of the storage LMIs and one endpoint LMI forces positive `q`. -/
theorem terminalLift_q_pos_of_storage {Y : Mat4} {a b r q h : ℝ}
    (he : (terminalLift Y a b r q).PosSemidef) (hs : (storageScalarLift q h).PosSemidef)
    (hl : (Y + ((7 / 10 : ℝ) * h) • 1).PosSemidef)
    (hu : (((4 / 5 : ℝ) * h) • 1 - Y).PosSemidef) : 0 < q := by
  have hsq := (storageScalarLift_posSemidef_iff q h).mp hs
  by_contra! hq
  have hh : h = 0 := by
    by_contra hne
    exact (not_le_of_gt (sq_pos_of_ne_zero hne)) (hsq.trans hq)
  have hY : Y = 0 := by
    apply le_antisymm
    · exact Matrix.le_iff.mpr (by simpa [hh] using hu)
    · exact Matrix.nonneg_iff_posSemidef.mpr (by simpa [hh] using hl)
  have hj := he.diag_nonneg (i := Sum.inl (0 : Fin 4))
  norm_num [hY, terminalLift, J0] at hj

/-- The two affine endpoint LMIs and the three storage LMIs describe the inclusive
physical terminal constraints under the reconstruction `W = √q`, `V = ρW`,
`U = 6I/5 + Y/W`. -/
theorem terminalLift_feasible_iff_physical (Y : Mat4) (a b ρ q : ℝ) :
    ((terminalLift Y a b 1 q).PosSemidef ∧ (terminalLift Y a b ρ q).PosSemidef ∧
      ∃ h : ℝ, (storageScalarLift q h).PosSemidef ∧
        (Y + ((7 / 10 : ℝ) * h) • 1).PosSemidef ∧ (((4 / 5 : ℝ) * h) • 1 - Y).PosSemidef) ↔
    let W := Real.sqrt q
    let U := (6 / 5 : ℝ) • 1 + W⁻¹ • Y
    0 < q ∧ (U - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((2 : ℝ) • 1 - U).PosSemidef ∧
      (RankOneKypTraceGap.pencil U a b W (4 / 3)).PosSemidef ∧
      (RankOneKypTraceGap.pencil U a b (ρ * W) (4 / 3)).PosSemidef := by
  let W := Real.sqrt q
  let U := (6 / 5 : ℝ) • 1 + W⁻¹ • Y
  change _ ↔ 0 < q ∧ (U - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((2 : ℝ) • 1 - U).PosSemidef ∧
    (RankOneKypTraceGap.pencil U a b W (4 / 3)).PosSemidef ∧
    (RankOneKypTraceGap.pencil U a b (ρ * W) (4 / 3)).PosSemidef
  have he (hq : 0 < q) (r : ℝ) : (terminalLift Y a b r q).PosSemidef ↔
      (RankOneKypTraceGap.pencil U a b (r * W) (4 / 3)).PosSemidef := by
    have hW : 0 < W := Real.sqrt_pos.mpr hq
    have hY : W • (U - (6 / 5 : ℝ) • 1) = Y := by
      dsimp only [U]
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hW.ne', one_smul]
    have h := terminalPencil_eq_pencil_at_four_thirds U a b r hW.ne'
    rw [hY, Real.sq_sqrt hq.le] at h
    rw [terminalLift_posSemidef_iff Y a b r hq, h]
  constructor
  · rintro ⟨h₁, hρ, hS⟩
    have hq : 0 < q := by
      obtain ⟨_, hs, hl, hu⟩ := hS
      exact terminalLift_q_pos_of_storage h₁ hs hl hu
    obtain ⟨hl, hu⟩ := (exists_storageLift_iff_physical Y hq).mp hS
    exact ⟨hq, hl, hu, by simpa only [one_mul] using (he hq 1).mp h₁, (he hq ρ).mp hρ⟩
  · rintro ⟨hq, hl, hu, h₁, hρ⟩
    exact ⟨(he hq 1).mpr (by simpa only [one_mul] using h₁), (he hq ρ).mpr hρ,
      (exists_storageLift_iff_physical Y hq).mpr ⟨hl, hu⟩⟩

end ExactLift

end Mhd.RankOneKypTerminalStorage
