import Max.Whitney.ProjectedCurlRankMinor
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Projected denominator bounds for cleared curl-work stationarity

Homogeneous stationarity gives zero work and zero curl energy. Positivity on
attained curls then gives zero canonical curl, supplying the projection kernel
condition of the rank-minor theorem.
-/

namespace Max.StationaryCurlDenominator

open Matrix
open ProjectedCurlRankMinor (Clears rationalMatrix)
open scoped Matrix

set_option autoImplicit false

noncomputable section

variable {I J K R : Type*}

/-- The physical metric is positive on every nonzero attained curl. -/
def PositiveOnAttainedCurls [Fintype I] [Fintype J] (C : Matrix I J ℤ) (M : Matrix I I ℚ) : Prop :=
  ∀ x : J → ℚ,
    let c := rationalMatrix C *ᵥ x
    c ≠ 0 → 0 < c ⬝ᵥ (M *ᵥ c)

/-- The unscaled curl-work stationarity equations, with primal then multiplier columns. -/
def stationarityMatrix [Fintype I] (C : Matrix I J ℤ) (M : Matrix I I ℚ) (T : Matrix K J ℚ) :
    Matrix (J ⊕ K) (J ⊕ K) ℚ :=
  let Cq := rationalMatrix C
  fromBlocks (Cqᵀ * M * Cq) (-Tᵀ) T 0

/-- Read the integral canonical curl from the primal coordinates. -/
def curlProjection (C : Matrix I J ℤ) : Matrix I (J ⊕ K) ℤ := fromCols C 0

theorem curlProjection_mulVec [Fintype J] [Fintype K] (C : Matrix I J ℤ) (z : J ⊕ K → ℚ) :
    rationalMatrix (curlProjection C) *ᵥ z = rationalMatrix C *ᵥ (z ∘ Sum.inl) := by
  simp only [curlProjection, rationalMatrix, fromCols_map,
    Matrix.map_zero _ ((Int.castRingHom ℚ).map_zero), fromCols_mulVec, zero_mulVec, add_zero]

private theorem curl_zero_of_homogeneous_stationarity [Fintype I] [Fintype J] [Fintype K]
    (C : Matrix I J ℤ) (M : Matrix I I ℚ) (T : Matrix K J ℚ)
    (positive : PositiveOnAttainedCurls C M) {z : J ⊕ K → ℚ}
    (homogeneous : stationarityMatrix C M T *ᵥ z = 0) :
    rationalMatrix C *ᵥ (z ∘ Sum.inl) = 0 := by
  let Cq := rationalMatrix C
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  change fromBlocks (Cqᵀ * M * Cq) (-Tᵀ) T 0 *ᵥ z = 0 at homogeneous
  rw [fromBlocks_mulVec] at homogeneous
  have work : T *ᵥ x = 0 := by
    funext i
    simpa only [Sum.elim_inr, zero_mulVec, add_zero, x, Pi.zero_apply] using
      congrFun homogeneous (Sum.inr i)
  have equilibrium : (Cqᵀ * M * Cq) *ᵥ x = Tᵀ *ᵥ y := by
    apply sub_eq_zero.mp
    funext i
    simpa only [Sum.elim_inl, neg_mulVec, sub_eq_add_neg, x, y, Pi.zero_apply] using
      congrFun homogeneous (Sum.inl i)
  have energy : (Cq *ᵥ x) ⬝ᵥ (M *ᵥ (Cq *ᵥ x)) = 0 := by
    calc
      (Cq *ᵥ x) ⬝ᵥ (M *ᵥ (Cq *ᵥ x)) = x ⬝ᵥ ((Cqᵀ * M * Cq) *ᵥ x) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Cqᵀ, vecMul_transpose]
      _ = x ⬝ᵥ (Tᵀ *ᵥ y) := congrArg (fun v => x ⬝ᵥ v) equilibrium
      _ = 0 := by rw [dotProduct_mulVec, vecMul_transpose, work, zero_dotProduct]
  by_contra nonzero
  exact (ne_of_gt (positive x nonzero)) energy

/-- Exact nonzero row clearing preserves the homogeneous equations, whose
canonical curl vanishes by physical positivity. -/
theorem cleared_stationarity_kernel_le_curl_kernel [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq (J ⊕ K)] (C : Matrix I J ℤ) (M : Matrix I I ℚ) (T : Matrix K J ℚ)
    (positive : PositiveOnAttainedCurls C M) (B : Matrix (J ⊕ K) (J ⊕ K) ℤ)
    (rowScales : J ⊕ K → ℚ)
    (rowBinding : rationalMatrix B = diagonal rowScales * stationarityMatrix C M T)
    (nonzero : ∀ i, rowScales i ≠ 0) :
    LinearMap.ker (rationalMatrix B).mulVecLin ≤
      LinearMap.ker (rationalMatrix (curlProjection C)).mulVecLin := by
  intro z kernel
  change rationalMatrix B *ᵥ z = 0 at kernel
  rw [rowBinding, ← mulVec_mulVec] at kernel
  have homogeneous : stationarityMatrix C M T *ᵥ z = 0 := by
    funext i
    have scaled := congrFun kernel i
    rw [mulVec_diagonal] at scaled
    exact (mul_eq_zero.mp scaled).resolve_left (nonzero i)
  change rationalMatrix (curlProjection C) *ᵥ z = 0
  rw [curlProjection_mulVec]
  exact curl_zero_of_homogeneous_stationarity C M T positive homogeneous

/-- A full-rank integer minor bounds the common denominator of the canonical
curl of any stationary solution. The work load is cleared by the same row scales. -/
theorem stationary_curl_denominator_dvd [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    [DecidableEq (J ⊕ K)] [DecidableEq R]
    (C : Matrix I J ℤ) (M : Matrix I I ℚ) (T : Matrix K J ℚ)
    (positive : PositiveOnAttainedCurls C M) (B : Matrix (J ⊕ K) (J ⊕ K) ℤ)
    (rowScales : J ⊕ K → ℚ)
    (rowBinding : rationalMatrix B = diagonal rowScales * stationarityMatrix C M T)
    (nonzero : ∀ i, rowScales i ≠ 0) (rows cols : R ↪ J ⊕ K)
    (hdet : (B.submatrix rows cols).det ≠ 0) (rankBound : (rationalMatrix B).rank ≤ Fintype.card R)
    (b : K → ℚ) (δ : ℕ) (hδ : 0 < δ)
    (clearLoad : Clears δ (diagonal rowScales *ᵥ Sum.elim 0 b)) {z : J ⊕ K → ℚ}
    (stationary : stationarityMatrix C M T *ᵥ z = Sum.elim (0 : J → ℚ) b) :
    Finset.univ.lcm (fun i => ((rationalMatrix C *ᵥ (z ∘ Sum.inl)) i).den) ∣
      δ * (B.submatrix rows cols).det.natAbs := by
  have solve : rationalMatrix B *ᵥ z = diagonal rowScales *ᵥ Sum.elim 0 b := by
    rw [rowBinding, ← mulVec_mulVec, stationary]
  have bound := ProjectedCurlRankMinor.projected_rank_minor B (curlProjection C)
    (diagonal rowScales *ᵥ Sum.elim 0 b) rows cols δ hδ clearLoad hdet rankBound ⟨z, solve⟩
    (cleared_stationarity_kernel_le_curl_kernel C M T positive B rowScales rowBinding nonzero)
  simpa only [curlProjection_mulVec] using bound.lcm_dvd solve

end

end Max.StationaryCurlDenominator

/-- info: 'Max.StationaryCurlDenominator.cleared_stationarity_kernel_le_curl_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.StationaryCurlDenominator.cleared_stationarity_kernel_le_curl_kernel

/-- info: 'Max.StationaryCurlDenominator.stationary_curl_denominator_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.StationaryCurlDenominator.stationary_curl_denominator_dvd
