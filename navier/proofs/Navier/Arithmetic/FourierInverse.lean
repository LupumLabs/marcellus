import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# finite Fourier inverse replay

`P` contains the signed fixed-point inverse entries and `H` contains the cleared
entries of the ambient Fourier block. The integer replay bounds use `Q = 2^30`,
`D = 259200`, and `W = 360` from the cutoff-two, signed 32-bit profile.

The exact dense scan supplies all row and column bounds.
-/

namespace Navier.FiniteFourierInverseReplay

open scoped BigOperators

set_option autoImplicit false

/-- Fixed-point inverse denominator. -/
def Q : ℕ := 2 ^ 30

/-- Fourier matrix denominator. -/
def D : ℕ := 259200

/-- Common multiple used to clear the Fourier column weights. -/
def W : ℕ := 360

private theorem q_pos : 0 < Q := by decide
private theorem d_pos : 0 < D := by decide
private theorem w_pos : 0 < W := by decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The left residual before weighting and division by `Q * D`. -/
def residual (P H : Matrix ι ι ℤ) (i j : ι) : ℤ :=
  (Q : ℤ) * (D : ℤ) * (if i = j then 1 else 0) - ∑ k, P i k * H k j

/-- Entry magnitudes of the weighted residual, with denominator `Q * D * W`. -/
def residualEntry (P H : Matrix ι ι ℤ) (w : ι → ℕ) (i j : ι) : ℕ :=
  (residual P H i j).natAbs * w i * (W / w j)

/-- Entry magnitudes of the inverse map into the weighted coordinates, with denominator `Q`. -/
def inverseEntry (P : Matrix ι ι ℤ) (w : ι → ℕ) (i j : ι) : ℕ :=
  (P i j).natAbs * w i

structure Bounds where
  eRow : ℕ
  eCol : ℕ
  aRow : ℕ
  aCol : ℕ
  deriving Repr, DecidableEq

abbrev Bounds.residualPass (b : Bounds) : Prop :=
  (1000000 * b.eRow) * (1000000 * b.eCol) < (Q * D * W) ^ 2

abbrev Bounds.inversePass (b : Bounds) : Prop :=
  (2 * b.aRow) * (2 * b.aCol) ≤ (7 * Q) ^ 2

/-- The row and column bounds refer to the exact integer products for the decoded data. -/
structure Replay (P H : Matrix ι ι ℤ) (w : ι → ℕ) (b : Bounds) : Prop where
  weight_pos : ∀ i, 0 < w i
  weight_dvd : ∀ i, w i ∣ W
  residual_row : ∀ i, (∑ j, residualEntry P H w i j) ≤ b.eRow
  residual_col : ∀ j, (∑ i, residualEntry P H w i j) ≤ b.eCol
  inverse_row : ∀ i, (∑ j, inverseEntry P w i j) ≤ b.aRow
  inverse_col : ∀ j, (∑ i, inverseEntry P w i j) ≤ b.aCol
  residual_gate : b.residualPass
  inverse_gate : b.inversePass

/-- Largest row and column sums for the two arrays of entry magnitudes. -/
def scanEntries (e a : ι → ι → ℕ) : Bounds where
  eRow := Finset.univ.sup fun i => ∑ j, e i j
  eCol := Finset.univ.sup fun j => ∑ i, e i j
  aRow := Finset.univ.sup fun i => ∑ j, a i j
  aCol := Finset.univ.sup fun j => ∑ i, a i j

/-- Dense reference scan using the exact integer entries. -/
def scanBounds (P H : Matrix ι ι ℤ) (w : ι → ℕ) : Bounds :=
  scanEntries (residualEntry P H w) (inverseEntry P w)

/-- Over the dense scan, only the weight conditions and scalar comparisons remain to be checked. -/
theorem replay_of_scanBounds (P H : Matrix ι ι ℤ) (w : ι → ℕ)
    (hwpos : ∀ i, 0 < w i) (hwdvd : ∀ i, w i ∣ W)
    (he : (scanBounds P H w).residualPass) (ha : (scanBounds P H w).inversePass) :
    Replay P H w (scanBounds P H w) where
  weight_pos := hwpos
  weight_dvd := hwdvd
  residual_row i := Finset.le_sup (f := fun i => ∑ j, residualEntry P H w i j) (Finset.mem_univ i)
  residual_col j := Finset.le_sup (f := fun j => ∑ i, residualEntry P H w i j) (Finset.mem_univ j)
  inverse_row i := Finset.le_sup (f := fun i => ∑ j, inverseEntry P w i j) (Finset.mem_univ i)
  inverse_col j := Finset.le_sup (f := fun j => ∑ i, inverseEntry P w i j) (Finset.mem_univ j)
  residual_gate := he
  inverse_gate := ha

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The stored Fourier block acts on inputs already scaled by their column weights. -/
def encodedSchur (H : Matrix ι ι ℤ) (w : ι → ℕ) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => (H i j : 𝕜) / ((D : 𝕜) * (w j : 𝕜))

/-- The approximate inverse outputs the row-weighted Fourier coordinates. -/
def encodedInverse (P : Matrix ι ι ℤ) (w : ι → ℕ) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => (P i j : 𝕜) * (w i : 𝕜) / (Q : 𝕜)

/-- Exact identification of the signed integer residual with the left operator defect. -/
theorem encodedResidual_apply (P H : Matrix ι ι ℤ) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (i j : ι) :
    (1 - encodedInverse 𝕜 P w * encodedSchur 𝕜 H w) i j =
      (residual P H i j : 𝕜) * (w i : 𝕜) / ((Q : 𝕜) * (D : 𝕜) * (w j : 𝕜)) := by
  have hQ : (Q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr q_pos.ne'
  have hD : (D : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr d_pos.ne'
  have hwj : (w j : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (hw j).ne'
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  calc
    _ = (if i = j then 1 else 0) -
        (∑ k, (P i k : 𝕜) * (H k j : 𝕜)) * (w i : 𝕜) / ((Q : 𝕜) * (D : 𝕜) * (w j : 𝕜)) := by
      congr 1
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [encodedInverse, encodedSchur, Matrix.of_apply]
      field_simp
    _ = _ := by
      simp only [residual, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs with h
      · subst j
        field_simp
      · ring

private theorem norm_int (x : ℤ) : ‖(x : 𝕜)‖ = (x.natAbs : ℝ) := by
  rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal, Nat.cast_natAbs, Int.cast_abs]

/-- The cleared natural entry divides back to the actual defect magnitude. -/
theorem norm_encodedResidual_entry (P H : Matrix ι ι ℤ) (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hdiv : ∀ i, w i ∣ W) (i j : ι) :
    ‖(1 - encodedInverse 𝕜 P w * encodedSchur 𝕜 H w) i j‖ =
      (residualEntry P H w i j : ℝ) / ((Q * D * W : ℕ) : ℝ) := by
  have hwj : (w j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hw j).ne'
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w_pos.ne'
  have hcancel : ((W / w j : ℕ) : ℝ) = (W : ℝ) / (w j : ℝ) := by
    apply (eq_div_iff hwj).mpr
    exact_mod_cast Nat.div_mul_cancel (hdiv j)
  rw [encodedResidual_apply 𝕜 P H w hw]
  simp only [norm_div, norm_mul, norm_int, RCLike.norm_natCast, residualEntry, Nat.cast_mul, hcancel]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- The cleared natural entry divides back to the actual inverse magnitude. -/
theorem norm_encodedInverse_entry (P : Matrix ι ι ℤ) (w : ι → ℕ) (i j : ι) :
    ‖encodedInverse 𝕜 P w i j‖ = (inverseEntry P w i j : ℝ) / (Q : ℝ) := by
  simp only [encodedInverse, Matrix.of_apply, norm_div, norm_mul, norm_int,
    RCLike.norm_natCast, inverseEntry, Nat.cast_mul, mul_comm]

/-- The Schur bound with separate row and column sums, for real or complex vectors. -/
private theorem opNorm_sq_le_row_col (M : Matrix ι ι 𝕜) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hrow : ∀ i, (∑ j, ‖M i j‖) ≤ r) (hcol : ∀ j, (∑ i, ‖M i j‖) ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ ^ 2 ≤ r * c := by
  have hprod := mul_nonneg hr hc
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ ≤ Real.sqrt (r * c) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hprod, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow_x (i : ι) :
        ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M x i‖ ^ 2 ≤ r * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := by
      have hsum : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M x i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (fun j => M i j * x j)
      have hcs : (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 ≤
          (∑ j, ‖M i j‖) * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (fun j _ => norm_nonneg (M i j))
          (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (fun j _ => by rw [mul_pow, ← mul_assoc, pow_two ‖M i j‖])
      exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (hcs.trans
        (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ => by positivity)))
    calc
      _ ≤ ∑ i, r * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow_x i
      _ = r * ∑ j, (∑ i, ‖M i j‖) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ r * ∑ j, c * ‖x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hr
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hop).trans_eq (Real.sq_sqrt hprod)

private theorem opNorm_sq_le_of_entries (M : Matrix ι ι 𝕜) (entry : ι → ι → ℕ) {s : ℕ}
    (hs : 0 < s) (hentry : ∀ i j, ‖M i j‖ = (entry i j : ℝ) / (s : ℝ)) {row col : ℕ}
    (hrow : ∀ i, (∑ j, entry i j) ≤ row) (hcol : ∀ j, (∑ i, entry i j) ≤ col) :
    ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ ^ 2 ≤ (row : ℝ) * (col : ℝ) / (s : ℝ) ^ 2 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [pow_two (s : ℝ), ← div_mul_div_comm]
  refine opNorm_sq_le_row_col 𝕜 M (by positivity) (by positivity) ?_ ?_
  · intro i
    simp_rw [hentry, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrow i) hs'.le
  · intro j
    simp_rw [hentry, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcol j) hs'.le

/-- The integer gates give the two stated operator bounds on the ambient Euclidean space. -/
theorem Replay.norm_bounds {P H : Matrix ι ι ℤ} {w : ι → ℕ} {b : Bounds}
    (h : Replay P H w b) :
    ‖ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 ι) -
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) (encodedInverse 𝕜 P w)).comp
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (encodedSchur 𝕜 H w))‖ < 1 / 1000000 ∧
    ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (encodedInverse 𝕜 P w)‖ ≤ 7 / 2 := by
  have hs : 0 < Q * D * W := Nat.mul_pos (Nat.mul_pos q_pos d_pos) w_pos
  have hs' : (0 : ℝ) < ((Q * D * W : ℕ) : ℝ) := by exact_mod_cast hs
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast q_pos
  have he := opNorm_sq_le_of_entries 𝕜 (1 - encodedInverse 𝕜 P w * encodedSchur 𝕜 H w)
    (residualEntry P H w) hs (norm_encodedResidual_entry 𝕜 P H w h.weight_pos h.weight_dvd)
    h.residual_row h.residual_col
  have ha := opNorm_sq_le_of_entries 𝕜 (encodedInverse 𝕜 P w) (inverseEntry P w) q_pos
    (norm_encodedInverse_entry 𝕜 P w) h.inverse_row h.inverse_col
  have heReal : (1000000 * (b.eRow : ℝ)) * (1000000 * (b.eCol : ℝ)) <
      ((Q * D * W : ℕ) : ℝ) ^ 2 := by exact_mod_cast h.residual_gate
  have haReal : (2 * (b.aRow : ℝ)) * (2 * (b.aCol : ℝ)) ≤ (7 * (Q : ℝ)) ^ 2 := by
    exact_mod_cast h.inverse_gate
  constructor
  · rw [← ContinuousLinearMap.one_def]
    change ‖(1 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) - _ * _‖ < _
    rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)), ← map_sub]
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (he.trans_lt ?_)
    rw [div_pow, one_pow]
    apply (div_lt_div_iff₀ (pow_pos hs' _) (by positivity)).mpr
    calc
      (b.eRow : ℝ) * b.eCol * (1000000 : ℝ) ^ 2 =
          (1000000 * (b.eRow : ℝ)) * (1000000 * (b.eCol : ℝ)) := by ring
      _ < ((Q * D * W : ℕ) : ℝ) ^ 2 := heReal
      _ = _ := by rw [one_mul]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (ha.trans ?_)
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hQ' _) (by positivity)).mpr
    calc
      (b.aRow : ℝ) * b.aCol * (2 : ℝ) ^ 2 = (2 * (b.aRow : ℝ)) * (2 * (b.aCol : ℝ)) := by ring
      _ ≤ (7 * (Q : ℝ)) ^ 2 := haReal
      _ = _ := mul_pow _ _ _

end

end Navier.FiniteFourierInverseReplay

/-- info: 'Navier.FiniteFourierInverseReplay.replay_of_scanBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FiniteFourierInverseReplay.replay_of_scanBounds

/-- info: 'Navier.FiniteFourierInverseReplay.Replay.norm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FiniteFourierInverseReplay.Replay.norm_bounds
