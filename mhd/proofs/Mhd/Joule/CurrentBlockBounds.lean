import Mhd.Joule.CurrentSaddleSpectrum
import Mathlib.Tactic.Abel

/-! Facewise comparisons for the coupled current and potential Schur blocks.
The current coordinates are integrated currents and the divergence rows can be
chosen in any fixed potential quotient. -/

namespace Mhd.CurrentBlockBounds

open Matrix
open scoped MatrixOrder

variable {current potential : Type*}
variable [DecidableEq current]

/-- The magnetic response stays fixed when only face conductance changes. -/
noncomputable def currentBlock (conductance : current → ℝ) (magnetic : Matrix current current ℝ) :
    Matrix current current ℝ :=
  diagonal (fun i => (conductance i)⁻¹) + magnetic

noncomputable def potentialSchur [Fintype current] (D : Matrix potential current ℝ)
    (T : Matrix current current ℝ) : Matrix potential potential ℝ :=
  D * T⁻¹ * Dᵀ

theorem currentBlock_pos {conductance : current → ℝ} (positive : ∀ i, 0 < conductance i)
    {magnetic : Matrix current current ℝ} (response : magnetic.PosSemidef) :
    (currentBlock conductance magnetic).PosDef :=
  (PosDef.diagonal fun i => inv_pos.mpr (positive i)).add_posSemidef response

private theorem scaled_current_le {c r : current → ℝ} {a : ℝ}
    (atMostOne : a ≤ 1) (face : ∀ i, a * (r i)⁻¹ ≤ (c i)⁻¹)
    {magnetic : Matrix current current ℝ} (response : magnetic.PosSemidef) :
    a • currentBlock r magnetic ≤ currentBlock c magnetic := by
  have resistive : (diagonal fun i => (c i)⁻¹ - a * (r i)⁻¹ : Matrix current current ℝ).PosSemidef :=
    PosSemidef.diagonal (fun i => sub_nonneg.mpr (face i))
  have coupled := response.smul (sub_nonneg.mpr atMostOne)
  apply Matrix.le_iff.mpr
  have difference : currentBlock c magnetic - a • currentBlock r magnetic =
      diagonal (fun i => (c i)⁻¹ - a * (r i)⁻¹) + (1 - a) • magnetic := by
    unfold currentBlock
    calc
      _ = (diagonal (fun i => (c i)⁻¹) - a • diagonal (fun i => (r i)⁻¹)) +
            (magnetic - a • magnetic) := by rw [smul_add]; abel
      _ = _ := by simp only [← diagonal_smul, diagonal_sub, Pi.smul_apply, smul_eq_mul, sub_smul,
        one_smul]
  rw [difference]
  exact resistive.add coupled

private theorem current_le_scaled {c r : current → ℝ} {b : ℝ}
    (atLeastOne : 1 ≤ b) (face : ∀ i, (c i)⁻¹ ≤ b * (r i)⁻¹)
    {magnetic : Matrix current current ℝ} (response : magnetic.PosSemidef) :
    currentBlock c magnetic ≤ b • currentBlock r magnetic := by
  have resistive : (diagonal fun i => b * (r i)⁻¹ - (c i)⁻¹ : Matrix current current ℝ).PosSemidef :=
    PosSemidef.diagonal (fun i => sub_nonneg.mpr (face i))
  have coupled := response.smul (sub_nonneg.mpr atLeastOne)
  apply Matrix.le_iff.mpr
  have difference : b • currentBlock r magnetic - currentBlock c magnetic =
      diagonal (fun i => b * (r i)⁻¹ - (c i)⁻¹) + (b - 1) • magnetic := by
    unfold currentBlock
    calc
      _ = (b • diagonal (fun i => (r i)⁻¹) - diagonal (fun i => (c i)⁻¹)) +
            (b • magnetic - magnetic) := by rw [smul_add]; abel
      _ = _ := by simp only [← diagonal_smul, diagonal_sub, Pi.smul_apply, smul_eq_mul, sub_smul,
        one_smul]
  rw [difference]
  exact resistive.add coupled

/-- Common magnetic response turns facewise contrast bounds into current block bounds. -/
theorem current_comparison {c r : current → ℝ} {α β : ℝ} (αpos : 0 < α) (βpos : 0 < β)
    (positive : ∀ i, 0 < r i) (lower : ∀ i, α * r i ≤ c i) (upper : ∀ i, c i ≤ β * r i)
    {magnetic : Matrix current current ℝ} (response : magnetic.PosSemidef) :
    min 1 β⁻¹ • currentBlock r magnetic ≤ currentBlock c magnetic ∧
      currentBlock c magnetic ≤ max 1 α⁻¹ • currentBlock r magnetic := by
  have cpos i := (mul_pos αpos (positive i)).trans_le (lower i)
  constructor
  · refine scaled_current_le (min_le_left ..) (fun i => ?_) response
    calc
      min 1 β⁻¹ * (r i)⁻¹ ≤ β⁻¹ * (r i)⁻¹ :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (inv_nonneg.mpr (positive i).le)
      _ = (β * r i)⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
      _ ≤ (c i)⁻¹ := (inv_le_inv₀ (mul_pos βpos (positive i)) (cpos i)).mpr (upper i)
  · refine current_le_scaled (le_max_left ..) (fun i => ?_) response
    calc
      (c i)⁻¹ ≤ (α * r i)⁻¹ := (inv_le_inv₀ (cpos i) (mul_pos αpos (positive i))).mpr (lower i)
      _ = α⁻¹ * (r i)⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
      _ ≤ max 1 α⁻¹ * (r i)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr (positive i).le)

variable [Fintype current]

private theorem inverse_le {A B : Matrix current current ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  apply Matrix.le_iff.mpr
  refine .of_dotProduct_mulVec_nonneg (hA.inv.isHermitian.sub hB.inv.isHermitian) fun z => ?_
  let x := A⁻¹ *ᵥ z
  let y := B⁻¹ *ᵥ z
  have ax : A *ᵥ x = z := by
    rw [show x = A⁻¹ *ᵥ z from rfl, mulVec_mulVec, mul_nonsing_inv A
      (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec]
  have byy : B *ᵥ y = z := by
    rw [show y = B⁻¹ *ᵥ z from rfl, mulVec_mulVec, mul_nonsing_inv B
      (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  have sym : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have cross : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ z := by
    simpa only [sym, ax] using (dotProduct_transpose_mulVec A y x).symm
  have work := hA.posSemidef.dotProduct_mulVec_nonneg (x - y)
  have excess := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, ax, cross] at work
  simp only [star_trivial, sub_mulVec, dotProduct_sub, byy] at excess
  simp only [star_trivial, sub_mulVec, dotProduct_sub]
  change 0 ≤ z ⬝ᵥ x - z ⬝ᵥ y
  rw [dotProduct_comm z x, dotProduct_comm z y]
  linarith

private theorem scaled_inverse {A : Matrix current current ℝ} (hA : A.PosDef)
    {a : ℝ} (ha : 0 < a) : (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  let u := Units.mk0 a ha.ne'
  exact inv_smul' A u (A.isUnit_iff_isUnit_det.mp hA.isUnit)

theorem inverse_comparison {T R : Matrix current current ℝ} (hR : R.PosDef) (hT : T.PosDef)
    {a b : ℝ} (apos : 0 < a) (bpos : 0 < b)
    (lower : a • R ≤ T) (upper : T ≤ b • R) :
    b⁻¹ • R⁻¹ ≤ T⁻¹ ∧ T⁻¹ ≤ a⁻¹ • R⁻¹ := by
  constructor
  · simpa only [scaled_inverse hR bpos] using inverse_le hT (hR.smul bpos) upper
  · simpa only [scaled_inverse hR apos] using inverse_le (hR.smul apos) hT lower

private theorem sandwich_le {m n : Type*} [Finite m] [Fintype n] (X : Matrix m n ℝ)
    {A B : Matrix n n ℝ} (h : A ≤ B) : X * A * Xᵀ ≤ X * B * Xᵀ := by
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.le_iff.mp h).mul_mul_conjTranspose_same X

/-- Inverting the current metric reverses comparison, including on the divergence range. -/
theorem potential_comparison [Finite potential] {T R : Matrix current current ℝ}
    (hR : R.PosDef) (hT : T.PosDef)
    {a b : ℝ} (apos : 0 < a) (bpos : 0 < b)
    (lower : a • R ≤ T) (upper : T ≤ b • R) (D : Matrix potential current ℝ) :
    b⁻¹ • potentialSchur D R ≤ potentialSchur D T ∧
      potentialSchur D T ≤ a⁻¹ • potentialSchur D R := by
  obtain ⟨lo, hi⟩ := inverse_comparison hR hT apos bpos lower upper
  exact ⟨by simpa only [potentialSchur, Matrix.mul_smul, Matrix.smul_mul] using sandwich_le D lo,
    by simpa only [potentialSchur, Matrix.mul_smul, Matrix.smul_mul] using sandwich_le D hi⟩

/-- Injective potential drops make the Schur energy positive definite on the quotient. -/
theorem potentialSchur_pos [Fintype potential] {T : Matrix current current ℝ}
    (hT : T.PosDef) {D : Matrix potential current ℝ}
    (gauge : Function.Injective (Dᵀ).mulVec) : (potentialSchur D T).PosDef := by
  simpa only [potentialSchur, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hT.inv.conjTranspose_mul_mul_same (B := Dᵀ) gauge

private theorem scale_le {n : Type*} {A B : Matrix n n ℝ} (h : A ≤ B)
    {s : ℝ} (nonneg : 0 ≤ s) : s • A ≤ s • B := by
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp h).smul nonneg

private theorem gram_pos {X : Matrix current current ℝ} (hX : IsUnit X) :
    (X * Xᵀ).PosDef := by
  have inj : Function.Injective X.vecMul := vecMul_injective_iff_isUnit.mpr hX
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    (PosDef.one : (1 : Matrix current current ℝ).PosDef).mul_mul_conjTranspose_same
      (B := X) (by simpa only [conjTranspose_eq_transpose_of_trivial] using inj)

private theorem normalize_inverse_bounds {A X : Matrix current current ℝ}
    (hA : A.PosDef) (hX : IsUnit X) {l u : ℝ} (lpos : 0 < l) (upos : 0 < u)
    (lower : l • A⁻¹ ≤ X * Xᵀ) (upper : X * Xᵀ ≤ u • A⁻¹) :
    l • (1 : Matrix current current ℝ) ≤ Xᵀ * A * X ∧
      Xᵀ * A * X ≤ u • (1 : Matrix current current ℝ) := by
  letI := Matrix.invertibleOfIsUnitDet A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  obtain ⟨lo, hi⟩ := inverse_comparison hA.inv (gram_pos hX) lpos upos lower upper
  rw [inv_inv_of_invertible] at lo hi
  have transposeUnit : IsUnit Xᵀ := by rwa [isUnit_transpose]
  have identity : Xᵀ * (X * Xᵀ)⁻¹ * X = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv Xᵀ
      ((Xᵀ).isUnit_iff_isUnit_det.mp transposeUnit), Matrix.one_mul,
      nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX)]
  have lo' := sandwich_le Xᵀ lo
  have hi' := sandwich_le Xᵀ hi
  simp only [transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, identity] at lo' hi'
  exact ⟨by simpa only [smul_smul, mul_inv_cancel₀ lpos.ne', one_smul] using scale_le hi' lpos.le,
    by simpa only [smul_smul, mul_inv_cancel₀ upos.ne', one_smul] using scale_le lo' upos.le⟩

/-- Bounds for the current block and squared coupling singular values after
applying the two inverse factors. The factors may be Cholesky factors. -/
theorem applied_comparison [Fintype potential] [DecidableEq potential]
    {T R X : Matrix current current ℝ} {D : Matrix potential current ℝ}
    {Y : Matrix potential potential ℝ} (hR : R.PosDef)
    (hS : (potentialSchur D R).PosDef) (hX : IsUnit X) (hY : IsUnit Y)
    {a b lT uT lφ uφ : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (lTpos : 0 < lT) (uTpos : 0 < uT) (lφpos : 0 < lφ) (uφpos : 0 < uφ)
    (lower : a • R ≤ T) (upper : T ≤ b • R)
    (currentLower : lT • R⁻¹ ≤ X * Xᵀ) (currentUpper : X * Xᵀ ≤ uT • R⁻¹)
    (potentialLower : lφ • (potentialSchur D R)⁻¹ ≤ Y * Yᵀ)
    (potentialUpper : Y * Yᵀ ≤ uφ • (potentialSchur D R)⁻¹) :
    CurrentSaddleSpectrum.Bounds (Xᵀ * T * X) (Yᵀ * D * X)
      (a * lT) (b * uT) (lT * lφ) (uT * uφ) := by
  obtain ⟨currentLo, currentHi⟩ :=
    normalize_inverse_bounds hR hX lTpos uTpos currentLower currentUpper
  have currentLower' := sandwich_le Xᵀ lower
  have currentUpper' := sandwich_le Xᵀ upper
  simp only [transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
    at currentLower' currentUpper'
  have gramLo := sandwich_le Yᵀ (sandwich_le D currentLower)
  have gramHi := sandwich_le Yᵀ (sandwich_le D currentUpper)
  simp only [transpose_transpose, Matrix.mul_smul, Matrix.smul_mul] at gramLo gramHi
  change lT • (Yᵀ * potentialSchur D R * Y) ≤ _ at gramLo
  change _ ≤ uT • (Yᵀ * potentialSchur D R * Y) at gramHi
  have gram : Yᵀ * (D * (X * Xᵀ) * Dᵀ) * Y =
      (Yᵀ * D * X) * (Yᵀ * D * X)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [gram] at gramLo gramHi
  obtain ⟨potentialLo, potentialHi⟩ :=
    normalize_inverse_bounds hS hY lφpos uφpos potentialLower potentialUpper
  exact ⟨by simpa only [smul_smul] using (scale_le currentLo an).trans currentLower',
    by simpa only [smul_smul] using currentUpper'.trans (scale_le currentHi bn),
    by simpa only [smul_smul] using (scale_le potentialLo lTpos.le).trans gramLo,
    by simpa only [smul_smul] using gramHi.trans (scale_le potentialHi uTpos.le)⟩

/-- Two uncoupled loop modes expose both contrast factors after a binary swap. -/
theorem swapped_binary_layer {χ a b : ℝ} (contrast : 1 ≤ χ)
    (lower : a • currentBlock ![χ, 1] 0 ≤ currentBlock ![1, χ] 0)
    (upper : currentBlock ![1, χ] 0 ≤ b • currentBlock ![χ, 1] 0) :
    a ≤ χ⁻¹ ∧ χ ≤ b := by
  have low := (Matrix.le_iff.mp lower).diag_nonneg (i := 1)
  have high := (Matrix.le_iff.mp upper).diag_nonneg (i := 0)
  simp [currentBlock, smul_eq_mul] at low high
  exact ⟨low, by
    have χpos : 0 < χ := zero_lt_one.trans_le contrast
    have h : 1 ≤ b / χ := by simpa only [div_eq_mul_inv] using high
    simpa only [one_mul] using (le_div_iff₀ χpos).mp h⟩

/-- info: 'Mhd.CurrentBlockBounds.current_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms current_comparison

/-- info: 'Mhd.CurrentBlockBounds.potential_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potential_comparison

/-- info: 'Mhd.CurrentBlockBounds.applied_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms applied_comparison

/-- info: 'Mhd.CurrentBlockBounds.swapped_binary_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms swapped_binary_layer

end Mhd.CurrentBlockBounds
