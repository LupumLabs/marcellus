import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.InertiaCertificate
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Inertia by signed diagonal dominance and integer congruence certificates.

A real symmetric matrix `W` is signed dominant when `∑_{j ≠ i} |W i j| < |W i i|` on every row.
Then its form has `sigPos` equal to the number of positive diagonal entries and `sigNeg` equal to
the number of negative ones, and its radical is zero (`inertia_of_signedDominant`). The proof
uses no path argument: on the coordinates with positive diagonal the form is positive definite
by the row-sum bound `diag_sub_row_le_form`, on the negative coordinates negative definite, and
the two coordinate subspaces have complementary dimensions, so Sylvester's law
(`sigPos_add_sigNeg_add_radical`) leaves no room.

For integer data `S, C : Matrix (Fin n) (Fin n) ℤ`, the Bool `IntCongruence.check` decides that
`S` is symmetric and that `W = Cᵀ S C`, computed exactly over `ℤ`, is signed dominant. When it
accepts, the form of `S` cast to `ℝ` has the diagonal sign counts of `W` as `sigPos` and `sigNeg`
(`IntCongruence.inertia_of_check`): `W` is nonsingular by the Levy–Desplanques bound, so the
square `C` is invertible and transports the form. If `QB x - c QR x = q⁻¹ (e x)ᵀ S (e x)` with
`0 < q` and a linear equivalence `e`, the mode count below `c` is the number of negative
diagonal entries of `W` (`IntCongruence.modeCount_eq_of_check`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Real matrices -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The form of a matrix at `x` is `xᵀ W x`. -/
theorem matrixForm_apply (W : Matrix n n ℝ) (x : n → ℝ) :
    W.toQuadraticForm' x = x ⬝ᵥ W *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- Strict signed dominance of every row: `∑_{j ≠ i} |W i j| < |W i i|`. -/
def SignedDominant (W : Matrix n n ℝ) : Prop :=
  ∀ i, ∑ j ∈ univ.erase i, |W i j| < |W i i|

/-- Row-sum bound: for symmetric `W`, `∑ i, (W i i - ∑_{j ≠ i} |W i j|) x i² ≤ xᵀ W x`. -/
theorem diag_sub_row_le_form {W : Matrix n n ℝ} (hW : W.IsSymm) (x : n → ℝ) :
    ∑ i, (W i i - ∑ j ∈ univ.erase i, |W i j|) * x i ^ 2 ≤ x ⬝ᵥ W *ᵥ x := by
  set r : n → ℝ := fun i => W i i - ∑ j ∈ univ.erase i, |W i j| with hr
  have hsym : (W - diagonal r).IsSymm := hW.sub (isSymm_diagonal r)
  have hdom : RowDominant (W - diagonal r) := by
    intro i
    have hoff : ∑ j ∈ univ.erase i, |(W - diagonal r) i j| = ∑ j ∈ univ.erase i, |W i j| :=
      Finset.sum_congr rfl fun j hj => by
        rw [Matrix.sub_apply, diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, sub_zero]
    rw [hoff, Matrix.sub_apply, diagonal_apply_eq, hr]
    linarith
  have h := dominant_form_nonneg hsym hdom x
  have e : x ⬝ᵥ (W - diagonal r) *ᵥ x = x ⬝ᵥ W *ᵥ x - ∑ i, r i * x i ^ 2 := by
    rw [sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- On the coordinates `s` where every row has `∑_{j ≠ i} |W i j| < W i i`, the form of a
symmetric `W` is positive definite. -/
theorem posDef_restrict_spanSubset {W : Matrix n n ℝ} (hW : W.IsSymm) (s : Set n)
    (hs : ∀ i ∈ s, ∑ j ∈ univ.erase i, |W i j| < W i i) :
    (W.toQuadraticForm'.restrict (Pi.spanSubset ℝ s)).PosDef := by
  rintro ⟨x, hx⟩ hx0
  rw [QuadraticMap.restrict_apply, matrixForm_apply]
  have hzero : ∀ i ∉ s, x i = 0 := Pi.mem_spanSubset_iff.mp hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 :=
    Function.ne_iff.mp fun h => hx0 (Subtype.ext h)
  have his : i ∈ s := by
    by_contra h
    exact hi (hzero i h)
  refine lt_of_lt_of_le ?_ (diag_sub_row_le_form hW x)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · by_cases hj : j ∈ s
    · exact mul_nonneg (by linarith [hs j hj]) (sq_nonneg _)
    · simp [hzero j hj]
  · exact mul_pos (by linarith [hs i his]) (by positivity)

theorem neg_toQuadraticForm' (W : Matrix n n ℝ) :
    -W.toQuadraticForm' = (-W).toQuadraticForm' := by
  ext x
  simp [matrixForm_apply, neg_mulVec]

/-- Inertia of a signed dominant symmetric matrix. If `W` is symmetric and
`∑_{j ≠ i} |W i j| < |W i i|` on every row, the form of `W` has `sigPos` the number of positive
diagonal entries, `sigNeg` the number of negative ones, and a zero radical. -/
theorem inertia_of_signedDominant {W : Matrix n n ℝ} (hW : W.IsSymm) (hdom : SignedDominant W) :
    sigPos W.toQuadraticForm' = (univ.filter fun i => 0 < W i i).card ∧
      sigNeg W.toQuadraticForm' = (univ.filter fun i => W i i < 0).card ∧
      Module.finrank ℝ W.toQuadraticForm'.radical = 0 := by
  classical
  have hpos : (W.toQuadraticForm'.restrict (Pi.spanSubset ℝ {i | 0 < W i i})).PosDef :=
    posDef_restrict_spanSubset hW _ fun i hi => by
      have h := hdom i
      rwa [abs_of_pos (show 0 < W i i from hi)] at h
  have hneg : ((-W.toQuadraticForm').restrict (Pi.spanSubset ℝ {i | W i i < 0})).PosDef := by
    rw [neg_toQuadraticForm']
    refine posDef_restrict_spanSubset hW.neg _ fun i hi => ?_
    have h := hdom i
    rw [abs_of_neg (show W i i < 0 from hi)] at h
    simpa [abs_neg] using h
  have h1 := le_sigPos_of_posDef _ hpos
  have h2 := le_sigNeg_of_negDef _ hneg
  rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at h1 h2
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := W.toQuadraticForm')
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have hne : ∀ i, W i i ≠ 0 := fun i h0 => by
    have h := hdom i
    rw [h0, abs_zero] at h
    exact absurd h (not_lt.mpr (Finset.sum_nonneg fun j _ => abs_nonneg _))
  have hsplit : (univ.filter fun i => 0 < W i i).card + (univ.filter fun i => W i i < 0).card =
      Fintype.card n := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := univ)
      (fun i => 0 < W i i)]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hne i)⟩
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Real

/-! ### Scaled forms -/

/-- A form that is `q⁻¹` times the form of `S` in coordinates `e`, with `0 < q`, is equivalent to
the form of `S`. -/
theorem equivalent_of_scaled {n : Type*} [Fintype n] [DecidableEq n] {Q : QuadraticForm ℝ V}
    {S : Matrix n n ℝ} {q : ℝ} (hq : 0 < q) (e : V ≃ₗ[ℝ] (n → ℝ))
    (h : ∀ x, Q x = q⁻¹ * (e x ⬝ᵥ S *ᵥ e x)) :
    QuadraticMap.Equivalent Q S.toQuadraticForm' := by
  have hs : Real.sqrt q⁻¹ ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hq)).ne'
  refine ⟨⟨e.trans (LinearEquiv.smulOfNeZero ℝ (n → ℝ) _ hs), fun x => ?_⟩⟩
  have hsq : Real.sqrt q⁻¹ * Real.sqrt q⁻¹ = q⁻¹ := Real.mul_self_sqrt (inv_pos.mpr hq).le
  change S.toQuadraticForm' (Real.sqrt q⁻¹ • e x) = Q x
  rw [matrixForm_apply, h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, hsq]

/-! ### Integer congruence certificates -/

/-- Strict signed dominance of an integer matrix, `∑_{j ≠ i} |W i j| < |W i i|` on every row. -/
def IntSignedDominant {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i, ∑ j ∈ univ.erase i, |W i j| < |W i i|

instance {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Decidable (IntSignedDominant W) :=
  inferInstanceAs (Decidable (∀ i : Fin n, ∑ j ∈ univ.erase i, |W i j| < |W i i|))

/-- A symmetric integer matrix `S` and a square integer congruence `C`. -/
structure IntCongruence (n : ℕ) where
  S : Matrix (Fin n) (Fin n) ℤ
  C : Matrix (Fin n) (Fin n) ℤ

namespace IntCongruence

variable {n : ℕ} (κ : IntCongruence n)

/-- The exact congruence `W = Cᵀ S C` over `ℤ`. -/
def congruence : Matrix (Fin n) (Fin n) ℤ :=
  κ.Cᵀ * κ.S * κ.C

/-- The check: `S` is symmetric and `Cᵀ S C` is signed dominant. -/
def check : Bool :=
  decide (∀ i j, κ.S i j = κ.S j i) && decide (IntSignedDominant κ.congruence)

/-- Number of positive diagonal entries of `Cᵀ S C`. -/
def posCount : ℕ :=
  (univ.filter fun i => 0 < κ.congruence i i).card

/-- Number of negative diagonal entries of `Cᵀ S C`. -/
def negCount : ℕ :=
  (univ.filter fun i => κ.congruence i i < 0).card

/-- `S` cast to `ℝ`. -/
def realS : Matrix (Fin n) (Fin n) ℝ :=
  κ.S.map (↑)

/-- `C` cast to `ℝ`. -/
def realC : Matrix (Fin n) (Fin n) ℝ :=
  κ.C.map (↑)

theorem congruence_cast :
    κ.congruence.map ((↑) : ℤ → ℝ) = κ.realCᵀ * κ.realS * κ.realC := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix
  change f (κ.Cᵀ * κ.S * κ.C) = _
  rw [map_mul, map_mul]
  rfl

/-- Soundness of `check`: the form of `S` cast to `ℝ` has `sigPos = posCount` and
`sigNeg = negCount`. -/
theorem inertia_of_check (h : κ.check = true) :
    sigPos κ.realS.toQuadraticForm' = κ.posCount ∧
      sigNeg κ.realS.toQuadraticForm' = κ.negCount := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsymm, hdom⟩ := h
  set W : Matrix (Fin n) (Fin n) ℝ := κ.congruence.map (↑) with hWdef
  have hS : κ.Sᵀ = κ.S := by
    ext i j
    exact hsymm j i
  have hWsymm : W.IsSymm := by
    refine IsSymm.map ?_ _
    unfold Matrix.IsSymm congruence
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  have hWdom : SignedDominant W := fun i => by
    simp only [hWdef, map_apply]
    exact_mod_cast hdom i
  obtain ⟨hp, hn, -⟩ := inertia_of_signedDominant hWsymm hWdom
  have hdet : W.det ≠ 0 :=
    det_ne_zero_of_sum_row_lt_diag fun k => by simpa [Real.norm_eq_abs] using hWdom k
  rw [hWdef, congruence_cast, det_mul, det_mul, det_transpose] at hdet
  have hC : IsUnit κ.realC.det := isUnit_iff_ne_zero.mpr fun h0 => hdet (by rw [h0]; ring)
  letI := κ.realC.invertibleOfIsUnitDet hC
  have hequiv : QuadraticMap.Equivalent W.toQuadraticForm' κ.realS.toQuadraticForm' := by
    refine ⟨⟨κ.realC.toLinearEquiv' (κ.realC.invertibleOfIsUnitDet hC), fun x => ?_⟩⟩
    change κ.realS.toQuadraticForm' (κ.realC *ᵥ x) = W.toQuadraticForm' x
    have key : ∀ y, x ⬝ᵥ κ.realCᵀ *ᵥ y = (κ.realC *ᵥ x) ⬝ᵥ y := fun y => by
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [matrixForm_apply, matrixForm_apply, hWdef, congruence_cast, ← mulVec_mulVec,
      ← mulVec_mulVec, key]
  have hpos : (univ.filter fun i => 0 < W i i) = univ.filter fun i => 0 < κ.congruence i i :=
    Finset.filter_congr fun i _ => by simp [hWdef]
  have hneg : (univ.filter fun i => W i i < 0) = univ.filter fun i => κ.congruence i i < 0 :=
    Finset.filter_congr fun i _ => by simp [hWdef]
  rw [hpos] at hp
  rw [hneg] at hn
  exact ⟨hequiv.sigPos_eq.symm.trans hp, hequiv.sigNeg_eq.symm.trans hn⟩

/-- Certified count. If `check` accepts, `0 < q`, `e` is a linear equivalence and
`QB x - c QR x = q⁻¹ (e x)ᵀ S (e x)` with `S` cast to `ℝ`, the mode count below `c` is the number of
negative diagonal entries of `Cᵀ S C`. -/
theorem modeCount_eq_of_check {QB QR : QuadraticForm ℝ V} {c q : ℝ} (h : κ.check = true)
    (hq : 0 < q) (e : V ≃ₗ[ℝ] (Fin n → ℝ))
    (hT : ∀ x, QB x - c * QR x = q⁻¹ * (e x ⬝ᵥ κ.realS *ᵥ e x)) :
    modeCount QB QR c = κ.negCount := by
  have hequiv := equivalent_of_scaled hq e (Q := QB - c • QR) fun x => by
    rw [shifted_apply]
    exact hT x
  rw [modeCount, hequiv.sigNeg_eq]
  exact (κ.inertia_of_check h).2

end IntCongruence

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
