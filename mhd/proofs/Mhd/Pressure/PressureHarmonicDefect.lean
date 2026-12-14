import Mhd.Pressure.PressureCappedCorrection
import Mhd.Pressure.PressureTrialEnclosure

/-!
# A pressure defect on a correction-free complement

In pressure coordinates `[Y,N]`, the cap and its restrictions act only on the
first summand. The complementary block is tested on the whole second summand.
An arbitrary trial frame `T = Y - N J` gives the exact reduced defect after
subtracting its residual coupling Gram. Certified lower and upper forms can
therefore be used for selection in the retained pressure coordinates.
-/

namespace Mhd.PressureHarmonicDefect

open Matrix
open scoped MatrixOrder

noncomputable section

variable {r c : Type*}

/-- The original pressure defect in retained and complementary coordinates. -/
def defect (H : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ) :
    Matrix (r ⊕ c) (r ⊕ c) ℝ := fromBlocks H Bᵀ B A

/-- A correction acting on the retained summand. It annihilates the complementary
summand, which is its entire kernel when `R` is invertible. -/
def supported (c : Type*) (R : Matrix r r ℝ) : Matrix (r ⊕ c) (r ⊕ c) ℝ :=
  fromBlocks R 0 0 0

/-- The trial pressure frame, with retained component equal to the identity. -/
def trialLift [DecidableEq r] (J : Matrix c r ℝ) : Matrix (r ⊕ c) r ℝ :=
  fromRows 1 (-J)

/-- The embedding of the complementary summand. -/
def complementFrame (r c : Type*) [DecidableEq c] : Matrix (r ⊕ c) c ℝ :=
  fromRows 0 1

variable [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- The actual projected defect on the supplied trial lift. -/
def projected (D : Matrix (r ⊕ c) (r ⊕ c) ℝ) (J : Matrix c r ℝ) : Matrix r r ℝ :=
  (trialLift J)ᵀ * D * trialLift J

/-- The coupling of the supplied trial lift to the entire complement. -/
def coupling (D : Matrix (r ⊕ c) (r ⊕ c) ℝ) (J : Matrix c r ℝ) : Matrix c r ℝ :=
  (complementFrame r c)ᵀ * D * trialLift J

/-- The Schur complement computed in the original pressure coordinates. -/
def reduced (H : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ) : Matrix r r ℝ :=
  H - Bᵀ * A⁻¹ * B

omit [Fintype r] in
theorem trialLift_eq (J : Matrix c r ℝ) :
    trialLift J = trialLift (0 : Matrix c r ℝ) - complementFrame r c * J := by
  rw [complementFrame, fromRows_mul]
  ext (i | i) j <;> simp [trialLift]

theorem coupling_eq (H : Matrix r r ℝ) (B J : Matrix c r ℝ) (A : Matrix c c ℝ) :
    coupling (defect H B A) J = B - A * J := by
  simp [coupling, defect, complementFrame, trialLift, transpose_fromRows,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, sub_eq_add_neg]

omit [DecidableEq c] in
private theorem projected_eq (H : Matrix r r ℝ) (B J : Matrix c r ℝ) (A : Matrix c c ℝ) :
    projected (defect H B A) J = H - Bᵀ * J - Jᵀ * (B - A * J) := by
  simp only [projected, defect, trialLift, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    transpose_fromRows, transpose_one, transpose_neg, fromCols_mul_fromRows, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]

/-- Any trial lift gives the same reduced defect after subtracting its coupling
Gram. In particular, the trial lift need not solve the harmonic equation. -/
theorem reduced_eq_projected_sub_coupling (H : Matrix r r ℝ) (B J : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef) :
    let D := defect H B A
    let K := coupling D J
    reduced H B A = projected D J - Kᵀ * A⁻¹ * K := by
  dsimp only
  have hsym : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hdet := A.isUnit_iff_isUnit_det.mp hA.isUnit
  rw [projected_eq, coupling_eq, reduced]
  simp only [transpose_sub, transpose_mul, hsym, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet, nonsing_inv_mul_cancel_left _ _ hdet]
  abel

/-- Certified bounds on the projected defect and the residual coupling imply
two-sided bounds on the exact reduced defect. -/
theorem reduced_enclosure (H : Matrix r r ℝ) (B J : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef) (Glo Ghi Ω : Matrix r r ℝ)
    (hlo : Glo ≤ projected (defect H B A) J) (hhi : projected (defect H B A) J ≤ Ghi)
    (hΩ : (coupling (defect H B A) J)ᵀ * A⁻¹ * coupling (defect H B A) J ≤ Ω) :
    Glo - Ω ≤ reduced H B A ∧ reduced H B A ≤ Ghi := by
  let K := coupling (defect H B A) J
  have hK : 0 ≤ Kᵀ * A⁻¹ * K := by
    apply nonneg_iff_posSemidef.mpr
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same K
  rw [reduced_eq_projected_sub_coupling H B J hA]
  exact ⟨sub_le_sub hlo hΩ, (sub_le_self _ hK).trans hhi⟩

section PrimalTrial

open PressureTrialEnclosure

/-- A primal residual Gram and a whole-complement pressure bound give a
reduced enclosure in the same chart as the trial and complement frames. -/
theorem reduced_enclosure_of_trials {primal : Type*} [Fintype primal] [DecidableEq primal]
    {F : Matrix primal primal ℝ} (hF : F.PosDef) (Γ : Matrix (r ⊕ c) primal ℝ)
    (S : Matrix (r ⊕ c) (r ⊕ c) ℝ) (H : Matrix r r ℝ) (B J : Matrix c r ℝ)
    {A M : Matrix c c ℝ} (hM : M.PosDef) {η a θ p : ℝ}
    (hη : 0 ≤ η) (ha : 0 < a) (hθ : 0 < θ) (hp : 0 ≤ p) (hA : a • M ≤ A)
    (hD : pressureDefect F Γ S η = defect H B A) (X : Matrix primal r ℝ)
    {E G : Matrix r r ℝ} (hE : inverseGram F (residual F (Γᵀ * trialLift J) X) ≤ E)
    (hP : inverseGram F (Γᵀ * complementFrame r c) ≤ p • M)
    (hG : inverseGram M ((complementFrame r c)ᵀ * S * trialLift J -
      η • ((complementFrame r c)ᵀ * Γ * X)) ≤ G) :
    let T := trialLift J
    let Q := trialForm F (Γᵀ * T) X
    let Ω := a⁻¹ • ((1 + θ) • G + (1 + θ⁻¹) • ((η ^ 2 * p) • E))
    Tᵀ * S * T - η • (Q + E) - Ω ≤ reduced H B A ∧
      reduced H B A ≤ Tᵀ * S * T - η • Q := by
  let T := trialLift J
  let N := complementFrame r c
  let K₀ := Nᵀ * S * T - η • (Nᵀ * Γ * X)
  have hAPos : A.PosDef := by
    have h := (hM.smul ha).add_posSemidef (Matrix.le_iff.mp hA)
    rwa [add_sub_cancel] at h
  obtain ⟨hlo, hhi⟩ := projected_defect_bounds hF Γ S T X hη hE
  rw [hD] at hlo hhi
  have cross := projected_coupling_sub_trial hF Γ S N T X η
  rw [hD] at cross
  change coupling (defect H B A) J - K₀ = _ at cross
  have hK : inverseGram M (coupling (defect H B A) J - K₀) ≤ (η ^ 2 * p) • E := by
    rw [cross]
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
      coupling_error_gram_le hF hM (Γᵀ * N) (residual F (Γᵀ * T) X) η hp hP hE
  have hΩ := coupling_penalty_bound hM ha hθ hA (coupling (defect H B A) J) K₀ hG hK
  exact reduced_enclosure H B J hAPos _ _ _ hlo hhi hΩ

end PrimalTrial

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
private theorem defect_add_supported (H R : Matrix r r ℝ) (B : Matrix c r ℝ)
    (A : Matrix c c ℝ) : defect H B A + supported c R = defect (H + R) B A := by
  simp only [defect, supported, fromBlocks_add, add_zero]

omit [Fintype r] [DecidableEq r] in
private theorem reduced_add (H R : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ) :
    reduced (H + R) B A = reduced H B A + R := by
  unfold reduced
  abel

omit [DecidableEq r] in
private theorem defect_posSemidef_iff (H : Matrix r r ℝ) (B : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef) :
    (defect H B A).PosSemidef ↔ (reduced H B A).PosSemidef := by
  letI := hA.isUnit.invertible
  simpa only [defect, reduced, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    Matrix.PosDef.fromBlocks₂₂ H Bᵀ hA

private theorem defect_posDef_iff (H : Matrix r r ℝ) (B : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef) :
    (defect H B A).PosDef ↔ (reduced H B A).PosDef := by
  letI := hA.isUnit.invertible
  have hunit : IsUnit (defect H B A) ↔ IsUnit (reduced H B A) := by
    simpa only [defect, reduced, invOf_eq_nonsing_inv] using
      (isUnit_fromBlocks_iff_of_invertible₂₂ (A := H) (B := Bᵀ) (C := B) (D := A))
  have hps := defect_posSemidef_iff H B hA
  exact ⟨fun h ↦ (hps.mp h.posSemidef).posDef_iff_isUnit.mpr (hunit.mp h.isUnit),
    fun h ↦ (hps.mpr h.posSemidef).posDef_iff_isUnit.mpr (hunit.mpr h.isUnit)⟩

/-- Strict feasibility requires positivity on the entire complementary
summand, and is then equivalent to strict feasibility of the reduced form. -/
theorem strict_iff (H R : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ) :
    (defect H B A + supported c R).PosDef ↔ A.PosDef ∧ (reduced H B A + R).PosDef := by
  rw [defect_add_supported, ← reduced_add]
  constructor
  · intro h
    have hA : A.PosDef := h.submatrix Sum.inr_injective
    exact ⟨hA, (defect_posDef_iff _ _ hA).mp h⟩
  · rintro ⟨hA, hr⟩
    exact (defect_posDef_iff _ _ hA).mpr hr

omit [DecidableEq r] in
/-- With a positive complementary block the inclusive test allows reduced
zero modes. A singular complementary block is outside this equivalence. -/
theorem inclusive_iff (H R : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) :
    (defect H B A + supported c R).PosSemidef ↔ (reduced H B A + R).PosSemidef := by
  rw [defect_add_supported, ← reduced_add]
  exact defect_posSemidef_iff _ _ hA

private theorem posDef_of_le {n : Type*} [Fintype n] {X Z : Matrix n n ℝ}
    (hX : X.PosDef) (h : X ≤ Z) : Z.PosDef := by
  have hZ := hX.add_posSemidef (Matrix.le_iff.mp h)
  rwa [add_sub_cancel] at hZ

/-- A strictly passing lower enclosure is a sufficient test for a proposed
supported repair. A failed lower enclosure gives no converse. -/
theorem strict_of_lower (H R L : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) (hL : L ≤ reduced H B A) (hpass : (L + R).PosDef) :
    (defect H B A + supported c R).PosDef :=
  (strict_iff H R B A).mpr ⟨hA, posDef_of_le hpass (add_le_add_left hL R)⟩

/-- If a certified upper enclosure becomes non-positive-definite after adding
`R`, the proposed supported repair fails the strict endpoint. -/
theorem strict_fails_of_upper (H R U : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ)
    (hU : reduced H B A ≤ U) (hfail : ¬ (U + R).PosDef) :
    ¬ (defect H B A + supported c R).PosDef := fun h ↦
  hfail (posDef_of_le ((strict_iff H R B A).mp h).2 (add_le_add_left hU R))

/-- On the exact harmonic frame the coupling vanishes and the projected form
attains the reduced defect. -/
theorem exact_lift (H : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ} (hA : A.PosDef) :
    coupling (defect H B A) (A⁻¹ * B) = 0 ∧
    projected (defect H B A) (A⁻¹ * B) = reduced H B A := by
  have hK : coupling (defect H B A) (A⁻¹ * B) = 0 := by
    rw [coupling_eq, mul_nonsing_inv_cancel_left _ _ (A.isUnit_iff_isUnit_det.mp hA.isUnit), sub_self]
  refine ⟨hK, ?_⟩
  simpa only [hK, transpose_zero, Matrix.zero_mul, sub_zero] using
    (reduced_eq_projected_sub_coupling H B (A⁻¹ * B) hA).symm

omit [DecidableEq c] [Fintype c] in
private theorem trialLift_injective (J : Matrix c r ℝ) :
    Function.Injective (trialLift J).mulVec := by
  intro x y h
  funext i
  simpa only [trialLift, fromRows_mulVec, one_mulVec, Sum.elim_inl] using congrFun h (Sum.inl i)

omit [DecidableEq c] in
private theorem projected_rank_le (Q : Matrix (r ⊕ c) (r ⊕ c) ℝ) (J : Matrix c r ℝ) :
    (projected Q J).rank ≤ Q.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The nonpositive count of *any upper enclosure* bounds every strictly
passing original correction, including competitors with off-diagonal blocks. -/
theorem rank_lower_of_upper (H U : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) (hU : reduced H B A ≤ U) (Q : Matrix (r ⊕ c) (r ⊕ c) ℝ)
    (hQ : (defect H B A + Q).PosDef) :
    Fintype.card r - sigPos U.toQuadraticForm' ≤ Q.rank := by
  let J := A⁻¹ * B
  have hp : (reduced H B A + projected Q J).PosDef := by
    rw [← (exact_lift H B hA).2]
    simpa only [projected, J, conjTranspose_eq_transpose_of_trivial, Matrix.mul_add,
      Matrix.add_mul] using hQ.conjTranspose_mul_mul_same (trialLift_injective J)
  exact (PressureCappedCorrection.rank_lower_of_posDef
    (posDef_of_le hp (add_le_add_left hU (projected Q J)))).trans (projected_rank_le Q J)

/-- At the inclusive endpoint only the negative index of an upper enclosure
gives this lower rank bound. -/
theorem inclusive_rank_lower_of_upper (H U : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) (hU : reduced H B A ≤ U) (Q : Matrix (r ⊕ c) (r ⊕ c) ℝ)
    (hQ : (defect H B A + Q).PosSemidef) : sigNeg U.toQuadraticForm' ≤ Q.rank := by
  let J := A⁻¹ * B
  have hp : (reduced H B A + projected Q J).PosSemidef := by
    rw [← (exact_lift H B hA).2]
    simpa only [projected, J, conjTranspose_eq_transpose_of_trivial, Matrix.mul_add,
      Matrix.add_mul] using hQ.conjTranspose_mul_mul_same (trialLift J)
  have hi := hp.nonneg.trans (add_le_add_left hU (projected Q J))
  exact (PressureCappedCorrection.rank_lower_of_posSemidef hi.posSemidef).trans (projected_rank_le Q J)

omit [Fintype c] [DecidableEq c] in
private theorem supported_eq_mul (R : Matrix r r ℝ) :
    supported c R = trialLift (0 : Matrix c r ℝ) * R * (trialLift (0 : Matrix c r ℝ))ᵀ := by
  simp only [trialLift, neg_zero, transpose_fromRows, transpose_one, transpose_zero]
  rw [fromRows_mul _ _ R, fromRows_mul_fromCols]
  simp [supported]

omit [DecidableEq c] in
private theorem supported_nonneg {R : Matrix r r ℝ} (hR : 0 ≤ R) : 0 ≤ supported c R := by
  rw [supported_eq_mul, nonneg_iff_posSemidef]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hR.posSemidef.mul_mul_conjTranspose_same (trialLift (0 : Matrix c r ℝ))

omit [DecidableEq c] in
private theorem supported_mono {R C : Matrix r r ℝ} (hRC : R ≤ C) :
    supported c R ≤ supported c C := by
  have h := supported_nonneg (c := c) (sub_nonneg.mpr hRC)
  have heq : supported c (C - R) = supported c C - supported c R := by
    simp only [supported_eq_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact sub_nonneg.mp (heq ▸ h)

omit [DecidableEq c] in
/-- Extension by zero to the correction-free block preserves the rank. -/
theorem supported_rank (R : Matrix r r ℝ) : (supported c R).rank = R.rank := by
  refine le_antisymm ?_ ((supported c R).rank_submatrix_le Sum.inl Sum.inl)
  rw [supported_eq_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A passing lower enclosure constructs a supported repair from the reduced
cap Gram. Its rank is the nonpositive count of the lower enclosure. The upper
enclosure bounds the ranks of all passing competitors. -/
theorem strict_reduced_selection (H L U C : Matrix r r ℝ) (B : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef) (hL : L ≤ reduced H B A) (hU : reduced H B A ≤ U)
    (hC : C.PosSemidef) (hcap : (L + C).PosDef) :
    ∃ (k : ℕ) (V : Matrix r (Fin k) ℝ), (Vᵀ * C * V).PosDef ∧
      let R := supported c (PressureCoarseImage.correction (C * V) (Vᵀ * C * V))
      0 ≤ R ∧ R ≤ supported c C ∧ (defect H B A + R).PosDef ∧ R.rank = k ∧
      k = Fintype.card r - sigPos L.toQuadraticForm' ∧
      ∀ Q : Matrix (r ⊕ c) (r ⊕ c) ℝ, (defect H B A + Q).PosDef →
        Fintype.card r - sigPos U.toQuadraticForm' ≤ Q.rank := by
  obtain ⟨k, V, hV, hR, hRC, hp, hr, hk⟩ :=
    PressureCappedCorrection.exists_minimal_strict_covectors hC hcap
  exact ⟨k, V, hV, supported_nonneg hR, supported_mono hRC, strict_of_lower H _ L B hA hL hp,
    (supported_rank _).trans hr, hk, rank_lower_of_upper H U B hA hU⟩

/-- On the exact reduced defect the selected supported repair minimizes rank
among all original-coordinate corrections meeting the strict endpoint. -/
theorem strict_minimum (H C : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) (hcap : (reduced H B A + C).PosDef) :
    ∃ (k : ℕ) (V : Matrix r (Fin k) ℝ), (Vᵀ * C * V).PosDef ∧
      let R := supported c (PressureCoarseImage.correction (C * V) (Vᵀ * C * V))
      0 ≤ R ∧ R ≤ supported c C ∧ (defect H B A + R).PosDef ∧ R.rank = k ∧
      k = Fintype.card r - sigPos (reduced H B A).toQuadraticForm' ∧
      ∀ Q : Matrix (r ⊕ c) (r ⊕ c) ℝ, (defect H B A + Q).PosDef → k ≤ Q.rank := by
  obtain ⟨k, V, hV, hR, hRC, hp, hr, hk, hmin⟩ :=
    strict_reduced_selection H _ _ C B hA le_rfl le_rfl hC hcap
  exact ⟨k, V, hV, hR, hRC, hp, hr, hk, fun Q hQ ↦ hk.trans_le (hmin Q hQ)⟩

/-- For a fixed strictly feasible cap, the optimal inclusive repair retains
only the strictly negative count of the reduced defect. -/
theorem inclusive_minimum (H C : Matrix r r ℝ) (B : Matrix c r ℝ) {A : Matrix c c ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) (hcap : (reduced H B A + C).PosDef) :
    ∃ R : Matrix r r ℝ, 0 ≤ supported c R ∧ supported c R ≤ supported c C ∧
      (defect H B A + supported c R).PosSemidef ∧
      (supported c R).rank = sigNeg (reduced H B A).toQuadraticForm' ∧
      ∀ Q : Matrix (r ⊕ c) (r ⊕ c) ℝ, (defect H B A + Q).PosSemidef →
        (supported c R).rank ≤ Q.rank := by
  obtain ⟨R, hR, hRC, hp, hr⟩ := PressureCappedCorrection.exists_minimal_capped_repair hC hcap
  have hcount := (supported_rank (c := c) R).trans hr
  exact ⟨R, supported_nonneg hR, supported_mono hRC, (inclusive_iff H R B hA).mpr hp, hcount,
    fun Q hQ ↦ hcount.trans_le (inclusive_rank_lower_of_upper H _ B hA le_rfl Q hQ)⟩

/-- A strictly feasible supported cap lets the reduced coordinates recover
both the negative index and the nullity of the full pressure defect. -/
theorem negative_index_and_nullity (H C : Matrix r r ℝ) (B : Matrix c r ℝ) (A : Matrix c c ℝ)
    (hC : C.PosSemidef) (hfull : (defect H B A + supported c C).PosDef) :
    sigNeg (defect H B A).toQuadraticForm' = sigNeg (reduced H B A).toQuadraticForm' ∧
    Module.finrank ℝ (defect H B A).toQuadraticForm'.radical =
      Module.finrank ℝ (reduced H B A).toQuadraticForm'.radical := by
  obtain ⟨hA, hcap⟩ := (strict_iff H C B A).mp hfull
  have hSC : (supported c C).PosSemidef := (supported_nonneg hC.nonneg).posSemidef
  obtain ⟨_, _, _, hi, hiRank⟩ := PressureCappedCorrection.exists_minimal_capped_repair hSC hfull
  obtain ⟨_, _, _, hs, hsRank⟩ := PressureCappedCorrection.exists_minimal_strict_capped_repair hSC hfull
  obtain ⟨_, _, _, hi', hiRank', hiMin⟩ := inclusive_minimum H C B hA hC hcap
  obtain ⟨_, _, _, _, _, hs', hsRank', hk, hsMin⟩ := strict_minimum H C B hA hC hcap
  have hneg := Nat.le_antisymm
    ((PressureCappedCorrection.rank_lower_of_posSemidef hi').trans_eq hiRank')
    (hiRank'.symm.trans_le ((hiMin _ hi).trans_eq hiRank))
  have hstrict := Nat.le_antisymm
    ((PressureCappedCorrection.rank_lower_of_posDef hs').trans_eq (hsRank'.trans hk))
    (hk.symm.trans_le ((hsMin _ hs).trans_eq hsRank))
  rw [PressureCappedCorrection.strict_rank_eq_negative_add_nullity (defect H B A),
    PressureCappedCorrection.strict_rank_eq_negative_add_nullity (reduced H B A), hneg] at hstrict
  exact ⟨hneg, Nat.add_left_cancel hstrict⟩

section Galerkin

open PressureCoarseImage

variable {m s k : Type*} [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s]
  [Fintype k] [DecidableEq k]

omit [DecidableEq c] [DecidableEq k] [Fintype k] in
private theorem supported_gram (C : Matrix r r ℝ) (J : Matrix c r ℝ) (V : Matrix r k ℝ) :
    (trialLift J * V)ᵀ * supported c C * (trialLift J * V) = Vᵀ * C * V := by
  simp [trialLift, supported, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

omit [DecidableEq c] in
private theorem supported_covectors (C : Matrix r r ℝ) (J : Matrix c r ℝ) (V : Matrix r k ℝ) :
    correction (supported c C * (trialLift J * V)) (Vᵀ * C * V) =
      supported c (correction (C * V) (Vᵀ * C * V)) := by
  have hImage : supported c C * (trialLift J * V) = fromRows (C * V) 0 := by
    simp [supported, trialLift, fromBlocks_mul_fromRows]
  rw [hImage, correction, transpose_fromRows, fromRows_mul _ _ (Vᵀ * C * V)⁻¹, fromRows_mul_fromCols]
  simp [supported, correction]

omit [DecidableEq c] [DecidableEq m] in
/-- Lift the reduced covectors through an existing Galerkin subspace `W₀`.
The resulting restriction of the original energy realizes exactly the selected
block, for covectors embedded using any of the trial frames. -/
theorem nested_covector_correction (U : Matrix (r ⊕ c) m ℝ) (E : Matrix m m ℝ)
    (W₀ : Matrix m s ℝ) (C : Matrix r r ℝ) (hE₀ : (W₀ᵀ * E * W₀).PosDef)
    (hC₀ : correction (U * W₀) (W₀ᵀ * E * W₀) = supported c C)
    (J : Matrix c r ℝ) (V : Matrix r k ℝ) (hV : (Vᵀ * C * V).PosDef) :
    let W := W₀ * ((W₀ᵀ * E * W₀)⁻¹ * (U * W₀)ᵀ * (trialLift J * V))
    Wᵀ * E * W = Vᵀ * C * V ∧
      correction (U * W) (Wᵀ * E * W) = supported c (correction (C * V) (Vᵀ * C * V)) := by
  let E₀ := W₀ᵀ * E * W₀
  let U₀ := U * W₀
  let V₀ := trialLift J * V
  let Z := E₀⁻¹ * U₀ᵀ * V₀
  have hgram : V₀ᵀ * correction U₀ E₀ * V₀ = Vᵀ * C * V := by
    rw [hC₀, supported_gram]
  obtain ⟨hz, hrep, _, _, _⟩ := covector_correction hE₀ U₀ V₀ (hgram.symm ▸ hV)
  change Zᵀ * E₀ * Z = _ at hz
  change correction (U₀ * Z) (Zᵀ * E₀ * Z) = _ at hrep
  change (W₀ * Z)ᵀ * E * (W₀ * Z) = _ ∧ correction (U * (W₀ * Z)) _ = _
  have hnest : (W₀ * Z)ᵀ * E * (W₀ * Z) = Zᵀ * E₀ * Z := by
    simp only [E₀, transpose_mul, Matrix.mul_assoc]
  rw [hnest, ← Matrix.mul_assoc U W₀ Z]
  refine ⟨hz.trans hgram, ?_⟩
  rw [hrep, hgram, hC₀]
  exact supported_covectors C J V

/-- The reduced enclosure selects an actual nested restriction of the original
coarse solve. It satisfies the strict lower and inclusive upper endpoints in
the original pressure metric. The lower rank certificate applies to every
strictly feasible full-space competitor. -/
theorem certified_galerkin_interval (H C Glo Ghi Ω : Matrix r r ℝ) (B J : Matrix c r ℝ)
    {A : Matrix c c ℝ} (hA : A.PosDef)
    (hlo : Glo ≤ projected (defect H B A) J) (hhi : projected (defect H B A) J ≤ Ghi)
    (hΩ : (coupling (defect H B A) J)ᵀ * A⁻¹ * coupling (defect H B A) J ≤ Ω)
    (hcap : (Glo - Ω + C).PosDef)
    (U : Matrix (r ⊕ c) m ℝ) {E : Matrix m m ℝ} (hE : E.PosDef) (W₀ : Matrix m s ℝ)
    (hE₀ : (W₀ᵀ * E * W₀).PosDef) (hC₀ : correction (U * W₀) (W₀ᵀ * E * W₀) = supported c C)
    (S P : Matrix (r ⊕ c) (r ⊕ c) ℝ) (η β : ℝ) (hD : S - η • P = defect H B A)
    (upper : S + correction U E ≤ β • P) :
    ∃ (k : ℕ) (V : Matrix r (Fin k) ℝ),
      let W := W₀ * ((W₀ᵀ * E * W₀)⁻¹ * (U * W₀)ᵀ * (trialLift J * V))
      let R := correction (U * W) (Wᵀ * E * W)
      (Wᵀ * E * W).PosDef ∧ R = supported c (correction (C * V) (Vᵀ * C * V)) ∧
      0 ≤ R ∧ R ≤ supported c C ∧ (S + R - η • P).PosDef ∧ S + R ≤ β • P ∧ R.rank = k ∧
      k = Fintype.card r - sigPos (Glo - Ω).toQuadraticForm' ∧
      ∀ Q : Matrix (r ⊕ c) (r ⊕ c) ℝ, (S + Q - η • P).PosDef →
        Fintype.card r - sigPos Ghi.toQuadraticForm' ≤ Q.rank := by
  have bounds := restricted_correction_bounds hE U W₀ hE₀
  rw [hC₀] at bounds
  have hC : C.PosSemidef := bounds.1.posSemidef.submatrix Sum.inl
  obtain ⟨hL, hU⟩ := reduced_enclosure H B J hA Glo Ghi Ω hlo hhi hΩ
  obtain ⟨k, V, hV, hR, hRC, hp, hr, hk, hmin⟩ := strict_reduced_selection H _ _ C B hA hL hU hC hcap
  obtain ⟨hGram, hRep⟩ := nested_covector_correction U E W₀ C hE₀ hC₀ J V hV
  have shift (Q : Matrix (r ⊕ c) (r ⊕ c) ℝ) : S + Q - η • P = defect H B A + Q := by
    rw [← hD]
    abel
  refine ⟨k, V, hGram.symm ▸ hV, hRep, ?_⟩
  rw [hRep, shift]
  exact ⟨hR, hRC, hp, (add_le_add_right (hRC.trans bounds.2) S).trans upper, hr, hk,
    fun Q hQ ↦ hmin Q ((shift Q) ▸ hQ)⟩

end Galerkin

namespace Controls

private abbrev Line := Matrix (Fin 1) (Fin 1) ℝ

/-- The full defect before the candidate adds one to its first diagonal. -/
def coupled := defect (0 : Line) ((2 : ℝ) • (1 : Line)) (1 : Line)

/-- The vector `(1,-2)` tests both pressure coordinates. -/
def witness : (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -2)

/-- Taking `J = 0` leaves a coupling of two. Both corrected diagonal blocks
are positive definite. The vector `(1,-2)` has negative energy. -/
theorem coupling_cannot_be_dropped :
    let D := coupled + supported (Fin 1) (1 : Line)
    D.toBlocks₁₁.PosDef ∧ D.toBlocks₂₂.PosDef ∧
      coupling coupled (0 : Line) = (2 : ℝ) • (1 : Line) ∧
      witness ⬝ᵥ (D *ᵥ witness) = -3 ∧ ¬ D.PosSemidef := by
  dsimp only
  have energy : witness ⬝ᵥ ((coupled + supported (Fin 1) (1 : Line)) *ᵥ witness) = -3 := by
    norm_num [coupled, supported, defect, witness, dotProduct, mulVec, Fintype.sum_sum_type,
      Matrix.one_apply]
  refine ⟨?_, ?_, ?_, energy, fun h ↦ ?_⟩
  · rw [coupled, defect_add_supported, zero_add]
    exact PosDef.one
  · rw [coupled, defect_add_supported]
    exact PosDef.one
  · simp [coupled, coupling_eq]
  · have hn := h.dotProduct_mulVec_nonneg witness
    rw [star_trivial, energy] at hn
    norm_num at hn

/-- A conservative coupling majorant of one leaves a tie in the certified
lower bound, while the uncoupled full defect already meets the strict target. -/
theorem conservative_enclosure_can_fail :
    let D := defect (1 : Line) (0 : Line) (1 : Line)
    let K := coupling D (0 : Line)
    Kᵀ * (1 : Line)⁻¹ * K ≤ (1 : Line) ∧
      ¬ (projected D (0 : Line) - (1 : Line)).PosDef ∧ D.PosDef := by
  dsimp only
  have hG : projected (defect (1 : Line) (0 : Line) (1 : Line)) (0 : Line) = 1 := by
    simp [projected_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [coupling_eq]
  · rw [hG, sub_self]
    intro h
    have hp := h.diag_pos (i := 0)
    norm_num at hp
  · apply (defect_posDef_iff _ _ PosDef.one).mpr
    simpa [reduced] using (PosDef.one : (1 : Line).PosDef)

end Controls

end

/-- info: 'Mhd.PressureHarmonicDefect.reduced_eq_projected_sub_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_eq_projected_sub_coupling

/-- info: 'Mhd.PressureHarmonicDefect.reduced_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_enclosure

/-- info: 'Mhd.PressureHarmonicDefect.reduced_enclosure_of_trials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_enclosure_of_trials

/-- info: 'Mhd.PressureHarmonicDefect.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_iff

/-- info: 'Mhd.PressureHarmonicDefect.inclusive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_iff

/-- info: 'Mhd.PressureHarmonicDefect.strict_fails_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_fails_of_upper

/-- info: 'Mhd.PressureHarmonicDefect.strict_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_minimum

/-- info: 'Mhd.PressureHarmonicDefect.inclusive_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_minimum

/-- info: 'Mhd.PressureHarmonicDefect.negative_index_and_nullity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negative_index_and_nullity

/-- info: 'Mhd.PressureHarmonicDefect.nested_covector_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nested_covector_correction

/-- info: 'Mhd.PressureHarmonicDefect.certified_galerkin_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_galerkin_interval

/-- info: 'Mhd.PressureHarmonicDefect.Controls.coupling_cannot_be_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.coupling_cannot_be_dropped

/-- info: 'Mhd.PressureHarmonicDefect.Controls.conservative_enclosure_can_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.conservative_enclosure_can_fail

end Mhd.PressureHarmonicDefect
