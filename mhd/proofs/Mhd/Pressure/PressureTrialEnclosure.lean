import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mhd.Pressure.PressureRankWitness

/-! # Pressure enclosures from primal trials

An arbitrary block of primal trials gives a lower pressure form on the supplied
pressure frame. The gap is the inverse-energy Gram of the recomputed residual.
A verified upper Gram closes the two-sided enclosure, while a nonpositive
projected defect can be certified from the lower pressure form alone. -/

namespace Mhd.PressureTrialEnclosure

open Matrix
open scoped MatrixOrder

noncomputable section

variable {primal pressure frame complement : Type*}
variable [Fintype primal] [DecidableEq primal] [Fintype frame]
variable {F : Matrix primal primal ℝ}

/-- The recomputed primal residual for the right-hand sides `B`. -/
def residual (F : Matrix primal primal ℝ) (B X : Matrix primal frame ℝ) :
    Matrix primal frame ℝ :=
  B - F * X

/-- The pressure form evaluated at the supplied primal trials. -/
def trialForm (F : Matrix primal primal ℝ) (B X : Matrix primal frame ℝ) :
    Matrix frame frame ℝ :=
  Bᵀ * X + Xᵀ * B - Xᵀ * F * X

/-- The inverse-energy Gram of a block of right-hand sides. -/
def inverseGram (F : Matrix primal primal ℝ) (B : Matrix primal frame ℝ) :
    Matrix frame frame ℝ :=
  Bᵀ * F⁻¹ * B

private theorem gram_nonneg {n m : Type*} [Fintype n] [Fintype m]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (V : Matrix n m ℝ) : 0 ≤ Vᵀ * H * V := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hH.conjTranspose_mul_mul_same V).nonneg

private theorem gram_mono {n m : Type*} [Fintype n] [Fintype m]
    {A H : Matrix n n ℝ} (h : A ≤ H) (V : Matrix n m ℝ) :
    Vᵀ * A * V ≤ Vᵀ * H * V := by
  apply Matrix.le_iff.mpr
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V

private theorem smul_loewner_mono {n : Type*} {A H : Matrix n n ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : A ≤ H) : a • A ≤ a • H := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul ha

omit [Fintype frame] in
private theorem inv_mul_mul_eq (hF : F.PosDef) (Y : Matrix primal frame ℝ) :
    F⁻¹ * (F * Y) = Y := by
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ (F.isUnit_iff_isUnit_det.mp hF.isUnit),
    Matrix.one_mul]

omit [Fintype frame] in
/-- Completing the square gives the whole residual Gram for every combination
of the trial columns. -/
theorem inverseGram_eq_trial_add_residual (hF : F.PosDef) (B X : Matrix primal frame ℝ) :
    inverseGram F B = trialForm F B X + inverseGram F (residual F B X) := by
  have symmetric : Fᵀ = F := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hF.isHermitian.eq
  have cancel (Y : Matrix primal frame ℝ) : F * (F⁻¹ * Y) = Y := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (F.isUnit_iff_isUnit_det.mp hF.isUnit),
      Matrix.one_mul]
  simp only [inverseGram, trialForm, residual, transpose_sub, transpose_mul, symmetric,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, cancel, inv_mul_mul_eq hF]
  abel

/-- The trial form is a lower bound even when only the trials are available. -/
theorem trialForm_le_inverseGram (hF : F.PosDef) (B X : Matrix primal frame ℝ) :
    trialForm F B X ≤ inverseGram F B := by
  rw [inverseGram_eq_trial_add_residual hF B X]
  exact le_add_of_nonneg_right (gram_nonneg hF.inv.posSemidef _)

/-- A verified upper Gram need only compare the inverse energies of the
residuals in this particular block. -/
theorem inverseGram_bounds (hF : F.PosDef) (B X : Matrix primal frame ℝ)
    {E : Matrix frame frame ℝ} (hE : inverseGram F (residual F B X) ≤ E) :
    trialForm F B X ≤ inverseGram F B ∧ inverseGram F B ≤ trialForm F B X + E := by
  refine ⟨trialForm_le_inverseGram hF B X, ?_⟩
  rw [inverseGram_eq_trial_add_residual hF B X]
  exact add_le_add_right hE _

/-- A global upper inverse bound is sufficient to compute a verified residual Gram. -/
theorem inverseGram_le_of_inverse_le (B : Matrix primal frame ℝ)
    {H : Matrix primal primal ℝ} (hH : F⁻¹ ≤ H) : inverseGram F B ≤ Bᵀ * H * B :=
  gram_mono hH B

section Projection

variable [Fintype pressure]

/-- The shifted pressure form at the lower endpoint `η`. -/
def pressureDefect (F : Matrix primal primal ℝ) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (η : ℝ) : Matrix pressure pressure ℝ :=
  S - η • (Γ * F⁻¹ * Γᵀ)

omit [Fintype frame] in
/-- Loads `ΓᵀT` recover the exact pressure Gram on the frame `T`. -/
theorem projected_pressure_eq_inverseGram (F : Matrix primal primal ℝ)
    (Γ : Matrix pressure primal ℝ) (T : Matrix pressure frame ℝ) :
    Tᵀ * (Γ * F⁻¹ * Γᵀ) * T = inverseGram F (Γᵀ * T) := by
  simp only [inverseGram, transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [Fintype frame] in
private theorem projected_defect_eq (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (η : ℝ) :
    Tᵀ * pressureDefect F Γ S η * T = Tᵀ * S * T - η • inverseGram F (Γᵀ * T) := by
  rw [pressureDefect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    projected_pressure_eq_inverseGram]

/-- The upper projected defect uses the trial form and the sign of `η`. -/
theorem projected_defect_le_trial (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ)
    {η : ℝ} (hη : 0 ≤ η) :
    Tᵀ * pressureDefect F Γ S η * T ≤ Tᵀ * S * T - η • trialForm F (Γᵀ * T) X := by
  rw [projected_defect_eq]
  exact sub_le_sub_left (smul_loewner_mono hη (trialForm_le_inverseGram hF _ X)) _

/-- A verified residual Gram yields the lower projected defect as well. -/
theorem projected_defect_bounds (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ)
    {η : ℝ} (hη : 0 ≤ η) {E : Matrix frame frame ℝ}
    (hE : inverseGram F (residual F (Γᵀ * T) X) ≤ E) :
    let Q := trialForm F (Γᵀ * T) X
    let G := Tᵀ * pressureDefect F Γ S η * T
    Tᵀ * S * T - η • (Q + E) ≤ G ∧ G ≤ Tᵀ * S * T - η • Q := by
  refine ⟨?_, projected_defect_le_trial hF Γ S T X hη⟩
  rw [projected_defect_eq]
  exact sub_le_sub_left (smul_loewner_mono hη (inverseGram_bounds hF _ X hE).2) _

/-- A nonpositive trial upper form certifies the sign on the witness frame.
The premises refer only to the trial form on that frame. -/
theorem projected_defect_nonpos_of_trial (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hQ : Tᵀ * S * T - η • trialForm F (Γᵀ * T) X ≤ 0) :
    Tᵀ * pressureDefect F Γ S η * T ≤ 0 :=
  (projected_defect_le_trial hF Γ S T X hη).trans hQ

/-- At a strict endpoint, an independent frame with a nonpositive trial upper
form bounds the rank of every passing correction. -/
theorem strict_rank_lower_of_trial (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ)
    {η : ℝ} (hη : 0 ≤ η) (independent : Function.Injective T.mulVec)
    (hQ : Tᵀ * S * T - η • trialForm F (Γᵀ * T) X ≤ 0) {R : Matrix pressure pressure ℝ}
    (feasible : (pressureDefect F Γ S η + R).PosDef) : Fintype.card frame ≤ R.rank := by
  refine PressureRankWitness.strict_rank_lower T independent ?_ feasible
  simpa only [zero_sub] using
    Matrix.le_iff.mp (projected_defect_nonpos_of_trial hF Γ S T X hη hQ)

/-- At an inclusive endpoint, a strictly negative trial upper form gives
the rank lower bound from the same primal trial data. -/
theorem inclusive_rank_lower_of_trial (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hQ : (-(Tᵀ * S * T - η • trialForm F (Γᵀ * T) X)).PosDef)
    {R : Matrix pressure pressure ℝ} (feasible : (pressureDefect F Γ S η + R).PosSemidef) :
    Fintype.card frame ≤ R.rank := by
  let U := Tᵀ * S * T - η • trialForm F (Γᵀ * T) X
  let G := Tᵀ * pressureDefect F Γ S η * T
  have hUpper : G ≤ U := projected_defect_le_trial hF Γ S T X hη
  have hsum : -U + (U - G) = -G := by abel
  exact PressureRankWitness.inclusive_rank_lower T
    (hsum ▸ hQ.add_posSemidef (Matrix.le_iff.mp hUpper)) feasible

omit [Fintype frame] in
/-- Using the primal trial in the coupling block leaves exactly the projected
inverse action of its residual. -/
theorem projected_coupling_sub_trial (hF : F.PosDef) (Γ : Matrix pressure primal ℝ)
    (S : Matrix pressure pressure ℝ) [Fintype complement] (N : Matrix pressure complement ℝ)
    (T : Matrix pressure frame ℝ) (X : Matrix primal frame ℝ) (η : ℝ) :
    Nᵀ * pressureDefect F Γ S η * T - (Nᵀ * S * T - η • (Nᵀ * Γ * X)) =
      -η • (Nᵀ * Γ * F⁻¹ * residual F (Γᵀ * T) X) := by
  simp only [pressureDefect, residual, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, inv_mul_mul_eq hF, neg_smul, smul_sub]
  abel

end Projection

section Coupling

variable [Fintype complement] [DecidableEq complement]

omit [DecidableEq complement] in
/-- Loewner Young inequality in a positive semidefinite metric. Its gap is
the scaled Gram of `θ • K₀ - L`. -/
theorem gram_add_le_young {H : Matrix complement complement ℝ} (hH : H.PosSemidef)
    (K₀ L : Matrix complement frame ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (K₀ + L)ᵀ * H * (K₀ + L) ≤
      (1 + θ) • (K₀ᵀ * H * K₀) + (1 + θ⁻¹) • (Lᵀ * H * L) := by
  apply Matrix.le_iff.mpr
  have gap : (1 + θ) • (K₀ᵀ * H * K₀) + (1 + θ⁻¹) • (Lᵀ * H * L) -
      (K₀ + L)ᵀ * H * (K₀ + L) = θ⁻¹ • ((θ • K₀ - L)ᵀ * H * (θ • K₀ - L)) := by
    simp only [transpose_add, transpose_sub, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, add_smul, one_smul,
      smul_sub, smul_smul, ← mul_assoc θ⁻¹ θ θ, inv_mul_cancel₀ hθ.ne', one_mul]
    abel
  rw [gap]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hH.conjTranspose_mul_mul_same (θ • K₀ - L)).smul (inv_nonneg.mpr hθ.le)

private theorem scaled_inverse_eq {M : Matrix complement complement ℝ} (hM : M.PosDef)
    {a : ℝ} (ha : 0 < a) : (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
  apply inv_eq_left_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hM.isUnit),
    mul_inv_cancel₀ ha.ne', one_smul]

/-- A certified positive scale in a coercivity comparison supplies an absolute
upper bound for the inverse. -/
theorem inverse_le_scaled_inverse {A M : Matrix complement complement ℝ} (hM : M.PosDef)
    {a : ℝ} (ha : 0 < a) (hA : a • M ≤ A) : A⁻¹ ≤ a⁻¹ • M⁻¹ := by
  have hScaled := hM.smul ha
  have hSum : a • M + (A - a • M) = A := by abel
  have hAPos : A.PosDef := hSum ▸ hScaled.add_posSemidef (Matrix.le_iff.mp hA)
  have hAct : A * A⁻¹ = 1 := mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hAPos.isUnit)
  have hTrial : trialForm A (1 : Matrix complement complement ℝ) A⁻¹ = A⁻¹ := by
    simp only [trialForm, transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      hAct, add_sub_cancel_right]
  have hOrder : trialForm A 1 A⁻¹ ≤ trialForm (a • M) 1 A⁻¹ :=
    sub_le_sub_left (gram_mono hA A⁻¹) _
  have hInv : A⁻¹ ≤ (a • M)⁻¹ := by
    simpa only [hTrial, inverseGram, transpose_one, Matrix.one_mul, Matrix.mul_one] using
      hOrder.trans (trialForm_le_inverseGram hScaled 1 A⁻¹)
  exact scaled_inverse_eq hM ha ▸ hInv

/-- Separate Gram bounds for the proposed coupling and its error give the
harmonic penalty majorant in the complementary metric. -/
theorem coupling_penalty_bound {A M : Matrix complement complement ℝ} (hM : M.PosDef)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hA : a • M ≤ A)
    (K K₀ : Matrix complement frame ℝ) {G E : Matrix frame frame ℝ}
    (hG : inverseGram M K₀ ≤ G) (hE : inverseGram M (K - K₀) ≤ E) :
    inverseGram A K ≤ a⁻¹ • ((1 + θ) • G + (1 + θ⁻¹) • E) := by
  have hK : K₀ + (K - K₀) = K := by abel
  have young := gram_add_le_young hM.inv.posSemidef K₀ (K - K₀) hθ
  rw [hK] at young
  change inverseGram M K ≤
    (1 + θ) • inverseGram M K₀ + (1 + θ⁻¹) • inverseGram M (K - K₀) at young
  calc
    inverseGram A K ≤ a⁻¹ • inverseGram M K := by
      simpa only [inverseGram, Matrix.mul_smul, Matrix.smul_mul] using
        gram_mono (inverse_le_scaled_inverse hM ha hA) K
    _ ≤ _ := smul_loewner_mono (inv_nonneg.mpr ha.le) (young.trans
      (add_le_add (smul_loewner_mono (by positivity) hG)
        (smul_loewner_mono (by positivity) hE)))

/-- A pressure Gram bound transfers to the cross Gram in the inverse metric.
The trial in the complementary metric is its exact inverse action. -/
theorem cross_inverseGram_le (hF : F.PosDef) {M : Matrix complement complement ℝ}
    (hM : M.PosDef) (C : Matrix primal complement ℝ) (R : Matrix primal frame ℝ)
    (hC : inverseGram F C ≤ M) :
    inverseGram M (Cᵀ * F⁻¹ * R) ≤ inverseGram F R := by
  let K := Cᵀ * F⁻¹ * R
  let Y := M⁻¹ * K
  have hzero : residual M K Y = 0 := by
    simp only [residual, Y, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM.isUnit), Matrix.one_mul, sub_self]
  have hExact : inverseGram M K = trialForm M K Y := by
    rw [inverseGram_eq_trial_add_residual hM K Y, hzero]
    simp [inverseGram]
  have symmetric : F⁻¹ᵀ = F⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hF.inv.isHermitian.eq
  have hGap : inverseGram F R =
      trialForm (inverseGram F C) K Y + inverseGram F (R - C * Y) := by
    simp only [inverseGram, trialForm, K, transpose_mul, transpose_transpose, transpose_sub,
      symmetric, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  calc
    inverseGram M K = trialForm M K Y := hExact
    _ ≤ trialForm (inverseGram F C) K Y := sub_le_sub_left (gram_mono hC Y) _
    _ ≤ inverseGram F R := by
      rw [hGap]
      exact le_add_of_nonneg_right (gram_nonneg hF.inv.posSemidef _)

/-- For a global complementary pressure bound `p`, the inverse Gram
of the cross residual is bounded by `η² p` times the residual Gram bound. -/
theorem coupling_error_gram_le (hF : F.PosDef) {M : Matrix complement complement ℝ}
    (hM : M.PosDef) (C : Matrix primal complement ℝ) (R : Matrix primal frame ℝ)
    (η : ℝ) {p : ℝ} (hp : 0 ≤ p) (hC : inverseGram F C ≤ p • M)
    {E : Matrix frame frame ℝ} (hE : inverseGram F R ≤ E) :
    inverseGram M (-η • (Cᵀ * F⁻¹ * R)) ≤ (η ^ 2 * p) • E := by
  obtain rfl | hpos := hp.eq_or_lt
  · have hGramZero : inverseGram F C = 0 :=
      le_antisymm (by simpa only [zero_smul] using hC) (gram_nonneg hF.inv.posSemidef C)
    have hCzero : C = 0 := by
      ext i j
      have hcol : C.col j = 0 := by
        by_contra hne
        have positive := hF.inv.dotProduct_mulVec_pos hne
        rw [star_trivial, dotProduct_mulVec] at positive
        exact positive.ne' (congrArg (fun G : Matrix complement complement ℝ => G j j) hGramZero)
      exact congrFun hcol i
    simp [hCzero, inverseGram]
  · have weighted := (cross_inverseGram_le hF (hM.smul hpos) C R hC).trans hE
    have scaled : inverseGram M (Cᵀ * F⁻¹ * R) ≤ p • E := by
      have h := smul_loewner_mono hpos.le weighted
      simpa only [inverseGram, scaled_inverse_eq hM hpos, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using h
    have h := smul_loewner_mono (sq_nonneg η) scaled
    simpa only [inverseGram, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← pow_two, neg_sq] using h

end Coupling

namespace Examples

/-- For any positive Euclidean squared-norm tolerance, an SPD scalar problem
has a smaller squared residual norm and unit inverse-energy Gram. -/
theorem arbitrarily_small_residual_has_unit_inverse_energy {δ : ℝ} (hδ : 0 < δ) :
    ∃ F B : Matrix (Fin 1) (Fin 1) ℝ, F.PosDef ∧
      ((residual F B 0)ᵀ * residual F B 0) 0 0 < δ ∧
      inverseGram F (residual F B 0) = 1 := by
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  let t := min δ 1 / 2
  have hmin : 0 < min δ 1 := lt_min hδ zero_lt_one
  have ht : 0 < t := div_pos hmin (by norm_num)
  have htlt : t < min δ 1 := div_lt_self hmin (by norm_num)
  have hsq : 0 < t ^ 2 := pow_pos ht _
  have hsmall : t ^ 2 < δ := by
    rw [pow_two]
    have hle : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left (htlt.le.trans (min_le_right _ _)) ht.le
    exact (by simpa only [mul_one] using hle : t * t ≤ t).trans_lt
      (htlt.trans_le (min_le_left _ _))
  have hI : I.PosDef := PosDef.one
  refine ⟨t ^ 2 • I, t • I, hI.smul hsq, ?_, ?_⟩
  · simpa [I, residual, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two] using hsmall
  · calc
      _ = ((t ^ 2)⁻¹ * (t * t)) • I := by
        simp only [residual, Matrix.mul_zero, sub_zero, inverseGram, scaled_inverse_eq hI hsq,
          I, inv_one, transpose_smul, transpose_one, Matrix.mul_smul, smul_smul,
          Matrix.mul_one]
        congr 1
        ac_rfl
      _ = 1 := by rw [← pow_two, inv_mul_cancel₀ hsq.ne', one_smul]

/-- The exact directional residual Gram certifies a positive corrected
defect. Replacing it by its valid scalar majorant makes the same test fail. -/
theorem localization_changes_decision :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3 / 4]
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![99 / 100, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 50, 0]
    let Q := trialForm I I X
    let E := inverseGram I (residual I I X)
    let U := (1 / 16 : ℝ) • I
    Q = diagonal ![1, 15 / 16] ∧ E = diagonal ![0, 1 / 16] ∧ E ≤ U ∧
      Q + E = inverseGram I I ∧ (S - (Q + E) + C).PosDef ∧ ¬(S - (Q + U) + C).PosDef := by
  intro I X S C Q E U
  have hI : I.PosDef := PosDef.one
  have hQ : Q = diagonal ![1, 15 / 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, I, X, trialForm, Matrix.mul_apply, Fin.sum_univ_two, diagonal, Matrix.one_apply]
  have hE : E = diagonal ![0, 1 / 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, I, X, residual, inverseGram, Matrix.mul_apply, Fin.sum_univ_two, diagonal,
        Matrix.one_apply]
  refine ⟨hQ, hE, ?_, (inverseGram_eq_trial_add_residual hI I X).symm, ?_, ?_⟩
  · have hgap : U - E = diagonal ![1 / 16, 0] := by
      rw [hE]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [U, I, diagonal, Matrix.one_apply]
    rw [Matrix.le_iff, hgap]
    exact PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  · have hgap : S - (Q + E) + C = diagonal ![1 / 100, 1] := by
      rw [hQ, hE]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [S, C, diagonal]
    rw [hgap]
    exact PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  · intro h
    have h00 : 0 < (S - (Q + U) + C) 0 0 := h.diag_pos
    rw [hQ] at h00
    norm_num [S, U, I, C] at h00

end Examples

/-- info: 'Mhd.PressureTrialEnclosure.inverseGram_eq_trial_add_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverseGram_eq_trial_add_residual

/-- info: 'Mhd.PressureTrialEnclosure.inverseGram_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverseGram_bounds

/-- info: 'Mhd.PressureTrialEnclosure.projected_defect_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projected_defect_bounds

/-- info: 'Mhd.PressureTrialEnclosure.projected_defect_nonpos_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projected_defect_nonpos_of_trial

/-- info: 'Mhd.PressureTrialEnclosure.strict_rank_lower_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_rank_lower_of_trial

/-- info: 'Mhd.PressureTrialEnclosure.inclusive_rank_lower_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_rank_lower_of_trial

/-- info: 'Mhd.PressureTrialEnclosure.projected_coupling_sub_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projected_coupling_sub_trial

/-- info: 'Mhd.PressureTrialEnclosure.coupling_penalty_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coupling_penalty_bound

/-- info: 'Mhd.PressureTrialEnclosure.coupling_error_gram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coupling_error_gram_le

/-- info: 'Mhd.PressureTrialEnclosure.Examples.arbitrarily_small_residual_has_unit_inverse_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.arbitrarily_small_residual_has_unit_inverse_energy

/-- info: 'Mhd.PressureTrialEnclosure.Examples.localization_changes_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.localization_changes_decision

end

end Mhd.PressureTrialEnclosure
