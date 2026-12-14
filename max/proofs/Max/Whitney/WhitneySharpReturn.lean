import Max.Whitney.WhitneyReturnFanCover
import Max.Whitney.WhitneyReturnDeterminant
import Max.Whitney.WhitneyWriteHaloControlsMatrix

/-! # The sharp two-run Whitney boundary

The return through center with thirteen excursions to fan 1, followed by the fixed
projector for fan 3, has a positive definite loss and one tight line. We check its
rational loss solve and its normalized coefficient against the original Gram transfers.
-/

namespace Max.WhitneySharpReturn

open Matrix
open WhitneyFiniteReturnControls (Gram Coordinates G0 A01 A10 A03 A30 U1 U3 f etaSq)
open WhitneyReturnRuns (Peripheral)
open RemeshingWhitneyControls (realMat realVec pullback)

set_option autoImplicit false
noncomputable section

/-- Fixed center projector for each peripheral round trip. -/
def fixedCenter : Peripheral → Gram
  | .one => (1 / 66 : ℚ) • !![38, 56, 28, 56, 28;
       19, 28, 14, 28, 14;
       7, -14, 26, -14, -40;
       0, 0, 0, 0, 0;
       -7, 14, -26, 14, 40]
  | .three => (1 / 66 : ℚ) • !![38, -28, -56, -28, -56;
       -7, 26, -14, -40, -14;
       -19, 14, 28, 14, 28;
       7, -26, 14, 40, 14;
       0, 0, 0, 0, 0]

/-- The closure operator with its first depth held fixed. -/
def sharpReturn : Gram := fixedCenter .three * U1 ^ 13

/-- Difference of the two squared endpoint norms. -/
def lossMatrix (W : Gram) : Gram := G0 - Wᵀ * G0 * W

/-- The final signed read minus its initial value, written as a column. -/
def driftColumn (W : Gram) : Coordinates := (W - 1)ᵀ *ᵥ f

/-- The exact normalized boundary coefficient. -/
def sharpGain : ℚ :=
  1786654695277981855743494084577977474514096231492771918800637438680421481150684022238148491452325849460956813620866427386216504537694486463884412234197419 /
  1527111395465718282227166089260063090653711582862927223410660394329853965119123727506855726648915523974048081083589038161766464720962023419772625607151681

/-- The loss representer; the numerator is the primitive 503-bit integer direction. -/
def representer : Coordinates :=
  (1 / 56422200318616718254382412631873988765037472191338098677301988317486096912519884924900843570888468557135466291858418522262640407774970238163694480380908 : ℚ) • ![21922283946614742681804443338135218755423967726573856666765219837855262925477729416977173535410349309649973825554840273722287220304677829111492814823872,
      11207670456643542448879162621656083405158024498877010957437441425620265665928296797544905243977637868435163432587931459730055593184421544992345088114459,
      -778384535461263813778279097311992567467922077576551673670709349902323889026455039140700306532393903636231007832397519516447758297603352710201573610513,
      246528483336171107976940952588474027446040635590082624054831506692634203189432089056318476272463213610176519810511322868911983032082630436598680702523,
      10182757437846107527123942571755616810244061785710376659711900569025307573712409669347886461172780751188755904945022617344695851854735561845544833801423]

private def power13 (U : Gram) : Gram :=
  let two := mulᵣ U U
  let four := mulᵣ two two
  let six := mulᵣ four two
  let twelve := mulᵣ six six
  mulᵣ twelve U

private theorem power13_eq (U : Gram) : power13 U = U ^ 13 := by
  simp only [power13, mulᵣ_eq]
  noncomm_ring

private def evaluatedReturn : Gram :=
  mulᵣ (fixedCenter .three) (power13 (mulᵣ A01 A10))

private theorem sharpReturn_eq : sharpReturn = evaluatedReturn := by
  rw [sharpReturn, U1, WhitneyFiniteReturnControls.transfer_matrices.2.1,
    WhitneyFiniteReturnControls.transfer_matrices.1, evaluatedReturn, mulᵣ_eq, power13_eq, mulᵣ_eq]

private def evaluatedLoss : Gram :=
  G0 - mulᵣ (mulᵣ evaluatedReturnᵀ G0) evaluatedReturn

private def evaluatedDrift : Coordinates := mulVecᵣ (evaluatedReturn - 1)ᵀ f

private theorem loss_eq : lossMatrix sharpReturn = evaluatedLoss := by
  simp only [lossMatrix, sharpReturn_eq, evaluatedLoss, mulᵣ_eq]

private theorem drift_eq : driftColumn sharpReturn = evaluatedDrift := by
  simp only [driftColumn, sharpReturn_eq, evaluatedDrift, mulVecᵣ_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem solve_sharp : lossMatrix sharpReturn *ᵥ representer = driftColumn sharpReturn := by
  rw [loss_eq, drift_eq, ← mulVecᵣ_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gain_sharp : driftColumn sharpReturn ⬝ᵥ representer = sharpGain * etaSq := by
  rw [drift_eq, WhitneyFiniteReturnControls.etaSq_value, ← dotProductᵣ_eq]
  decide +kernel

private def lossFactors := FanBridgeGain.ldlL 5 (FanBridgeGain.rowsOf evaluatedLoss)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLoss_posDef : (realMat (lossMatrix sharpReturn)).PosDef := by
  rw [loss_eq]
  apply WhitneyWriteHaloControlsMatrix.realPosDef_of_unit_upper_factor
    (U := (FanBridgeGain.ofL lossFactors.1)ᵀ) (d := FanBridgeGain.vecL lossFactors.2)
  · simp only [pullback, transpose_transpose, ← mulᵣ_eq]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


/-- At the sharp coefficient of a positive loss, square completion identifies
the full equality set, including the zero input. -/
theorem rankOne_boundary {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : D.PosDef) {d v : ι → ℝ} (solve : D *ᵥ v = d)
    {c : ℝ} (sharp : d ⬝ᵥ v = c) (hc : 0 < c) (x : ι → ℝ) :
    (d ⬝ᵥ x) ^ 2 ≤ c * (x ⬝ᵥ (D *ᵥ x)) ∧
    ((d ⬝ᵥ x) ^ 2 = c * (x ⬝ᵥ (D *ᵥ x)) ↔ ∃ t : ℝ, x = t • v) := by
  have symm : Dᵀ = D := by simpa using hD.isHermitian.eq
  have dual : v ⬝ᵥ (D *ᵥ x) = d ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symm, solve]
  let y := x - ((d ⬝ᵥ x) / c) • v
  have complete : c * (y ⬝ᵥ (D *ᵥ y)) = c * (x ⬝ᵥ (D *ᵥ x)) - (d ⬝ᵥ x) ^ 2 := by
    simp only [y, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, solve, dual, dotProduct_comm x d, dotProduct_comm v d, sharp]
    field_simp
    ring
  have nonneg : 0 ≤ y ⬝ᵥ (D *ᵥ y) := by simpa using hD.posSemidef.dotProduct_mulVec_nonneg y
  refine ⟨by linarith [mul_nonneg hc.le nonneg], ?_⟩
  constructor
  · intro eq
    have zero : y = 0 := by
      by_contra h
      have pos : 0 < y ⬝ᵥ (D *ᵥ y) := by simpa using hD.dotProduct_mulVec_pos h
      linarith [mul_pos hc pos]
    exact ⟨_, sub_eq_zero.mp zero⟩
  · rintro ⟨t, rfl⟩
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, solve,
      dotProduct_comm v d, sharp]
    ring

open WhitneyReturnFanCover (centerMetric centerRead centerMetric_apply centerRead_apply)
open WhitneyReturnFanSpectrum (ReturnMatrix)

def terminalDrift (W : ReturnMatrix) (x : Fin 5 → ℝ) : ℝ :=
  centerRead (W *ᵥ x) - centerRead x

def terminalLoss (W : ReturnMatrix) (x : Fin 5 → ℝ) : ℝ :=
  centerMetric x x - centerMetric (W *ᵥ x) (W *ᵥ x)

theorem terminalDrift_cast (W : Gram) (x : Fin 5 → ℝ) :
    terminalDrift (realMat W) x = realVec (driftColumn W) ⬝ᵥ x := by
  rw [terminalDrift, centerRead_apply, centerRead_apply, driftColumn,
    ← RemeshingWhitneyControls.realMat_mulVec, WhitneyWriteHaloControlsMatrix.realMat_transpose,
    WhitneyWriteHaloControlsMatrix.realMat_sub]
  change _ = (((realMat W - (Rat.castHom ℝ).mapMatrix (1 : Gram))ᵀ *ᵥ realVec f) ⬝ᵥ x)
  rw [map_one, mulVec_transpose, vecMul_sub, vecMul_one, sub_dotProduct, ← dotProduct_mulVec]
  rfl

theorem terminalLoss_cast (W : Gram) (x : Fin 5 → ℝ) :
    terminalLoss (realMat W) x = x ⬝ᵥ (realMat (lossMatrix W) *ᵥ x) := by
  rw [terminalLoss, centerMetric_apply, centerMetric_apply, lossMatrix,
    WhitneyWriteHaloControlsMatrix.realMat_sub, sub_mulVec, dotProduct_sub]
  congr 1
  exact (RemeshingWhitneyControls.squaredEnergy_pullback (realMat W) (realMat G0) x).symm.trans
    (congrArg (fun M => x ⬝ᵥ (M *ᵥ x))
      (WhitneyWriteHaloControlsMatrix.realMat_pullback W G0).symm)

/-- Real state-level comparison and the exact equality line, with the normalized read scale. -/
theorem sharp_boundary (x : Fin 5 → ℝ) :
    terminalDrift (realMat sharpReturn) x ^ 2 ≤
        ((sharpGain * etaSq : ℚ) : ℝ) * terminalLoss (realMat sharpReturn) x ∧
      (terminalDrift (realMat sharpReturn) x ^ 2 =
        ((sharpGain * etaSq : ℚ) : ℝ) * terminalLoss (realMat sharpReturn) x ↔
          ∃ t : ℝ, x = t • realVec representer) := by
  rw [terminalDrift_cast, terminalLoss_cast]
  apply rankOne_boundary sharpLoss_posDef
  · rw [RemeshingWhitneyControls.realMat_mulVec, solve_sharp]
  · rw [← gain_sharp]
    exact ((Rat.castHom ℝ).map_dotProduct _ _).symm
  · exact_mod_cast (show (0 : ℚ) < sharpGain * etaSq by
      rw [WhitneyFiniteReturnControls.etaSq_value]
      decide +kernel)

theorem representer_ne_zero : realVec representer ≠ 0 := by
  intro eq
  have h := congrFun eq 0
  change ((representer 0 : ℚ) : ℝ) = 0 at h
  have hn : representer 0 ≠ 0 := by decide +kernel
  exact hn (by exact_mod_cast h)

/-- A finite storage closure may test a fixed suffix prematurely: the incoming
state on the sharp equality line still has a nonzero moving component. -/
theorem moving_before_fixed :
    let r := (1 - fixedCenter .three) *ᵥ (U1 ^ 13 *ᵥ representer)
    296971 / 1000000 < r 0 ∧ r 0 < 296972 / 1000000 := by
  dsimp only
  rw [U1, WhitneyFiniteReturnControls.transfer_matrices.2.1,
    WhitneyFiniteReturnControls.transfer_matrices.1, ← power13_eq, ← mulᵣ_eq]
  simp only [← mulVecᵣ_eq]
  decide +kernel

end

end Max.WhitneySharpReturn
