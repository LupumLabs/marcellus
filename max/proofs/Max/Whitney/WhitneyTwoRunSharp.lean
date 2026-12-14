import Max.Whitney.WhitneyTwoRunRationalCover
import Max.Whitney.WhitneyTwoRunRationalChecks
import Max.Whitney.WhitneySharpReturnLimit

/-! # Exact sharp gain of both Whitney two-run languages

The adaptive rational polytopes include every independent pair of integral peripheral
repeat depths. A positive-weight strictly certified vertex makes the comparison strict
at every nonzero finite input. The center-bridged mixed limit gives the common supremum.
-/

namespace Max.WhitneyTwoRunSharp

open Matrix
open WhitneyFiniteReturnControls (Gram Coordinates G0 f etaSq)
open WhitneySharpReturn (sharpGain sharpReturn representer terminalDrift terminalLoss lossMatrix driftColumn)
open WhitneyReturnRuns
open WhitneyReturnFanTransfer (Coord transfer state)
open WhitneyReturnFanCover (centerMetric centerRead)
open WhitneyFiniteReturnCover (endpointSlack mix)
open WhitneyTwoRunRationalData
open WhitneyTwoRunRationalCover
open RemeshingWhitneyControls (realMat realVec pullback)
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev coefficient : ℝ := ((sharpGain * etaSq : ℚ) : ℝ)
private abbrev op (W : Gram) : Module.End ℝ (Coord .center) := Matrix.toLinAlgEquiv' (realMat W)

private theorem coefficient_pos : 0 < coefficient := by
  exact_mod_cast (show (0 : ℚ) < sharpGain * etaSq by
    rw [WhitneyFiniteReturnControls.etaSq_value]
    decide +kernel)

theorem factorCheck_sound (H : Gram) (s : Bool) (h : factorCheck H s = true) :
    (realMat H).PosSemidef ∧ (s = true → (realMat H).PosDef) := by
  let r := FanBridgeGain.ldlL 5 (FanBridgeGain.rowsOf H)
  let U := (FanBridgeGain.ofL r.1)ᵀ
  let d := FanBridgeGain.vecL r.2
  simp only [factorCheck, decide_eq_true_eq] at h
  obtain ⟨hfac, lower, diag, nonneg, pos, _⟩ := h
  have factor : H = pullback U (diagonal d) := by
    simpa only [U, d, r, pullback, transpose_transpose, mulᵣ_eq] using hfac
  constructor
  · rw [factor, WhitneyWriteHaloControlsMatrix.realMat_pullback,
      WhitneyWriteHaloControlsMatrix.realMat_diagonal]
    have posd : (diagonal (realVec d)).PosSemidef := PosSemidef.diagonal fun i =>
      (Rat.cast_nonneg.mpr (nonneg i))
    simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
      posd.conjTranspose_mul_mul_same (realMat U)
  · intro strict
    exact WhitneyWriteHaloControlsMatrix.realPosDef_of_unit_upper_factor factor lower diag
      (pos strict)

private theorem cast_rankOne (d : Coordinates) :
    realMat (vecMulVec d d) = vecMulVec (realVec d) (realVec d) := by
  ext i j
  exact Rat.cast_mul _ _

private theorem slack_diag (W : Gram) (x : Coord .center) :
    endpointSlack centerMetric centerRead coefficient LinearMap.id (op W) x x =
      x ⬝ᵥ (realMat (slackMatrix W) *ᵥ x) := by
  rw [WhitneyFiniteReturnCover.endpointSlack_diag]
  simp only [RemeshingSignedReturn.lossForm_apply, RemeshingSignedReturn.defect_apply,
    LinearMap.id_apply, op, Matrix.toLinAlgEquiv'_apply]
  change coefficient * terminalLoss (realMat W) x - terminalDrift (realMat W) x ^ 2 = _
  rw [WhitneySharpReturn.terminalLoss_cast, WhitneySharpReturn.terminalDrift_cast]
  have H : slackMatrix W = (sharpGain * etaSq) • lossMatrix W -
      vecMulVec (driftColumn W) (driftColumn W) := by
    simp only [slackMatrix, lossMatrix, driftColumn, WhitneyFiniteReturnControls.etaSq_value,
      mulᵣ_eq, mulVecᵣ_eq]
  have scale : realMat ((sharpGain * etaSq) • lossMatrix W) =
      coefficient • realMat (lossMatrix W) :=
    Matrix.map_smul' (Rat.castHom ℝ) _ _ (map_mul _)
  rw [H, WhitneyWriteHaloControlsMatrix.realMat_sub, scale, cast_rankOne]
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, vecMulVec_mulVec,
    smul_eq_mul, dotProduct_comm x (realVec (driftColumn W))]
  rw [op_smul_eq_mul, sq]

private theorem op_sum {ι : Type*} [Fintype ι] (w : ι → ℚ) (M : ι → Gram) :
    op (∑ i, w i • M i) = mix (fun i => (w i : ℝ)) (fun i => op (M i)) := by
  simp only [op, realMat_sum, map_sum, map_smul, mix]

/-- Run depths are named after the peripheral, independently of its chronological position. -/
def runs (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) : Runs p :=
  match p with
  | .one => .next n₁ b (.last n₃)
  | .three => .next n₃ b (.last n₁)

private theorem op_pow (W : Gram) (n : ℕ) : op (W ^ n) = op W ^ n := by
  change Matrix.toLinAlgEquiv' ((Rat.castHom ℝ).mapMatrix (W ^ n)) = _
  rw [map_pow, map_pow]
  rfl

private theorem op_turn (p : Peripheral) : op (turn p) = transfer.excursion p := by
  rw [op, turn_eq, WhitneyReturnFanTransfer.excursion_eq]

theorem runs_eq (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) :
    (runs p b n₁ n₃).linearReturn transfer =
      op (product p b (turn .one ^ n₁) (turn .three ^ n₃)) := by
  have opmul (A B : Gram) : op (A * B) = op A * op B := by
    rw [op, RemeshingWhitneyControls.realMat_mul, map_mul]
  cases p <;> simp only [runs, Runs.linearReturn, Runs.linearTail, product, mulᵣ_eq, opmul,
    op_pow, op_turn, enter_eq, leave_eq, bridge_eq, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  all_goals rfl

private theorem product_strict (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) (x : Coord .center)
    (hx : x ≠ 0) :
    0 < endpointSlack centerMetric centerRead coefficient LinearMap.id
      (op (product p b (turn .one ^ n₁) (turn .three ^ n₃))) x x := by
  obtain ⟨w, hw, hs, ⟨j, hj, hstrict⟩, hprod⟩ := twoPower_mix p b n₁ n₃
  rw [hprod, op_sum]
  have localSign (k : LeafIndex) := factorCheck_sound _ _ (leaf_check p b k.1 k.2)
  apply WhitneyFiniteReturnCover.mixture_strict_of_branch WhitneyReturnFanCover.centerMetric_psd coefficient_pos.le
    (fun i => by exact_mod_cast hw i) (by exact_mod_cast hs) x (j := j)
  · intro i
    rw [slack_diag]
    simpa using (localSign i).1.dotProduct_mulVec_nonneg x
  · exact_mod_cast hj
  · rw [slack_diag]
    simpa using ((localSign j).2 hstrict).dotProduct_mulVec_pos hx

/-- Every nonzero state satisfies the strict terminal inequality at each finite pair,
even though the coefficient is attained on a one-dimensional line in the closure. -/
theorem run_strict (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) (x : Coord .center) (hx : x ≠ 0) :
    let W := (runs p b n₁ n₃).linearReturn transfer
    (centerRead (W x) - centerRead x) ^ 2 <
      ((sharpGain * etaSq : ℚ) : ℝ) * (centerMetric x x - centerMetric (W x) (W x)) := by
  dsimp only
  have h := product_strict p b n₁ n₃ x hx
  rw [← runs_eq, WhitneyFiniteReturnCover.endpointSlack_diag] at h
  simpa only [RemeshingSignedReturn.lossForm_apply, RemeshingSignedReturn.defect_apply,
    LinearMap.id_apply] using sub_pos.mp h

open WhitneyReturnFanCover (runWord run_on_fields)
open RemeshingProjectionCycle (wordMap loss word_loss)

/-- The strict comparison on the assembled Whitney fields, with chronological
projection order and the full squared norm loss. -/
theorem physical_run_strict (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) (x : Coord .center)
    (hx : x ≠ 0) :
    let word := runWord (runs p b n₁ n₃)
    let y := state .center x
    ⟪WhitneyFanGeometry.read, wordMap word y - y⟫_ℝ ^ 2 <
      ((sharpGain * etaSq : ℚ) : ℝ) * (2 * loss word y) := by
  dsimp only
  rw [word_loss, run_on_fields, inner_sub_right]
  simpa only [centerRead, centerMetric, LinearMap.comp_apply, LinearMap.BilinForm.comp_apply,
    innerₗ_apply_apply, real_inner_self_eq_norm_sq] using run_strict p b n₁ n₃ x hx

/-- State inequality for all finite, exactly two-run words, with either bridge and
orientation. Zero inputs are included. -/
def Admits (k : ℝ) : Prop :=
  ∀ (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) (x : Coord .center),
    let W := (runs p b n₁ n₃).linearReturn transfer
    (centerRead (W x) - centerRead x) ^ 2 ≤
      k * (etaSq : ℝ) * (centerMetric x x - centerMetric (W x) (W x))

/-- The least uniform normalized coefficient of all finite two-run comparisons is
the exact gain at the mixed closure operator. -/
theorem sharpGain_isLeast : IsLeast {k : ℝ | Admits k} (sharpGain : ℝ) := by
  constructor
  · intro p b n₁ n₃ x
    by_cases hx : x = 0
    · subst x
      simp
    · exact (by simpa only [Rat.cast_mul] using (run_strict p b n₁ n₃ x hx).le)
  · intro k hk
    by_contra! h
    obtain ⟨m, hm⟩ := (WhitneySharpReturn.smaller_gain_eventually_fails h).exists
    have admitted := hk .one .throughCenter 12 m (realVec representer)
    have typed := WhitneySharpReturn.twoCenterRuns_word .one 12 m
    change (runs .one .throughCenter 12 m).linearReturn transfer =
      Matrix.toLinAlgEquiv' (realMat WhitneyFiniteReturnControls.U3 ^ (m+1) *
        realMat WhitneyFiniteReturnControls.U1 ^ 13) at typed
    dsimp only at admitted
    rw [typed] at admitted
    simp only [Matrix.toLinAlgEquiv'_apply] at admitted
    exact (not_lt_of_ge admitted) hm

/-- The run grammar has exactly two runs precisely for a single switch. -/
theorem one_switch_iff {p : Peripheral} (r : Runs p) :
    r.switches = 1 ↔ ∃ b n₁ n₃, r = runs p b n₁ n₃ := by
  constructor
  · intro count
    cases r with
    | last n => simp [Runs.switches] at count
    | next n b rest =>
      cases rest with
      | last m =>
        cases p with
        | one => exact ⟨b, n, m, rfl⟩
        | three => exact ⟨b, m, n, rfl⟩
      | next m c rest => simp [Runs.switches] at count
  · rintro ⟨b, n₁, n₃, rfl⟩
    cases p <;> rfl

/-- Endpoint comparison in the form consumed by the all-length physical cover. -/
theorem one_switch_psd {p : Peripheral} (r : Runs p) (count : r.switches = 1) :
    (endpointSlack centerMetric centerRead ((sharpGain * etaSq : ℚ) : ℝ) LinearMap.id
      (r.linearReturn transfer)).IsPosSemidef := by
  obtain ⟨b, n₁, n₃, rfl⟩ := (one_switch_iff r).mp count
  apply (WhitneyFiniteReturnCover.endpointSlack_psd_iff WhitneyReturnFanCover.centerMetric_psd.isSymm _).mpr
  intro x
  simpa only [RemeshingSignedReturn.lossForm_apply, RemeshingSignedReturn.defect_apply,
    LinearMap.id_apply, Rat.cast_mul] using sharpGain_isLeast.1 p b n₁ n₃ x

/-- Using anchor zero also on the fixed suffix admits a nonphysical ray with
strictly negative slack, witnessed by a small integer state. -/
theorem coarse_fixed_refused :
    let W := product .one .direct (tailVertex .one false 1) (tailVertex .three false 0)
    let x : Coordinates := ![5000, 2258, -166, -242, 2334]
    (-3230 : ℚ) < x ⬝ᵥ (slackMatrix W *ᵥ x) ∧ x ⬝ᵥ (slackMatrix W *ᵥ x) < -3229 := by
  dsimp only
  simp only [← mulVecᵣ_eq, ← dotProductᵣ_eq]
  decide +kernel

/-- Each of four orientation/bridge choices has 39 rational products, with one
rank-four factorization and 38 positive definite factorizations. -/
theorem leaf_counts :
    Fintype.card LeafIndex = 39 ∧
      (Finset.univ.filter fun k : LeafIndex => strictLeaf k.1 k.2 = true).card = 38 ∧
      (Finset.univ.filter fun k : LeafIndex => strictLeaf k.1 k.2 = false).card = 1 := by
  decide +kernel

end

end Max.WhitneyTwoRunSharp

/-- info: 'Max.WhitneyTwoRunSharp.sharpGain_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTwoRunSharp.sharpGain_isLeast

/-- info: 'Max.WhitneyTwoRunSharp.physical_run_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTwoRunSharp.physical_run_strict
