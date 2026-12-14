import Navier.Stokes3Analytic.TransientGain.WitnessData
import Mathlib.Tactic.Ring

/-! Evaluation of the physical energy form on the seven-mode witness. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

theorem rowDot_real (u v : RationalRow) :
    rowDot (rowReal u) (rowReal v) = ((rowDot u v : ℚ) : ℝ) := by
  simp only [rowDot, rowReal, Rat.cast_sum, Rat.cast_mul]

private theorem rowDot_mul_left (u v : RealRow) (c : ℝ) :
    rowDot (fun k => c * u k) v = c * rowDot u v := by
  simp only [rowDot, mul_assoc, Finset.mul_sum]

private theorem rowDot_mul_right (u v : RealRow) (c : ℝ) :
    rowDot u (fun k => c * v k) = c * rowDot u v := by
  simp only [rowDot, mul_left_comm, ← Finset.mul_sum]

private theorem rowDot_sub (u v w : RealRow) :
    rowDot u (fun k => v k - w k) = rowDot u v - rowDot u w := by
  simp only [rowDot, mul_sub, Finset.sum_sub_distrib]

private theorem rowDot_sum (u : RealRow) (v : Fin 7 → RealRow) :
    rowDot u (fun k => ∑ i, v i k) = ∑ i, rowDot u (v i) := by
  simp only [rowDot, Finset.mul_sum]
  exact Finset.sum_comm

theorem shiftedFrequency_eq (l : Mode) :
    shiftedFrequency l = fun j => (Real.pi / 960) * rowReal (rationalNormal l) j := by
  funext j
  simp only [shiftedFrequency, rowReal, rationalNormal, Rat.cast_intCast]

/-- Squared amplitude in the Cartesian Fourier norm, before real-pair normalization. -/
def witnessNormSqQ : ℚ := ∑ i, rowDot (witnessRows i) (witnessRows i)

noncomputable def witnessNormSq : ℝ := ∑ i, rowDot (rowReal (witnessRows i)) (rowReal (witnessRows i))

theorem witnessNormSq_eq : witnessNormSq = (witnessNormSqQ : ℝ) := by
  simp only [witnessNormSq, witnessNormSqQ, Rat.cast_sum, rowDot_real]

/-- Squared physical shifted gradient, divided by `π²`. -/
def witnessGradientSqQ : ℚ :=
  (∑ i, rowDot (rationalNormal (witnessModes i)) (rationalNormal (witnessModes i)) *
    rowDot (witnessRows i) (witnessRows i)) / 960 ^ 2

noncomputable def witnessGradientSq : ℝ :=
  ∑ i, rowDot (shiftedFrequency (witnessModes i)) (shiftedFrequency (witnessModes i)) *
    rowDot (rowReal (witnessRows i)) (rowReal (witnessRows i))

theorem witnessGradientSq_eq : witnessGradientSq = Real.pi ^ 2 * (witnessGradientSqQ : ℝ) := by
  let a (i : Fin 7) := rationalNormal (witnessModes i)
  calc
    witnessGradientSq = (Real.pi / 960) ^ 2 * ∑ i : Fin 7,
        ((rowDot (a i) (a i) : ℚ) : ℝ) * ((rowDot (witnessRows i) (witnessRows i) : ℚ) : ℝ) := by
      rw [witnessGradientSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, shiftedFrequency_eq, rowDot_mul_left, rowDot_mul_right, rowDot_real]
      ring
    _ = _ := by
      simp only [a, witnessGradientSqQ, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum,
        Rat.cast_mul]
      ring

/-- The action of the shifted generator before the output Leray projection.
`a_l` denotes the real coefficient in the odd base convention `ẑ_l = -i a_l`. -/
noncomputable def unprojectedAction (a : Mode → RealRow) (l : Mode) : RealRow := fun k =>
  let d := shiftedFrequency l
  (-(rowDot d d / 20) * rowReal (witness l) k) -
    (∑ j : Fin 7,
      let v := rowReal (witnessRows j)
      let z := a (l - witnessModes j)
      z k * rowDot d v + v k * rowDot d z)

/-- Real self-pairing of the full generator on this finite witness.
The witness is orthogonal to the output projection correction on each tested row. -/
noncomputable def sparseForm (a : Mode → RealRow) : ℝ :=
  ∑ i, rowDot (rowReal (witnessRows i)) (unprojectedAction a (witnessModes i))

noncomputable def trialForm (base : Mode → RationalRow) : ℝ :=
  sparseForm (fun l => rowReal (base l))

/-- One signed ordered pair uses the output normal in both contractions. -/
def pairTerm {R : Type*} [AddCommMonoid R] [Mul R]
    (d u v z : Fin 3 → R) : R :=
  rowDot u z * rowDot d v + rowDot u v * rowDot d z

private theorem rowDot_pairTerm (d u v z : RealRow) :
    rowDot u (fun k => z k * rowDot d v + v k * rowDot d z) = pairTerm d u v z := by
  simp only [rowDot, pairTerm, mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]

private theorem pairTerm_mul_normal (d u v z : RealRow) (c : ℝ) :
    pairTerm (fun k => c * d k) u v z = c * pairTerm d u v z := by
  simp only [pairTerm, rowDot_mul_left]
  ring

private theorem pairTerm_real (d u v z : RationalRow) :
    pairTerm (rowReal d) (rowReal u) (rowReal v) (rowReal z) = ((pairTerm d u v z : ℚ) : ℝ) := by
  simp only [pairTerm, rowDot_real, Rat.cast_add, Rat.cast_mul]

/-- The convection coefficient of `π`, including all `7 × 7` ordered pairs. -/
def convectionCoeffQ (a : Mode → RationalRow) (rows : Fin 7 → RationalRow) : ℚ :=
  -(∑ i : Fin 7, ∑ j : Fin 7,
    pairTerm (rationalNormal (witnessModes i)) (rows i) (rows j)
      (a (witnessModes i - witnessModes j))) / 960

/-- The coefficient of `π` for a real base on the tested difference modes. -/
noncomputable def convectionCoeff (a : Mode → RealRow) : ℝ :=
  -(∑ i : Fin 7, ∑ j : Fin 7,
    pairTerm (rowReal (rationalNormal (witnessModes i)))
      (rowReal (witnessRows i)) (rowReal (witnessRows j))
      (a (witnessModes i - witnessModes j))) / 960

theorem convectionCoeff_eq_cast (base : Mode → RationalRow) :
    convectionCoeff (fun l => rowReal (base l)) = (convectionCoeffQ base witnessRows : ℝ) := by
  simp only [convectionCoeff, convectionCoeffQ, pairTerm_real, Rat.cast_div, Rat.cast_neg,
    Rat.cast_sum, Rat.cast_ofNat]

def trialConvectionCoefficient : ℚ := convectionCoeffQ trialOnDifferences witnessRows

def witnessDiffusionCoefficient : ℚ := witnessGradientSqQ / 20

theorem sparseForm_congr {a b : Mode → RealRow} (h : ∀ l ∈ witnessDifferences, a l = b l) :
    sparseForm a = sparseForm b := by
  unfold sparseForm
  refine Finset.sum_congr rfl fun i _ => congrArg (rowDot (rowReal (witnessRows i))) ?_
  funext k
  simp only [unprojectedAction]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)]

/-- The same unprojected row action splits into all signed ordered pairs and
the physical diffusion rate of the witness. -/
theorem sparseForm_eq_convectionCoeff (a : Mode → RealRow) :
    sparseForm a = Real.pi * convectionCoeff a - witnessGradientSq / 20 := by
  have hdiff : (∑ i : Fin 7, -(rowDot (shiftedFrequency (witnessModes i))
      (shiftedFrequency (witnessModes i)) / 20) *
        rowDot (rowReal (witnessRows i)) (rowReal (witnessRows i))) = -witnessGradientSq / 20 := by
    rw [witnessGradientSq, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold sparseForm
  delta unprojectedAction
  simp only [witness_at_mode, rowDot_sub, rowDot_mul_right, rowDot_sum,
    rowDot_pairTerm, Finset.sum_sub_distrib]
  rw [hdiff]
  simp only [convectionCoeff, shiftedFrequency_eq, pairTerm_mul_normal, ← Finset.mul_sum]
  ring

private theorem trialForm_coefficients (base : Mode → RationalRow) :
    trialForm base =
      Real.pi * (convectionCoeffQ base witnessRows : ℝ) - Real.pi ^ 2 * (witnessDiffusionCoefficient : ℝ) := by
  rw [trialForm, sparseForm_eq_convectionCoeff, convectionCoeff_eq_cast, witnessGradientSq_eq]
  simp only [witnessDiffusionCoefficient, Rat.cast_div, Rat.cast_ofNat]
  ring

/-- Only the differences of test and source indices are needed from a full trial base. -/
theorem trialForm_eq_coefficients {base : Mode → RationalRow} (h : OnWitnessDifferences base) :
    trialForm base =
      Real.pi * (trialConvectionCoefficient : ℝ) - Real.pi ^ 2 * (witnessDiffusionCoefficient : ℝ) := by
  have htrial : trialForm base = trialForm trialOnDifferences :=
    sparseForm_congr (fun l hl => congrArg rowReal (h l hl))
  rw [htrial, trialForm_coefficients, trialConvectionCoefficient]

set_option maxRecDepth 4096 in
theorem trialConvectionCoefficient_eq :
    trialConvectionCoefficient =
      195715186742845515978408077868481585397145858962442579392279 /
        12561395194795862088916564045595605480192241203881915187200000 := by
  decide +kernel

theorem witnessDiffusionCoefficient_eq :
    witnessDiffusionCoefficient = 2987698733 / 6144000000000 := by
  decide +kernel

theorem witnessGradientSqQ_eq : witnessGradientSqQ = 2987698733 / 307200000000 := by
  decide +kernel

theorem witnessNormSqQ_eq : witnessNormSqQ =
    145986346095731397542092237077545886053643559 / 145270314236230931603297047584734003521000000 := by
  decide +kernel

theorem witnessNormSq_pos : 0 < witnessNormSq := by
  rw [witnessNormSq_eq, witnessNormSqQ_eq]
  norm_num

set_option maxRecDepth 4096 in
/-- Reversing the relative phase of the mean and the six other rows destroys
the positive convection pairing. -/
theorem reversedRelativePhase_convection_neg :
    convectionCoeffQ trialOnDifferences (fun i => if i = 0 then witnessRows i else -witnessRows i) < 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- A pure transverse mean has zero instantaneous convection pairing and
negative instantaneous diffusion, since its Bloch frequency is nonzero. -/
theorem pureMean_form_terms :
    convectionCoeffQ trialOnDifferences (fun i => if i = 0 then witnessRows i else 0) = 0 ∧
      -((rowDot (rationalNormal 0) (rationalNormal 0) / 960 ^ 2 : ℚ) / 20) = -1 / 81920 := by
  decide +kernel

end Navier.Stokes3Analytic.TransientGain
