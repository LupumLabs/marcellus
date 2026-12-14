import Max.Remeshing.RemeshingSignedReturn
import Mathlib.Data.Matrix.Reflection

/-! # Exact central Whitney return exceeding the proposed squared gain

The blocks are the active Gram data report's “Exact benchmark and sharp fraction”
section. Each transfer solves the normal equations in its target metric. The replay uses the
report's common denominator, with integer signs checked in the kernel and decoded in the
center metric.
-/

namespace Max.WhitneyFiniteReturnControls

open Matrix
open RemeshingSignedReturn (defect defect_apply lossForm lossForm_apply)

set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Coordinates := Fin 5 → ℚ
abbrev Gram := Matrix (Fin 5) (Fin 5) ℚ

private abbrev IntColumn := Fin 5 → ℤ
private abbrev IntMatrix := Matrix (Fin 5) (Fin 5) ℤ

private def castColumn (x : IntColumn) : Coordinates := fun i => x i
private def castMatrix (M : IntMatrix) : Gram := M.map (Int.castRingHom ℚ)

private def J : IntMatrix :=
  !![1159, -532, 532, 532, -532;
     -532, 2912, 924, 784, 924;
     532, 924, 2912, 924, 784;
     532, 784, 924, 2912, 924;
     -532, 924, 784, 924, 2912]

def G0 : Gram := (1 / 5544 : ℚ) • castMatrix J

def G1 : Gram :=
  (1 / 6741504 : ℚ) •
    !![1422623, -82908, 740544, 738332, -646912;
       -82908, 4264176, 468160, 979216, 2528064;
       740544, 468160, 1855616, 468160, 953344;
       738332, 979216, 468160, 4264176, 2528064;
       -646912, 2528064, 953344, 2528064, 9720704]

def G3 : Gram :=
  (1 / 6741504 : ℚ) •
    !![1422623, -740544, 82908, 646912, -738332;
       -740544, 1855616, 468160, 953344, 468160;
       82908, 468160, 4264176, 2528064, 979216;
       646912, 953344, 2528064, 9720704, 2528064;
       -738332, 468160, 979216, 2528064, 4264176]

/-- A cross block's rows index the target basis and its columns index the source basis. -/
def G10 : Gram :=
  (1 / 44352 : ℚ) •
    !![7977, 2492, 6720, 5824, -2716;
       -3332, 19600, 4928, 6272, 8624;
       4256, 2772, 13440, 2772, -1736;
       3332, 6272, 4928, 19600, 8624;
       -4256, 8316, 6272, 8316, 28840]

def G30 : Gram :=
  (1 / 44352 : ℚ) •
    !![7977, -6720, -2492, 2716, -5824;
       -4256, 13440, 2772, -1736, 2772;
       3332, 4928, 19600, 8624, 6272;
       4256, 6272, 8316, 28840, 8316;
       -3332, 4928, 6272, 8624, 19600]

theorem gram_det_nonzero : G0.det ≠ 0 ∧ G1.det ≠ 0 ∧ G3.det ≠ 0 := by
  decide +kernel

noncomputable section

/-- The return through label 1 is the composition of the two Gram transfers. -/
def U1 : Gram := (G0⁻¹ * G10ᵀ) * (G1⁻¹ * G10)

/-- The return through label 3 is the composition of the two Gram transfers. -/
def U3 : Gram := (G0⁻¹ * G30ᵀ) * (G3⁻¹ * G30)

/-- Starting at the center, visit label 1 and return thirteen times, then do the
same with label 3 twenty-three times. -/
def returnWord : Gram := U3 ^ 23 * U1 ^ 13

/-- Exact rational transfer from center 0 to fan 1. -/
def A10 : Gram :=
  (1 / 962384340 : ℚ) •
    !![815206400, 294355880, 165796624, 294355880, 165796624;
       -109965331, 701122832, 67773250, 107614208, 67773250;
       31883805, -63767610, 977252136, -63767610, -466324374;
       -17012619, 34025238, 26324094, 627533862, 26324094;
       20101525, -40203050, -14896288, -40203050, 466295882]

/-- Exact rational transfer from fan 1 to center 0. -/
def A01 : Gram :=
  (1 / 10944 : ℚ) •
    !![10440, 2016, 1008, 2016, 3024;
       3097, 9500, 176, 932, 528;
       385, -1540, 6830, -1540, -1398;
       19, -76, -328, 8492, -984;
       -461, 1844, -2422, 1844, 14622]

/-- Exact rational transfer from center 0 to fan 3. -/
def A30 : Gram :=
  (1 / 962384340 : ℚ) •
    !![815206400, -165796624, -294355880, -165796624, -294355880;
       -31883805, 977252136, -63767610, -466324374, -63767610;
       109965331, 67773250, 701122832, 67773250, 107614208;
       -20101525, -14896288, -40203050, 466295882, -40203050;
       17012619, 26324094, 34025238, 26324094, 627533862]

/-- Exact rational transfer from fan 3 to center 0. -/
def A03 : Gram :=
  (1 / 10944 : ℚ) •
    !![10440, -1008, -2016, -3024, -2016;
       -385, 6830, -1540, -1398, -1540;
       -3097, 176, 9500, 528, 932;
       461, -2422, 1844, 14622, 1844;
       -19, -328, -76, -984, 8492]

/-- The four central transfers solve their target Gram normal equations. -/
theorem transfer_rows : G1 * A10 = G10 ∧ G0 * A01 = G10ᵀ ∧
    G3 * A30 = G30 ∧ G0 * A03 = G30ᵀ := by
  simp only [← Matrix.mulᵣ_eq]
  decide +kernel

private theorem transfer_of_rows {G C A : Gram} (invertible : G.det ≠ 0) (rows : G * A = C) :
    G⁻¹ * C = A := by
  rw [← rows, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr invertible)]

/-- The evaluated transfer matrices are the Gram-based orthogonal transfers. -/
theorem transfer_matrices : G1⁻¹ * G10 = A10 ∧ G0⁻¹ * G10ᵀ = A01 ∧
    G3⁻¹ * G30 = A30 ∧ G0⁻¹ * G30ᵀ = A03 :=
  ⟨transfer_of_rows gram_det_nonzero.2.1 transfer_rows.1,
    transfer_of_rows gram_det_nonzero.1 transfer_rows.2.1,
    transfer_of_rows gram_det_nonzero.2.2 transfer_rows.2.2.1,
    transfer_of_rows gram_det_nonzero.1 transfer_rows.2.2.2⟩

private def h : ℤ := 1924768680

private def P1 : IntMatrix :=
  !![1525528720, 798479920, 522777920, 798479920, 522777920;
     270539651, 1383689378, 245976464, 454379822, 245976464;
     127753100, -255506200, 1208768072, -255506200, -716000608;
     -27569931, 55139862, -15412496, 984449418, -15412496;
     -71866880, 143733760, -454611648, 143733760, 1470157032]

private def P3 : IntMatrix :=
  !![1525528720, -522777920, -798479920, -522777920, -798479920;
     -127753100, 1208768072, -255506200, -716000608, -255506200;
     -270539651, 245976464, 1383689378, 245976464, 454379822;
     71866880, -454611648, 143733760, 1470157032, 143733760;
     27569931, -15412496, 55139862, -15412496, 984449418]

private theorem excursion_products : A01 * A10 = (h : ℚ)⁻¹ • castMatrix P1 ∧
    A03 * A30 = (h : ℚ)⁻¹ • castMatrix P3 := by
  simp only [← Matrix.mulᵣ_eq]
  decide +kernel

private theorem excursion_one : U1 = (h : ℚ)⁻¹ • castMatrix P1 := by
  rw [U1, transfer_matrices.2.1, transfer_matrices.1]
  exact excursion_products.1

private theorem excursion_three : U3 = (h : ℚ)⁻¹ • castMatrix P3 := by
  rw [U3, transfer_matrices.2.2.2, transfer_matrices.2.2.1]
  exact excursion_products.2

private def v : IntColumn := ![-3, -7, -7, -7, -7]

def f : Coordinates := (1 / 84 : ℚ) • castColumn v

/-- The squared dual norm of the fixed report readout in the center metric. -/
def etaSq : ℚ := f ⬝ᵥ (G0⁻¹ *ᵥ f)

theorem etaSq_value : etaSq = 187 / 4788 := by
  let readDirection : Coordinates := (1 / 228 : ℚ) • ![-72, -37, -1, -1, -37]
  have rows : G0 *ᵥ readDirection = f := by
    rw [← Matrix.mulVecᵣ_eq]
    decide +kernel
  have solution : G0⁻¹ *ᵥ f = readDirection := by
    rw [← rows, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr gram_det_nonzero.1), Matrix.one_mulVec]
  rw [etaSq, solution, ← Matrix.dotProductᵣ_eq]
  decide +kernel

def squaredGainThreshold : ℚ := 12033 / 10285

theorem normalized_threshold : squaredGainThreshold * etaSq = 191 / 4180 := by
  rw [squaredGainThreshold, etaSq_value]
  norm_num

/-- Full squared-norm loss in the center metric. -/
def fullLoss (W : Gram) : LinearMap.BilinForm ℚ Coordinates :=
  lossForm G0.toBilin' LinearMap.id W.toLin'

/-- Signed difference of the fixed center read at the physical endpoints. -/
def signedDrift (W : Gram) : Coordinates →ₗ[ℚ] ℚ :=
  defect LinearMap.id W.toLin' (dotProductBilin ℚ ℚ f)

theorem fullLoss_apply (W : Gram) (x : Coordinates) :
    fullLoss W x x = x ⬝ᵥ (G0 *ᵥ x) - (W *ᵥ x) ⬝ᵥ (G0 *ᵥ (W *ᵥ x)) := by
  simp only [fullLoss, lossForm_apply, toBilin'_apply', LinearMap.id_apply, toLin'_apply]

theorem signedDrift_apply (W : Gram) (x : Coordinates) :
    signedDrift W x = f ⬝ᵥ (W *ᵥ x) - f ⬝ᵥ x := by
  simp only [signedDrift, defect_apply, LinearMap.id_apply, toLin'_apply]
  rfl

private def integerWitness : IntColumn := ![4872, 2491, -173, 55, 2263]

def witness : Coordinates := castColumn integerWitness

private def replay (P : IntMatrix) : ℕ → IntColumn → IntColumn
  | 0, x => x
  | n + 1, x => mulVecᵣ P (replay P n x)

private def y : IntColumn := replay P3 23 (replay P1 13 integerWitness)
private def s : ℤ := h ^ 36
private def r : ℤ := v ⬝ᵥ y - s * (v ⬝ᵥ integerWitness)
private def t : ℤ := s ^ 2 * (integerWitness ⬝ᵥ (J *ᵥ integerWitness)) - y ⬝ᵥ (J *ᵥ y)

set_option maxHeartbeats 1000000 in
private theorem integer_signs : 0 < t ∧ 1337 * t < 22990 * r ^ 2 := by
  simp only [r, t, ← Matrix.dotProductᵣ_eq, ← Matrix.mulVecᵣ_eq]
  decide +kernel

private theorem s_positive : 0 < (s : ℚ) := by
  rw [s, Int.cast_pow]
  unfold h
  positivity

private theorem castColumn_mulVec (M : IntMatrix) (x : IntColumn) :
    castColumn (M *ᵥ x) = castMatrix M *ᵥ castColumn x := by
  funext i
  exact (Int.castRingHom ℚ).map_mulVec M x i

private theorem castColumn_dotProduct (x z : IntColumn) :
    ((x ⬝ᵥ z : ℤ) : ℚ) = castColumn x ⬝ᵥ castColumn z :=
  (Int.castRingHom ℚ).map_dotProduct x z

private theorem replay_scale (P : IntMatrix) (U : Gram) (scaled : U = (h : ℚ)⁻¹ • castMatrix P)
    (n : ℕ) (x : IntColumn) :
    U ^ n *ᵥ castColumn x = ((h : ℚ)⁻¹) ^ n • castColumn (replay P n x) := by
  induction n with
  | zero => simp [replay]
  | succ n ih =>
    rw [pow_succ' U, ← Matrix.mulVec_mulVec, ih, scaled, Matrix.mulVec_smul, Matrix.smul_mulVec,
      ← castColumn_mulVec, replay, Matrix.mulVecᵣ_eq, smul_smul, pow_succ]

private theorem endpoint_replay : returnWord *ᵥ witness = (s : ℚ)⁻¹ • castColumn y := by
  rw [returnWord, ← Matrix.mulVec_mulVec, witness,
    replay_scale P1 U1 excursion_one, Matrix.mulVec_smul, replay_scale P3 U3 excursion_three,
    smul_smul, ← pow_add, y, s, Int.cast_pow, ← inv_pow]

private theorem read_scaled (c : ℚ) (x : IntColumn) :
    f ⬝ᵥ (c • castColumn x) = c * ((v ⬝ᵥ x : ℤ) : ℚ) / 84 := by
  simp only [f, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← castColumn_dotProduct]
  ring

private theorem mass_scaled (c : ℚ) (x : IntColumn) :
    (c • castColumn x) ⬝ᵥ (G0 *ᵥ (c • castColumn x)) =
      c ^ 2 * ((x ⬝ᵥ (J *ᵥ x) : ℤ) : ℚ) / 5544 := by
  simp only [G0, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← castColumn_mulVec, ← castColumn_dotProduct]
  ring

private theorem witness_scaled : witness = (1 : ℚ) • castColumn integerWitness := by
  simp [witness]

private theorem drift_decode : signedDrift returnWord witness = (r : ℚ) / (84 * (s : ℚ)) := by
  rw [signedDrift_apply, endpoint_replay, witness_scaled, read_scaled, read_scaled, r]
  push_cast
  field_simp [s_positive.ne']

private theorem loss_decode :
    fullLoss returnWord witness witness = (t : ℚ) / (5544 * (s : ℚ) ^ 2) := by
  rw [fullLoss_apply, endpoint_replay, witness_scaled, mass_scaled, mass_scaled, t]
  push_cast
  field_simp [s_positive.ne']

private theorem excess_decode :
    signedDrift returnWord witness ^ 2 - (191 / 4180 : ℚ) * fullLoss returnWord witness witness =
      (22990 * (r : ℚ) ^ 2 - 1337 * (t : ℚ)) / (22990 * 7056 * (s : ℚ) ^ 2) := by
  rw [drift_decode, loss_decode]
  field_simp [s_positive.ne']
  ring

/-- The finite witness has positive full loss and strictly exceeds the proposed
comparison coefficient on that loss. -/
theorem finite_counterexample : 0 < fullLoss returnWord witness witness ∧
    (191 / 4180 : ℚ) * fullLoss returnWord witness witness < signedDrift returnWord witness ^ 2 := by
  constructor
  · rw [loss_decode]
    have positive : 0 < (t : ℚ) := by exact_mod_cast integer_signs.1
    exact div_pos positive (mul_pos (by norm_num) (pow_pos s_positive _))
  · apply sub_pos.mp
    rw [excess_decode]
    have positive : 1337 * (t : ℚ) < 22990 * (r : ℚ) ^ 2 := by exact_mod_cast integer_signs.2
    exact div_pos (sub_pos.mpr positive) (mul_pos (by norm_num) (pow_pos s_positive _))

/-- The state gain of the physical central-only word already exceeds `12033 / 10285`. -/
theorem squaredGain_exceeds_threshold :
    squaredGainThreshold <
      signedDrift returnWord witness ^ 2 / (etaSq * fullLoss returnWord witness witness) := by
  have etaPositive : 0 < etaSq := by rw [etaSq_value]; norm_num
  apply (lt_div_iff₀ (mul_pos etaPositive finite_counterexample.1)).mpr
  rw [← mul_assoc, normalized_threshold]
  exact finite_counterexample.2

/-- An empty return has vanishing signed drift and full loss at every state. -/
theorem identity_control (x : Coordinates) : signedDrift 1 x = 0 ∧ fullLoss 1 x x = 0 := by
  simp only [signedDrift_apply, fullLoss_apply, Matrix.one_mulVec, sub_self, and_self]

end

end Max.WhitneyFiniteReturnControls

/-- info: 'Max.WhitneyFiniteReturnControls.finite_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnControls.finite_counterexample

/-- info: 'Max.WhitneyFiniteReturnControls.squaredGain_exceeds_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnControls.squaredGain_exceeds_threshold
