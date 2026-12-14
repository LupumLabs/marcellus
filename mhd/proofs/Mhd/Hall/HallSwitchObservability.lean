import Mhd.Hall.HallExchangeMidpoint
import Mhd.Hall.HallExchangeNativeBounds
import Mhd.Hall.HallSwitchPrecision
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Six-layer switched Hall midpoint observability

A letter is one accepted unit-width step on the native six-layer strip.
The checkpoint is an aligned pair field, while the intermediate states
retain all twelve transverse components. The reference reads the signed
helicity difference in chronological order.
-/

namespace Mhd.HallSwitchObservability

open Matrix
open Mhd.HallAdjoint (Triple dot)
open Mhd.HelicityContinuationMoments (centralDiff generator mass native_generator stripField)
open Mhd.HelicityRestriction.SixLayer (grid next)
open Mhd.NativeHallGuide (Density curl electricField midpoint)

abbrev Layer := Fin 6
abbrev FineIndex := Layer ⊕ Layer
abbrev Fine (K : Type*) := FineIndex → K
abbrev FineMatrix (K : Type*) := Matrix FineIndex FineIndex K

/-- Each letter denotes a single accepted unit midpoint step. -/
inductive Letter where
  | p
  | r
  deriving DecidableEq

private def profileQ : Letter → Layer → ℚ
  | .p => ![1, 1, 2, 2, 1, 1]
  | .r => ![1, 1, 1, 1, 2, 2]

noncomputable def profile (d : Letter) (i : Layer) : ℝ := profileQ d i

private def centeredStencil : Matrix Layer Layer ℚ := fun i j ↦
  ((if j = next i then 1 else 0) - (if j = next.symm i then 1 else 0)) / 2

private def weightedStencil (d : Letter) : Matrix Layer Layer ℚ :=
  centeredStencil * diagonal (profileQ d) * centeredStencil

private def generatorQ (d : Letter) : FineMatrix ℚ :=
  fromBlocks 0 (weightedStencil d) (-weightedStencil d) 0

/-- The numerator blocks of the first Cayley map, with denominator 6497. -/
private def realBlock : Matrix Layer Layer ℚ :=
  !![5429, 0, 534, 0, 534, 0;
     0, 4405, 0, 1558, 0, 534;
     534, 0, 4405, 0, 1558, 0;
     0, 1558, 0, 4405, 0, 534;
     534, 0, 1558, 0, 4405, 0;
     0, 534, 0, 534, 0, 5429]

private def crossBlock : Matrix Layer Layer ℚ :=
  !![-2848, 0, 1424, 0, 1424, 0;
     0, -3632, 0, 2208, 0, 1424;
     1424, 0, -3632, 0, 2208, 0;
     0, 2208, 0, -3632, 0, 1424;
     1424, 0, 2208, 0, -3632, 0;
     0, 1424, 0, 1424, 0, -2848]

/-- The defect in `R` is translated by two fine layers. -/
private def shiftBlock (d : Letter) (B : Matrix Layer Layer ℚ) : Matrix Layer Layer ℚ :=
  match d with
  | .p => B
  | .r => fun i j ↦ B (i - 2) (j - 2)

private def cayleyQ (d : Letter) : FineMatrix ℚ :=
  (1 / 6497 : ℚ) • fromBlocks (shiftBlock d realBlock) (shiftBlock d crossBlock)
    (-shiftBlock d crossBlock) (shiftBlock d realBlock)

private def midpointLeftQ (d : Letter) : FineMatrix ℚ := 1 - (1 / 2 : ℚ) • generatorQ d
private def midpointRightQ (d : Letter) : FineMatrix ℚ := 1 + (1 / 2 : ℚ) • generatorQ d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem cayley_check (d : Letter) : midpointLeftQ d * cayleyQ d = midpointRightQ d := by
  ext i j
  revert i j
  cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem midpointLeft_inverse_check (d : Letter) :
    ((1 / 2 : ℚ) • (1 + cayleyQ d)) * midpointLeftQ d = 1 := by
  ext i j
  revert i j
  cases d <;> decide +kernel

noncomputable def stepMatrix (d : Letter) : FineMatrix ℝ :=
  (cayleyQ d).map (Rat.castHom ℝ)

private noncomputable def axialGenerator (d : Letter) : FineMatrix ℝ :=
  (generatorQ d).map (Rat.castHom ℝ)

private noncomputable def midpointLeft (d : Letter) : FineMatrix ℝ :=
  1 - (1 / 2 : ℝ) • axialGenerator d

private noncomputable def midpointRight (d : Letter) : FineMatrix ℝ :=
  1 + (1 / 2 : ℝ) • axialGenerator d

private theorem cast_smul {m n : Type*} (a : ℚ) (B : Matrix m n ℚ) :
    (a • B).map (Rat.castHom ℝ) = (a : ℝ) • B.map (Rat.castHom ℝ) := by
  ext i j
  exact map_mul (Rat.castHom ℝ) a (B i j)

private theorem cast_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℚ).map (Rat.castHom ℝ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

private theorem cast_midpointLeft (d : Letter) : (midpointLeftQ d).map (Rat.castHom ℝ) = midpointLeft d := by
  rw [midpointLeftQ, Matrix.map_sub _ (map_sub (Rat.castHom ℝ)), cast_one, cast_smul]
  norm_num [midpointLeft, axialGenerator]

private theorem cast_midpointRight (d : Letter) : (midpointRightQ d).map (Rat.castHom ℝ) = midpointRight d := by
  rw [midpointRightQ, Matrix.map_add _ (map_add (Rat.castHom ℝ)), cast_one, cast_smul]
  norm_num [midpointRight, axialGenerator]

private theorem cayley_valid (d : Letter) : midpointLeft d * stepMatrix d = midpointRight d := by
  have h := congrArg (fun A : FineMatrix ℚ ↦ A.map (Rat.castHom ℝ)) (cayley_check d)
  simpa only [Matrix.map_mul, cast_midpointLeft, cast_midpointRight, stepMatrix] using h

private theorem midpointLeft_inverse (d : Letter) :
    ((1 / 2 : ℝ) • (1 + stepMatrix d)) * midpointLeft d = 1 := by
  have h := congrArg (fun A : FineMatrix ℚ ↦ A.map (Rat.castHom ℝ)) (midpointLeft_inverse_check d)
  rw [Matrix.map_mul, cast_smul, Matrix.map_add _ (map_add (Rat.castHom ℝ)), cast_one,
    cast_midpointLeft] at h
  simpa [stepMatrix] using h

private theorem cast_indicator (p : Prop) [Decidable p] :
    (Rat.cast (if p then 1 else 0) : ℝ) = if p then 1 else 0 := by
  split_ifs <;> norm_num

private theorem centeredStencil_action (x : Layer → ℝ) :
    centeredStencil.map (Rat.castHom ℝ) *ᵥ x = centralDiff x := by
  funext i
  simp [centeredStencil, centralDiff, mulVec, dotProduct, sub_mul, cast_indicator, ite_mul,
    Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]

private theorem weightedStencil_action (d : Letter) (x : Layer → ℝ) :
    (weightedStencil d).map (Rat.castHom ℝ) *ᵥ x = generator (profile d) x := by
  rw [weightedStencil, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero (Rat.castHom ℝ))]
  simp only [← mulVec_mulVec, centeredStencil_action, generator]
  congr 1
  funext j
  rw [mulVec_diagonal]
  rfl

private def first {K : Type*} (x : Fine K) : Layer → K := x ∘ Sum.inl
private def second {K : Type*} (x : Fine K) : Layer → K := x ∘ Sum.inr

/-- The real matrix applies the centered Hall stencil with the native signs. -/
theorem axialGenerator_action (d : Letter) (x : Fine ℝ) :
    axialGenerator d *ᵥ x =
      Sum.elim (generator (profile d) (second x)) (-generator (profile d) (first x)) := by
  simp only [axialGenerator, generatorQ, fromBlocks_map,
    Matrix.map_zero _ (map_zero (Rat.castHom ℝ)), Matrix.map_neg _ (map_neg (Rat.castHom ℝ)),
    fromBlocks_mulVec, weightedStencil_action, neg_mulVec, zero_mulVec, zero_add, add_zero]
  rfl

noncomputable def nativeField (x : Fine ℝ) : Density Layer := stripField (first x) (second x)

noncomputable def stageEMF (d : Letter) (x y : Fine ℝ) : Density Layer :=
  electricField grid (profile d) (midpoint (nativeField x) (nativeField y))

/-- The full native Faraday equation for one accepted unit step on the strip. -/
def IsAccepted (d : Letter) (x y : Fine ℝ) : Prop :=
  nativeField y - nativeField x = -curl grid (stageEMF d x y)

private theorem midpoint_native (x y : Fine ℝ) :
    midpoint (nativeField x) (nativeField y) = nativeField ((1 / 2 : ℝ) • (x + y)) := by
  funext i
  norm_num [NativeHallGuide.midpoint, nativeField, stripField, first, second, smul_eq_mul,
    Prod.ext_iff, mul_add]

private theorem accepted_iff_equation (d : Letter) (x y : Fine ℝ) :
    IsAccepted d x y ↔ y - x = axialGenerator d *ᵥ ((1 / 2 : ℝ) • (x + y)) := by
  rw [IsAccepted, stageEMF, midpoint_native, nativeField, nativeField, nativeField,
    native_generator, axialGenerator_action]
  constructor
  · intro h
    funext i
    cases i with
    | inl j => exact congrArg (fun b : Density Layer ↦ (b j).1) h
    | inr j => exact congrArg (fun b : Density Layer ↦ (b j).2.1) h
  · intro h
    funext i
    exact Prod.ext (congrFun h (.inl i)) (Prod.ext (congrFun h (.inr i)) (sub_self _))

private theorem accepted_iff (d : Letter) (x y : Fine ℝ) :
    IsAccepted d x y ↔ midpointLeft d *ᵥ y = midpointRight d *ᵥ x := by
  rw [accepted_iff_equation]
  simp only [midpointLeft, midpointRight, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, mulVec_add]
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h i <;> specialize h i <;> linarith

/-- The checked Cayley map satisfies the native equation for every real axial state. -/
theorem step_accepted (d : Letter) (x : Fine ℝ) :
    IsAccepted d x (stepMatrix d *ᵥ x) := by
  rw [accepted_iff, mulVec_mulVec, cayley_valid]

theorem accepted_iff_step (d : Letter) (x y : Fine ℝ) :
    IsAccepted d x y ↔ y = stepMatrix d *ᵥ x := by
  constructor
  · intro h
    have e := (accepted_iff _ _ _).mp h
    have e' := (accepted_iff _ _ _).mp (step_accepted d x)
    have a := congrArg (fun v : Fine ℝ ↦ ((1 / 2 : ℝ) • (1 + stepMatrix d)) *ᵥ v)
      (e.trans e'.symm)
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, midpointLeft_inverse, Matrix.one_mul,
      one_mulVec] using a
  · rintro rfl
    exact step_accepted d x

private def runWith {K : Type*} [NonAssocSemiring K] (step : Letter → FineMatrix K)
    (word : List Letter) (x : Fine K) : Fine K :=
  word.foldl (fun state d ↦ step d *ᵥ state) x

/-- A word lists accepted steps chronologically. The last letter acts on the left. -/
noncomputable def evolve (word : List Letter) (x : Fine ℝ) : Fine ℝ :=
  runWith stepMatrix word x

private def stateCast (x : Fine ℚ) : Fine ℝ := fun i ↦ x i

private theorem cast_run (word : List Letter) (x : Fine ℚ) :
    stateCast (runWith cayleyQ word x) = evolve word (stateCast x) := by
  induction word generalizing x with
  | nil => rfl
  | cons d word ih =>
    change stateCast (runWith cayleyQ word (cayleyQ d *ᵥ x)) =
      evolve word (stepMatrix d *ᵥ stateCast x)
    rw [ih, show stateCast (cayleyQ d *ᵥ x) = stepMatrix d *ᵥ stateCast x from
      funext (RingHom.map_mulVec (Rat.castHom ℝ) _ _)]

private def prefixIncidence (K : Type*) [Zero K] [One K] : Matrix Layer Layer K :=
  fun i j ↦ if j < i then 1 else 0

private def positionCorrection (K : Type*) [Field K] : Matrix Layer Layer K :=
  fun i j ↦ ((i.val : K) - j.val) / 3

/-- The sign kernel with its constant modes removed. If both transverse sums
vanish, the term linear in `i-j` contributes zero to the helicity. -/
private def primitiveKernel : Matrix Layer Layer ℚ :=
  prefixIncidence ℚ - (prefixIncidence ℚ)ᵀ - positionCorrection ℚ

private def helicityFormQ : FineMatrix ℚ :=
  (1 / 2 : ℚ) • fromBlocks 0 primitiveKernel (-primitiveKernel) 0

private def readForm {K : Type*} [NonAssocSemiring K] (F : FineMatrix K) (x : Fine K) : K :=
  x ⬝ᵥ (F *ᵥ x)

noncomputable def fineHelicity (x : Fine ℝ) : ℝ :=
  readForm (helicityFormQ.map (Rat.castHom ℝ)) x

private theorem cast_read (F : FineMatrix ℚ) (x : Fine ℚ) :
    ((readForm F x : ℚ) : ℝ) = readForm (F.map (Rat.castHom ℝ)) (stateCast x) := by
  change (Rat.castHom ℝ) (x ⬝ᵥ (F *ᵥ x)) = _
  rw [RingHom.map_dotProduct]
  congr 1
  exact funext (RingHom.map_mulVec (Rat.castHom ℝ) _ _)

private def embedTriple {K : Type*} [Neg K] (u : K × K × K) : Layer → K :=
  ![u.1, -u.1, u.2.1, -u.2.1, u.2.2, -u.2.2]

/-- The aligned two-polarization checkpoint pairs occupy successive opposite layers. -/
def embedPair {K : Type*} [Neg K] (u v : K × K × K) : Fine K :=
  Sum.elim (embedTriple u) (embedTriple v)

abbrev Checkpoint := {p : Triple × Triple // mass p.1 p.2 = 1}

/-- Real fine state represented by the unit-energy checkpoint. -/
def checkpointState (p : Checkpoint) : Fine ℝ := embedPair p.1.1 p.1.2

/-- Signed exchange across a word is the endpoint reading minus the start reading. -/
noncomputable def signedExchange (word : List Letter) (p : Checkpoint) : ℝ :=
  fineHelicity (evolve word (checkpointState p)) - fineHelicity (checkpointState p)

private def samplePair {K : Type*} [Field K] (i : Fin 4) : (K × K × K) × (K × K × K) :=
  ![((1, 0, 0), (0, 0, 0)), ((0, 1, 0), (0, 0, 0)),
    ((0, 0, 1), (0, 0, 0)), ((3 / 5, 0, 0), (0, 0, 4 / 5))] i

/-- Four physical starts with unit transverse energy. -/
noncomputable def checkpointSample (i : Fin 4) : Checkpoint :=
  ⟨samplePair i, by fin_cases i <;> norm_num [samplePair, mass, dot]⟩

private def sampleStateQ (i : Fin 4) : Fine ℚ :=
  embedPair (samplePair i).1 (samplePair i).2

private theorem cast_sample (i : Fin 4) : stateCast (sampleStateQ i) = checkpointState (checkpointSample i) := by
  funext j
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [stateCast, sampleStateQ, checkpointState, checkpointSample, samplePair, embedPair, embedTriple]

private def sampleExchangeQ (word : List Letter) (i : Fin 4) : ℚ :=
  readForm helicityFormQ (runWith cayleyQ word (sampleStateQ i)) -
    readForm helicityFormQ (sampleStateQ i)

private theorem cast_sampleExchange (word : List Letter) (i : Fin 4) :
    (sampleExchangeQ word i : ℝ) = signedExchange word (checkpointSample i) := by
  simp only [sampleExchangeQ, Rat.cast_sub, cast_read, cast_run, cast_sample, signedExchange,
    fineHelicity]

set_option maxRecDepth 10000 in
private theorem order_controlQ :
    sampleExchangeQ [.p, .r] 0 = -323584 / 42211009 ∧
    sampleExchangeQ [.r, .p] 0 = 323584 / 42211009 := by
  decide +kernel

/-- The same physical start has opposite signed exchanges when the two accepted
profiles are played in reverse order. -/
theorem order_control :
    signedExchange [.p, .r] (checkpointSample 0) = -323584 / 42211009 ∧
    signedExchange [.r, .p] (checkpointSample 0) = 323584 / 42211009 := by
  constructor
  · rw [← cast_sampleExchange, order_controlQ.1]
    norm_num
  · rw [← cast_sampleExchange, order_controlQ.2]
    norm_num

/-- The two words have the same integrated coefficient on every fine layer. -/
theorem integrated_profile_control :
    profile .p + profile .r = ![2, 2, 3, 3, 3, 3] ∧
    profile .p + profile .r = profile .r + profile .p := by
  refine ⟨?_, add_comm _ _⟩
  funext i
  fin_cases i <;> norm_num [profile, profileQ]

set_option maxRecDepth 10000 in
/-- The first physical checkpoint has this signed exchange over one accepted P step. -/
theorem p_midpoint_control :
    signedExchange [.p] (checkpointSample 0) = 1264 / 6497 := by
  have h : sampleExchangeQ [.p] 0 = 1264 / 6497 := by decide +kernel
  rw [← cast_sampleExchange, h]
  norm_num

private theorem sine_half_gap :
    (1 / 25 : ℝ) < Real.sin (1 / 2) / 2 - 1264 / 6497 := calc
  (1 / 25 : ℝ) < (479425 / 1000000) / 2 - 1264 / 6497 := by norm_num
  _ ≤ Real.sin (1 / 2) / 2 - 1264 / 6497 := by
    linarith only [Mhd.HallExchangeNativeBounds.sine_bounds.1]

/-- The fixed P profile has native cumulative exchange `sin (t / 2) / 2`
at the first checkpoint. At time one it exceeds the accepted unit midpoint
exchange by more than `1 / 25`. -/
theorem p_native_time_rule_control :
    profile .p = HelicityContinuationMoments.coefficient 1 ∧
    HelicityContinuationMoments.NativeContinuation 1 (checkpointSample 0).1.1
      (checkpointSample 0).1.2 (fun t ↦ Real.sin (t / 2) / 2) ∧
    1 / 25 < Real.sin (1 / 2) / 2 - signedExchange [.p] (checkpointSample 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [HallExchangeMidpoint.unit_coefficient]
    funext i
    fin_cases i <;> norm_num [profile, profileQ]
  · apply (HelicityContinuationMoments.native_continuation_iff _ _ _ _).mpr
    funext t
    change Real.sin (t / 2) / 2 = HelicityContinuationMoments.exchange 1 t (1, 0, 0) (0, 0, 0)
    norm_num [HelicityContinuationMoments.exchange, HelicityContinuationMoments.readout,
      HelicityContinuationMoments.momentA, HelicityContinuationMoments.momentB,
      HelicityContinuationMoments.Q, HelicityContinuationMoments.S, dot]
    ring
  · rw [p_midpoint_control]
    exact sine_half_gap

/-- The query menu used by the physical affine lower witness. -/
def menu : Fin 3 → List Letter := ![[.p], [.r], [.p, .p]]

noncomputable def menuReadout (p : Checkpoint) (j : Fin 3) : ℝ := signedExchange (menu j) p

/-- Matrix with columns given by the differences from the first physical output. -/
noncomputable def sampleDifferences : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
  menuReadout (checkpointSample j.succ) i - menuReadout (checkpointSample 0) i

private def sampleDifferencesQ : Matrix (Fin 3) (Fin 3) ℚ := fun i j ↦
  sampleExchangeQ (menu i) j.succ - sampleExchangeQ (menu i) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem sample_determinant_check :
    sampleDifferencesQ.det = -58897465344 / 6856123136825 := by
  rw [det_fin_three]
  decide +kernel

/-- The four outputs are affinely independent, with determinant in the report's order. -/
theorem physical_affine_determinant : sampleDifferences.det = -58897465344 / 6856123136825 := by
  have h : sampleDifferencesQ.map (Rat.castHom ℝ) = sampleDifferences := by
    ext i j
    change ((sampleDifferencesQ i j : ℚ) : ℝ) = sampleDifferences i j
    simp only [sampleDifferencesQ, Rat.cast_sub, cast_sampleExchange, sampleDifferences, menuReadout]
  rw [← h]
  change ((Rat.castHom ℝ).mapMatrix sampleDifferencesQ).det = _
  rw [← RingHom.map_det, sample_determinant_check]
  norm_num

/-- An arbitrary encoder into two real scalars cannot support exact affine
decoders for the three queries on the unit-energy physical checkpoint sphere. -/
theorem no_two_affine_coordinates (encode : Checkpoint → ℝ × ℝ) (offset a b : Fin 3 → ℝ) :
    ¬ ∀ p j, menuReadout p j = offset j + a j * (encode p).1 + b j * (encode p).2 := by
  intro h
  have hzero : sampleDifferences.det = 0 := by
    simp only [det_fin_three, sampleDifferences, h]
    ring
  rw [physical_affine_determinant] at hzero
  norm_num at hzero

private def separatingQuery (i j : Fin 4) : Fin 3 :=
  ![![0, 1, 2, 2], ![1, 0, 2, 1], ![2, 2, 0, 2], ![2, 1, 2, 0]] i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem separation_check :
    ∀ i j : Fin 4, i ≠ j →
      let word := menu (separatingQuery i j)
      (1 / 10 : ℚ) < |sampleExchangeQ word i - sampleExchangeQ word j| := by
  decide +kernel

/-- The four physical starts need two fixed-width bits at tolerance `1/20`
even with a nonlinear decoder for the three-query midpoint menu. -/
theorem sample_menu_requires_two_bits (bits : ℕ) (encode : Checkpoint → Fin (2 ^ bits))
    (decode : Fin 3 → Fin (2 ^ bits) → ℝ)
    (accurate : ∀ i j, |menuReadout (checkpointSample i) j -
      decode j (encode (checkpointSample i))| ≤ 1 / 20) : 2 ≤ bits := by
  have count := HallSwitchPrecision.packing_capacity (Finset.univ : Finset (Fin 4)) bits
    (fun j i ↦ menuReadout (checkpointSample i) j) (encode ∘ checkpointSample) decode (1 / 20)
    (fun i _ j ↦ accurate i j) (fun i _ j _ distinct ↦ by
      refine ⟨separatingQuery i j, ?_⟩
      simp only [menuReadout, ← cast_sampleExchange]
      have threshold : 2 * (1 / 20 : ℝ) = ((1 / 10 : ℚ) : ℝ) := by norm_num
      rw [threshold, ← Rat.cast_sub, ← Rat.cast_abs, Rat.cast_lt]
      exact separation_check i j distinct)
  rw [Finset.card_univ, Fintype.card_fin] at count
  by_contra! few
  have small : 2 ^ bits ≤ 2 ^ (1 : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

section NativeExchange

open Mhd.HallAdjoint.Periodic (Field)
open Mhd.NativeHallGuide (accepted_hall_midpoint constant gatherEdges gatherFaces helicity
  metricPair totalField wedge)

/-- A strip has a periodic transverse primitive when its two sums vanish. -/
def ZeroPeriods (x : Fine ℝ) : Prop := (∑ i, first x i) = 0 ∧ (∑ i, second x i) = 0

theorem embedPair_zeroPeriods (u v : Triple) : ZeroPeriods (embedPair u v) := by
  simp [ZeroPeriods, first, second, embedPair, embedTriple, Fin.sum_univ_succ]

private theorem generator_sum (d : Letter) (x : Layer → ℝ) :
    ∑ i, generator (profile d) x i = 0 := by
  let f := fun i ↦ profile d i * centralDiff x i
  change ∑ i, (f (next i) - f (next.symm i)) / 2 = 0
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Equiv.sum_comp next f, Equiv.sum_comp next.symm f]
  simp

theorem step_zeroPeriods (d : Letter) {x : Fine ℝ} (hx : ZeroPeriods x) :
    ZeroPeriods (stepMatrix d *ᵥ x) := by
  have h := (accepted_iff_equation _ _ _).mp (step_accepted d x)
  rw [axialGenerator_action] at h
  have h₁ := congrArg (fun z : Fine ℝ ↦ ∑ i, first z i) h
  have h₂ := congrArg (fun z : Fine ℝ ↦ ∑ i, second z i) h
  have h₁' : (∑ i, first (stepMatrix d *ᵥ x) i) - (∑ i, first x i) = 0 := by
    simpa [first, Finset.sum_sub_distrib, generator_sum] using h₁
  have h₂' : (∑ i, second (stepMatrix d *ᵥ x) i) - (∑ i, second x i) = 0 := by
    simpa [second, Finset.sum_sub_distrib, generator_sum] using h₂
  exact ⟨(sub_eq_zero.mp h₁').trans hx.1, (sub_eq_zero.mp h₂').trans hx.2⟩

private theorem xWrap : grid.wraps.x = Equiv.refl _ := rfl
private theorem yWrap : grid.wraps.y = Equiv.refl _ := rfl
private theorem zWrap : grid.wraps.z = next := rfl
private theorem stripSpacing : grid.spacing = (1, 1, 1) := rfl
private theorem stripVolume : grid.volume = 1 := by norm_num [NativeHallGuide.Grid.volume, stripSpacing]

private def prefixSum (f : Layer → ℝ) (i : Layer) : ℝ := ∑ j, if j < i then f j else 0

private theorem prefix_action (f : Layer → ℝ) :
    prefixIncidence ℝ *ᵥ f = prefixSum f := by
  funext i
  simp [mulVec, dotProduct, prefixIncidence, prefixSum, ite_mul]

private theorem prefix_next (f : Layer → ℝ) (hf : ∑ j, f j = 0) (i : Layer) :
    prefixSum f (next i) = prefixSum f i + f i := by
  have check : ∀ k j : Layer,
      prefixIncidence ℚ (next k) j - prefixIncidence ℚ k j =
        (if j = k then 1 else 0) - (if k = 5 then 1 else 0) := by decide +kernel
  have row (k j : Layer) : prefixIncidence ℝ (next k) j - prefixIncidence ℝ k j =
      (if j = k then 1 else 0) - (if k = 5 then 1 else 0) := by
    have h := congrArg (Rat.castHom ℝ) (check k j)
    simpa only [prefixIncidence, Rat.coe_castHom, Rat.cast_sub, cast_indicator] using h
  have increment : prefixSum f (next i) - prefixSum f i = f i := calc
    _ = ∑ j, (prefixIncidence ℝ (next i) j - prefixIncidence ℝ i j) * f j := by
      rw [← prefix_action]
      simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    _ = f i := by
      by_cases hi : i = 5 <;> simp [row, hi, hf, sub_mul, ite_mul, Finset.sum_sub_distrib]
  linarith only [increment]

/-- Choose the axial edge primitive with zero initial value. -/
def periodicPrimitive (x : Fine ℝ) : Density Layer :=
  fun i ↦ (prefixSum (second x) i, -prefixSum (first x) i, 0)

private def fluctuation (x : Fine ℝ) : Density Layer := fun i ↦ (first x i, second x i, 0)

private theorem curl_primitive {x : Fine ℝ} (hx : ZeroPeriods x) :
    curl grid (periodicPrimitive x) = fluctuation x := by
  funext i
  simp [curl, xWrap, yWrap, zWrap, stripSpacing, Field.ofComponents, Field.x, Field.y, Field.z,
    periodicPrimitive, fluctuation, prefix_next _ hx.1, prefix_next _ hx.2]

private theorem primitive_totalField {x : Fine ℝ} (hx : ZeroPeriods x) :
    totalField grid (0, 0, 1) (periodicPrimitive x) = nativeField x := by
  rw [totalField, curl_primitive hx]
  funext i
  simp [fluctuation, constant, nativeField, stripField]

private theorem primitive_helicity_formula {x : Fine ℝ} (hx : ZeroPeriods x) :
    helicity grid (periodicPrimitive x) =
      ∑ i, (prefixSum (second x) i * first x i - prefixSum (first x) i * second x i) := by
  rw [NativeHallGuide.helicity, curl_primitive hx]
  simp [wedge, metricPair, stripVolume, gatherEdges, gatherFaces, xWrap, yWrap, zWrap,
    Module.End.mul_apply, HallAdjoint.Periodic.pair, dot, Field.ofComponents, Field.x, Field.y,
    Field.z, periodicPrimitive, fluctuation, prefix_next _ hx.1, prefix_next _ hx.2]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem cast_primitiveKernel : primitiveKernel.map (Rat.castHom ℝ) =
    prefixIncidence ℝ - (prefixIncidence ℝ)ᵀ - positionCorrection ℝ := by
  have hprefix : (prefixIncidence ℚ).map (Rat.castHom ℝ) = prefixIncidence ℝ := by
    ext i j
    exact cast_indicator _
  have hpos : (positionCorrection ℚ).map (Rat.castHom ℝ) = positionCorrection ℝ := by
    ext i j
    simp [positionCorrection]
  rw [primitiveKernel, Matrix.map_sub _ (map_sub (Rat.castHom ℝ)),
    Matrix.map_sub _ (map_sub (Rat.castHom ℝ))]
  change (prefixIncidence ℚ).map (Rat.castHom ℝ) -
      ((prefixIncidence ℚ).map (Rat.castHom ℝ))ᵀ -
      (positionCorrection ℚ).map (Rat.castHom ℝ) = _
  rw [hprefix, hpos]

private theorem positionCorrection_pair (a b : Layer → ℝ) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) : a ⬝ᵥ (positionCorrection ℝ *ᵥ b) = 0 := by
  have hconst : positionCorrection ℝ *ᵥ b = fun _ ↦ -(∑ j, (j.val : ℝ) * b j) / 3 := by
    funext i
    simp only [mulVec, dotProduct, positionCorrection, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, mul_zero, zero_sub]
  rw [hconst]
  simp only [dotProduct]
  rw [← Finset.sum_mul, ha, zero_mul]

private theorem primitiveKernel_pair (a b : Layer → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    a ⬝ᵥ (primitiveKernel.map (Rat.castHom ℝ) *ᵥ b) =
      (a ⬝ᵥ prefixSum b) - (b ⬝ᵥ prefixSum a) := by
  rw [cast_primitiveKernel, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_transpose_mulVec, positionCorrection_pair a b ha hb, sub_zero, prefix_action,
    prefix_action]

private theorem fineHelicity_blocks (x : Fine ℝ) :
    fineHelicity x =
      ((first x ⬝ᵥ (primitiveKernel.map (Rat.castHom ℝ) *ᵥ second x)) -
        (second x ⬝ᵥ (primitiveKernel.map (Rat.castHom ℝ) *ᵥ first x))) / 2 := by
  simp only [fineHelicity, readForm, helicityFormQ, cast_smul, smul_mulVec, dotProduct_smul,
    fromBlocks_map, Matrix.map_zero _ (map_zero (Rat.castHom ℝ)),
    Matrix.map_neg _ (map_neg (Rat.castHom ℝ)), fromBlocks_mulVec, zero_mulVec, neg_mulVec,
    zero_add, add_zero, smul_eq_mul]
  simp [dotProduct, Fintype.sum_sum_type, first, second, mul_neg]
  ring

/-- On the physical zero-period strip, the matrix reads the native periodic
primitive helicity, including the sign of the edge/face contraction. -/
theorem fineHelicity_native {x : Fine ℝ} (hx : ZeroPeriods x) :
    fineHelicity x = helicity grid (periodicPrimitive x) := by
  rw [primitive_helicity_formula hx, fineHelicity_blocks,
    primitiveKernel_pair _ _ hx.1 hx.2, primitiveKernel_pair _ _ hx.2 hx.1]
  calc
    _ = (first x ⬝ᵥ prefixSum (second x)) - (second x ⬝ᵥ prefixSum (first x)) := by ring
    _ = _ := by simp [dotProduct, Finset.sum_sub_distrib, mul_comm]

/-- The exchange from the accepted native midpoint EMF. -/
noncomputable def stageExchange (d : Letter) (x y : Fine ℝ) : ℝ :=
  2 * wedge grid (stageEMF d x y) (constant (0, 0, 1))

theorem accepted_step_exchange (d : Letter) {x y : Fine ℝ} (hx : ZeroPeriods x)
    (h : IsAccepted d x y) : fineHelicity y - fineHelicity x = stageExchange d x y := by
  have hy : ZeroPeriods y := (accepted_iff_step d x y).mp h ▸ step_zeroPeriods d hx
  have he : stageEMF d x y =
      electricField grid (profile d)
        (midpoint (totalField grid (0, 0, 1) (periodicPrimitive x))
          (totalField grid (0, 0, 1) (periodicPrimitive y))) := by
    rw [primitive_totalField hx, primitive_totalField hy, stageEMF]
  have hf : totalField grid (0, 0, 1) (periodicPrimitive y) - totalField grid (0, 0, 1) (periodicPrimitive x) =
      (-(1 : ℝ)) • curl grid (stageEMF d x y) := by
    simpa only [primitive_totalField hx, primitive_totalField hy, neg_smul, one_smul] using (show nativeField y - nativeField x = -curl grid (stageEMF d x y) from h)
  have hb := (accepted_hall_midpoint grid (profile d) (0, 0, 1) (periodicPrimitive x) (periodicPrimitive y)
    (stageEMF d x y) 1 0 _ he hf rfl).2.1
  simpa only [fineHelicity_native hx, fineHelicity_native hy, stageExchange, mul_one] using hb

/-- Sum the actual native guide exchanges in the same order as the accepted states. -/
noncomputable def cumulativeStageExchange : List Letter → Fine ℝ → ℝ
  | [], _ => 0
  | d :: word, x =>
      let y := stepMatrix d *ᵥ x
      stageExchange d x y + cumulativeStageExchange word y

private theorem cumulative_stage_identity (word : List Letter) {x : Fine ℝ} (hx : ZeroPeriods x) :
    cumulativeStageExchange word x = fineHelicity (evolve word x) - fineHelicity x := by
  induction word generalizing x with
  | nil => simp [cumulativeStageExchange, evolve, runWith]
  | cons d word ih =>
    let y := stepMatrix d *ᵥ x
    change stageExchange d x y + cumulativeStageExchange word y =
      fineHelicity (evolve word y) - fineHelicity x
    rw [ih (step_zeroPeriods d hx), ← accepted_step_exchange d hx (step_accepted d x)]
    ring

/-- The signed control is exactly the sum of accepted native EMF contributions. -/
theorem signedExchange_native (word : List Letter) (p : Checkpoint) :
    signedExchange word p = cumulativeStageExchange word (checkpointState p) :=
  (cumulative_stage_identity word (embedPair_zeroPeriods _ _)).symm

end NativeExchange

private def pullback {K : Type*} [NonAssocSemiring K] (M F : FineMatrix K) : FineMatrix K :=
  Mᵀ * F * M

private def endpointForms {K : Type*} [NonAssocSemiring K] (step : Letter → FineMatrix K)
    (F : FineMatrix K) (j : Fin 4) : FineMatrix K :=
  ![F, pullback (step .p) F, pullback (step .r) F, pullback (step .p) (pullback (step .p) F)] j

private def liftingFormQ : Fin 4 → FineMatrix ℚ := endpointForms cayleyQ helicityFormQ

private def transferQ (d : Letter) : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 84422018 : ℚ) •
    match d with
    | .p => !![0, 0, -116653635, 84422018;
        84422018, 0, 158864644, -239960198;
        0, 0, 84422018, 0;
        0, 84422018, -42211009, 239960198]
    | .r => !![0, -116653635, 0, -130499332;
        0, 162191108, -155538180, 143280900;
        84422018, 81095554, 155538180, 64987522;
        0, -42211009, 84422018, 6652928]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem pullback_check (d : Letter) (j : Fin 4) :
    pullback (cayleyQ d) (liftingFormQ j) = ∑ i, transferQ d i j • liftingFormQ i := by
  ext u v
  revert j u v
  cases d <;> decide +kernel

private theorem transfer_column_check (d : Letter) (j : Fin 4) :
    ∑ i, transferQ d i j = 1 := by
  revert j
  cases d <;> decide +kernel

/-- Forms for the absolute endpoints of the empty word, P, R and PP. -/
noncomputable def liftingForm : Fin 4 → FineMatrix ℝ :=
  endpointForms stepMatrix (helicityFormQ.map (Rat.castHom ℝ))

/-- Column `j` expresses the pullback of endpoint form `j` in the basis. -/
noncomputable def transfer (d : Letter) : Matrix (Fin 4) (Fin 4) ℝ :=
  (transferQ d).map (Rat.castHom ℝ)

private theorem cast_pullback (M F : FineMatrix ℚ) :
    (pullback M F).map (Rat.castHom ℝ) =
      pullback (M.map (Rat.castHom ℝ)) (F.map (Rat.castHom ℝ)) := by
  rw [pullback, Matrix.map_mul, Matrix.map_mul]
  rfl

private theorem cast_liftingForm (j : Fin 4) :
    (liftingFormQ j).map (Rat.castHom ℝ) = liftingForm j := by
  fin_cases j
  · rfl
  · change (pullback (cayleyQ .p) helicityFormQ).map (Rat.castHom ℝ) = _
    exact cast_pullback _ _
  · change (pullback (cayleyQ .r) helicityFormQ).map (Rat.castHom ℝ) = _
    exact cast_pullback _ _
  · change (pullback (cayleyQ .p) (pullback (cayleyQ .p) helicityFormQ)).map (Rat.castHom ℝ) = _
    rw [cast_pullback, cast_pullback]
    rfl

private theorem cast_sum {ι m n : Type*} [Fintype ι] (F : ι → Matrix m n ℚ) :
    (∑ i, F i).map (Rat.castHom ℝ) = ∑ i, (F i).map (Rat.castHom ℝ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

/-- Both accepted unit-step maps preserve the same four-form lift. -/
theorem liftingForm_invariant (d : Letter) (j : Fin 4) :
    (stepMatrix d)ᵀ * liftingForm j * stepMatrix d = ∑ i, transfer d i j • liftingForm i := by
  have h := congrArg (fun A : FineMatrix ℚ ↦ A.map (Rat.castHom ℝ)) (pullback_check d j)
  rw [cast_pullback, cast_liftingForm, cast_sum] at h
  simp only [cast_smul, cast_liftingForm] at h
  exact h

theorem transfer_columns_sum_one (d : Letter) (j : Fin 4) : ∑ i, transfer d i j = 1 := by
  have h := congrArg (Rat.castHom ℝ) (transfer_column_check d j)
  simpa only [map_sum, map_one, transfer, Matrix.map_apply] using h

private theorem read_pullback (M F : FineMatrix ℝ) (x : Fine ℝ) :
    readForm (pullback M F) x = readForm F (M *ᵥ x) := by
  simp only [readForm, pullback, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Mᵀ, vecMul_transpose]

private theorem read_sum (c : Fin 4 → ℝ) (F : Fin 4 → FineMatrix ℝ) (x : Fine ℝ) :
    readForm (∑ i, c i • F i) x = ∑ i, c i * readForm (F i) x := by
  simp only [readForm, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

private noncomputable def liftedReadout (x : Fine ℝ) (j : Fin 4) : ℝ :=
  readForm (liftingForm j) x

private theorem liftedReadout_initial (x : Fine ℝ) :
    liftedReadout x 0 = fineHelicity x := rfl

private theorem liftedReadout_menu (x : Fine ℝ) (j : Fin 3) :
    liftedReadout x j.succ = fineHelicity (evolve (menu j) x) := by
  fin_cases j <;>
    simp [liftedReadout, liftingForm, endpointForms, fineHelicity, evolve, runWith, menu, read_pullback]

private theorem liftedReadout_step (d : Letter) (x : Fine ℝ) :
    liftedReadout (stepMatrix d *ᵥ x) = (transfer d)ᵀ *ᵥ liftedReadout x := by
  funext j
  change readForm (liftingForm j) (stepMatrix d *ᵥ x) =
    ∑ i, transfer d i j * readForm (liftingForm i) x
  rw [← read_pullback]
  exact (congrArg (fun F ↦ readForm F x) (liftingForm_invariant d j)).trans (read_sum _ _ _)

private theorem transfer_constant (d : Letter) (c : ℝ) :
    (transfer d)ᵀ *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  funext j
  change (∑ i, transfer d i j * c) = c
  rw [← Finset.sum_mul, transfer_columns_sum_one, one_mul]

private noncomputable def transferProduct : List Letter → Matrix (Fin 4) (Fin 4) ℝ
  | [] => 1
  | d :: word => transferProduct word * (transfer d)ᵀ

private theorem transferProduct_readout (word : List Letter) (x : Fine ℝ) (c : ℝ) :
    transferProduct word *ᵥ (liftedReadout x - fun _ ↦ c) =
      liftedReadout (evolve word x) - fun _ ↦ c := by
  induction word generalizing x with
  | nil => rw [transferProduct, one_mulVec]; rfl
  | cons d word ih =>
    change (transferProduct word * (transfer d)ᵀ) *ᵥ (liftedReadout x - fun _ ↦ c) =
      liftedReadout (evolve word (stepMatrix d *ᵥ x)) - fun _ ↦ c
    rw [← mulVec_mulVec, mulVec_sub, transfer_constant, ← liftedReadout_step, ih]

/-- A shared linear decoder for three stored signed readings, in menu order. -/
noncomputable def decodeExchange (word : List Letter) (record : Fin 3 → ℝ) : ℝ :=
  ∑ j, transferProduct word 0 j.succ * record j

/-- Subtracting the initial helicity from each lifted reading removes one
stored coordinate. Every chronological word is reconstructed by a linear
combination of the P, R and PP exchanges. -/
theorem three_signed_coordinates (word : List Letter) (x : Fine ℝ) :
    decodeExchange word (fun j ↦ fineHelicity (evolve (menu j) x) - fineHelicity x) =
      fineHelicity (evolve word x) - fineHelicity x := by
  have h := congrFun (transferProduct_readout word x (fineHelicity x)) 0
  change (∑ j, transferProduct word 0 j * (liftedReadout x j - fineHelicity x)) =
    liftedReadout (evolve word x) 0 - fineHelicity x at h
  rw [Fin.sum_univ_succ] at h
  simpa only [liftedReadout_initial, sub_self, mul_zero, zero_add, liftedReadout_menu,
    decodeExchange] using h

/-- The same three-coordinate record suffices on the unit-energy pair prior. -/
theorem decode_checkpoint (word : List Letter) (p : Checkpoint) :
    decodeExchange word (menuReadout p) = signedExchange word p :=
  three_signed_coordinates word (checkpointState p)

/-- info: 'Mhd.HallSwitchObservability.order_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_control
/-- info: 'Mhd.HallSwitchObservability.p_midpoint_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p_midpoint_control
/-- info: 'Mhd.HallSwitchObservability.p_native_time_rule_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p_native_time_rule_control
/-- info: 'Mhd.HallSwitchObservability.physical_affine_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_affine_determinant
/-- info: 'Mhd.HallSwitchObservability.no_two_affine_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_two_affine_coordinates
/-- info: 'Mhd.HallSwitchObservability.sample_menu_requires_two_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_menu_requires_two_bits
/-- info: 'Mhd.HallSwitchObservability.step_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_accepted
/-- info: 'Mhd.HallSwitchObservability.accepted_iff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_iff_step
/-- info: 'Mhd.HallSwitchObservability.fineHelicity_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fineHelicity_native
/-- info: 'Mhd.HallSwitchObservability.signedExchange_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedExchange_native
/-- info: 'Mhd.HallSwitchObservability.liftingForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liftingForm_invariant
/-- info: 'Mhd.HallSwitchObservability.decode_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_checkpoint

end Mhd.HallSwitchObservability
