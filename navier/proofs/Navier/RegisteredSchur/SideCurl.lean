import Navier.RegisteredSchur.RectangularField

/-! Registered full-side curl measurements in increasing Cartesian coordinates. -/

namespace Navier.RegisteredSchur.SideCurl

open Polynomial TraceSchur RegisteredTrace RectangularField
open Navier.HangingFaceFlux.RepairContract (lowerHalf upperHalf)
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
  (coarsePair coarsePair_comm finePair_apply)

noncomputable section

/-- One normalized Legendre coefficient on a full side in its increasing coordinate. -/
def normalizedMoment (n : ℕ) (f : ℝ[X]) : ℝ := (2 * (n : ℝ) + 1) * coarsePair (mode n) f

theorem moments_eq_normalized (p : ℕ) (f : ℝ[X]) :
    moments p f = (normalizedMoment p f, normalizedMoment (p + 1) f) := by
  apply Prod.ext
  · rfl
  · simp only [moments, normalizedMoment, Nat.cast_add, Nat.cast_one]
    ring

/-- The Cartesian factors of the signed curl potential. The signs compensate for
the outward normals and the convention `(∂y, -∂x)` for the curl. -/
def orientedTensor (p n : ℕ) (s : Side) : ℝ[X] × ℝ[X] :=
  match s with
  | .east => (X ^ (3 * p), primitive n)
  | .west => ((1 - X) ^ (3 * p), -primitive n)
  | .south => (primitive n, (1 - X) ^ (3 * p))
  | .north => (-primitive n, X ^ (3 * p))

private theorem intervalPair_eq (f g : ℝ[X]) : intervalPair f g = coarsePair f g := rfl

theorem normalizedMoment_smul (n : ℕ) (c : ℝ) (f : ℝ[X]) :
    normalizedMoment n (c • f) = c * normalizedMoment n f := by
  simp only [normalizedMoment, map_smul, smul_eq_mul]
  ring

private theorem derivative_pair (n : ℕ) (f : ℝ[X]) :
    intervalPair f (primitive n).derivative = normalizedMoment n f := by
  rw [intervalPair_eq, primitive_derivative, map_smul, coarsePair_comm f (mode n)]
  rfl

private theorem curlWork_primitive {n : ℕ} (hn : 0 < n) (a b normal : ℝ[X]) :
    curlWork a b normal (primitive n) =
      (a.eval 1 * normal.eval 1 - a.eval 0 * normal.eval 0) * normalizedMoment n b := by
  have hNormal := pair_by_parts 0 1 a normal
  have hTangent := pair_by_parts 0 1 b (primitive n)
  have hEnds := primitive_ends hn
  change intervalPair a.derivative normal + intervalPair a normal.derivative = _ at hNormal
  change intervalPair b.derivative (primitive n) + intervalPair b (primitive n).derivative = _ at hTangent
  rw [hEnds.1, hEnds.2, mul_zero, mul_zero, sub_self] at hTangent
  unfold curlWork
  rw [show intervalPair b.derivative (primitive n) = -intervalPair b (primitive n).derivative by
    linarith only [hTangent], derivative_pair]
  calc
    _ = (intervalPair a.derivative normal + intervalPair a normal.derivative) * normalizedMoment n b := by ring
    _ = _ := by rw [hNormal]

private theorem curlWork_swap (a b c d : ℝ[X]) : curlWork a b c d = -curlWork b a d c := by
  unfold curlWork
  ring

private theorem curlWork_neg_right (a b c d : ℝ[X]) :
    curlWork a b c (-d) = -curlWork a b c d := by
  simp only [curlWork, intervalPair_eq, map_neg]
  ring

/-- The signed potential gives the normalized work on any one of the four sides. -/
theorem orientedTensor_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n) (s : Side) (a b : ℝ[X]) :
    let z := orientedTensor p n s
    curlWork a b z.1 z.2 = normalizedMoment n (tensorTrace s a b) := by
  have hPower : 3 * p ≠ 0 := by omega
  cases s with
  | east =>
    simp [orientedTensor, tensorTrace, curlWork_primitive hn, normalizedMoment_smul, hPower]
  | west =>
    simp [orientedTensor, tensorTrace, curlWork_neg_right, curlWork_primitive hn, normalizedMoment_smul, hPower]
  | south =>
    change curlWork a b (primitive n) ((1 - X) ^ (3 * p)) = _
    rw [curlWork_swap]
    simp [tensorTrace, curlWork_primitive hn, normalizedMoment_smul, hPower]
  | north =>
    change curlWork a b (-primitive n) (X ^ (3 * p)) = _
    rw [curlWork_swap]
    simp [tensorTrace, curlWork_neg_right, curlWork_primitive hn, normalizedMoment_smul, hPower]

private def reflect (f : ℝ[X]) : ℝ[X] := f.comp (1 - X)

private theorem reflect_eval (f : ℝ[X]) (x : ℝ) : (reflect f).eval x = f.eval (1 - x) := by
  simp [reflect, eval_comp]

private theorem reflect_derivative (f : ℝ[X]) : (reflect f).derivative = -reflect f.derivative := by
  simp [reflect, derivative_comp]

private theorem reflect_power (n : ℕ) : reflect (X ^ n) = (1 - X) ^ n := by
  simp [reflect, pow_comp]

private theorem coarsePair_reflect (f g : ℝ[X]) : coarsePair (reflect f) (reflect g) = coarsePair f g := by
  change (∫ x in (0 : ℝ)..1, (reflect f).eval x * (reflect g).eval x) =
    ∫ x in (0 : ℝ)..1, f.eval x * g.eval x
  simp only [reflect_eval]
  have h := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => f.eval x * g.eval x)
    (a := 0) (b := 1) 1
  simpa using h

private theorem energy_reflect_left (f g : ℝ[X]) :
    squareCurlEnergy (reflect f) g = squareCurlEnergy f g := by
  rw [squareCurlEnergy, coarsePair_reflect, reflect_derivative]
  simp [squareCurlEnergy, coarsePair_reflect]

private theorem energy_neg_left (f g : ℝ[X]) :
    squareCurlEnergy (-f) g = squareCurlEnergy f g := by
  simp [squareCurlEnergy, derivative_neg]

private theorem energy_neg_right (f g : ℝ[X]) :
    squareCurlEnergy f (-g) = squareCurlEnergy f g := by
  simp [squareCurlEnergy, derivative_neg]

private theorem energy_swap (f g : ℝ[X]) : squareCurlEnergy f g = squareCurlEnergy g f := by
  unfold squareCurlEnergy
  ring

/-- Reflection of the normal coordinate, reversal of sign, and exchange of axes
preserve the physical squared norm of the full-side measurement. -/
theorem orientedTensor_energy (p n : ℕ) (s : Side) :
    let z := orientedTensor p n s
    squareCurlEnergy z.1 z.2 = squareCurlEnergy (X ^ (3 * p)) (primitive n) := by
  cases s with
  | east => rfl
  | west =>
    change squareCurlEnergy ((1 - X) ^ (3 * p)) (-primitive n) = _
    rw [energy_neg_right, ← reflect_power, energy_reflect_left]
  | south =>
    change squareCurlEnergy (primitive n) ((1 - X) ^ (3 * p)) = _
    rw [energy_swap, ← reflect_power, energy_reflect_left]
  | north =>
    change squareCurlEnergy (-primitive n) (X ^ (3 * p)) = _
    rw [energy_neg_left, energy_swap]

/-- The L² field measuring one side of the unit chart. -/
def fullSideCurl (p n : ℕ) (s : Side) : Field :=
  let z := orientedTensor p n s
  curl unitSquare z.1 z.2

/-- Work against an arbitrary tensor gradient reads the normalized moment of its actual trace. -/
theorem fullSideCurl_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n) (s : Side) (a b : ℝ[X]) :
    inner ℝ (gradient unitSquare a b) (fullSideCurl p n s) = normalizedMoment n (tensorTrace s a b) := by
  rw [fullSideCurl, inner_gradient_curl_unit]
  exact orientedTensor_work hp hn s a b

theorem fullSideCurl_norm_sq {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n) (s : Side) :
    ‖fullSideCurl p n s‖ ^ 2 = curlEnergy p n := by
  rw [fullSideCurl, normSq_curl_unit, orientedTensor_energy, registered_curl_norm hp hn]

theorem fullSideCurl_energy_le_one {p n : ℕ} (hp : 4 ≤ p) (hn : p ≤ n) (hn' : n ≤ p + 1) (s : Side) :
    ‖fullSideCurl p n s‖ ^ 2 ≤ 1 := by
  rw [fullSideCurl_norm_sq hp (by omega)]
  exact curlEnergy_le_one hp hn hn'

/-- Either registered order gives a unit-norm bound for all four oriented measurements. -/
theorem fullSideCurl_norm_le_one {p n : ℕ} (hp : 4 ≤ p) (hn : p ≤ n) (hn' : n ≤ p + 1) (s : Side) :
    ‖fullSideCurl p n s‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [one_pow] using fullSideCurl_energy_le_one hp hn hn' s

/-- The contribution to a coarse-side read from one local half polynomial. -/
def quarterMoment (n : ℕ) (upper : Bool) (q : ℝ[X]) : ℝ :=
  (2 * (n : ℝ) + 1) * (1 / 2) * coarsePair (halfPolynomial upper (mode n)) q

theorem splitMoments_eq_quarterMoments (p : ℕ) (f : ℝ[X] × ℝ[X]) :
    splitMoments p f =
      (quarterMoment p false f.1 + quarterMoment p true f.2,
        quarterMoment (p + 1) false f.1 + quarterMoment (p + 1) true f.2) := by
  ext <;> simp [splitMoments, quarterMoment, finePair_apply, halfPolynomial, Nat.cast_add,
    Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.restrict] <;> ring

private theorem halfPolynomial_smul (upper : Bool) (c : ℝ) (q : ℝ[X]) :
    halfPolynomial upper (c • q) = c • halfPolynomial upper q := by
  cases upper <;> simp [halfPolynomial, lowerHalf, upperHalf, smul_comp]

/-- A supported coarse quarter contributes to the east measurement alone. -/
theorem orientedTensor_quarter_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n)
    (s : Side) (upper : Bool) (v : Pair) :
    let z := orientedTensor p n s
    quarterWork p upper (coherentTrace p v) z.1 z.2 =
      if s = .east then quarterMoment n upper (coherentTrace p v) else 0 := by
  dsimp only
  rw [quarter_work hp]
  have hPower : 3 * p ≠ 0 := by omega
  obtain ⟨_, hEnds⟩ := primitive_ends hn
  cases s with
  | east =>
    simp [orientedTensor, quarterMoment, primitive_derivative, halfPolynomial_smul, smul_eq_mul,
      coarsePair_comm (coherentTrace p v)]
    ring
  | west => simp [orientedTensor, hPower]
  | south => simp [orientedTensor, hEnds]
  | north => simp [orientedTensor, hEnds]

/-- Coarse right-half support in the intact square coordinates. -/
def coarseQuarter (upper : Bool) : Rectangle := ⟨1 / 2, 1, offset upper / 2, (offset upper + 1) / 2⟩

def coarseQuarterGradient (p : ℕ) (upper : Bool) (v : Pair) : Field :=
  gradient (coarseQuarter upper) (quarterNormal p) (quarterTangent upper (coherentTrace p v))

/-- Work of the actual supported quarter against an intact coarse-side measurement. -/
theorem coarseQuarterGradient_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n)
    (s : Side) (upper : Bool) (v : Pair) :
    inner ℝ (coarseQuarterGradient p upper v) (fullSideCurl p n s) =
      if s = .east then quarterMoment n upper (coherentTrace p v) else 0 := by
  have hOrdered : (coarseQuarter upper).Ordered := by
    cases upper <;> norm_num [coarseQuarter, Rectangle.Ordered, offset]
  have hWithin : (coarseQuarter upper).Within unitSquare := by
    cases upper <;> norm_num [coarseQuarter, Rectangle.Within, offset, unitSquare]
  rw [coarseQuarterGradient, fullSideCurl, inner_gradient_curl_of_subset _ _ hOrdered hWithin]
  exact orientedTensor_quarter_work hp hn s upper v

end

end Navier.RegisteredSchur.SideCurl

/-- info: 'Navier.RegisteredSchur.SideCurl.fullSideCurl_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.SideCurl.fullSideCurl_work

/-- info: 'Navier.RegisteredSchur.SideCurl.fullSideCurl_norm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.SideCurl.fullSideCurl_norm_le_one

/-- info: 'Navier.RegisteredSchur.SideCurl.coarseQuarterGradient_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.SideCurl.coarseQuarterGradient_work
