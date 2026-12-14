import Max.BackwardEuler.BackwardEulerMomentEnclosure
import Max.BackwardEuler.BackwardEulerWindowMoments
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact inverse masses for fitted affine moment anchors

Replay takes indexed rational operands and a table with proved order and support.
Its caps apply to the number of entries, the binary input widths and the uniform
dyadic grid exponent. The output masses denote exact expressions in the original
powers and rational inverse.
-/

namespace Max.BackwardEulerMomentAnchors

open Matrix
open Max.BackwardEulerMomentEnclosure (DyadicInterval power powerWithCount weightedBounds momentBounds momentBounds_spec)
open Max.LossRelative (implicitEuler exactFlow implicitEuler_mem_convexHull_exactFlow_of_power_moments)
open scoped BigOperators NNReal

set_option autoImplicit false

variable {m n : ℕ}

/-- Admitted distinct rational base nodes in the submitted window. -/
structure NodeTable (n : ℕ) (base : ℚ) where
  node : Fin n → ℚ
  ordered : StrictMono node
  base_nonneg : 0 ≤ base
  support : ∀ j, node j ∈ Set.Icc base 1

variable {base : ℚ}

theorem NodeTable.node_nonneg (t : NodeTable n base) (j : Fin n) : 0 ≤ t.node j :=
  t.base_nonneg.trans (t.support j).1

theorem NodeTable.node_le_one (t : NodeTable n base) (j : Fin n) : t.node j ≤ 1 :=
  (t.support j).2

/-- The constant row is exactly one, including at a zero base node. -/
def powerMatrix (t : NodeTable n base) (degree : Fin m → ℕ) : Matrix (Fin (m + 1)) (Fin n) ℚ :=
  fun i j => Fin.cases 1 (fun k => t.node j ^ degree k) i

def targetVector (a : Fin m → ℚ) : Fin (m + 1) → ℚ := Fin.cons 1 a

/-- The columns of the mixing matrix specify laws on the same node table. -/
structure Certificate (n m : ℕ) where
  mix : Matrix (Fin n) (Fin (m + 1)) ℚ
  fitted : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ
  inverse : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ
  radius : ℚ
  precision : ℕ

/-- Caller-supplied limits for the finite rational replay on admitted inputs. -/
structure Limits where
  maxNodes : ℕ
  maxMoments : ℕ
  maxInputBits : ℕ
  maxDegreeBits : ℕ
  maxPrecision : ℕ

namespace Certificate

def fittedMass (c : Certificate n m) (a : Fin m → ℚ) : Fin (m + 1) → ℚ :=
  c.inverse *ᵥ targetVector a

private def intervalError (fit : ℚ) (bounds : ℚ × ℚ) : ℚ :=
  max (fit - bounds.1) (bounds.2 - fit)

/-- The worst coordinate displacement allowed by the two directed endpoints. -/
def coordinateError (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ)
    (j : Fin (m + 1)) (i : Fin m) : ℚ :=
  intervalError (c.fitted i.succ j) (momentBounds c.precision t.node (fun k => c.mix k j)
    t.node_nonneg t.node_le_one (degree i))

/-- All comparisons use rational data and directed powers of the submitted nodes. -/
def Checks (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ) (a : Fin m → ℚ) :
    Prop :=
  (∀ k j, 0 ≤ c.mix k j) ∧
  (∀ j, ∑ k, c.mix k j = 1) ∧
  (∀ k, 0 < ∑ j, c.mix k j) ∧
  (∀ j, c.fitted 0 j = 1) ∧
  c.fitted * c.inverse = 1 ∧
  0 < c.radius ∧
  (∀ j, 0 < c.fittedMass a j) ∧
  (∀ j, c.radius ^ 2 * (∑ i : Fin m, c.inverse j i.succ ^ 2) ≤ c.fittedMass a j ^ 2) ∧
  (∀ j, ∑ i, c.coordinateError t degree j i ^ 2 ≤ c.radius ^ 2 / 4)

private def allFin {k : ℕ} (test : Fin k → Bool) : Bool := (List.finRange k).all test

private theorem allFin_iff {k : ℕ} (test : Fin k → Bool) :
    allFin test = true ↔ ∀ i, test i = true := by simp [allFin, List.all_eq_true]

private def sumFin {k : ℕ} (x : Fin k → ℚ) : ℚ := Fin.foldl k (fun acc i => acc + x i) 0

private theorem sumFin_eq {k : ℕ} (x : Fin k → ℚ) : sumFin x = ∑ i, x i := by
  have fold {d : ℕ} (v : Fin d → ℚ) (s : ℚ) :
      Fin.foldl d (fun acc i => acc + v i) s = s + ∑ i, v i := by
    induction d generalizing s with
    | zero => simp
    | succ d ih => rw [Fin.foldl_succ, ih, Fin.sum_univ_succ, add_assoc]
  simpa only [sumFin, zero_add] using fold x 0

/-- Bound dimensions and the grid exponent before scanning binary degrees
and rational numerator and denominator magnitudes. -/
def withinLimits (c : Certificate n m) (limits : Limits) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ) : Bool :=
  if n ≤ limits.maxNodes ∧ m ≤ limits.maxMoments ∧ c.precision ≤ limits.maxPrecision then
    let fits (q : ℚ) := decide ((max q.num.natAbs q.den).log2 < limits.maxInputBits)
    fits base && fits c.radius &&
      allFin (fun k => fits (t.node k) && allFin (fun j => fits (c.mix k j))) &&
      allFin (fun i => decide (degree i = 0 ∨ (degree i).log2 < limits.maxDegreeBits) && fits (a i)) &&
      allFin (fun i => allFin (fun j => fits (c.fitted i j) && fits (c.inverse i j)))
  else false

private def powerStep {p : ℕ} (a b : DyadicInterval p) (even : Bool) : DyadicInterval p :=
  let sq := b.mul b
  if even then sq else sq.mul a

/-- Collect the halving parities, then fold the directed products from the leading digit. -/
private def powerLoop {p : ℕ} (a : DyadicInterval p) (d : ℕ) (parities : List Bool) : DyadicInterval p :=
  if d = 0 then parities.foldl (powerStep a) (DyadicInterval.one p)
  else if d = 1 then parities.foldl (powerStep a) a
  else powerLoop a (d / 2) (decide (d % 2 = 0) :: parities)
termination_by d
decreasing_by omega

private theorem powerLoop_eq {p : ℕ} (a : DyadicInterval p) (d : ℕ) (parities : List Bool) :
    powerLoop a d parities = parities.foldl (powerStep a) (a.powWithCount d).1 := by
  induction d using Nat.strong_induction_on generalizing parities with
  | h d ih =>
    by_cases zero : d = 0
    · subst d
      rw [powerLoop, if_pos rfl, DyadicInterval.powWithCount_zero]
    by_cases one : d = 1
    · subst d
      rw [powerLoop, if_neg (by decide : 1 ≠ (0 : ℕ)), if_pos rfl, DyadicInterval.powWithCount_one]
    have step : (a.powWithCount d).1 =
        powerStep a (a.powWithCount (d / 2)).1 (d % 2 = 0) := by
      conv_lhs => rw [DyadicInterval.powWithCount, if_neg zero, if_neg one]
      by_cases e : d % 2 = 0 <;> simp [powerStep, e]
    rw [powerLoop, if_neg zero, if_neg one, ih (d / 2) (by omega), List.foldl_cons, step]

private def evaluatedPower (p : ℕ) (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) (d : ℕ) : DyadicInterval p :=
  if d = 0 then DyadicInterval.one p
  else if x = 0 then DyadicInterval.zero p
  else if x = 1 then DyadicInterval.one p
  else powerLoop (DyadicInterval.ofRat p x lo hi) d []

private theorem evaluatedPower_eq (p : ℕ) (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) (d : ℕ) :
    evaluatedPower p x lo hi d = power p x lo hi d := by
  unfold evaluatedPower power powerWithCount
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [powerLoop_eq, List.foldl_nil]

/-- Compute each node power once on the uniform grid, then mix its endpoints. -/
private def checkDisplacements (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ) :
    Bool :=
  let boxes := Vector.ofFn fun i : Fin m => Vector.ofFn fun k : Fin n =>
    evaluatedPower c.precision (t.node k) (t.node_nonneg k) (t.node_le_one k) (degree i)
  allFin fun j : Fin (m + 1) => decide ((sumFin fun i : Fin m =>
    let row := boxes[i.val]
    let lo := sumFin fun k => c.mix k j * row[k.val].lower
    let hi := sumFin fun k => c.mix k j * row[k.val].upper
    intervalError (c.fitted i.succ j) (lo, hi) ^ 2) ≤ c.radius ^ 2 / 4)

private theorem checkDisplacements_iff (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) : c.checkDisplacements t degree = true ↔
      ∀ j, ∑ i, c.coordinateError t degree j i ^ 2 ≤ c.radius ^ 2 / 4 := by
  simp only [checkDisplacements, allFin_iff, decide_eq_true_eq, Vector.getElem_ofFn, sumFin_eq,
    evaluatedPower_eq, coordinateError, momentBounds, weightedBounds]

private def checkFacets (c : Certificate n m) (a : Fin m → ℚ) : Bool :=
  allFin fun j : Fin (m + 1) =>
    let b := sumFin fun i => c.inverse j i * targetVector a i
    decide (0 < b) && decide (c.radius ^ 2 * (sumFin fun i : Fin m => c.inverse j i.succ ^ 2) ≤ b ^ 2)

private theorem checkFacets_iff (c : Certificate n m) (a : Fin m → ℚ) :
    c.checkFacets a = true ↔ (∀ j, 0 < c.fittedMass a j) ∧
      ∀ j, c.radius ^ 2 * (∑ i : Fin m, c.inverse j i.succ ^ 2) ≤ c.fittedMass a j ^ 2 := by
  simp only [checkFacets, allFin_iff, Bool.and_eq_true, decide_eq_true_eq, sumFin_eq,
    fittedMass, Matrix.mulVec, dotProduct, forall_and]

/-- The grid exponent is uniform across moment rows. The inverse identity and
all finite quantifiers are checked entry by entry after operand admission. -/
def check (c : Certificate n m) (limits : Limits) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ) : Bool :=
  if c.withinLimits limits t degree a then
    allFin (fun k => allFin (fun j => decide (0 ≤ c.mix k j))) &&
    allFin (fun j => decide (sumFin (fun k => c.mix k j) = 1)) &&
    allFin (fun k => decide (0 < sumFin (fun j => c.mix k j))) &&
    allFin (fun j => decide (c.fitted 0 j = 1)) &&
    allFin (fun i => allFin (fun j => decide (sumFin (fun k => c.fitted i k * c.inverse k j) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) i j))) &&
    decide (0 < c.radius) && c.checkFacets a && c.checkDisplacements t degree
  else false

theorem check_iff (c : Certificate n m) (limits : Limits) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ) :
    c.check limits t degree a = true ↔ c.withinLimits limits t degree a = true ∧ c.Checks t degree a := by
  unfold check Checks
  split <;> simp_all only [Bool.and_eq_true, allFin_iff, decide_eq_true_eq, Matrix.ext_iff,
    checkDisplacements_iff, checkFacets_iff, sumFin_eq,
    and_assoc, true_and, Bool.false_eq_true, false_and]
  rfl

theorem dimensions_of_check {c : Certificate n m} {limits : Limits} {t : NodeTable n base}
    {degree : Fin m → ℕ} {a : Fin m → ℚ} (ok : c.check limits t degree a = true) :
    n ≤ limits.maxNodes ∧ m ≤ limits.maxMoments ∧ c.precision ≤ limits.maxPrecision := by
  have admitted := ((c.check_iff limits t degree a).mp ok).1
  unfold withinLimits at admitted
  split at admitted <;> simp_all

def trueAnchors (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  powerMatrix t degree * c.mix

/-- The exact law uses the original powers even when the checker sees only intervals. -/
noncomputable def mass (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ)
    (a : Fin m → ℚ) : Fin n → ℚ :=
  c.mix *ᵥ ((c.trueAnchors t degree)⁻¹ *ᵥ targetVector a)

end Certificate

private theorem relative_dot_bound (g d : Fin m → ℚ) {r b q : ℚ} (hb : 0 < b) (hq : 0 ≤ q)
    (facet : r ^ 2 * (∑ i, g i ^ 2) ≤ b ^ 2)
    (close : ∑ i, d i ^ 2 ≤ q ^ 2 * r ^ 2) :
    |∑ i, g i * d i| ≤ q * b := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g d
  have gNonneg : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have prod := mul_le_mul_of_nonneg_left close gNonneg
  have scaled := mul_le_mul_of_nonneg_left facet (sq_nonneg q)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hq hb.le)).mp
  rw [sq_abs]
  linarith only [cs, prod, scaled, mul_pow q b 2]

private theorem sum_mulVec_first (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (hH : ∀ j, H 0 j = 1) (x : Fin (m + 1) → ℚ) :
    (H *ᵥ x) 0 = ∑ i, x i := by
  simp [Matrix.mulVec, dotProduct, hH]

private theorem abs_mulVec_le (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (b : Fin (m + 1) → ℚ) (q : ℚ) (bound : ∀ i j, |E i j| ≤ q * b i)
    (x : Fin (m + 1) → ℚ) (i : Fin (m + 1)) :
    |(E *ᵥ x) i| ≤ q * b i * ∑ j, |x j| := by
  calc
    _ ≤ ∑ j, |E i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (q * b i) * |x j| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- The relative entry bound gives a contraction in the sum of absolute coordinates. -/
private theorem sum_abs_mulVec_le (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (b : Fin (m + 1) → ℚ) (hb : ∑ i, b i = 1) (q : ℚ)
    (bound : ∀ i j, |E i j| ≤ q * b i)
    (x : Fin (m + 1) → ℚ) :
    ∑ i, |(E *ᵥ x) i| ≤ q * ∑ j, |x j| := by
  calc
    _ ≤ ∑ i, q * b i * ∑ j, |x j| := Finset.sum_le_sum fun i _ => abs_mulVec_le E b q bound x i
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hb, mul_one]

/-- Spending at most a fraction `q < 1` of the fitted radius retains at
least `1 - q` of each fitted mass. -/
theorem inverse_weights_of_relative_displacement
    (H F A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (a : Fin m → ℚ) (r q : ℚ)
    (qNonneg : 0 ≤ q) (qSmall : q < 1)
    (trueFirst : ∀ j, H 0 j = 1) (fitFirst : ∀ j, F 0 j = 1) (inverse : F * A = 1)
    (positive : ∀ j, 0 < (A *ᵥ targetVector a) j)
    (facet : ∀ j, r ^ 2 * (∑ i : Fin m, A j i.succ ^ 2) ≤ (A *ᵥ targetVector a) j ^ 2)
    (close : ∀ j, ∑ i : Fin m, (F i.succ j - H i.succ j) ^ 2 ≤ q ^ 2 * r ^ 2) :
    H.det ≠ 0 ∧ ∀ j, (1 - q) * (A *ᵥ targetVector a) j ≤ (H⁻¹ *ᵥ targetVector a) j := by
  let y := targetVector a
  let b := A *ᵥ y
  let E := A * (F - H)
  have bpos (i : Fin (m + 1)) : 0 < b i := positive i
  have hb : ∑ i, b i = 1 := by
    rw [← sum_mulVec_first F fitFirst]
    change (F *ᵥ (A *ᵥ y)) 0 = 1
    rw [Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]
    rfl
  have bound (i j : Fin (m + 1)) : |E i j| ≤ q * b i := by
    change |∑ k, A i k * (F k j - H k j)| ≤ q * b i
    rw [Fin.sum_univ_succ, fitFirst, trueFirst, sub_self, mul_zero, zero_add]
    exact relative_dot_bound _ _ (positive i) qNonneg (facet i) (close j)
  have action (x : Fin (m + 1) → ℚ) : E *ᵥ x = x - A *ᵥ (H *ᵥ x) := by
    rw [show E = 1 - A * H by rw [← mul_eq_one_comm.mp inverse, ← Matrix.mul_sub]]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have det : H.det ≠ 0 := by
    intro singular
    obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
    have fixed : E *ᵥ x = x := by rw [action, hzero, Matrix.mulVec_zero, sub_zero]
    have small := sum_abs_mulVec_le E b hb q bound x
    rw [fixed] at small
    have nonneg : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have zeroSum : ∑ j, |x j| = 0 := le_antisymm (le_of_not_gt fun pos =>
      (not_lt_of_ge small) (by simpa using mul_lt_mul_of_pos_right qSmall pos)) nonneg
    apply hx
    funext i
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (x j)).mp
      zeroSum i (Finset.mem_univ _))
  refine ⟨det, ?_⟩
  let w := H⁻¹ *ᵥ y
  have solves : H *ᵥ w = y := by
    rw [show w = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 det),
      Matrix.one_mulVec]
  have normalized : ∑ j, w j = 1 := by rw [← sum_mulVec_first H trueFirst, solves]; rfl
  have residual : E *ᵥ w = w - b := by rw [action, solves]
  -- Shift the error by fitted mass to obtain a nonnegative matrix with column mass q.
  let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j => E i j + q * b i
  have nonneg (i j) : 0 ≤ K i j := by
    change 0 ≤ E i j + q * b i
    linarith only [(abs_le.mp (bound i j)).1]
  have product : F * E = F - H := by
    rw [show E = A * (F - H) from rfl, ← Matrix.mul_assoc, inverse, Matrix.one_mul]
  have col (j : Fin (m + 1)) : ∑ i, K i j = q := by
    have sumE : ∑ i, E i j = 0 := by
      simpa only [Matrix.mul_apply, fitFirst, trueFirst, Matrix.sub_apply, one_mul, sub_self] using
        congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ => M 0 j) product
    simp only [K, Finset.sum_add_distrib, sumE, ← Finset.mul_sum, hb, mul_one, zero_add]
  have decomposition (i) : w i = (1 - q) * b i + (K *ᵥ w) i := by
    have hK : (K *ᵥ w) i = (E *ᵥ w) i + q * b i := by
      simp only [Matrix.mulVec, dotProduct, K, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, normalized, mul_one]
    rw [hK, residual, Pi.sub_apply]
    ring
  have small : ∑ i, |w i| ≤ (1 - q) + q * ∑ j, |w j| := by
    calc
      _ ≤ ∑ i, ((1 - q) * b i + ∑ j, K i j * |w j|) := Finset.sum_le_sum fun i _ => by
        rw [decomposition i]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr qSmall.le) (bpos i).le)]
        refine add_le_add_right ?_ _
        calc
          |(K *ᵥ w) i| ≤ ∑ j, |K i j * w j| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (nonneg i j)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb, mul_one, Finset.sum_comm]
        simp only [← Finset.sum_mul, col, Finset.mul_sum]
  have total : ∑ j, |w j| ≤ 1 := by
    apply le_of_not_gt
    intro large
    have := mul_pos (sub_pos.mpr qSmall) (sub_pos.mpr large)
    linarith only [small, this]
  intro i
  have err := abs_mulVec_le E b q bound w i
  rw [residual, Pi.sub_apply] at err
  have lower := (abs_le.mp err).1
  have upper := mul_le_mul_of_nonneg_left total (mul_nonneg qNonneg (bpos i).le)
  change (1 - q) * b i ≤ w i
  linarith only [lower, upper]

/-- The captured replay profile spends at most half the fitted radius. -/
theorem inverse_weights_of_fitted_anchors
    (H F A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (a : Fin m → ℚ) (r : ℚ)
    (trueFirst : ∀ j, H 0 j = 1) (fitFirst : ∀ j, F 0 j = 1) (inverse : F * A = 1)
    (positive : ∀ j, 0 < (A *ᵥ targetVector a) j)
    (facet : ∀ j, r ^ 2 * (∑ i : Fin m, A j i.succ ^ 2) ≤ (A *ᵥ targetVector a) j ^ 2)
    (close : ∀ j, ∑ i : Fin m, (F i.succ j - H i.succ j) ^ 2 ≤ r ^ 2 / 4) :
    H.det ≠ 0 ∧ ∀ j, (A *ᵥ targetVector a) j / 2 ≤ (H⁻¹ *ᵥ targetVector a) j := by
  obtain ⟨det, bound⟩ :=
    inverse_weights_of_relative_displacement H F A a r (1 / 2) (by norm_num) (by norm_num)
      trueFirst fitFirst inverse positive facet (fun j => by convert close j using 1; ring)
  exact ⟨det, fun j => by convert bound j using 1; ring⟩

namespace DisplacementControl

private def trueColumns (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 1; (1 + q) / 4, (3 + q) / 4]

private def fittedInverse : Matrix (Fin 2) (Fin 2) ℚ :=
  !![3 / 2, -2; -1 / 2, 2]

private def target : Fin 1 → ℚ := fun _ => 1 / 2

/-- For degree one and Euler parameter one, a common node translation attains
the relative mass bound. At the full fitted radius the second true mass is zero. -/
theorem relative_displacement_is_sharp {q : ℚ} (hq : 0 ≤ q) (hqOne : q ≤ 1) :
    let H := trueColumns q
    let F := trueColumns 0
    let A := fittedInverse
    let r : ℚ := 1 / 4
    (∀ j, H 0 j = 1 ∧ F 0 j = 1 ∧ H 1 j ∈ Set.Ioc (0 : ℚ) 1) ∧
    H 1 0 < H 1 1 ∧ F * A = 1 ∧
    (∀ j, (A *ᵥ targetVector target) j = 1 / 2 ∧
      r ^ 2 * (∑ i : Fin 1, A j i.succ ^ 2) = (A *ᵥ targetVector target) j ^ 2 ∧
      (∑ i : Fin 1, (F i.succ j - H i.succ j) ^ 2) = q ^ 2 * r ^ 2) ∧
    H.det = 1 / 2 ∧ (H⁻¹ *ᵥ targetVector target) 1 = (1 - q) / 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [trueColumns, Set.mem_Ioc] <;> constructor <;> linarith
  · norm_num [trueColumns]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [trueColumns, fittedInverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro j
    fin_cases j <;> norm_num [trueColumns, fittedInverse, target, targetVector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Fin.sum_univ_two] <;> ring
  · simp [trueColumns, Matrix.det_fin_two]
    ring
  · let w : Fin 2 → ℚ := ![(1 + q) / 2, (1 - q) / 2]
    have solves : trueColumns q *ᵥ w = targetVector target := by
      funext i
      fin_cases i <;> norm_num [trueColumns, w, target, targetVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring
    have det : (trueColumns q).det ≠ 0 := by
      simp [trueColumns, Matrix.det_fin_two]
      linarith
    rw [← solves, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det),
      Matrix.one_mulVec]
    rfl

/-- Squared facet tests can pass for a target beyond the last fitted node. -/
theorem squared_facets_allow_negative_mass :
    let A := fittedInverse
    let a : Fin 1 → ℚ := fun _ => 7 / 8
    (∀ j, (1 / 8 : ℚ) ^ 2 * (∑ i : Fin 1, A j i.succ ^ 2) ≤ (A *ᵥ targetVector a) j ^ 2) ∧
      (A *ᵥ targetVector a) 0 < 0 := by
  dsimp only
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [fittedInverse, targetVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two]
  · norm_num [fittedInverse, targetVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end DisplacementControl

namespace Certificate

private theorem coordinateError_bounds (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (nonneg : ∀ k j, 0 ≤ c.mix k j) (stochastic : ∀ j, ∑ k, c.mix k j = 1)
    (j : Fin (m + 1)) (i : Fin m) :
    |c.fitted i.succ j - c.trueAnchors t degree i.succ j| ≤ c.coordinateError t degree j i := by
  let interval := momentBounds c.precision t.node (fun k => c.mix k j) t.node_nonneg
    t.node_le_one (degree i)
  obtain ⟨_, lo, hi, _⟩ := momentBounds_spec c.precision t.node (fun k => c.mix k j)
    t.node_nonneg t.node_le_one (fun k => nonneg k j) (stochastic j) (degree i)
  have moment : c.trueAnchors t degree i.succ j = ∑ k, c.mix k j * t.node k ^ degree i := by
    simp only [trueAnchors, Matrix.mul_apply, powerMatrix, Fin.cases_succ, mul_comm]
  change interval.1 ≤ _ at lo
  change _ ≤ interval.2 at hi
  change _ ≤ max (c.fitted i.succ j - interval.1) (interval.2 - c.fitted i.succ j)
  rw [moment, abs_le]
  constructor
  · linarith only [hi, le_max_right (c.fitted i.succ j - interval.1) (interval.2 - c.fitted i.succ j)]
  · exact (sub_le_sub_left lo _).trans (le_max_left _ _)

/-- The full normalized power system solved by the exact masses on the admitted nodes. -/
structure ExactLaw (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ)
    (a : Fin m → ℚ) : Prop where
  nonsingular : (c.trueAnchors t degree).det ≠ 0
  anchor_pos : ∀ j, 0 < ((c.trueAnchors t degree)⁻¹ *ᵥ targetVector a) j
  mass_pos : ∀ k, 0 < c.mass t degree a k
  normalized : ∑ k, c.mass t degree a k = 1
  moments : ∀ i, ∑ k, c.mass t degree a k * t.node k ^ degree i = a i

/-- Identity mixing specializes the admitted law to the inverse of the true
power columns on the submitted nodes. -/
theorem ExactLaw.pure_nodes {c : Certificate (m + 1) m} {t : NodeTable (m + 1) base}
    {degree : Fin m → ℕ} {a : Fin m → ℚ} (law : c.ExactLaw t degree a)
    (pure : c.mix = 1) :
    (powerMatrix t degree).det ≠ 0 ∧
    c.mass t degree a = (powerMatrix t degree)⁻¹ *ᵥ targetVector a := by
  have columns : c.trueAnchors t degree = powerMatrix t degree := by
    simp [trueAnchors, pure]
  exact ⟨columns ▸ law.nonsingular, by simp [mass, pure, columns]⟩

private theorem exact_law_of_true_inverse (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ)
    (nonneg : ∀ k j, 0 ≤ c.mix k j) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (det : (c.trueAnchors t degree).det ≠ 0)
    (wpos : ∀ j, 0 < ((c.trueAnchors t degree)⁻¹ *ᵥ targetVector a) j) :
    c.ExactLaw t degree a := by
  let H := c.trueAnchors t degree
  let w := H⁻¹ *ᵥ targetVector a
  have solves : powerMatrix t degree *ᵥ c.mass t degree a = targetVector a := by
    change powerMatrix t degree *ᵥ (c.mix *ᵥ w) = _
    rw [Matrix.mulVec_mulVec]
    change H *ᵥ (H⁻¹ *ᵥ targetVector a) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 det), Matrix.one_mulVec]
  refine ⟨det, wpos, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => nonneg k j).mp (used k)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (nonneg k j) (wpos j).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (wpos j)⟩
  · simpa only [powerMatrix, Matrix.mulVec, dotProduct, Fin.cases_zero, one_mul,
      targetVector, Fin.cons_zero] using congrFun solves 0
  · intro i
    simpa only [powerMatrix, Matrix.mulVec, dotProduct, Fin.cases_succ, mul_comm,
      targetVector, Fin.cons_succ] using congrFun solves i.succ

private theorem trueAnchors_first (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (stochastic : ∀ j, ∑ k, c.mix k j = 1) (j : Fin (m + 1)) :
    c.trueAnchors t degree 0 j = 1 := by
  simpa only [trueAnchors, Matrix.mul_apply, powerMatrix, Fin.cases_zero, one_mul]
    using stochastic j

/-- A certified displacement bound suffices for the exact law. Backends may
use any directed arithmetic that establishes this bound. -/
theorem exact_law_of_displacement (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ)
    (nonneg : ∀ k j, 0 ≤ c.mix k j) (stochastic : ∀ j, ∑ k, c.mix k j = 1)
    (used : ∀ k, 0 < ∑ j, c.mix k j) (first : ∀ j, c.fitted 0 j = 1)
    (inv : c.fitted * c.inverse = 1) (pos : ∀ j, 0 < c.fittedMass a j)
    (facet : ∀ j, c.radius ^ 2 * (∑ i : Fin m, c.inverse j i.succ ^ 2) ≤ c.fittedMass a j ^ 2)
    (displaced : ∀ j, ∑ i : Fin m, (c.fitted i.succ j - c.trueAnchors t degree i.succ j) ^ 2 ≤
      c.radius ^ 2 / 4) : c.ExactLaw t degree a := by
  obtain ⟨det, floor⟩ := inverse_weights_of_fitted_anchors (c.trueAnchors t degree)
    c.fitted c.inverse a c.radius (c.trueAnchors_first t degree stochastic) first inv pos facet
    displaced
  exact c.exact_law_of_true_inverse t degree a nonneg used det
    (fun j => (half_pos (pos j)).trans_le (floor j))

/-- With exact fitted columns, the checked inverse and positive fitted masses
give the exact law. Any enclosure backend may establish the column equality. -/
theorem exact_law_of_fitted_equality (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ)
    (nonneg : ∀ k j, 0 ≤ c.mix k j) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (inv : c.fitted * c.inverse = 1) (pos : ∀ j, 0 < c.fittedMass a j)
    (equal : c.trueAnchors t degree = c.fitted) : c.ExactLaw t degree a := by
  have trueInv : (c.trueAnchors t degree) * c.inverse = 1 := equal ▸ inv
  apply c.exact_law_of_true_inverse t degree a nonneg used
    (Matrix.det_ne_zero_of_right_inverse trueInv)
  rwa [Matrix.inv_eq_right_inv trueInv]

/-- Exact directed boxes and signed positive barycentric weights suffice. -/
theorem exact_law_of_zero_error (c : Certificate n m) (t : NodeTable n base)
    (degree : Fin m → ℕ) (a : Fin m → ℚ)
    (nonneg : ∀ k j, 0 ≤ c.mix k j) (stochastic : ∀ j, ∑ k, c.mix k j = 1)
    (used : ∀ k, 0 < ∑ j, c.mix k j) (first : ∀ j, c.fitted 0 j = 1)
    (inv : c.fitted * c.inverse = 1) (pos : ∀ j, 0 < c.fittedMass a j)
    (zero_error : ∀ j i, c.coordinateError t degree j i = 0) :
    c.ExactLaw t degree a := by
  have equal : c.trueAnchors t degree = c.fitted := by
    ext i j
    induction i using Fin.cases with
    | zero => exact (c.trueAnchors_first t degree stochastic j).trans (first j).symm
    | succ i =>
      have bound := c.coordinateError_bounds t degree nonneg stochastic j i
      rw [zero_error] at bound
      exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))).symm
  exact c.exact_law_of_fitted_equality t degree a nonneg used inv pos equal

/-- Directed ranges for the mixed columns imply all true anchor and node signs. -/
theorem exact_law (c : Certificate n m) (t : NodeTable n base) (degree : Fin m → ℕ)
    (a : Fin m → ℚ) (checked : c.Checks t degree a) : c.ExactLaw t degree a := by
  obtain ⟨nonneg, stochastic, used, first, inv, _, pos, facet, close⟩ := checked
  refine c.exact_law_of_displacement t degree a nonneg stochastic used first inv pos facet (fun j => ?_)
  refine (Finset.sum_le_sum fun i _ => ?_).trans (close j)
  have err := c.coordinateError_bounds t degree nonneg stochastic j i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) err 2

/-- Acceptance of the finite rational checks gives the exact inverse law. -/
theorem check_sound {c : Certificate n m} {t : NodeTable n base} {degree : Fin m → ℕ}
    {a : Fin m → ℚ} {limits : Limits} (ok : c.check limits t degree a = true) :
    c.ExactLaw t degree a := by
  exact c.exact_law t degree a ((c.check_iff limits t degree a).mp ok).2

/-- The exact law covers the physical Euler window for the submitted spectral rates. -/
theorem ExactLaw.exactFlow_window {c : Certificate n m} {t : NodeTable n base} {degree : Fin m → ℕ}
    {a : Fin m → ℚ} (law : c.ExactLaw t degree a)
    {N : Type*} [Fintype N] [DecidableEq N] {L : Matrix N N ℝ} (psd : L.PosSemidef)
    (h H : ℝ≥0) {rate : ℝ} (hrate : 0 < rate)
    (cover : ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      ∃ j : Fin m, psd.isHermitian.eigenvalues i = (degree j : ℝ) * rate)
    (deadline : ∀ k, Real.exp (-((H : ℝ) * rate)) ≤ (t.node k : ℝ))
    (target : ∀ i, (a i : ℝ) = (1 + (h : ℝ) * ((degree i : ℝ) * rate))⁻¹) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Set.Iic H) := by
  let degrees := Finset.univ.image degree
  have covered (k : N) : psd.isHermitian.eigenvalues k = 0 ∨
      ∃ d ∈ degrees, psd.isHermitian.eigenvalues k = (d : ℝ) * rate := by
    rcases cover k with zero | ⟨j, eq⟩
    · exact Or.inl zero
    · exact Or.inr ⟨degree j, Finset.mem_image_of_mem degree (Finset.mem_univ j), eq⟩
  refine implicitEuler_mem_convexHull_exactFlow_of_power_moments psd h H hrate covered
    (fun k => (t.node k : ℝ)) (fun k => (c.mass t degree a k : ℝ))
    (fun k => ⟨deadline k, by exact_mod_cast t.node_le_one k⟩)
    (fun k => by exact_mod_cast (law.mass_pos k).le) (by exact_mod_cast law.normalized) ?_
  intro d hd
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
  rw [← target i]
  exact_mod_cast law.moments i

/-- The checked law covers the physical Euler window for the submitted spectral rates. -/
theorem exactFlow_window {c : Certificate n m} {t : NodeTable n base} {degree : Fin m → ℕ}
    {a : Fin m → ℚ} {limits : Limits} (ok : c.check limits t degree a = true)
    {N : Type*} [Fintype N] [DecidableEq N] {L : Matrix N N ℝ} (psd : L.PosSemidef)
    (h H : ℝ≥0) {rate : ℝ} (hrate : 0 < rate)
    (cover : ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      ∃ j : Fin m, psd.isHermitian.eigenvalues i = (degree j : ℝ) * rate)
    (deadline : ∀ k, Real.exp (-((H : ℝ) * rate)) ≤ (t.node k : ℝ))
    (target : ∀ i, (a i : ℝ) = (1 + (h : ℝ) * ((degree i : ℝ) * rate))⁻¹) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Set.Iic H) :=
  (check_sound ok).exactFlow_window psd h H hrate cover deadline target

end Certificate

namespace MixedControl

private def table : NodeTable 4 0 where
  node := ![0, 1 / 3, 2 / 3, 1]
  ordered := by decide +kernel
  base_nonneg := by norm_num
  support := by decide +kernel

private def record : Certificate 4 2 where
  mix := !![1, 0, 0; 0, 0, 1 / 2; 0, 0, 1 / 2; 0, 1, 0]
  fitted := !![1, 1, 1; 0, 1, 1 / 2; 0, 1, 9 / 32]
  inverse := !![1, -(23 / 7), 16 / 7; 0, -(9 / 7), 16 / 7; 0, 32 / 7, -(32 / 7)]
  radius := 1 / 48
  precision := 12

private def run (c : Certificate 4 2) : Bool :=
  c.check ⟨4, 2, 12, 2, 12⟩ table ![1, 2] ![1 / 2, 1 / 3]

/-- The mixed second moment is fitted at 9/32 while its true value is 5/18. -/
example : run record = true := by decide +kernel

/-- An unused node and a negative mixing entry both fail with normalized columns. -/
example :
    run { record with mix := !![1, 0, 0; 0, 0, 0; 0, 0, 1; 0, 1, 0] } = false ∧
    run { record with mix := !![5 / 4, 0, 0; -(1 / 4), 0, 1 / 2; 0, 0, 1 / 2; 0, 1, 0] } = false := by
  decide +kernel

/-- An incorrect inverse, an insufficient displacement margin and coarse powers fail replay. -/
example : run { record with inverse := 1 } = false ∧
    run { record with radius := 1 / 192 } = false ∧
    run { record with precision := 0 } = false := by decide +kernel

end MixedControl

namespace LargeDegreeControl

private def degree : ℕ := 2 ^ 64

private def table : NodeTable 2 (1 / 4) where
  node := ![1 / 2, 1]
  ordered := by decide +kernel
  base_nonneg := by norm_num
  support := by decide +kernel

private def record : Certificate 2 1 where
  mix := 1
  fitted := !![1, 1; 0, 1]
  inverse := !![1, -1; 0, 1]
  radius := 1 / (2 : ℚ) ^ 65
  precision := 72

private def run (degreeBits : ℕ) : Bool :=
  record.check ⟨2, 1, 96, degreeBits, 72⟩ table ![degree] ![(1 + (degree : ℚ))⁻¹]

/-- The interior node needs directed powering on the fixed grid. -/
private theorem acceptsAtDegreeLimit : run 65 = true := by decide +kernel

private theorem rejectsOneBitShort : run 64 = false := by decide +kernel

end LargeDegreeControl

/-- info: 'Max.BackwardEulerMomentAnchors.inverse_weights_of_fitted_anchors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_weights_of_fitted_anchors

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.exact_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.exact_law

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.exact_law_of_zero_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.exact_law_of_zero_error

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.check_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.check_sound

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.exactFlow_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.exactFlow_window

end Max.BackwardEulerMomentAnchors
