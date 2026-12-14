import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite stationary Poisson witnesses

A potential for a state readout or an edge payoff separates its accumulated
sum into centered edge increments and a bounded difference of endpoint potentials.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates

/-- A finite transition law and a stationary initial distribution. -/
structure StationaryKernel (State : Type*) [Fintype State] where
  transition : State → State → ℝ
  weight : State → ℝ
  transition_nonneg : ∀ i j, 0 ≤ transition i j
  weight_nonneg : ∀ i, 0 ≤ weight i
  row_sum : ∀ i, ∑ j, transition i j = 1
  weight_sum : ∑ i, weight i = 1
  stationary : ∀ j, ∑ i, weight i * transition i j = weight j

namespace StationaryKernel

variable {State : Type*} [Fintype State] (K : StationaryKernel State)

def rowMean (i : State) (f : State → ℝ) : ℝ := ∑ j, K.transition i j * f j

def average (f : State → ℝ) : ℝ := ∑ i, K.weight i * f i

private theorem rowMean_const (i : State) (c : ℝ) :
    K.rowMean i (fun _ => c) = c := by
  rw [rowMean, ← Finset.sum_mul, K.row_sum, one_mul]

private theorem average_const (c : ℝ) : K.average (fun _ => c) = c := by
  rw [average, ← Finset.sum_mul, K.weight_sum, one_mul]

private theorem rowMean_add (i : State) (f g : State → ℝ) :
    K.rowMean i (fun j => f j + g j) = K.rowMean i f + K.rowMean i g := by
  simp only [rowMean, mul_add, Finset.sum_add_distrib]

private theorem average_add (f g : State → ℝ) :
    K.average (fun i => f i + g i) = K.average f + K.average g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

private theorem rowMean_smul (i : State) (a : ℝ) (f : State → ℝ) :
    K.rowMean i (fun j => a * f j) = a * K.rowMean i f := by
  simp only [rowMean, Finset.mul_sum, mul_left_comm]

private theorem average_smul (a : ℝ) (f : State → ℝ) :
    K.average (fun i => a * f i) = a * K.average f := by
  simp only [average, Finset.mul_sum, mul_left_comm]

private theorem average_sub (f g : State → ℝ) :
    K.average (fun i => f i - g i) = K.average f - K.average g := by
  have hn : K.average (fun i => -g i) = -K.average g := by
    simpa only [neg_one_mul] using K.average_smul (-1) g
  simp only [sub_eq_add_neg, average_add, hn]

private theorem rowMean_mono (i : State) {f g : State → ℝ} (h : ∀ j, f j ≤ g j) :
    K.rowMean i f ≤ K.rowMean i g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (K.transition_nonneg i j)

private theorem average_mono {f g : State → ℝ} (h : ∀ i, f i ≤ g i) :
    K.average f ≤ K.average g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (K.weight_nonneg i)

theorem average_rowMean (f : State → ℝ) :
    K.average (fun i => K.rowMean i f) = K.average f := by
  unfold average rowMean
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, K.stationary]

/-- The payoff sums over all paths from the given state and starting accumulator. -/
def pathExpectation (edge : State → State → ℝ) (payoff : ℝ → State → ℝ) :
    ℕ → ℝ → State → ℝ
  | 0, a, i => payoff a i
  | n + 1, a, i =>
    K.rowMean i fun j => pathExpectation edge payoff n (a + edge i j) j

private theorem pathExpectation_mono (edge : State → State → ℝ)
    {f g : ℝ → State → ℝ} (h : ∀ a i, f a i ≤ g a i)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge f n a i ≤ K.pathExpectation edge g n a i := by
  induction n generalizing a i with
  | zero => exact h a i
  | succ n ih =>
      rw [pathExpectation, pathExpectation]
      exact K.rowMean_mono i fun j => ih (a + edge i j) j

private theorem pathExpectation_add (edge : State → State → ℝ)
    (f g : ℝ → State → ℝ) (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge (fun b j => f b j + g b j) n a i =
      K.pathExpectation edge f n a i + K.pathExpectation edge g n a i := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => simp only [pathExpectation, ih, rowMean_add]

private theorem pathExpectation_smul (edge : State → State → ℝ)
    (c : ℝ) (f : ℝ → State → ℝ) (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge (fun b j => c * f b j) n a i =
      c * K.pathExpectation edge f n a i := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => simp only [pathExpectation, ih, rowMean_smul]

private theorem pathExpectation_sub (edge : State → State → ℝ)
    (f g : ℝ → State → ℝ) (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge (fun b j => f b j - g b j) n a i =
      K.pathExpectation edge f n a i - K.pathExpectation edge g n a i := by
  have hn : K.pathExpectation edge (fun b j => -g b j) n a i =
      -K.pathExpectation edge g n a i := by
    simpa only [neg_one_mul] using K.pathExpectation_smul edge (-1) g n a i
  simp only [sub_eq_add_neg, pathExpectation_add, hn]

private theorem pathExpectation_const (edge : State → State → ℝ) (c : ℝ)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge (fun _ _ => c) n a i = c := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => simp only [pathExpectation, ih, rowMean_const]

private theorem pathExpectation_shift (edge : State → State → ℝ)
    (payoff : ℝ → State → ℝ) (n : ℕ) (a b : ℝ) (i : State) :
    K.pathExpectation edge payoff n (a + b) i =
      K.pathExpectation edge (fun t j => payoff (t + b) j) n a i := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih =>
      simp only [pathExpectation]
      congr 1
      funext j
      rw [show a + b + edge i j = (a + edge i j) + b by ring, ih]

private theorem pathExpectation_terminal (edge : State → State → ℝ) (f : State → ℝ)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge (fun _ j => f j) n a i =
      ((fun g j => K.rowMean j g)^[n] f) i := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih =>
      simp only [pathExpectation, ih, Function.iterate_succ_apply']

private theorem average_terminal (edge : State → State → ℝ) (f : State → ℝ)
    (n : ℕ) (a : State → ℝ) :
    K.average (fun i => K.pathExpectation edge (fun _ j => f j) n (a i) i) =
      K.average f := by
  simp_rw [pathExpectation_terminal]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', average_rowMean] using ih

private def innovationSecondMoment (d : State → State → ℝ) (i : State) : ℝ :=
  K.rowMean i fun j => (d i j)^2

private theorem average_innovationSecondMoment_nonneg (d : State → State → ℝ) :
    0 ≤ K.average (K.innovationSecondMoment d) := by
  rw [← K.average_const 0]
  apply K.average_mono
  intro i
  rw [innovationSecondMoment, ← K.rowMean_const i 0]
  exact K.rowMean_mono i fun j => sq_nonneg (d i j)

/-- A potential is a witness for the actual state readout. -/
def IsPoissonWitness (f u : State → ℝ) : Prop := ∀ i, f i = u i - K.rowMean i u

def increment (u : State → ℝ) (i j : State) : ℝ := u j - K.rowMean i u

def edgeVariance (u : State → ℝ) (i : State) : ℝ :=
  K.rowMean i fun j => (K.increment u i j)^2

/-- The stationary mean square of the centered edge increments. -/
def varianceRate (u : State → ℝ) : ℝ := K.average (K.edgeVariance u)

theorem varianceRate_nonneg (u : State → ℝ) : 0 ≤ K.varianceRate u :=
  K.average_innovationSecondMoment_nonneg (K.increment u)

theorem increment_rowMean_zero (u : State → ℝ) (i : State) :
    K.rowMean i (K.increment u i) = 0 := by
  change K.rowMean i (fun j => u j - K.rowMean i u) = 0
  simp only [sub_eq_add_neg, rowMean_add, rowMean_const, add_neg_cancel]

theorem varianceRate_eq (u : State → ℝ) :
    K.varianceRate u = K.average (fun i => (u i)^2) -
      K.average (fun i => (K.rowMean i u)^2) := by
  have h : K.edgeVariance u =
      fun i => K.rowMean i (fun j => (u j)^2) - (K.rowMean i u)^2 := by
    funext j
    unfold edgeVariance increment
    calc
      K.rowMean j (fun z => (u z - K.rowMean j u)^2) =
          K.rowMean j (fun z => (u z)^2 + ((-2 * K.rowMean j u) * u z + (K.rowMean j u)^2)) := by
            congr 1
            funext z
            ring
      _ = _ := by rw [rowMean_add, rowMean_add, rowMean_smul, rowMean_const]; ring
  rw [varianceRate, h]
  rw [average_sub, average_rowMean]

/-- The stationary mean of the one-step payoff under the declared transition law. -/
def edgeDrift (h : State → State → ℝ) : ℝ := K.average (fun i => K.rowMean i (h i))

/-- Subtract the stationary drift from each transition payoff. -/
def centeredEdgePayoff (h : State → State → ℝ) (i j : State) : ℝ := h i j - K.edgeDrift h

/-- The Poisson equation for the conditional mean of a centered edge payoff. -/
def IsEdgePoissonWitness (h : State → State → ℝ) (u : State → ℝ) : Prop :=
  ∀ i, K.rowMean i (h i) = u i - K.rowMean i u

/-- The edge payoff with the potential difference added along the same transition. -/
def edgeInnovation (h : State → State → ℝ) (u : State → ℝ) (i j : State) : ℝ :=
  h i j + u j - u i

theorem edgeInnovation_rowMean_zero {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness h u) (i : State) :
    K.rowMean i (edgeInnovation h u i) = 0 := by
  change K.rowMean i (fun j => h i j + u j - u i) = 0
  simp only [sub_eq_add_neg, rowMean_add, rowMean_const, witness i]
  ring

/-- The stationary mean square of the innovation of the actual edge payoff. -/
def edgeVarianceRate (h : State → State → ℝ) (u : State → ℝ) : ℝ :=
  K.average (K.innovationSecondMoment (edgeInnovation h u))

theorem edgeVarianceRate_nonneg (h : State → State → ℝ) (u : State → ℝ) :
    0 ≤ K.edgeVarianceRate h u :=
  K.average_innovationSecondMoment_nonneg (edgeInnovation h u)

private def incrementBudget (d : State → State → ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | n + 1, i => K.innovationSecondMoment d i + K.rowMean i (incrementBudget d n)

private theorem average_incrementBudget (d : State → State → ℝ) (n : ℕ) :
    K.average (K.incrementBudget d n) = (n : ℝ) * K.average (K.innovationSecondMoment d) := by
  induction n with
  | zero => simp [incrementBudget, K.average_const]
  | succ n ih =>
      change K.average (fun i =>
        K.innovationSecondMoment d i + K.rowMean i (K.incrementBudget d n)) = _
      rw [average_add, average_rowMean, ih, Nat.cast_succ]
      ring

private theorem first_increment {d : State → State → ℝ} (hd : ∀ i, K.rowMean i (d i) = 0)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation d (fun b _ => b) n a i = a := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih =>
      rw [pathExpectation]
      simp only [ih, rowMean_add, rowMean_const, hd, add_zero]

private theorem second_increment {d : State → State → ℝ} (hd : ∀ i, K.rowMean i (d i) = 0)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation d (fun b _ => b^2) n a i = a^2 + K.incrementBudget d n i := by
  induction n generalizing a i with
  | zero => simp [pathExpectation, incrementBudget]
  | succ n ih =>
      simp only [pathExpectation, ih, incrementBudget]
      have h : (fun j => (a + d i j)^2 + K.incrementBudget d n j) =
          fun j => a^2 + ((2*a) * d i j + ((d i j)^2 + K.incrementBudget d n j)) := by
        funext j
        ring
      rw [h]
      simp only [rowMean_add, rowMean_const, rowMean_smul, hd, mul_zero,
        zero_add, innovationSecondMoment]

private theorem coboundary_shift (h : State → State → ℝ) (u : State → ℝ)
    (payoff : ℝ → State → ℝ) (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation h payoff n a i =
      K.pathExpectation (edgeInnovation h u) (fun b j => payoff (b - u j) j) n (a + u i) i := by
  induction n generalizing a i with
  | zero => simp [pathExpectation]
  | succ n ih =>
      simp only [pathExpectation, ih]
      congr 1
      funext j
      rw [show a + h i j + u j = a + u i + edgeInnovation h u i j by
        unfold edgeInnovation
        ring]

private theorem coboundary (h : State → State → ℝ) (u : State → ℝ)
    (payoff : ℝ → State → ℝ) (n : ℕ) (i : State) :
    K.pathExpectation h payoff n 0 i =
      K.pathExpectation (edgeInnovation h u) (fun a j => payoff (a + u i - u j) j) n 0 i := by
  rw [K.coboundary_shift h u]
  simpa only [zero_add] using
    K.pathExpectation_shift (edgeInnovation h u) (fun b j => payoff (b - u j) j) n 0 (u i) i

def edgeReadoutMean (h : State → State → ℝ) (n : ℕ) : ℝ :=
  K.average fun i => K.pathExpectation h (fun s _ => s) n 0 i

def edgeReadoutSecondMoment (h : State → State → ℝ) (n : ℕ) : ℝ :=
  K.average fun i => K.pathExpectation h (fun s _ => s^2) n 0 i

/-- The variance of the sum of the supplied payoffs along the declared kernel's transitions. -/
def edgeReadoutVariance (h : State → State → ℝ) (n : ℕ) : ℝ :=
  K.edgeReadoutSecondMoment h n - (K.edgeReadoutMean h n)^2

theorem edgeReadoutMean_eq_zero_of_rowMean_zero {d : State → State → ℝ}
    (hd : ∀ i, K.rowMean i (d i) = 0) (n : ℕ) : K.edgeReadoutMean d n = 0 := by
  simp only [edgeReadoutMean, K.first_increment hd, average_const]

theorem edgeReadoutSecondMoment_eq_mul_of_rowMean_zero {d : State → State → ℝ}
    (hd : ∀ i, K.rowMean i (d i) = 0) (n : ℕ) :
    K.edgeReadoutSecondMoment d n = (n : ℝ) * K.edgeDrift (fun i j => (d i j)^2) := by
  change K.edgeReadoutSecondMoment d n = (n : ℝ) * K.average (K.innovationSecondMoment d)
  simp only [edgeReadoutSecondMoment, K.second_increment hd, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, average_incrementBudget]

theorem edgeReadoutMean_eq_zero {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness h u) (n : ℕ) :
    K.edgeReadoutMean h n = 0 := by
  have hmean (i : State) : K.pathExpectation h (fun s _ => s) n 0 i =
      u i - K.pathExpectation (edgeInnovation h u) (fun _ j => u j) n 0 i := by
    rw [K.coboundary h u]
    simp only [pathExpectation_sub, pathExpectation_add, pathExpectation_const,
      K.first_increment (K.edgeInnovation_rowMean_zero witness), zero_add]
  unfold edgeReadoutMean
  simp only [hmean, average_sub]
  rw [K.average_terminal (edgeInnovation h u) u n (fun _ => 0), sub_self]

private def trajectoryAverage (edge : State → State → ℝ) (n : ℕ)
    (payoff : State → ℝ → State → ℝ) : ℝ :=
  K.average fun i => K.pathExpectation edge (payoff i) n 0 i

private theorem trajectoryAverage_mono (edge : State → State → ℝ) (n : ℕ)
    {f g : State → ℝ → State → ℝ} (h : ∀ i a j, f i a j ≤ g i a j) :
    K.trajectoryAverage edge n f ≤ K.trajectoryAverage edge n g :=
  K.average_mono fun i => K.pathExpectation_mono edge (h i) n 0 i

private theorem trajectoryAverage_add (edge : State → State → ℝ) (n : ℕ)
    (f g : State → ℝ → State → ℝ) :
    K.trajectoryAverage edge n (fun i a j => f i a j + g i a j) =
      K.trajectoryAverage edge n f + K.trajectoryAverage edge n g := by
  simp only [trajectoryAverage, pathExpectation_add, average_add]

private theorem trajectoryAverage_sub (edge : State → State → ℝ) (n : ℕ)
    (f g : State → ℝ → State → ℝ) :
    K.trajectoryAverage edge n (fun i a j => f i a j - g i a j) =
      K.trajectoryAverage edge n f - K.trajectoryAverage edge n g := by
  simp only [trajectoryAverage, pathExpectation_sub, average_sub]

private theorem trajectoryAverage_smul (edge : State → State → ℝ) (n : ℕ)
    (c : ℝ) (f : State → ℝ → State → ℝ) :
    K.trajectoryAverage edge n (fun i a j => c * f i a j) =
      c * K.trajectoryAverage edge n f := by
  simp only [trajectoryAverage, pathExpectation_smul, average_smul]

theorem edgeInnovationSecondMoment {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness h u) (n : ℕ) :
    K.edgeReadoutSecondMoment (edgeInnovation h u) n = (n : ℝ) * K.edgeVarianceRate h u :=
  K.edgeReadoutSecondMoment_eq_mul_of_rowMean_zero (K.edgeInnovation_rowMean_zero witness) n

/-- Stationarity bounds the second moment of the difference between the endpoint potentials. -/
theorem endpointDifferenceSecondMoment_le (d : State → State → ℝ) (u : State → ℝ) (n : ℕ) :
    K.average (fun i => K.pathExpectation d (fun _ j => (u i - u j)^2) n 0 i) ≤
      4 * K.average (fun i => (u i)^2) := by
  change K.trajectoryAverage d n (fun i _ j => (u i - u j)^2) ≤ _
  calc
    _ ≤ K.trajectoryAverage d n (fun i _ j => 2*(u i)^2 + 2*(u j)^2) := by
      apply K.trajectoryAverage_mono
      intro i a j
      nlinarith only [sq_nonneg (u i + u j)]
    _ = _ := by
      rw [trajectoryAverage_add, trajectoryAverage_smul, trajectoryAverage_smul]
      unfold trajectoryAverage
      simp only [pathExpectation_const]
      rw [K.average_terminal d (fun j => (u j)^2) n (fun _ => 0)]
      ring

private theorem square_shift_bounds (a d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    a^2 - (δ*a^2 + (1+δ⁻¹)*d^2) ≤ (a+d)^2 ∧
      (a+d)^2 ≤ a^2 + (δ*a^2 + (1+δ⁻¹)*d^2) := by
  constructor
  · nlinarith only [two_mul_le_add_mul_sq (a := a) (b := -d) hδ, sq_nonneg d]
  · nlinarith only [two_mul_le_add_mul_sq (a := a) (b := d) hδ]

/-- Finite-time error about the certified variance rate. The endpoint cost is
the stationary second moment of the supplied potential. -/
theorem edgeReadoutVariance_bound {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness h u)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |K.edgeReadoutVariance h n - (n : ℝ) * K.edgeVarianceRate h u| ≤
      δ * ((n : ℝ) * K.edgeVarianceRate h u) + (1+δ⁻¹) * (4 * K.average (fun i => (u i)^2)) := by
  have hmoment :
      K.trajectoryAverage (edgeInnovation h u) n (fun _ s _ => s^2) =
        (n : ℝ) * K.edgeVarianceRate h u :=
    K.edgeInnovationSecondMoment witness n
  have he := K.endpointDifferenceSecondMoment_le (edgeInnovation h u) u n
  have hcoeff : 0 ≤ 1+δ⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hδ.le)
  let budget := fun (i : State) (a : ℝ) (j : State) => δ*a^2 + (1+δ⁻¹)*(u i - u j)^2
  have hbudget : K.trajectoryAverage (edgeInnovation h u) n budget ≤
      δ * ((n : ℝ) * K.edgeVarianceRate h u) + (1+δ⁻¹) * (4 * K.average (fun i => (u i)^2)) := by
    dsimp only [budget]
    rw [trajectoryAverage_add, trajectoryAverage_smul, trajectoryAverage_smul,
      hmoment]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hcoeff)
  have hreadout : K.edgeReadoutVariance h n =
      K.trajectoryAverage (edgeInnovation h u) n (fun i a j => (a+(u i - u j))^2) := by
    unfold edgeReadoutVariance edgeReadoutSecondMoment trajectoryAverage
    simp only [K.edgeReadoutMean_eq_zero witness, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      K.coboundary h u, add_sub_assoc]
  have lower := K.trajectoryAverage_mono (edgeInnovation h u) n
    (f := fun i a j => a^2 - budget i a j)
    (g := fun i a j => (a+(u i - u j))^2)
    (fun i a j => (square_shift_bounds a (u i - u j) hδ).1)
  have upper := K.trajectoryAverage_mono (edgeInnovation h u) n
    (f := fun i a j => (a+(u i - u j))^2)
    (g := fun i a j => a^2 + budget i a j)
    (fun i a j => (square_shift_bounds a (u i - u j) hδ).2)
  rw [trajectoryAverage_sub, hmoment, ← hreadout] at lower
  rw [trajectoryAverage_add, hmoment, ← hreadout] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A supplied edge witness certifies the long-time variance per step of the
actual edge payoff for the declared stationary model. -/
theorem tendsto_edgeReadoutVariance_div {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness h u) :
    Tendsto (fun n : ℕ => K.edgeReadoutVariance h n / (n : ℝ)) atTop
      (𝓝 (K.edgeVarianceRate h u)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hrate := K.edgeVarianceRate_nonneg h u
  have hp : 0 < K.edgeVarianceRate h u + 1 := by linarith
  let δ := ε / (2 * (K.edgeVarianceRate h u + 1))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hp)
  have hδrate : δ * K.edgeVarianceRate h u ≤ ε / 2 := by
    have heq : δ * (K.edgeVarianceRate h u + 1) = ε / 2 := by
      dsimp [δ]
      field_simp
    nlinarith only [heq, hδ]
  let C := (1+δ⁻¹) * (4 * K.average (fun i => (u i)^2))
  have htail := Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat C)
    (ε/2) (by linarith)
  obtain ⟨N, hN⟩ := htail
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  have hdiff : K.edgeReadoutVariance h n / (n : ℝ) - K.edgeVarianceRate h u =
      (K.edgeReadoutVariance h n - (n : ℝ) * K.edgeVarianceRate h u) / (n : ℝ) := by
    field_simp
  have hnormalize :
      (δ * ((n : ℝ) * K.edgeVarianceRate h u) + C) / (n : ℝ) =
        δ * K.edgeVarianceRate h u + C / (n : ℝ) := by
    field_simp
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hnpos]
  have hbound := div_le_div_of_nonneg_right (K.edgeReadoutVariance_bound witness n hδ) hnpos.le
  change _ ≤ (δ * ((n : ℝ) * K.edgeVarianceRate h u) + C) / (n : ℝ) at hbound
  rw [hnormalize] at hbound
  have ht := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero] at ht
  linarith only [hbound, ht, le_abs_self (C / (n : ℝ)), hδrate]

private theorem pathExpectation_add_edge_const (h : State → State → ℝ)
    (payoff : ℝ → State → ℝ) (n : ℕ) (a c : ℝ) (i : State) :
    K.pathExpectation (fun x y => h x y + c) payoff n a i =
      K.pathExpectation h payoff n (a + (n : ℝ) * c) i := by
  induction n generalizing a i with
  | zero => simp [pathExpectation]
  | succ n ih =>
      simp only [pathExpectation, ih, Nat.cast_succ]
      congr 1
      funext j
      rw [show a + (h i j + c) + (n : ℝ) * c = a + ((n : ℝ) + 1) * c + h i j by ring]

/-- Adding a fixed amount to each increment leaves the cumulative variance unchanged. -/
theorem edgeReadoutVariance_add_const (h : State → State → ℝ) (c : ℝ) (n : ℕ) :
    K.edgeReadoutVariance (fun i j => h i j + c) n = K.edgeReadoutVariance h n := by
  let shift := (n : ℝ) * c
  have shift_path (payoff : ℝ → State → ℝ) (i : State) :
      K.pathExpectation (fun x y => h x y + c) payoff n 0 i =
        K.pathExpectation h (fun s j => payoff (s + shift) j) n 0 i := by
    rw [K.pathExpectation_add_edge_const, K.pathExpectation_shift]
  have hmean :
      K.edgeReadoutMean (fun i j => h i j + c) n = K.edgeReadoutMean h n + shift := by
    simp only [edgeReadoutMean, shift_path, pathExpectation_add, pathExpectation_const,
      average_add, average_const]
  have hsecond :
      K.edgeReadoutSecondMoment (fun i j => h i j + c) n =
        K.edgeReadoutSecondMoment h n + 2 * shift * K.edgeReadoutMean h n + shift^2 := by
    have hsq (s : ℝ) : (s + shift)^2 = s^2 + (2 * shift) * s + shift^2 := by ring
    simp only [edgeReadoutSecondMoment, edgeReadoutMean, shift_path, hsq, pathExpectation_add,
      pathExpectation_smul, pathExpectation_const, average_add, average_smul, average_const]
  unfold edgeReadoutVariance
  rw [hmean, hsecond]
  ring

theorem edgeReadoutVariance_centered (h : State → State → ℝ) (n : ℕ) :
    K.edgeReadoutVariance (K.centeredEdgePayoff h) n = K.edgeReadoutVariance h n := by
  change K.edgeReadoutVariance (fun i j => h i j - K.edgeDrift h) n = _
  simpa only [sub_eq_add_neg] using K.edgeReadoutVariance_add_const h (-K.edgeDrift h) n

/-- A potential for the drift-centered payoff gives a finite-time bound for the raw payoff. -/
theorem edgeReadoutVariance_bound_of_centering {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness (K.centeredEdgePayoff h) u)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |K.edgeReadoutVariance h n - (n : ℝ) * K.edgeVarianceRate (K.centeredEdgePayoff h) u| ≤
      δ * ((n : ℝ) * K.edgeVarianceRate (K.centeredEdgePayoff h) u) +
        (1+δ⁻¹) * (4 * K.average (fun i => (u i)^2)) := by
  simpa only [edgeReadoutVariance_centered] using K.edgeReadoutVariance_bound witness n hδ

/-- The drift-centered witness certifies the variance rate of the raw payoff. -/
theorem tendsto_edgeReadoutVariance_div_of_centering
    {h : State → State → ℝ} {u : State → ℝ}
    (witness : K.IsEdgePoissonWitness (K.centeredEdgePayoff h) u) :
    Tendsto (fun n : ℕ => K.edgeReadoutVariance h n / (n : ℝ)) atTop
      (𝓝 (K.edgeVarianceRate (K.centeredEdgePayoff h) u)) := by
  simpa only [edgeReadoutVariance_centered] using K.tendsto_edgeReadoutVariance_div witness

def readoutMean (f : State → ℝ) (n : ℕ) : ℝ :=
  K.average fun i => K.pathExpectation (fun x _ => f x) (fun s _ => s) n 0 i

def readoutSecondMoment (f : State → ℝ) (n : ℕ) : ℝ :=
  K.average fun i => K.pathExpectation (fun x _ => f x) (fun s _ => s^2) n 0 i

def readoutVariance (f : State → ℝ) (n : ℕ) : ℝ :=
  K.readoutSecondMoment f n - (K.readoutMean f n)^2

private theorem edgePoissonWitness_of_state {f u : State → ℝ}
    (witness : K.IsPoissonWitness f u) : K.IsEdgePoissonWitness (fun i _ => f i) u := by
  intro i
  rw [K.rowMean_const, witness i]

private theorem edgeVarianceRate_of_state {f u : State → ℝ} (witness : K.IsPoissonWitness f u) :
    K.edgeVarianceRate (fun i _ => f i) u = K.varianceRate u := by
  have hd : edgeInnovation (fun i _ => f i) u = K.increment u := by
    funext i j
    simp only [edgeInnovation, increment, witness i]
    ring
  unfold edgeVarianceRate innovationSecondMoment varianceRate edgeVariance
  rw [hd]

theorem readoutMean_eq_zero {f u : State → ℝ} (witness : K.IsPoissonWitness f u) (n : ℕ) :
    K.readoutMean f n = 0 :=
  K.edgeReadoutMean_eq_zero (K.edgePoissonWitness_of_state witness) n

/-- Finite-time error about the certified variance rate. The endpoint cost is
the stationary second moment of the supplied potential. -/
theorem readoutVariance_bound {f u : State → ℝ} (witness : K.IsPoissonWitness f u)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |K.readoutVariance f n - (n : ℝ) * K.varianceRate u| ≤
      δ * ((n : ℝ) * K.varianceRate u) + (1+δ⁻¹) * (4 * K.average (fun i => (u i)^2)) := by
  have hb := K.edgeReadoutVariance_bound (K.edgePoissonWitness_of_state witness) n hδ
  rw [K.edgeVarianceRate_of_state witness] at hb
  exact hb

/-- A supplied Poisson witness certifies the long-time variance of the lifted
readout per step for the declared stationary model. -/
theorem tendsto_readoutVariance_div {f u : State → ℝ} (witness : K.IsPoissonWitness f u) :
    Tendsto (fun n : ℕ => K.readoutVariance f n / (n : ℝ)) atTop (𝓝 (K.varianceRate u)) := by
  have ht := K.tendsto_edgeReadoutVariance_div (K.edgePoissonWitness_of_state witness)
  rw [K.edgeVarianceRate_of_state witness] at ht
  exact ht

end StationaryKernel

/-- Numerical data for a finite Poisson witness, before validation. -/
structure RationalPoissonData (State : Type*) where
  transition : State → State → ℚ
  weight : State → ℚ
  readout : State → ℚ
  potential : State → ℚ

namespace RationalPoissonData

variable {State : Type*} [Fintype State] (data : RationalPoissonData State)

def Valid : Prop :=
  (∀ i j, 0 ≤ data.transition i j) ∧ (∀ i, 0 ≤ data.weight i) ∧
  (∀ i, ∑ j, data.transition i j = 1) ∧ (∑ i, data.weight i = 1) ∧
  (∀ j, ∑ i, data.weight i * data.transition i j = data.weight j) ∧
  (∀ i, data.readout i = data.potential i - ∑ j, data.transition i j * data.potential j)

instance : Decidable data.Valid := by
  unfold Valid
  infer_instance

/-- Exact arithmetic checks the transition law, its stationary weights, and
the supplied potential equation. -/
def check : Bool := decide data.Valid

theorem valid_of_check (pass : data.check = true) : data.Valid :=
  of_decide_eq_true pass

noncomputable def toKernel (valid : data.Valid) : StationaryKernel State := by
  refine {
    transition := fun i j => (data.transition i j : ℝ)
    weight := fun i => (data.weight i : ℝ)
    transition_nonneg := fun i j => ?_
    weight_nonneg := fun i => ?_
    row_sum := fun i => ?_
    weight_sum := ?_
    stationary := fun j => ?_ }
  · exact_mod_cast valid.1 i j
  · exact_mod_cast valid.2.1 i
  · exact_mod_cast valid.2.2.1 i
  · exact_mod_cast valid.2.2.2.1
  · exact_mod_cast valid.2.2.2.2.1 j

private theorem poisson_of_valid (valid : data.Valid) :
    (data.toKernel valid).IsPoissonWitness
      (fun i => (data.readout i : ℝ)) (fun i => (data.potential i : ℝ)) := by
  intro i
  change (data.readout i : ℝ) = (data.potential i : ℝ) -
    ∑ j, (data.transition i j : ℝ) * (data.potential j : ℝ)
  exact_mod_cast valid.2.2.2.2.2 i

theorem tendsto_of_check (pass : data.check = true) :
    let K := data.toKernel (data.valid_of_check pass)
    Tendsto (fun n : ℕ => K.readoutVariance (fun i => (data.readout i : ℝ)) n / (n : ℝ))
      atTop (𝓝 (K.varianceRate (fun i => (data.potential i : ℝ)))) :=
  StationaryKernel.tendsto_readoutVariance_div _ (data.poisson_of_valid (data.valid_of_check pass))

private def alternating : RationalPoissonData Bool where
  transition i j := if j = !i then 1 else 0
  weight _ := 1/2
  readout i := if i then 1 else -1
  potential i := if i then 1/2 else -1/2

private theorem alternating_passes : alternating.check = true := by decide +kernel

private theorem wrong_potential_refused :
    ({ alternating with potential := fun _ => 0 }).check = false := by decide +kernel

end RationalPoissonData

namespace DriftedRing

/-- Signed displacement for a forward or backward step along the periodic ring. -/
def signedStep (i j : Fin 3) : ℤ :=
  if j = i + 1 then 1 else if j = i + 2 then -1 else 0

private def transition (i j : Fin 3) : ℚ :=
  if signedStep i j = 1 then 3/4 else if signedStep i j = -1 then 1/4 else 0

private def kernelData : RationalPoissonData (Fin 3) where
  transition := transition
  weight _ := 1/3
  readout _ := 0
  potential _ := 0

private theorem kernel_passes : kernelData.check = true := by decide +kernel

/-- The uniform stationary law on three cells, with a clockwise bias. -/
noncomputable def kernel : StationaryKernel (Fin 3) :=
  kernelData.toKernel (kernelData.valid_of_check kernel_passes)

/-- Signed number of boundary crossings on a transition. -/
def winding (i j : Fin 3) : ℤ :=
  if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else 0

theorem signedStep_eq_coordinate_add_winding :
    ∀ i j : Fin 3, signedStep i j = (j.val : ℤ) - (i.val : ℤ) + 3 * winding i j := by
  decide +kernel

theorem wrap_steps : signedStep 2 0 = 1 ∧ signedStep 0 2 = -1 := by
  decide +kernel

def payoff (i j : Fin 3) : ℝ := ((signedStep i j : ℚ) : ℝ)

private theorem row_payoff (i : Fin 3) : kernel.rowMean i (payoff i) = 1/2 := by
  have h : ∀ i : Fin 3, (∑ j, transition i j * (signedStep i j : ℚ)) = 1/2 := by
    decide +kernel
  change (∑ j, (transition i j : ℝ) * ((signedStep i j : ℚ) : ℝ)) = 1/2
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) (h i)

theorem drift_eq : kernel.edgeDrift payoff = 1/2 := by
  simp only [StationaryKernel.edgeDrift, row_payoff, StationaryKernel.average_const]

theorem centered_witness :
    kernel.IsEdgePoissonWitness (kernel.centeredEdgePayoff payoff) (fun _ => 0) := by
  intro i
  change kernel.rowMean i (fun j => payoff i j - kernel.edgeDrift payoff) =
    0 - kernel.rowMean i (fun _ => 0)
  simp only [drift_eq, sub_eq_add_neg,
    StationaryKernel.rowMean_add, row_payoff, StationaryKernel.rowMean_const, add_neg_cancel]

theorem rate_eq :
    kernel.edgeVarianceRate (kernel.centeredEdgePayoff payoff) (fun _ => 0) = 3/4 := by
  have h : ∀ i : Fin 3, (∑ j, transition i j * ((signedStep i j : ℚ) - 1/2)^2) = 3/4 := by
    decide +kernel
  have hrow (i : Fin 3) :
      kernel.innovationSecondMoment
        (StationaryKernel.edgeInnovation (kernel.centeredEdgePayoff payoff) (fun _ => 0)) i =
        3/4 := by
    simp only [StationaryKernel.innovationSecondMoment, StationaryKernel.edgeInnovation,
      StationaryKernel.centeredEdgePayoff, drift_eq, add_zero, sub_zero]
    change (∑ j, (transition i j : ℝ) * (((signedStep i j : ℚ) : ℝ) - 1/2)^2) = 3/4
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using congrArg (fun q : ℚ => (q : ℝ)) (h i)
  change kernel.average (fun i => kernel.innovationSecondMoment
    (StationaryKernel.edgeInnovation (kernel.centeredEdgePayoff payoff) (fun _ => 0)) i) = _
  simp only [hrow, StationaryKernel.average_const]

theorem readoutVariance_eq (n : ℕ) : kernel.edgeReadoutVariance payoff n = (n : ℝ) * (3/4) := by
  rw [← kernel.edgeReadoutVariance_centered payoff n, StationaryKernel.edgeReadoutVariance,
    kernel.edgeReadoutMean_eq_zero centered_witness, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have hd : StationaryKernel.edgeInnovation (kernel.centeredEdgePayoff payoff) (fun _ => 0) =
      kernel.centeredEdgePayoff payoff := by
    funext i j
    simp only [StationaryKernel.edgeInnovation, add_zero, sub_zero]
  have h := kernel.edgeInnovationSecondMoment centered_witness n
  rwa [hd, rate_eq] at h

theorem tendsto_readoutVariance_div :
    Tendsto (fun n : ℕ => kernel.edgeReadoutVariance payoff n / (n : ℝ)) atTop (𝓝 (3/4)) := by
  simpa only [rate_eq] using kernel.tendsto_edgeReadoutVariance_div_of_centering centered_witness

end DriftedRing
end Navier.ObservationCertificates
