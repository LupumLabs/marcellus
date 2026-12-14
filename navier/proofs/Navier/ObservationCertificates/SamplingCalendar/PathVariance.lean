import Navier.ObservationCertificates.SamplingCalendar.Stationary

/-! # Stationary path variance for sparse weighted observations

At a chronological command (g, w), the finite path expectation sums over g transitions of the
declared kernel, adds w times the reached state's readout, and continues on that state.
Its first and second moments identify the completed calendar quadratic with the variance of
this path sum, without any mixing, reversibility, or independence hypothesis.
-/

namespace Navier.ObservationCertificates.SamplingCalendar

open ProjectedRate ResidualMemory ResidualOrbit StationaryKernel

variable {S : Type*} [Fintype S] (K : StationaryKernel S) (r : S → ℝ)

/-- Conditional expectation of a terminal payoff of the accumulated calendar readout. -/
def expectation : Calendar ℝ → (ℝ → ℝ) → ℝ → S → ℝ
  | [], payoff, a => fun _ => payoff a
  | (g, w) :: u, payoff, a => (sourceAction K ^ g) fun i => expectation u payoff (a + w * r i) i

/-- Variance under the stationary start of the declared kernel. -/
def pathVariance (u : Calendar ℝ) : ℝ :=
  K.average (expectation K r u (fun x => x ^ 2) 0) - (K.average (expectation K r u id 0)) ^ 2

private def firstMoment : Calendar ℝ → S → ℝ
  | [] => 0
  | (g, w) :: u => (sourceAction K ^ g) (w • r + firstMoment u)

private def secondMoment : Calendar ℝ → S → ℝ
  | [] => 0
  | (g, w) :: u => (sourceAction K ^ g) fun i =>
      (w * r i) ^ 2 + 2 * (w * r i) * firstMoment K r u i + secondMoment u i

private theorem power_const (g : ℕ) (a : ℝ) :
    (sourceAction K ^ g) (fun _ => a) = fun _ => a := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext i
    change (∑ j, K.transition i j * a) = _
    rw [← Finset.sum_mul, K.row_sum, one_mul]

private theorem stationary_power (g : ℕ) (f : S → ℝ) :
    K.average ((sourceAction K ^ g) f) = K.average f := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (K.average_rowMean _).trans ih

private theorem expectation_first (u : Calendar ℝ) (a : ℝ) (i : S) :
    expectation K r u id a i = a + firstMoment K r u i := by
  induction u generalizing a i with
  | nil => simp [expectation, firstMoment]
  | cons e u ih =>
    change ((sourceAction K ^ e.1) (fun j => expectation K r u id (a + e.2 * r j) j)) i = _
    have split : (fun j => expectation K r u id (a + e.2 * r j) j) =
        (fun _ => a) + (e.2 • r + firstMoment K r u) := by
      funext j
      rw [ih]
      change a + e.2 * r j + _ = a + (e.2 * r j + _)
      ring
    rw [split, map_add, power_const]
    rfl

private theorem expectation_second (u : Calendar ℝ) (a : ℝ) (i : S) :
    expectation K r u (fun x => x ^ 2) a i =
      a ^ 2 + 2 * a * firstMoment K r u i + secondMoment K r u i := by
  induction u generalizing a i with
  | nil => simp [expectation, firstMoment, secondMoment]
  | cons e u ih =>
    change ((sourceAction K ^ e.1)
      (fun j => expectation K r u (fun x => x ^ 2) (a + e.2 * r j) j)) i = _
    have split : (fun j => expectation K r u (fun x => x ^ 2) (a + e.2 * r j) j) =
        (fun _ => a ^ 2) + (2 * a) • (e.2 • r + firstMoment K r u) +
          (fun j => (e.2 * r j) ^ 2 + 2 * (e.2 * r j) * firstMoment K r u j +
            secondMoment K r u j) := by
      funext j
      rw [ih]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [split, map_add, map_add, map_smul, power_const]
    rfl

private theorem average_first (centered : K.average r = 0) (u : Calendar ℝ) :
    K.average (firstMoment K r u) = 0 := by
  induction u with
  | nil => simp [firstMoment, average]
  | cons e u ih =>
    rw [firstMoment, stationary_power]
    have add : K.average (e.2 • r + firstMoment K r u) =
        e.2 * K.average r + K.average (firstMoment K r u) := by
      simp only [average, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm]
    rw [add, ih, centered, mul_zero, add_zero]

private theorem paired_first (centered : K.average r = 0) (u : Calendar ℝ) (k : ℕ) :
    sourceOutput K r ((sourceAction K ^ k) (firstMoment K r u)) =
      signature (covariance K r) (dates u) k := by
  induction u generalizing k with
  | nil => simp [firstMoment, dates, signature, weightedSum]
  | cons e u ih =>
    rw [firstMoment, ← Module.End.mul_apply, ← pow_add, map_add, map_smul, map_add, map_smul, ih]
    change e.2 * pairing K r ((sourceAction K ^ (k + e.1)) r) + _ = _
    rw [sourceAction_pow_apply, ← covariance_eq_pairing_of_centered K r centered, dates, signature_age]
    change _ = e.2 * covariance K r (0 + (e.1 + k)) + signature (covariance K r) (dates u) (e.1 + k)
    rw [Nat.zero_add, Nat.add_comm e.1]

private theorem average_second (centered : K.average r = 0) (u : Calendar ℝ) :
    K.average (secondMoment K r u) = quadratic (covariance K r) (dates u) := by
  induction u with
  | nil => simp [secondMoment, average, dates, quadratic, weightedSum]
  | cons e u ih =>
    rw [secondMoment, stationary_power, dates, quadratic_age, quadratic_cons_zero]
    have split : K.average (fun i => (e.2 * r i) ^ 2 + 2 * (e.2 * r i) * firstMoment K r u i +
        secondMoment K r u i) =
        e.2 ^ 2 * pairing K r r + 2 * e.2 * pairing K r (firstMoment K r u) +
          K.average (secondMoment K r u) := by
      simp only [average, pairing, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    have hc : covariance K r 0 = pairing K r r := covariance_eq_pairing_of_centered K r centered 0
    have hp : pairing K r (firstMoment K r u) = signature (covariance K r) (dates u) 0 :=
      paired_first K r centered u 0
    rw [split, ih, ← hc, hp]
    ring

/-- The full quadratic is the actual variance of the sparse weighted finite path sum. -/
theorem pathVariance_eq_quadratic (centered : K.average r = 0) (u : Calendar ℝ) :
    pathVariance K r u = quadratic (covariance K r) (extend [] u) := by
  have h₁ : expectation K r u id 0 = firstMoment K r u := by
    funext i
    simpa only [zero_add] using expectation_first K r u 0 i
  have h₂ : expectation K r u (fun x => x ^ 2) 0 = secondMoment K r u := by
    funext i
    simpa using expectation_second K r u 0 i
  rw [pathVariance, h₁, h₂, average_first K r centered, average_second K r centered,
    quadratic_from_empty]
  ring

/-- For two chronological prefixes the compressed boundary is necessary and sufficient for equality
of actual variances after every common extension. The starting law is stationary in both paths. -/
theorem all_pathVariances_iff (centered : K.average r = 0) (p q : Calendar ℝ) :
    (∀ u, pathVariance K r (p ++ u) = pathVariance K r (q ++ u)) ↔
      pathVariance K r p = pathVariance K r q ∧
        reachedHistory K r (extend [] p) = reachedHistory K r (extend [] q) := by
  simp only [pathVariance_eq_quadratic K r centered, extend_append]
  exact continuationEq_iff_reached K r centered (extend [] p) (extend [] q)

end Navier.ObservationCertificates.SamplingCalendar

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.pathVariance_eq_quadratic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.pathVariance_eq_quadratic

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.all_pathVariances_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.all_pathVariances_iff
