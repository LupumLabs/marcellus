import Navier.ObservationCertificates.ProjectedInnovation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A variance transfer on one weighted law of finite trajectories. The
decomposition and the moment certificates concern the same trajectories.
Stationarity, martingale orthogonality, and residual memory supply those
certificates at the source boundary. No independence between its parts is used. -/

namespace Navier.ObservationCertificates.ResidualTransfer

set_option autoImplicit false

noncomputable section

variable {Path : Type*} [Fintype Path]

def secondMoment (weight readout : Path → ℝ) : ℝ :=
  ∑ path, weight path * readout path ^ 2

/-- A second moment uses a centered readout when interpreting it as variance. -/
def radius (weight readout : Path → ℝ) : ℝ :=
  Real.sqrt (secondMoment weight readout)

private def weighted (weight readout : Path → ℝ) : EuclideanSpace ℝ Path :=
  WithLp.toLp 2 fun path => Real.sqrt (weight path) * readout path

private theorem norm_weighted (weight readout : Path → ℝ)
    (nonneg : ∀ path, 0 ≤ weight path) : ‖weighted weight readout‖ = radius weight readout := by
  rw [EuclideanSpace.norm_eq]
  unfold radius secondMoment
  congr 1
  apply Finset.sum_congr rfl
  intro path _
  change ‖Real.sqrt (weight path) * readout path‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (nonneg path)]

theorem secondMoment_nonneg (weight readout : Path → ℝ)
    (nonneg : ∀ path, 0 ≤ weight path) : 0 ≤ secondMoment weight readout :=
  Finset.sum_nonneg fun path _ => mul_nonneg (nonneg path) (sq_nonneg _)

/-- Compare a source sum with its innovations on the same path distribution. -/
theorem radius_difference_le (weight source innovation endpoint residual : Path → ℝ)
    (nonneg : ∀ path, 0 ≤ weight path)
    (decompose : ∀ path, source path = innovation path + endpoint path + residual path) :
    |radius weight source - radius weight innovation| ≤
      radius weight endpoint + radius weight residual := by
  have diff : weighted weight source - weighted weight innovation =
      weighted weight endpoint + weighted weight residual := by
    ext path
    change Real.sqrt (weight path) * source path - Real.sqrt (weight path) * innovation path =
      Real.sqrt (weight path) * endpoint path + Real.sqrt (weight path) * residual path
    rw [decompose]
    ring
  have add_le := norm_add_le (weighted weight endpoint) (weighted weight residual)
  rw [← diff] at add_le
  simpa only [norm_weighted _ _ nonneg] using
    (abs_norm_sub_norm_le (weighted weight source) (weighted weight innovation)).trans add_le

theorem normalized_radius_difference_le (weight source innovation endpoint residual : Path → ℝ)
    (nonneg : ∀ path, 0 ≤ weight path)
    (decompose : ∀ path, source path = innovation path + endpoint path + residual path)
    {n a H L : ℝ} (positive : 0 < n)
    (endpoint_nonneg : 0 ≤ H) (residual_nonneg : 0 ≤ L)
    (innovationMoment : secondMoment weight innovation = n * a)
    (endpointMoment : secondMoment weight endpoint ≤ 4 * H ^ 2)
    (residualMoment : secondMoment weight residual ≤ n * L ^ 2) :
    |Real.sqrt (secondMoment weight source / n) - Real.sqrt a| ≤ L + 2 * H / Real.sqrt n := by
  have sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 positive
  have innovation_radius : radius weight innovation = Real.sqrt n * Real.sqrt a := by
    rw [radius, innovationMoment, Real.sqrt_mul positive.le]
  have endpoint_radius : radius weight endpoint ≤ 2 * H := by
    unfold radius
    calc
      _ ≤ Real.sqrt ((2 * H) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [endpointMoment])
      _ = _ := Real.sqrt_sq (by positivity)
  have residual_radius : radius weight residual ≤ Real.sqrt n * L := by
    unfold radius
    calc
      _ ≤ Real.sqrt (n * L ^ 2) := Real.sqrt_le_sqrt residualMoment
      _ = _ := by rw [Real.sqrt_mul positive.le, Real.sqrt_sq residual_nonneg]
  have unnormalized := radius_difference_le weight source innovation endpoint residual nonneg decompose
  have total : |radius weight source - radius weight innovation| ≤
      Real.sqrt n * L + 2 * H := by
    linarith only [unnormalized, endpoint_radius, residual_radius]
  have normalize : Real.sqrt a = radius weight innovation / Real.sqrt n :=
    (eq_div_iff sqrt_pos.ne').mpr (by rw [innovation_radius, mul_comm])
  rw [Real.sqrt_div (secondMoment_nonneg _ _ nonneg), ← radius, normalize, ← sub_div, abs_div,
    abs_of_pos sqrt_pos]
  calc
    _ ≤ (Real.sqrt n * L + 2 * H) / Real.sqrt n := (div_le_div_iff_of_pos_right sqrt_pos).mpr total
    _ = _ := by field_simp [sqrt_pos.ne']

/-- A finite root-variance error gives a nonnegative interval in variance units. -/
theorem variance_interval {v a width : ℝ} (v_nonneg : 0 ≤ v)
    (width_nonneg : 0 ≤ width)
    (bound : |Real.sqrt v - Real.sqrt a| ≤ width) :
    max 0 (Real.sqrt a - width) ^ 2 ≤ v ∧ v ≤ (Real.sqrt a + width) ^ 2 := by
  obtain ⟨lower, upper⟩ := abs_le.mp bound
  rw [← Real.sq_sqrt v_nonneg]
  constructor
  · exact (sq_le_sq₀ (le_max_left _ _) (Real.sqrt_nonneg _)).mpr
      (max_le (Real.sqrt_nonneg _) (by linarith only [lower]))
  · exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (by linarith only [upper])

section FinitePaths

variable {State : Type*} [Fintype State] (K : StationaryKernel State)

/-- The start and the sequence of actual destination states in a finite prefix. -/
abbrev Prefix (State : Type*) (n : ℕ) := State × (Fin n → State)

private def futureWeight : (n : ℕ) → State → (Fin n → State) → ℝ
  | 0, _, _ => 1
  | n + 1, i, p => K.transition i (p 0) * futureWeight n (p 0) (Fin.tail p)

private def terminal : (n : ℕ) → State → (Fin n → State) → State
  | 0, i, _ => i
  | n + 1, _, p => terminal n (p 0) (Fin.tail p)

private def total (edge : State → State → ℝ) : (n : ℕ) → State → (Fin n → State) → ℝ
  | 0, _, _ => 0
  | n + 1, i, p => edge i (p 0) + total edge n (p 0) (Fin.tail p)

def pathWeight (n : ℕ) (p : Prefix State n) : ℝ :=
  K.weight p.1 * futureWeight K n p.1 p.2

def prefixSum (edge : State → State → ℝ) (n : ℕ) (p : Prefix State n) : ℝ :=
  total edge n p.1 p.2

private def endpointDifference (u : State → ℝ) (n : ℕ) (p : Prefix State n) : ℝ :=
  u p.1 - u (terminal n p.1 p.2)

private theorem futureWeight_nonneg (n : ℕ) (i : State) (p : Fin n → State) :
    0 ≤ futureWeight K n i p := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (K.transition_nonneg _ _) (ih _ _)

theorem pathWeight_nonneg (n : ℕ) (p : Prefix State n) : 0 ≤ pathWeight K n p :=
  mul_nonneg (K.weight_nonneg _) (futureWeight_nonneg K n _ _)

private theorem sum_futures (edge : State → State → ℝ) (payoff : ℝ → State → ℝ)
    (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation edge payoff n a i =
      ∑ p, futureWeight K n i p * payoff (a + total edge n i p) (terminal n i p) := by
  classical
  induction n generalizing a i with
  | zero =>
    letI : Unique (Fin 0 → State) :=
      ⟨⟨fun j => Fin.elim0 j⟩, fun p => funext (fun j => Fin.elim0 j)⟩
    simp [StationaryKernel.pathExpectation, futureWeight, total, terminal]
  | succ n ih =>
    simp only [StationaryKernel.pathExpectation, StationaryKernel.rowMean, ih]
    simp_rw [Finset.mul_sum]
    let term (pair : State × (Fin n → State)) : ℝ :=
      K.transition i pair.1 *
        (futureWeight K n pair.1 pair.2 *
          payoff (a + edge i pair.1 + total edge n pair.1 pair.2) (terminal n pair.1 pair.2))
    refine (Fintype.sum_prod_type term).symm.trans ?_
    apply Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => State)
    rintro ⟨j, p⟩
    have cons_eq : (Fin.consEquiv fun _ : Fin (n + 1) => State) (j, p) = Fin.cons j p := rfl
    rw [cons_eq]
    simp only [term, futureWeight, total, terminal, Fin.cons_zero, Fin.tail_cons]
    ring_nf

/-- The explicit weighted finite paths have the same payoff as the kernel's path recurrence. -/
private theorem pathAverage_eq (edge : State → State → ℝ)
    (payoff : State → ℝ → State → ℝ) (n : ℕ) :
    (∑ p, pathWeight K n p * payoff p.1 (prefixSum edge n p) (terminal n p.1 p.2)) =
      K.average (fun i => K.pathExpectation edge (payoff i) n 0 i) := by
  simp only [Fintype.sum_prod_type, pathWeight, prefixSum, StationaryKernel.average,
    sum_futures, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem prefix_coboundary (f u : State → ℝ) (n : ℕ) (p : Prefix State n) :
    prefixSum (fun i _ => f i) n p =
      prefixSum (K.increment u) n p + endpointDifference u n p +
        prefixSum (fun i _ => f i - u i + K.rowMean i u) n p := by
  obtain ⟨i, future⟩ := p
  unfold prefixSum endpointDifference
  induction n generalizing i with
  | zero => simp [total, terminal]
  | succ n ih =>
    simp only [total, terminal, StationaryKernel.increment]
    linarith only [ih (future 0) (Fin.tail future)]

private theorem state_sum_add_start (f : State → ℝ) (n : ℕ) (a : ℝ) (i : State) :
    K.pathExpectation (fun x _ => f x) (fun b _ => b) n a i =
      a + K.pathExpectation (fun x _ => f x) (fun b _ => b) n 0 i := by
  induction n generalizing a i with
  | zero => simp [StationaryKernel.pathExpectation]
  | succ n ih =>
    simp only [StationaryKernel.pathExpectation, StationaryKernel.rowMean, zero_add,
      ih (a + f i), ih (f i)]
    have row (j : State) :
        K.transition i j * (a + f i + K.pathExpectation (fun x _ => f x) (fun b _ => b) n 0 j) =
          K.transition i j * a +
            K.transition i j * (f i + K.pathExpectation (fun x _ => f x) (fun b _ => b) n 0 j) := by ring
    simp only [row, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, K.row_sum, one_mul]

theorem source_mean_eq_zero (f : State → ℝ) (centered : K.average f = 0) (n : ℕ) :
    K.readoutMean f n = 0 := by
  induction n with
  | zero => simp [StationaryKernel.readoutMean, StationaryKernel.average,
      StationaryKernel.pathExpectation]
  | succ n ih =>
    unfold StationaryKernel.readoutMean at *
    change K.average (fun i => K.rowMean i (fun j =>
      K.pathExpectation (fun x _ => f x) (fun b _ => b) n (0 + f i) j)) = _
    simp only [zero_add]
    have split (i : State) :
        K.rowMean i (fun j => K.pathExpectation (fun x _ => f x) (fun b _ => b) n (f i) j) =
          f i + K.rowMean i (fun j =>
            K.pathExpectation (fun x _ => f x) (fun b _ => b) n 0 j) := by
      simp only [StationaryKernel.rowMean, state_sum_add_start K f n (f i), mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, K.row_sum, one_mul]
    simp only [split, StationaryKernel.average, mul_add, Finset.sum_add_distrib]
    change K.average f + K.average (fun i => K.rowMean i (fun j =>
      K.pathExpectation (fun x _ => f x) (fun b _ => b) n 0 j)) = 0
    rw [K.average_rowMean, centered]
    simpa only [zero_add] using ih

/-- A centered state readout has the same variance in the explicit path law
and in the source kernel's accumulated-observation recurrence. -/
theorem readoutVariance_eq_secondMoment (f : State → ℝ) (centered : K.average f = 0) (n : ℕ) :
    K.readoutVariance f n = secondMoment (pathWeight K n) (prefixSum (fun i _ => f i) n) := by
  simp only [StationaryKernel.readoutVariance, source_mean_eq_zero K f centered,
    show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
  symm
  exact pathAverage_eq K (fun i _ => f i) (fun _ t _ => t ^ 2) n

/-- The stationary standard deviation of the potential. A constant shift leaves
the endpoint difference unchanged. -/
def potentialRadius (u : State → ℝ) : ℝ := radius K.weight (fun i => u i - K.average u)

private theorem innovation_secondMoment (u : State → ℝ) (n : ℕ) :
    secondMoment (pathWeight K n) (prefixSum (K.increment u) n) = (n : ℝ) * K.varianceRate u := by
  rw [secondMoment, pathAverage_eq K (K.increment u) (fun _ t _ => t ^ 2) n]
  exact K.edgeReadoutSecondMoment_eq_mul_of_rowMean_zero (K.increment_rowMean_zero u) n

private theorem endpoint_secondMoment_le (u : State → ℝ) (n : ℕ) :
    secondMoment (pathWeight K n) (endpointDifference u n) ≤ 4 * potentialRadius K u ^ 2 := by
  let centered := fun i => u i - K.average u
  have same : endpointDifference u n = endpointDifference centered n := by
    funext p
    simp only [endpointDifference, centered]
    ring
  rw [same]
  simp only [secondMoment, endpointDifference]
  rw [pathAverage_eq K (K.increment u) (fun i _ j => (centered i - centered j) ^ 2) n]
  change _ ≤ 4 * Real.sqrt (secondMoment K.weight centered) ^ 2
  rw [Real.sq_sqrt (secondMoment_nonneg _ _ K.weight_nonneg)]
  exact K.endpointDifferenceSecondMoment_le (K.increment u) centered n

/-- Only the actual source residual moment remains to be bounded. Stationarity
and the centered innovations give the endpoint and martingale moments. -/
theorem stationary_prefix_transfer (f u : State → ℝ) (centered : K.average f = 0)
    {n : ℕ} (positive : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    (residual : secondMoment (pathWeight K n)
      (prefixSum (fun i _ => f i - u i + K.rowMean i u) n) ≤ (n : ℝ) * L ^ 2) :
    |Real.sqrt (K.readoutVariance f n / (n : ℝ)) - Real.sqrt (K.varianceRate u)| ≤
      L + 2 * potentialRadius K u / Real.sqrt n := by
  rw [readoutVariance_eq_secondMoment K f centered n]
  exact normalized_radius_difference_le _ _ _ _ _ (pathWeight_nonneg K n)
    (prefix_coboundary K f u n) (Nat.cast_pos.mpr positive) (Real.sqrt_nonneg _) hL
    (innovation_secondMoment K u n) (endpoint_secondMoment_le K u n) residual

/-- Under stationary conditional projection, subtract the exact innovation
loss from the model rate and bound the full source residual on the source law. -/
theorem projected_prefix_transfer {Label : Type*} [Fintype Label] [DecidableEq Label]
    {P : StationaryKernel Label} {label : State → Label}
    (projection : K.IsStationaryProjection P label) {g u : Label → ℝ}
    (witness : P.IsPoissonWitness g u) (f : State → ℝ) (centered : K.average f = 0)
    {n : ℕ} (positive : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    (residual : secondMoment (pathWeight K n)
      (prefixSum (fun i _ => (f i - g (label i)) + K.potentialDiscrepancy P label u i) n) ≤
        (n : ℝ) * L ^ 2) :
    |Real.sqrt (K.readoutVariance f n / (n : ℝ)) -
        Real.sqrt (P.varianceRate u - K.average (fun i => (K.potentialDiscrepancy P label u i)^2))| ≤
      L + 2 * potentialRadius K (u ∘ label) / Real.sqrt n := by
  have discrepancy := projection.varianceRate_sub u
  rw [← discrepancy, sub_sub_cancel]
  apply stationary_prefix_transfer K f (u ∘ label) centered positive hL
  simp only [Function.comp_apply, K.liftedPotentialResidual_eq P label witness f]
  exact residual

end FinitePaths

end

end Navier.ObservationCertificates.ResidualTransfer
