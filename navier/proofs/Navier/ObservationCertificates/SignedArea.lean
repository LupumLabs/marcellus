import Navier.ObservationCertificates.ResidualMemory

/-!
# Signed area of a finite stationary tracer

A path emits a pair of real increments at its successive departure states. The
polygonal area sums half their exterior products in time order. The finite
expectation uses the same stationary initial law and finite path evaluator as
the scalar Poisson witnesses. A forward and a backward witness for each channel
leave an exact endpoint correction at every horizon.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates.SignedArea

open StationaryKernel ProjectedRate ResidualMemory

set_option autoImplicit false

variable {S : Type*} [Fintype S]

/-- The two state readouts, in oriented coordinate order. -/
abbrev Channels (S : Type*) := (S → ℝ) × (S → ℝ)

def wedge (K : StationaryKernel S) (f g : Channels S) : ℝ :=
  pairing K f.1 g.2 - pairing K f.2 g.1

def lag (K : StationaryKernel S) (n : ℕ) (g : Channels S) : Channels S :=
  (power K n g.1, power K n g.2)

def PoissonPair (K : StationaryKernel S) (g h : Channels S) : Prop :=
  K.IsPoissonWitness g.1 h.1 ∧ K.IsPoissonWitness g.2 h.2

/-- At time `k`, the path evaluator holds the sum of `f` at the preceding
departure states. Its payoff multiplies this sum by `g` at the terminal state.
Summing these stationary expectations over `k < n` counts each pair of
distinct times once, with the earlier time in the first channel. -/
noncomputable def orderedMoment (K : StationaryKernel S) (f g : S → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, K.average fun i =>
    K.pathExpectation (fun x _ => f x) (fun a j => a * g j) k 0 i

/-- Expected signed area of the polygonal path starting at the origin and
taking `n` increments. Closing by a straight segment to the origin contributes
zero. -/
noncomputable def expectedArea (K : StationaryKernel S) (g : Channels S) (n : ℕ) : ℝ :=
  (orderedMoment K g.1 g.2 n - orderedMoment K g.2 g.1 n) / 2

private theorem action_sub (K : StationaryKernel S) (f g : S → ℝ) :
    action K (f - g) = action K f - action K g := by
  funext i
  simp only [action, rowMean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sub_right (K : StationaryKernel S) (f g h : S → ℝ) :
    pairing K f (g - h) = pairing K f g - pairing K f h := by
  simp only [pairing, average, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sub_left (K : StationaryKernel S) (f g h : S → ℝ) :
    pairing K (f - g) h = pairing K f h - pairing K g h := by
  simp only [pairing, average, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_comm (K : StationaryKernel S) (f g : S → ℝ) : pairing K f g = pairing K g f := by
  simp only [pairing, mul_comm (f _) (g _)]

/-- Conditional expectation of earlier departures paired with the last state.
The first term pairs the current departure with that future state. -/
private noncomputable def terminalMoment (K : StationaryKernel S) (f g : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, i => f i * power K (k + 1) g i + action K (terminalMoment K f g k) i

private theorem path_terminalMoment (K : StationaryKernel S) (f g : S → ℝ) (k : ℕ) (a : ℝ) (i : S) :
    K.pathExpectation (fun x _ => f x) (fun t j => t * g j) k a i =
      a * power K k g i + terminalMoment K f g k i := by
  induction k generalizing a i with
  | zero => simp [pathExpectation, power, terminalMoment]
  | succ k ih =>
    simp only [pathExpectation, ih, terminalMoment, power, action, rowMean, mul_add,
      Finset.sum_add_distrib, add_mul]
    simp only [← Finset.mul_sum, mul_left_comm (K.transition i _) a,
      mul_left_comm (K.transition i _) (f i)]
    ring

private theorem terminalMoment_average_succ (K : StationaryKernel S) (f g : S → ℝ) (k : ℕ) :
    K.average (terminalMoment K f g (k + 1)) =
      pairing K f (power K (k + 1) g) + K.average (terminalMoment K f g k) := by
  change K.average (fun i => f i * power K (k + 1) g i + action K (terminalMoment K f g k) i) = _
  rw [← K.average_rowMean (terminalMoment K f g k)]
  simp only [pairing, average, action, mul_add, Finset.sum_add_distrib]

private theorem orderedMoment_succ (K : StationaryKernel S) (f g : S → ℝ) (n : ℕ) :
    orderedMoment K f g (n + 1) = orderedMoment K f g n + K.average (terminalMoment K f g n) := by
  simp only [orderedMoment, Finset.sum_range_succ, path_terminalMoment, zero_mul, zero_add]

/-- The finite path expectation is the sum of the positive-lag pairings,
one for every strictly ordered pair of time indices. -/
theorem orderedMoment_eq_lags (K : StationaryKernel S) (f g : S → ℝ) (n : ℕ) :
    orderedMoment K f g n =
      ∑ t ∈ Finset.range n, ∑ k ∈ Finset.range t, pairing K f (power K (k + 1) g) := by
  have atTime (t : ℕ) : K.average (terminalMoment K f g t) =
      ∑ k ∈ Finset.range t, pairing K f (power K (k + 1) g) := by
    induction t with
    | zero => simp [average, terminalMoment]
    | succ t ih => rw [terminalMoment_average_succ, ih, Finset.sum_range_succ, add_comm]
  induction n with
  | zero => simp [orderedMoment]
  | succ n ih => rw [orderedMoment_succ, Finset.sum_range_succ, ih, atTime n]

/-- Ordered products evaluated on one realized prefix. The first departure is
paired with every later departure, then the tail contributes its own pairs. -/
def prefixPairs (f g : S → ℝ) : (n : ℕ) → ResidualTransfer.Prefix S n → ℝ
  | 0, _ => 0
  | n + 1, (i, p) => f i * ResidualTransfer.prefixSum (fun j _ => g j) n (p 0, Fin.tail p) +
      prefixPairs f g n (p 0, Fin.tail p)

/-- Conditional path weights factor the existing stationary path law at its
initial state, including states of zero stationary mass. -/
private def futureWeight (K : StationaryKernel S) : (n : ℕ) → S → (Fin n → S) → ℝ
  | 0, _, _ => 1
  | n + 1, i, p => K.transition i (p 0) * futureWeight K n (p 0) (Fin.tail p)

private theorem pathWeight_eq (K : StationaryKernel S) (n : ℕ) (i : S) (p : Fin n → S) :
    ResidualTransfer.pathWeight K n (i, p) = K.weight i * futureWeight K n i p := by
  unfold ResidualTransfer.pathWeight
  apply congrArg (K.weight i * ·)
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg (K.transition i (p 0) * ·) (ih (p 0) (Fin.tail p))

private noncomputable def futureMean (K : StationaryKernel S) (n : ℕ) (i : S)
    (F : (Fin n → S) → ℝ) : ℝ := ∑ p, futureWeight K n i p * F p

private theorem futureMean_succ (K : StationaryKernel S) (n : ℕ) (i : S) (F : (Fin (n + 1) → S) → ℝ) :
    futureMean K (n + 1) i F = K.rowMean i (fun j => futureMean K n j (fun p => F (Fin.cons j p))) := by
  classical
  simp only [futureMean, rowMean, Finset.mul_sum]
  symm
  let term (jp : S × (Fin n → S)) := K.transition i jp.1 * (futureWeight K n jp.1 jp.2 * F (Fin.cons jp.1 jp.2))
  refine (Fintype.sum_prod_type term).symm.trans ?_
  apply Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => S)
  rintro ⟨j, p⟩
  change _ = futureWeight K (n + 1) i (Fin.cons j p) * F (Fin.cons j p)
  simp [term, futureWeight, mul_assoc]

private theorem futureMean_const (K : StationaryKernel S) (n : ℕ) (i : S) (c : ℝ) :
    futureMean K n i (fun _ => c) = c := by
  classical
  induction n generalizing i with
  | zero =>
    letI : Unique (Fin 0 → S) := ⟨⟨Fin.elim0⟩, fun p => funext (fun j => Fin.elim0 j)⟩
    simp [futureMean, futureWeight]
  | succ n ih => simp only [futureMean_succ, ih, rowMean, ← Finset.sum_mul, K.row_sum, one_mul]

private theorem futureMean_add (K : StationaryKernel S) (n : ℕ) (i : S) (F G : (Fin n → S) → ℝ) :
    futureMean K n i (fun p => F p + G p) = futureMean K n i F + futureMean K n i G := by
  simp only [futureMean, mul_add, Finset.sum_add_distrib]

private theorem futureMean_smul (K : StationaryKernel S) (n : ℕ) (i : S) (c : ℝ) (F : (Fin n → S) → ℝ) :
    futureMean K n i (fun p => c * F p) = c * futureMean K n i F := by
  simp only [futureMean, Finset.mul_sum, mul_left_comm]

private theorem rowMean_lags (K : StationaryKernel S) (g : S → ℝ) (n : ℕ) (i : S) :
    K.rowMean i (fun j => ∑ k ∈ Finset.range n, power K k g j) =
      ∑ k ∈ Finset.range n, power K (k + 1) g i := by
  simp only [power, action, rowMean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem futureMean_prefixSum (K : StationaryKernel S) (g : S → ℝ) (n : ℕ) (i : S) :
    futureMean K n i (fun p => ResidualTransfer.prefixSum (fun j _ => g j) n (i, p)) =
      ∑ k ∈ Finset.range n, power K k g i := by
  induction n generalizing i with
  | zero =>
    change futureMean K 0 i (fun _ => 0) = _
    simpa using futureMean_const K 0 i 0
  | succ n ih =>
    rw [futureMean_succ, Finset.sum_range_succ']
    have step (j : S) (p : Fin n → S) :
        ResidualTransfer.prefixSum (fun j _ => g j) (n + 1) (i, Fin.cons j p) =
          g i + ResidualTransfer.prefixSum (fun j _ => g j) n (j, p) := by
      change g i + ResidualTransfer.prefixSum (fun j _ => g j) n
        ((Fin.cons j p : Fin (n + 1) → S) 0, Fin.tail (Fin.cons j p : Fin (n + 1) → S)) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    simp_rw [step]
    simp only [futureMean_add, futureMean_const, ih]
    rw [← rowMean_lags]
    simp only [rowMean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, K.row_sum, one_mul, power]
    ring

private theorem average_prefixPairs (K : StationaryKernel S) (f g : S → ℝ) (n : ℕ) :
    K.average (fun i => futureMean K n i (fun p => prefixPairs f g n (i, p))) =
      orderedMoment K f g n := by
  induction n with
  | zero => simp [prefixPairs, futureMean_const, orderedMoment, average]
  | succ n ih =>
    have first (i : S) :
        futureMean K (n + 1) i (fun p => prefixPairs f g (n + 1) (i, p)) =
          f i * (∑ k ∈ Finset.range n, power K (k + 1) g i) +
            K.rowMean i (fun j => futureMean K n j (fun p => prefixPairs f g n (j, p))) := by
      rw [futureMean_succ, ← rowMean_lags]
      simp only [prefixPairs, Fin.cons_zero, Fin.tail_cons, futureMean_add, futureMean_smul, futureMean_prefixSum,
        rowMean, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    simp_rw [first]
    rw [orderedMoment_eq_lags, Finset.sum_range_succ, ← orderedMoment_eq_lags, ← ih]
    have add (u w : S → ℝ) : K.average (fun i => u i + w i) = K.average u + K.average w := by
      simp only [average, mul_add, Finset.sum_add_distrib]
    rw [add, K.average_rowMean, add_comm]
    congr 1
    simp only [pairing, average, Finset.mul_sum]
    exact Finset.sum_comm

/-- One finite stationary trajectory carries all ordered pairs at once, with
the same path weights used for the scalar residual transfer. -/
theorem expectedArea_eq_prefix (K : StationaryKernel S) (g : Channels S) (n : ℕ) :
    expectedArea K g n = ∑ p : ResidualTransfer.Prefix S n, ResidualTransfer.pathWeight K n p *
      ((prefixPairs g.1 g.2 n p - prefixPairs g.2 g.1 n p) / 2) := by
  simp only [expectedArea, ← average_prefixPairs, average, futureMean, Fintype.sum_prod_type, pathWeight_eq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem power_poisson {K : StationaryKernel S} {g h : S → ℝ}
    (forward : K.IsPoissonWitness g h) (n : ℕ) :
    power K n g = power K n h - power K (n + 1) h := by
  induction n with
  | zero => exact funext forward
  | succ n ih => exact (congrArg (action K) ih).trans (action_sub K _ _)

private theorem terminalMoment_poisson {K : StationaryKernel S} (f : S → ℝ) {g h : S → ℝ}
    (forward : K.IsPoissonWitness g h) (n : ℕ) :
    K.average (terminalMoment K f g n) =
      pairing K f (action K h) - pairing K f (power K (n + 1) h) := by
  induction n with
  | zero => simp [terminalMoment, average, power]
  | succ n ih =>
    rw [terminalMoment_average_succ, power_poisson forward, pairing_sub_right, ih]
    ring

private theorem backward_difference {K : StationaryKernel S} (A : StationaryAdjoint K)
    {f v : S → ℝ} (backward : A.backward.IsPoissonWitness f v) (u : S → ℝ) :
    pairing K f u = pairing K v u - pairing K v (action K u) := by
  rw [show f = v - action A.backward v from funext backward, pairing_sub_left]
  exact congrArg (pairing K v u - ·) (A.rowMean_adjoint v u)

private theorem orderedMoment_endpoint {K : StationaryKernel S} (A : StationaryAdjoint K)
    {f g h v : S → ℝ} (forward : K.IsPoissonWitness g h) (backward : A.backward.IsPoissonWitness f v) (n : ℕ) :
    orderedMoment K f g n = n * pairing K f (action K h) -
      (pairing K v (action K h) - pairing K v (power K (n + 1) h)) := by
  induction n with
  | zero => simp [orderedMoment, power]
  | succ n ih =>
    rw [orderedMoment_succ, ih, terminalMoment_poisson f forward,
      backward_difference A backward (power K (n + 1) h)]
    simp only [Nat.cast_add, Nat.cast_one]
    change _ = _ - (_ - pairing K _ (action K (power K (n + 1) h)))
    ring

/-- Forward and adjoint Poisson witnesses yield an exact finite-horizon area
including the endpoint correction, even at zero steps. The hypotheses permit
periodic kernels and vanishing stationary weights. -/
theorem expectedArea_endpoint {K : StationaryKernel S} (A : StationaryAdjoint K)
    {g h v : Channels S} (forward : PoissonPair K g h) (backward : PoissonPair A.backward g v) (n : ℕ) :
    2 * expectedArea K g n = n * wedge K g h - wedge K v (lag K 1 h - lag K (n + 1) h) := by
  have hx : action K h.1 = h.1 - g.1 := by
    funext i
    change K.rowMean i h.1 = h.1 i - g.1 i
    linarith only [forward.1 i]
  have hy : action K h.2 = h.2 - g.2 := by
    funext i
    change K.rowMean i h.2 = h.2 i - g.2 i
    linarith only [forward.2 i]
  have cross : wedge K g (lag K 1 h) = wedge K g h := by
    simp only [wedge, lag, power, hx, hy, pairing_sub_right, pairing_comm K g.2 g.1]
    ring
  rw [← cross]
  unfold expectedArea
  rw [orderedMoment_endpoint A forward.2 backward.1, orderedMoment_endpoint A forward.1 backward.2]
  have one (f : S → ℝ) : power K 1 f = action K f := rfl
  simp only [wedge, lag, one, Prod.fst_sub, Prod.snd_sub, pairing_sub_right]
  ring

/-- The coefficient of the explicit normalized error bound, using the two
cross-channel products of stationary seminorms. -/
noncomputable def endpointBound (K : StationaryKernel S) (v h : Channels S) : ℝ :=
  stationaryNorm K v.1 * stationaryNorm K h.2 + stationaryNorm K v.2 * stationaryNorm K h.1

private theorem abs_pairing_power_le (K : StationaryKernel S) (u w : S → ℝ) (n : ℕ) :
    |pairing K u (power K n w)| ≤ stationaryNorm K u * stationaryNorm K w :=
  (abs_pairing_le K _ _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (power_energy_le K w n)) (Real.sqrt_nonneg _))

private theorem abs_wedge_lag_le (K : StationaryKernel S) (v h : Channels S) (n : ℕ) :
    |wedge K v (lag K n h)| ≤ endpointBound K v h :=
  (abs_sub _ _).trans (add_le_add (abs_pairing_power_le K _ _ n) (abs_pairing_power_le K _ _ n))

private theorem wedge_sub (K : StationaryKernel S) (v f g : Channels S) :
    wedge K v (f - g) = wedge K v f - wedge K v g := by
  simp only [wedge, Prod.fst_sub, Prod.snd_sub, pairing_sub_right]
  ring

/-- The endpoint term costs at most the displayed cross-norm constant divided
by the number of steps. Weights of individual states may vanish. -/
theorem normalized_error_le {K : StationaryKernel S} (A : StationaryAdjoint K)
    {g h v : Channels S} (forward : PoissonPair K g h) (backward : PoissonPair A.backward g v)
    {n : ℕ} (hn : 0 < n) :
    |expectedArea K g n / n - wedge K g h / 2| ≤ endpointBound K v h / n := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  let correction := wedge K v (lag K 1 h - lag K (n + 1) h)
  have exactValue := expectedArea_endpoint A forward backward n
  change 2 * _ = _ - correction at exactValue
  have diff : expectedArea K g n / n - wedge K g h / 2 = -correction / (2 * n) := by
    field_simp [npos.ne']
    linarith only [exactValue]
  have bound : |correction| ≤ endpointBound K v h + endpointBound K v h := by
    dsimp only [correction]
    rw [wedge_sub]
    exact (abs_sub _ _).trans (add_le_add (abs_wedge_lag_le K v h 1) (abs_wedge_lag_le K v h (n + 1)))
  rw [diff, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
  calc
    _ ≤ (endpointBound K v h + endpointBound K v h) / (2 * n) :=
      div_le_div_of_nonneg_right bound (by positivity)
    _ = _ := by ring

theorem tendsto_expectedArea_div {K : StationaryKernel S} (A : StationaryAdjoint K)
    {g h v : Channels S} (forward : PoissonPair K g h) (backward : PoissonPair A.backward g v) :
    Tendsto (fun n : ℕ => expectedArea K g n / n) atTop (𝓝 (wedge K g h / 2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, gt⟩ := exists_nat_gt (endpointBound K v h / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  rw [Real.dist_eq]
  apply (normalized_error_le A forward backward (by omega : 0 < n)).trans_lt
  apply (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n))).2
  have le : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  nlinarith only [(div_lt_iff₀ hε).1 gt, mul_le_mul_of_nonneg_right le hε.le]

private theorem power_adjoint {K : StationaryKernel S} (A : StationaryAdjoint K) (f g : S → ℝ) (k : ℕ) :
    pairing K (power A.backward k f) g = pairing K f (power K k g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    exact (A.rowMean_adjoint (power A.backward k f) g).trans
      ((ih (action K g)).trans (congrArg (pairing K f) (power_action K k g)))

private theorem lag_reversed {K : StationaryKernel S} (A : StationaryAdjoint K) (f g : S → ℝ) (n : ℕ) :
    pairing A.backward f (power A.backward n g) = pairing K g (power K n f) := by
  have same (u w : S → ℝ) : pairing A.backward u w = pairing K u w := by
    simp only [pairing, average, A.weight_eq]
  rw [same, pairing_comm K f, power_adjoint]

/-- Every scalar state observable has identical stationary autocovariances in
both time directions. This includes all real projections of a planar tracer. -/
theorem covariance_reversed {K : StationaryKernel S} (A : StationaryAdjoint K) (f : S → ℝ) (n : ℕ) :
    covariance A.backward f n = covariance K f n := by
  simp only [covariance, lag_reversed A, average, A.weight_eq]

/-- Reversing stationary time changes the sign of the oriented expectation
at each finite horizon, including for periodic kernels. -/
theorem expectedArea_reversed {K : StationaryKernel S} (A : StationaryAdjoint K) (g : Channels S) (n : ℕ) :
    expectedArea A.backward g n = -expectedArea K g n := by
  simp only [expectedArea, orderedMoment_eq_lags, lag_reversed A]
  ring

theorem expectedArea_of_detailedBalance (K : StationaryKernel S)
    (balance : ∀ i j, K.weight i * K.transition i j = K.weight j * K.transition j i)
    (g : Channels S) (n : ℕ) : expectedArea K g n = 0 := by
  have eq := expectedArea_reversed (adjointOfFlux K K rfl balance) g n
  change expectedArea K g n = -expectedArea K g n at eq
  linarith

namespace Rotor

/-- The positive order reads east, north, west, south. In either direction
the chain holds its state or advances one place, each with probability one half. -/
def transition (reverse : Bool) (i j : Fin 4) : ℚ :=
  if j = i ∨ j = (if reverse then i - 1 else i + 1) then 1 / 2 else 0

private def x : Fin 4 → ℚ := ![1, 0, -1, 0]
private def y : Fin 4 → ℚ := ![0, 1, 0, -1]

private def hx (reverse : Bool) (i : Fin 4) : ℚ := if reverse then x i + y i else x i - y i
private def hy (reverse : Bool) (i : Fin 4) : ℚ := if reverse then y i - x i else y i + x i

private def data (reverse : Bool) : RationalPoissonData (Fin 4) where
  transition := transition reverse
  weight _ := 1 / 4
  readout := x
  potential := hx reverse

private theorem valid (reverse : Bool) : (data reverse).Valid := by
  cases reverse <;> decide +kernel

noncomputable def kernel (reverse : Bool) : StationaryKernel (Fin 4) := (data reverse).toKernel (valid reverse)

/-- Every state holds with probability one half, and every other state can be
reached by taking positive-probability turns in the chosen direction. -/
theorem lazy_irreducible (reverse : Bool) :
    (∀ i, (kernel reverse).transition i i = 1 / 2) ∧
    (∀ i j, Relation.ReflTransGen (fun a b => 0 < (kernel reverse).transition a b) i j) := by
  let turn (d : Bool) (i : Fin 4) := if d then i - 1 else i + 1
  have holds : ∀ d i, transition d i i = 1 / 2 := by decide +kernel
  have advances : ∀ d i, 0 < transition d i (turn d i) := by decide +kernel
  have cycle : ∀ d i j, ∃ k : Fin 4, (turn d)^[k.val] i = j := by decide +kernel
  constructor
  · intro i
    change (transition reverse i i : ℝ) = _
    rw [holds]
    norm_num
  · intro i j
    obtain ⟨k, hk⟩ := cycle reverse i j
    rw [← hk]
    have path (n : ℕ) : Relation.ReflTransGen (fun a b => 0 < (kernel reverse).transition a b)
        i ((turn reverse)^[n] i) := by
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        apply ih.tail
        change 0 < (transition reverse _ _ : ℝ)
        exact_mod_cast advances reverse _
    exact path k.val

noncomputable def heading : Channels (Fin 4) := (fun i => (x i : ℝ), fun i => (y i : ℝ))

noncomputable def potential (reverse : Bool) : Channels (Fin 4) :=
  (fun i => (hx reverse i : ℝ), fun i => (hy reverse i : ℝ))

theorem poisson (reverse : Bool) : PoissonPair (kernel reverse) heading (potential reverse) := by
  have xeq := (valid reverse).2.2.2.2.2
  have yeq : ∀ d i, y i = hy d i - ∑ j, transition d i j * hy d j := by decide +kernel
  constructor
  · intro i
    change (x i : ℝ) = (hx reverse i : ℝ) - ∑ j, (transition reverse i j : ℝ) * (hx reverse j : ℝ)
    exact_mod_cast xeq i
  · intro i
    change (y i : ℝ) = (hy reverse i : ℝ) - ∑ j, (transition reverse i j : ℝ) * (hy reverse j : ℝ)
    exact_mod_cast yeq reverse i

noncomputable def adjoint (reverse : Bool) : StationaryAdjoint (kernel reverse) :=
  adjointOfFlux (kernel reverse) (kernel (!reverse)) rfl (fun i j => by
    have eq : ∀ d i j, transition d i j = transition (!d) j i := by decide +kernel
    change ((1 / 4 : ℚ) : ℝ) * (transition reverse i j : ℝ) =
      ((1 / 4 : ℚ) : ℝ) * (transition (!reverse) j i : ℝ)
    rw [eq reverse i j])

theorem all_scalar_covariances (f : Fin 4 → ℝ) (n : ℕ) :
    covariance (kernel true) f n = covariance (kernel false) f n :=
  covariance_reversed (adjoint false) f n

private def qPair (f g : Fin 4 → ℚ) : ℚ := ∑ i, (1 / 4 : ℚ) * (f i * g i)

private def qPower (reverse : Bool) : ℕ → (Fin 4 → ℚ) → Fin 4 → ℚ
  | 0, f => f
  | k + 1, f => fun i => ∑ j, transition reverse i j * qPower reverse k f j

private theorem pairing_cast (reverse : Bool) (f g : Fin 4 → ℚ) :
    pairing (kernel reverse) (fun i => (f i : ℝ)) (fun i => (g i : ℝ)) = (qPair f g : ℝ) := by
  change (∑ i, ((1 / 4 : ℚ) : ℝ) * ((f i : ℝ) * (g i : ℝ))) = _
  simp only [qPair, Rat.cast_sum, Rat.cast_mul]

private theorem power_cast (reverse : Bool) (k : ℕ) (f : Fin 4 → ℚ) :
    power (kernel reverse) k (fun i => (f i : ℝ)) = fun i => (qPower reverse k f i : ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [power, ih, qPower, Rat.cast_sum, Rat.cast_mul]
    rfl

private def qOrdered (reverse : Bool) (f g : Fin 4 → ℚ) (n : ℕ) : ℚ :=
  ∑ t ∈ Finset.range n, ∑ k ∈ Finset.range t, qPair f (qPower reverse (k + 1) g)

private theorem ordered_cast (reverse : Bool) (f g : Fin 4 → ℚ) (n : ℕ) :
    orderedMoment (kernel reverse) (fun i => (f i : ℝ)) (fun i => (g i : ℝ)) n =
      (qOrdered reverse f g n : ℝ) := by
  simp only [orderedMoment_eq_lags, power_cast, pairing_cast, qOrdered, Rat.cast_sum]

private def qArea (reverse : Bool) (n : ℕ) : ℚ := (qOrdered reverse x y n - qOrdered reverse y x n) / 2

private theorem area_cast (reverse : Bool) (n : ℕ) :
    expectedArea (kernel reverse) heading n = (qArea reverse n : ℝ) := by
  simp only [expectedArea, heading, ordered_cast, qArea, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]

/-- The same holding probability and stationary weights give opposite oriented
finite expectations after two and four steps. -/
theorem finite_controls :
    expectedArea (kernel false) heading 2 = 1 / 4 ∧ expectedArea (kernel true) heading 2 = -(1 / 4) ∧
    expectedArea (kernel false) heading 4 = 11 / 8 ∧ expectedArea (kernel true) heading 4 = -(11 / 8) := by
  have values : qArea false 2 = 1 / 4 ∧ qArea false 4 = 11 / 8 := by decide +kernel
  have f2 : expectedArea (kernel false) heading 2 = 1 / 4 := by
    rw [area_cast, values.1]
    norm_num
  have f4 : expectedArea (kernel false) heading 4 = 11 / 8 := by
    rw [area_cast, values.2]
    norm_num
  exact ⟨f2, (expectedArea_reversed (adjoint false) heading 2).trans (congrArg Neg.neg f2),
    f4, (expectedArea_reversed (adjoint false) heading 4).trans (congrArg Neg.neg f4)⟩

/-- The normalized area rates of the forward and backward lazy rotors have
equal magnitude and opposite signs. -/
theorem limiting_rates (reverse : Bool) :
    Tendsto (fun n : ℕ => expectedArea (kernel reverse) heading n / n) atTop
      (𝓝 (if reverse then -(1 / 2 : ℝ) else 1 / 2)) := by
  have rate : wedge (kernel reverse) heading (potential reverse) / 2 =
      if reverse then -(1 / 2 : ℝ) else 1 / 2 := by
    have check : ∀ b : Bool, (qPair x (hy b) - qPair y (hx b)) / 2 =
        if b then -(1 / 2) else 1 / 2 := by decide +kernel
    simp only [wedge, heading, potential, pairing_cast]
    cases reverse with
    | false => simpa using congrArg (fun r : ℚ => (r : ℝ)) (check false)
    | true => simpa using congrArg (fun r : ℚ => (r : ℝ)) (check true)
  rw [← rate]
  exact tendsto_expectedArea_div (adjoint reverse) (poisson reverse) (poisson (!reverse))

end Rotor

end Navier.ObservationCertificates.SignedArea

/-- info: 'Navier.ObservationCertificates.SignedArea.orderedMoment_eq_lags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.orderedMoment_eq_lags

/-- info: 'Navier.ObservationCertificates.SignedArea.expectedArea_eq_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.expectedArea_eq_prefix

/-- info: 'Navier.ObservationCertificates.SignedArea.expectedArea_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.expectedArea_endpoint

/-- info: 'Navier.ObservationCertificates.SignedArea.normalized_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.normalized_error_le

/-- info: 'Navier.ObservationCertificates.SignedArea.tendsto_expectedArea_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.tendsto_expectedArea_div

/-- info: 'Navier.ObservationCertificates.SignedArea.covariance_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.covariance_reversed

/-- info: 'Navier.ObservationCertificates.SignedArea.expectedArea_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.expectedArea_reversed

/-- info: 'Navier.ObservationCertificates.SignedArea.Rotor.lazy_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.Rotor.lazy_irreducible

/-- info: 'Navier.ObservationCertificates.SignedArea.Rotor.finite_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.Rotor.finite_controls

/-- info: 'Navier.ObservationCertificates.SignedArea.Rotor.limiting_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SignedArea.Rotor.limiting_rates
