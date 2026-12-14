import Navier.ObservationCertificates.ProjectedRate
import Navier.ObservationCertificates.ResidualTransfer

/-!
# All-horizon variance of one stationary residual

A finite path calculation gives the signed Fejér sum. Two checked Poisson
actions then give an exact endpoint expression, which makes early horizons and
the remaining tail a finite certificate on the original source law.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates.ResidualMemory

open StationaryKernel
open ProjectedRate

variable {S : Type*} [Fintype S] (K : StationaryKernel S)

def action (f : S → ℝ) : S → ℝ := fun i => K.rowMean i f

private theorem action_const (a : ℝ) (i : S) : action K (fun _ => a) i = a := by
  simp only [action, rowMean, ← Finset.sum_mul, K.row_sum, one_mul]

private theorem action_add (f g : S → ℝ) (i : S) :
    action K (fun j => f j + g j) i = action K f i + action K g i := by
  simp only [action, rowMean, mul_add, Finset.sum_add_distrib]

private theorem action_mul (a : ℝ) (f : S → ℝ) (i : S) :
    action K (fun j => a * f j) i = a * action K f i := by
  simp only [action, rowMean, Finset.mul_sum, mul_left_comm]

private theorem action_sub (f g : S → ℝ) : action K (f - g) = action K f - action K g := by
  funext i
  simp only [action, rowMean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem action_sum {I : Type*} (s : Finset I) (f : I → S → ℝ) (i : S) :
    action K (fun x => ∑ j ∈ s, f j x) i = ∑ j ∈ s, action K (f j) i := by
  simp only [action, rowMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem average_add (f g : S → ℝ) :
    K.average (fun j => f j + g j) = K.average f + K.average g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

private theorem average_mul (a : ℝ) (f : S → ℝ) :
    K.average (fun j => a * f j) = a * K.average f := by
  simp only [average, Finset.mul_sum, mul_left_comm]

private theorem pairing_sum_right {I : Type*} (s : Finset I) (f : S → ℝ) (g : I → S → ℝ) :
    pairing K f (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, pairing K f (g j) := by
  simp only [pairing, average, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem pairing_sub_left (f g h : S → ℝ) :
    pairing K (f - g) h = pairing K f h - pairing K g h := by
  simp only [pairing, average, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sub_right (f g h : S → ℝ) :
    pairing K f (g - h) = pairing K f g - pairing K f h := by
  simp only [pairing, average, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Apply the same stationary source action at every lag. -/
def power : ℕ → (S → ℝ) → (S → ℝ)
  | 0, f => f
  | n + 1, f => action K (power n f)

private theorem power_sub (n : ℕ) (f g : S → ℝ) :
    power K n (f - g) = power K n f - power K n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, ih, action_sub]

theorem power_action (n : ℕ) (f : S → ℝ) :
    power K n (action K f) = power K (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, ih]

/-- Full action equality propagates to all future powers on the reached representation. -/
theorem power_intertwines {V : Type*} (Q : V → S → ℝ) (T : V → V)
    (closure : ∀ x, action K (Q x) = Q (T x)) (n : ℕ) (z : V) :
    power K n (Q z) = Q ((T^[n]) z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, closure, Function.iterate_succ_apply']

/-- The lag-k covariance under the stationary start. Both marginals have mean
`K.average r`, including for a noncentered readout. -/
def covariance (r : S → ℝ) (k : ℕ) : ℝ :=
  pairing K r (power K k r) - (K.average r) ^ 2

theorem covariance_eq_pairing_of_centered (r : S → ℝ) (centered : K.average r = 0) (k : ℕ) :
    covariance K r k = pairing K r (power K k r) := by
  simp only [covariance, centered, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]

noncomputable def normalizedVariance (r : S → ℝ) (n : ℕ) : ℝ := K.readoutVariance r n / (n : ℝ)

private def first (r : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, i => r i + action K (first r n) i

private def second (r : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, i => r i ^ 2 + 2 * (r i * action K (first K r n) i) + action K (second r n) i

private theorem pathSecond (r : S → ℝ) (n : ℕ) (a : ℝ) (i : S) :
    K.pathExpectation (fun x _ => r x) (fun t _ => t ^ 2) n a i =
      a ^ 2 + 2 * (a * first K r n i) + second K r n i := by
  induction n generalizing a i with
  | zero => simp [pathExpectation, first, second]
  | succ n ih =>
    change action K (fun j => K.pathExpectation (fun x _ => r x) (fun t _ => t ^ 2)
      n (a + r i) j) i = _
    simp only [ih, action_add, action_const, action_mul, first, second]
    ring

private theorem first_eq_sum (r : S → ℝ) (n : ℕ) (i : S) :
    first K r n i = ∑ j ∈ Finset.range n, power K j r i := by
  induction n generalizing i with
  | zero => simp [first]
  | succ n ih =>
    rw [first, Finset.sum_range_succ']
    simp only [show first K r n = fun x => ∑ j ∈ Finset.range n, power K j r x by
      funext x
      exact ih x, action_sum, power]
    exact add_comm _ _

private theorem secondMoment_succ (r : S → ℝ) (n : ℕ) :
    K.readoutSecondMoment r (n + 1) = K.readoutSecondMoment r n + pairing K r r +
      2 * ∑ j ∈ Finset.range n, pairing K r (power K (j + 1) r) := by
  simp only [readoutSecondMoment, pathSecond, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, mul_zero, zero_add, second]
  rw [average_add, average_add, average_mul]
  rw [show K.average (action K (second K r n)) = K.average (second K r n) from
    K.average_rowMean _]
  have hc : action K (first K r n) =
      fun i => ∑ j ∈ Finset.range n, power K (j + 1) r i := by
    funext i
    simp only [show first K r n = fun x => ∑ j ∈ Finset.range n, power K j r x by
      funext x
      exact first_eq_sum K r n x, action_sum, power]
  have hs : K.average (fun i => r i * action K (first K r n) i) =
      ∑ j ∈ Finset.range n, pairing K r (power K (j + 1) r) := by
    change pairing K r (action K (first K r n)) = _
    rw [hc, pairing_sum_right]
  have h0 : K.average (fun i => r i ^ 2) = pairing K r r := by
    simp only [pairing, pow_two]
  rw [hs, h0]
  ring

private theorem triangular_step (c : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - 1 - j) * c (j + 1)) =
      (∑ j ∈ Finset.range n, ((n : ℝ) - 1 - j) * c (j + 1)) +
        ∑ j ∈ Finset.range n, c (j + 1) := by
  rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_self, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The signed Fejér sum for a centered readout on the same path law as tracer transfer. -/
theorem readoutVariance_eq_fejer (r : S → ℝ) (centered : K.average r = 0) (n : ℕ) :
    K.readoutVariance r n = (n : ℝ) * covariance K r 0 +
      2 * ∑ j ∈ Finset.range n, ((n : ℝ) - 1 - j) * covariance K r (j + 1) := by
  simp only [readoutVariance, ResidualTransfer.source_mean_eq_zero K r centered,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, covariance_eq_pairing_of_centered K r centered]
  induction n with
  | zero => simp [readoutSecondMoment, pathExpectation, average]
  | succ n ih =>
    rw [secondMoment_succ, ih, triangular_step (fun j => pairing K r (power K j r)) n]
    simp only [power, Nat.cast_add, Nat.cast_one]
    ring

theorem normalizedVariance_one (r : S → ℝ) (centered : K.average r = 0) :
    normalizedVariance K r 1 = covariance K r 0 := by
  rw [normalizedVariance, readoutVariance_eq_fejer K r centered]
  norm_num [Finset.sum_range_succ]

private theorem sum_second_differences (a : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a (j + 1) - 2 * a (j + 2) + a (j + 3))) =
      a 1 - a 2 - a (n + 1) + a (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem fejer_second_differences (a : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * (a 0 - 2 * a 1 + a 2) +
      2 * (∑ j ∈ Finset.range n, ((n : ℝ) - 1 - j) *
        (a (j + 1) - 2 * a (j + 2) + a (j + 3))) =
      (n : ℝ) * (a 0 - a 2) + 2 * (a (n + 1) - a 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (↑(n + 1) : ℝ) * _ +
      2 * (∑ j ∈ Finset.range (n + 1), ((↑(n + 1) : ℝ) - 1 - j) *
        (fun k => a k - 2 * a (k + 1) + a (k + 2)) (j + 1)) = _
    rw [triangular_step (fun k => a k - 2 * a (k + 1) + a (k + 2)) n]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [sum_second_differences]
    linarith only [ih]

theorem centered_of_poisson {r w : S → ℝ} (hw : K.IsPoissonWitness r w) :
    K.average r = 0 := by
  conv_lhs => arg 2; ext i; rw [hw]
  simp only [average, mul_sub, Finset.sum_sub_distrib]
  change K.average w - K.average (fun i => K.rowMean i w) = 0
  rw [K.average_rowMean, sub_self]

/-- Both Poisson equations leave an endpoint with the first forward action on
the primal witness. This exact formula is valid at every positive horizon. -/
theorem dual_endpoint {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    {n : ℕ} (hn : 0 < n) :
    normalizedVariance K r n = K.varianceRate w + 2 *
      (pairing K v (power K n (action K w)) - pairing K v (action K w)) / (n : ℝ) := by
  let a (j : ℕ) := pairing K v (power K j w)
  have hrw : r = w - action K w := funext hw
  have hrv : r = v - action A.backward v := funext hv
  have telescope (j : ℕ) : pairing K r (power K j w) = a j - a (j + 1) := by
    rw [hrv, pairing_sub_left]
    rw [show pairing K (action A.backward v) (power K j w) =
      pairing K v (action K (power K j w)) from A.rowMean_adjoint v (power K j w)]
    rfl
  have diff (j : ℕ) : covariance K r j = a j - 2 * a (j + 1) + a (j + 2) := by
    rw [covariance_eq_pairing_of_centered K r (centered_of_poisson K hw)]
    conv_lhs => arg 3; arg 3; rw [hrw]
    rw [power_sub, pairing_sub_right, power_action, telescope, telescope]
    ring
  have rate : K.varianceRate w = a 0 - a 2 := by
    have h : pairing K r r = pairing K r w - pairing K r (action K w) := by
      conv_lhs => arg 3; rw [hrw]
      rw [pairing_sub_right]
    rw [varianceRate_eq_pairing hw, h]
    change 2 * pairing K r (power K 0 w) -
        (pairing K r (power K 0 w) - pairing K r (power K 1 w)) = _
    rw [telescope, telescope]
    ring
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [normalizedVariance, readoutVariance_eq_fejer K r (centered_of_poisson K hw)]
  simp only [diff]
  rw [fejer_second_differences, rate, power_action]
  change ((n : ℝ) * (a 0 - a 2) + 2 * (a (n + 1) - a 1)) / (n : ℝ) = _
  change _ = a 0 - a 2 + 2 * (a (n + 1) - a 1) / (n : ℝ)
  field_simp

private theorem action_energy_le (f : S → ℝ) :
    pairing K (action K f) (action K f) ≤ pairing K f f := by
  have hr := K.varianceRate_nonneg f
  rw [K.varianceRate_eq] at hr
  simp only [pairing, ← pow_two]
  exact sub_nonneg.mp hr

theorem power_energy_le (f : S → ℝ) (n : ℕ) :
    pairing K (power K n f) (power K n f) ≤ pairing K f f := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => exact (action_energy_le K _).trans ih

private theorem endpoint_abs_le (v h : S → ℝ) (n : ℕ) {D : ℝ}
    (hD : 0 ≤ D) (hD_sq : pairing K v v * pairing K h h ≤ D ^ 2) :
    |pairing K v (power K n h)| ≤ D := by
  calc
    _ ≤ stationaryNorm K v * stationaryNorm K (power K n h) := abs_pairing_le K _ _
    _ ≤ stationaryNorm K v * stationaryNorm K h := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (power_energy_le K h n))
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (pairing K v v * pairing K h h) := by
      unfold stationaryNorm
      rw [Real.sqrt_mul (by
        unfold pairing average
        exact Finset.sum_nonneg fun i _ => mul_nonneg (K.weight_nonneg i) (mul_self_nonneg _))]
    _ ≤ D := by simpa only [Real.sqrt_sq hD] using Real.sqrt_le_sqrt hD_sq

/-- A nonnegative norm-product allowance and the signed shifted
endpoint certify every horizon from one cutoff onward. -/
theorem dual_tail_le {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    {D : ℝ} (hD : 0 ≤ D)
    (hD_sq : pairing K v v * pairing K (action K w) (action K w) ≤ D ^ 2)
    {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) :
    normalizedVariance K r n ≤ K.varianceRate w +
      2 * (D - pairing K v (action K w)) / (N : ℝ) := by
  have hC : pairing K v (action K w) ≤ D :=
    (le_abs_self _).trans (endpoint_abs_le K v (action K w) 0 hD hD_sq)
  have hA : pairing K v (power K n (action K w)) ≤ D :=
    (le_abs_self _).trans (endpoint_abs_le K v (action K w) n hD hD_sq)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [dual_endpoint K A hw hv (hN.trans_le hn)]
  gcongr

/-- Explicit early prefixes and the one tail comparison suffice for the
uniform squared budget on the declared law. -/
theorem budget_of_dual_cutoff {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    {D budget : ℝ} (hD : 0 ≤ D)
    (hD_sq : pairing K v v * pairing K (action K w) (action K w) ≤ D ^ 2)
    {N : ℕ} (hN : 0 < N) (early : ∀ n, 0 < n → n < N → normalizedVariance K r n ≤ budget)
    (tail : K.varianceRate w + 2 * (D - pairing K v (action K w)) / (N : ℝ) ≤ budget) :
    ∀ n, 0 < n → normalizedVariance K r n ≤ budget := by
  intro n hn
  rcases lt_or_ge n N with h | h
  · exact early n hn h
  · exact (dual_tail_le K A hw hv hD hD_sq hN h).trans tail

/-- A common forward and backward Poisson potential certifies the exact
uniform budget. Global detailed balance is unnecessary. -/
theorem common_poisson_budget_iff {r w : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r w)
    (budget : ℝ) :
    (∀ n, 0 < n → normalizedVariance K r n ≤ budget) ↔
      max (covariance K r 0) (K.varianceRate w) ≤ budget := by
  have first := normalizedVariance_one K r (centered_of_poisson K hw)
  constructor
  · intro all
    refine max_le (first ▸ all 1 Nat.one_pos) ?_
    exact le_of_tendsto (K.tendsto_readoutVariance_div hw)
      ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => all n hn)
  · intro h n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let q := action K w
    have sameAction : action A.backward w = q := by
      funext i
      have hf := hw i
      have hb := hv i
      change A.backward.rowMean i w = K.rowMean i w
      linarith
    have corr (k : ℕ) : pairing K w (power K (k + 1) q) = pairing K q (power K k q) := by
      change pairing K w (action K (power K k q)) = _
      calc
        _ = pairing K (action A.backward w) (power K k q) :=
          (A.rowMean_adjoint w (power K k q)).symm
        _ = _ := by rw [sameAction]
    have q_nonneg : 0 ≤ pairing K q q :=
      Finset.sum_nonneg fun i _ => mul_nonneg (K.weight_nonneg i) (mul_self_nonneg _)
    have q_bound : pairing K q (power K j q) ≤ pairing K q q :=
      (le_abs_self _).trans (endpoint_abs_le K q q j q_nonneg (by rw [pow_two]))
    have endpoint_one := dual_endpoint K A hw hv (n := 1) Nat.one_pos
    change normalizedVariance K r 1 =
      K.varianceRate w + 2 * (pairing K w (power K 1 q) - pairing K w q) / (↑(1 : ℕ) : ℝ)
      at endpoint_one
    rw [first, corr 0] at endpoint_one
    norm_num [power] at endpoint_one
    have endpoint := dual_endpoint K A hw hv hn
    change normalizedVariance K r (j + 1) =
      K.varianceRate w + 2 * (pairing K w (power K (j + 1) q) - pairing K w q) /
        (↑(j + 1 : ℕ) : ℝ) at endpoint
    rw [corr j] at endpoint
    have j_pos : (0 : ℝ) < ↑(j + 1 : ℕ) := by positivity
    have j_ge : (1 : ℝ) ≤ ↑(j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    have bounded :
        normalizedVariance K r (j + 1) ≤
          K.varianceRate w + 2 * (pairing K q q - pairing K w q) / (↑(j + 1 : ℕ) : ℝ) := by
      rw [endpoint]
      gcongr
    by_cases sign : 0 ≤ 2 * (pairing K q q - pairing K w q)
    · have bound := div_le_self sign j_ge
      have le_first : normalizedVariance K r (j + 1) ≤ covariance K r 0 := by
        linarith only [bounded, bound, endpoint_one]
      exact le_first.trans ((le_max_left _ _).trans h)
    · have bound := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) j_pos.le
      have le_rate : normalizedVariance K r (j + 1) ≤ K.varianceRate w := by
        linarith only [bounded, bound]
      exact le_rate.trans ((le_max_right _ _).trans h)

/-- A memory bound for the whole residual plugs into finite transfer
without choosing a new trajectory law. -/
theorem transfer_of_budget (f u : S → ℝ) (centered : K.average f = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (budget : ∀ n, 0 < n →
      normalizedVariance K (fun i => f i - u i + K.rowMean i u) n ≤ L ^ 2)
    {n : ℕ} (hn : 0 < n) :
    |Real.sqrt (normalizedVariance K f n) - Real.sqrt (K.varianceRate u)| ≤
      L + 2 * ResidualTransfer.potentialRadius K u / Real.sqrt n := by
  let r (i : S) := f i - u i + K.rowMean i u
  have hmean : K.average r = 0 := by
    simpa only [r, id_eq, Function.comp_id] using
      (K.average_liftedPotentialResidual (label := id) f u).trans centered
  apply ResidualTransfer.stationary_prefix_transfer K f u centered hn hL
  rw [← ResidualTransfer.readoutVariance_eq_secondMoment K r hmean n]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (budget n hn)).trans_eq (mul_comm _ _)

end Navier.ObservationCertificates.ResidualMemory
