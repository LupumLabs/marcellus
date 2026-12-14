import Navier.Semantics.FreeSurfaceEvolutionResolvent

/-! Finite implicit histories with unrestricted initial physical energy data. -/

namespace Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory

open FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceEvolutionResolvent
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def state (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) : (k : ℕ) → k ≤ n → X p
  | 0, _ => initial
  | k + 1, bound =>
    stateStep p (h ⟨k, Nat.lt_of_succ_le bound⟩).1 (h ⟨k, Nat.lt_of_succ_le bound⟩).2
      (state p h f initial k (Nat.le_of_succ_le bound)) (f ⟨k, Nat.lt_of_succ_le bound⟩)

def formState (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) : W p :=
  resolvent p (h i).1 (h i).2 (state p h f initial i i.isLt.le) (f i)

theorem state_zero (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) :
    state p h f initial 0 (Nat.zero_le n) = initial := rfl

theorem state_succ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) :
    state p h f initial (i + 1) (Nat.succ_le_of_lt i.isLt) = stateInclusion p (formState p h f initial i) := rfl

theorem formState_spec (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) :
    (h i).1⁻¹ • formPivot p (formState p h f initial i) + coupledForm p (formState p h f initial i) =
      (h i).1⁻¹ • pivot p (state p h f initial i i.isLt.le) + momentumInsert p (f i) :=
  resolvent_spec p (h i).1 (h i).2 _ _

def increment (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) : X p :=
  stateInclusion p (formState p h f initial i) - state p h f initial i i.isLt.le

def dualDerivative (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) : StrongDual ℝ (W p) :=
  (h i).1⁻¹ • pivot p (increment p h f initial i)

theorem dualDerivative_balance (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) :
    dualDerivative p h f initial i = momentumInsert p (f i) - coupledForm p (formState p h f initial i) := by
  have equation := formState_spec p h f initial i
  change (h i).1⁻¹ • pivot p (stateInclusion p (formState p h f initial i)) + _ = _ at equation
  unfold dualDerivative increment
  rw [map_sub, smul_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact equation.trans (add_comm _ _)

theorem dualDerivative_state_difference (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n) :
    dualDerivative p h f initial i = (h i).1⁻¹ •
      (pivot p (state p h f initial (i + 1) (Nat.succ_le_of_lt i.isLt)) -
        pivot p (state p h f initial i i.isLt.le)) := by
  rw [state_succ]
  simp only [dualDerivative, increment, map_sub]

private def prefixSum {n : ℕ} (a : Fin n → ℝ) (m : ℕ) (bound : m ≤ n) : ℝ :=
  ∑ i : Fin m, a (i.castLE bound)

@[simp] private theorem prefixSum_zero {n : ℕ} (a : Fin n → ℝ) :
    prefixSum a 0 (Nat.zero_le n) = 0 := by simp [prefixSum]

private theorem prefixSum_succ {n : ℕ} (a : Fin n → ℝ) (m : ℕ) (bound : m + 1 ≤ n) :
    prefixSum a (m + 1) bound = prefixSum a m (Nat.le_of_succ_le bound) + a ⟨m, Nat.lt_of_succ_le bound⟩ := by
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem prefixSum_nonneg {n : ℕ} (a : Fin n → ℝ) (m : ℕ) (bound : m ≤ n)
    (nonnegative : ∀ i, 0 ≤ a i) : 0 ≤ prefixSum a m bound :=
  Finset.sum_nonneg fun i _ => nonnegative (i.castLE bound)

private theorem prefixSum_mono {n : ℕ} (a : Fin n → ℝ) (m k : ℕ) (hm : m ≤ n) (hk : k ≤ n)
    (order : k ≤ m) (nonnegative : ∀ i, 0 ≤ a i) : prefixSum a k hk ≤ prefixSum a m hm := by
  induction m with
  | zero =>
    have same : k = 0 := by omega
    subst k
    exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le order with same | smaller
    · subst k
      exact le_rfl
    · rw [prefixSum_succ]
      exact (ih (Nat.le_of_succ_le hm) (by omega)).trans
        (le_add_of_nonneg_right (nonnegative _))

def elapsed {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1) m bound

def loadEnergy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1 * ‖f i‖ ^ 2) m bound

def incrementEnergy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => ‖increment p h f initial i‖ ^ 2) m bound

def velocityEnergy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1 * ‖formVelocity p (formState p h f initial i)‖ ^ 2) m bound

def formEnergy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1 * ‖formState p h f initial i‖ ^ 2) m bound

def dualEnergy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1 * ‖dualDerivative p h f initial i‖ ^ 2) m bound

def work (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) : ℝ :=
  prefixSum (fun i => (h i).1 * f i (formVelocity p (formState p h f initial i))) m bound

theorem candidate_unique (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p)
    (candidate : (k : ℕ) → k ≤ n → X p) (forms : Fin n → W p)
    (atZero : candidate 0 (Nat.zero_le n) = initial)
    (equations : ∀ i : Fin n, resolventForm p (h i).1 (forms i) =
      resolventLoad p (h i).1 (candidate i i.isLt.le) (f i))
    (updates : ∀ i : Fin n, candidate (i + 1) (Nat.succ_le_of_lt i.isLt) = stateInclusion p (forms i)) :
    (∀ k bound, candidate k bound = state p h f initial k bound) ∧
      (∀ i, forms i = formState p h f initial i) := by
  have states : ∀ k bound, candidate k bound = state p h f initial k bound := by
    intro k
    induction k with
    | zero => exact fun _ => atZero
    | succ k ih =>
      intro bound
      let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
      have equation := equations i
      rw [ih i.isLt.le] at equation
      have unique := resolvent_unique p (h i).1 (h i).2 _ _ (forms i) equation
      change candidate (i + 1) _ = stateInclusion p (formState p h f initial i)
      rw [updates i, unique]
      rfl
  refine ⟨states, fun i => ?_⟩
  have equation := equations i
  rw [states i i.isLt.le] at equation
  exact resolvent_unique p (h i).1 (h i).2 _ _ (forms i) equation

theorem energy_identity (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound‖ ^ 2 - ‖initial‖ ^ 2 + incrementEnergy p h f initial m bound +
      2 * velocityEnergy p h f initial m bound = 2 * work p h f initial m bound := by
  induction m with
  | zero => simp [state, incrementEnergy, velocityEnergy, work, prefixSum_zero]
  | succ m ih =>
    have previous := ih (Nat.le_of_succ_le bound)
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    have step := discrete_energy_identity p (h i).2 (state p h f initial m (Nat.le_of_succ_le bound))
      (f i) (formState p h f initial i) (formState_spec p h f initial i)
    change ‖stateInclusion p (formState p h f initial i)‖ ^ 2 - ‖initial‖ ^ 2 + _ + _ = _
    simp only [incrementEnergy, velocityEnergy, work, prefixSum_succ] at previous ⊢
    change ‖stateInclusion p (formState p h f initial i)‖ ^ 2 - ‖initial‖ ^ 2 +
      (prefixSum (fun j => ‖increment p h f initial j‖ ^ 2) m _ + ‖increment p h f initial i‖ ^ 2) +
      2 * (prefixSum (fun j => (h j).1 * ‖formVelocity p (formState p h f initial j)‖ ^ 2) m _ +
        (h i).1 * ‖formVelocity p (formState p h f initial i)‖ ^ 2) = _
    change ‖stateInclusion p (formState p h f initial i)‖ ^ 2 - _ + ‖increment p h f initial i‖ ^ 2 + _ = _ at step
    nlinarith

theorem energy_increment_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound‖ ^ 2 + incrementEnergy p h f initial m bound ≤
      ‖initial‖ ^ 2 + loadEnergy p h f m bound / 2 := by
  induction m with
  | zero => simp [state, incrementEnergy, loadEnergy, prefixSum_zero]
  | succ m ih =>
    have previous := ih (Nat.le_of_succ_le bound)
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    have step := discrete_energy_bound p (h i).2 (state p h f initial m (Nat.le_of_succ_le bound))
      (f i) (formState p h f initial i) (formState_spec p h f initial i)
    change ‖stateInclusion p (formState p h f initial i)‖ ^ 2 + _ ≤ _
    simp only [incrementEnergy, loadEnergy, prefixSum_succ] at previous ⊢
    change ‖stateInclusion p (formState p h f initial i)‖ ^ 2 + ‖increment p h f initial i‖ ^ 2 ≤ _ at step
    nlinarith

theorem state_energy_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound‖ ^ 2 ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound / 2 := by
  have energy := energy_increment_bound p h f initial m bound
  have nonnegative : 0 ≤ incrementEnergy p h f initial m bound :=
    prefixSum_nonneg _ m bound (fun i => sq_nonneg _)
  linarith

theorem energy_dissipation_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound‖ ^ 2 + incrementEnergy p h f initial m bound +
      velocityEnergy p h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound := by
  have workBound : 2 * work p h f initial m bound ≤
      velocityEnergy p h f initial m bound + loadEnergy p h f m bound := by
    unfold work velocityEnergy loadEnergy prefixSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let i : Fin n := j.castLE bound
    let v := formVelocity p (formState p h f initial i)
    have action : f i v ≤ ‖f i‖ * ‖v‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (f i).le_opNorm v)
    have young : 2 * f i v ≤ ‖v‖ ^ 2 + ‖f i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - ‖f i‖)]
    have scaled := mul_le_mul_of_nonneg_left young (h i).2.le
    change 2 * ((h i).1 * f i v) ≤ (h i).1 * ‖v‖ ^ 2 + (h i).1 * ‖f i‖ ^ 2
    nlinarith
  have identity := energy_identity p h f initial m bound
  linarith

theorem homogeneous_energy (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (initial : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h (fun _ => 0) initial m bound‖ ^ 2 +
      incrementEnergy p h (fun _ => 0) initial m bound +
      2 * velocityEnergy p h (fun _ => 0) initial m bound = ‖initial‖ ^ 2 := by
  have identity := energy_identity p h (fun _ => 0) initial m bound
  simp only [work, prefixSum, zero_apply, mul_zero, Finset.sum_const_zero] at identity
  linarith

theorem state_sub (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n) :
    state p h (fun i => f i - g i) (initial - other) m bound =
      state p h f initial m bound - state p h g other m bound := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    change stateInclusion p (resolvent p (h i).1 (h i).2
      (state p h (fun i => f i - g i) (initial - other) m _) (f i - g i)) = _
    rw [ih (Nat.le_of_succ_le bound), resolvent_sub, map_sub]
    rfl

theorem formState_sub (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (i : Fin n) :
    formState p h (fun i => f i - g i) (initial - other) i =
      formState p h f initial i - formState p h g other i := by
  unfold formState
  rw [state_sub, resolvent_sub]

theorem increment_sub (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (i : Fin n) :
    increment p h (fun i => f i - g i) (initial - other) i =
      increment p h f initial i - increment p h g other i := by
  unfold increment
  rw [formState_sub, map_sub, state_sub]
  abel

theorem comparison_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound - state p h g other m bound‖ ^ 2 +
      (∑ i : Fin m, ‖increment p h f initial (i.castLE bound) -
        increment p h g other (i.castLE bound)‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + loadEnergy p h (fun i => f i - g i) m bound / 2 := by
  have energy := energy_increment_bound p h (fun i => f i - g i) (initial - other) m bound
  simpa only [state_sub, incrementEnergy, prefixSum, increment_sub] using energy

theorem same_load_contraction (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n) :
    ‖state p h f initial m bound - state p h f other m bound‖ ≤ ‖initial - other‖ := by
  have comparison := comparison_bound p h f f initial other m bound
  have nonnegative : 0 ≤ ∑ i : Fin m, ‖increment p h f initial (i.castLE bound) -
      increment p h f other (i.castLE bound)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [loadEnergy, prefixSum, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, Finset.sum_const_zero, zero_div, add_zero] at comparison
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((le_add_of_nonneg_right nonnegative).trans comparison)

theorem full_form_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    formEnergy p h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound +
      elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p h f m bound / 2) := by
  let cap := ‖initial‖ ^ 2 + loadEnergy p h f m bound / 2
  have sumBound : formEnergy p h f initial m bound ≤
      velocityEnergy p h f initial m bound + elapsed h m bound * cap := by
    unfold formEnergy velocityEnergy elapsed prefixSum
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let i : Fin n := j.castLE bound
    have prefixOrder : i.val + 1 ≤ m := by change j.val + 1 ≤ m; omega
    have loadOrder : loadEnergy p h f (i.val + 1) (Nat.succ_le_of_lt i.isLt) ≤
        loadEnergy p h f m bound :=
      prefixSum_mono _ m (i.val + 1) bound (Nat.succ_le_of_lt i.isLt) prefixOrder
        (fun k => mul_nonneg (h k).2.le (sq_nonneg _))
    have energy := state_energy_bound p h f initial (i.val + 1) (Nat.succ_le_of_lt i.isLt)
    rw [state_succ] at energy
    have coercive := shiftedForm_coercive p (formState p h f initial i)
    rw [shiftedForm_self] at coercive
    have pointBound : ‖formState p h f initial i‖ ^ 2 ≤
        ‖formVelocity p (formState p h f initial i)‖ ^ 2 + cap := by
      dsimp [cap]
      linarith
    have scaled := mul_le_mul_of_nonneg_left pointBound (h i).2.le
    simpa only [mul_add] using scaled
  have dissipation := energy_dissipation_bound p h f initial m bound
  have nonnegative : 0 ≤ incrementEnergy p h f initial m bound :=
    prefixSum_nonneg _ m bound (fun i => sq_nonneg _)
  dsimp [cap] at sumBound
  nlinarith [sq_nonneg ‖state p h f initial m bound‖]

theorem dual_derivative_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n) :
    dualEnergy p h f initial m bound ≤ 2 * loadEnergy p h f m bound +
      2 * ‖coupledForm p‖ ^ 2 * (‖initial‖ ^ 2 + loadEnergy p h f m bound +
        elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p h f m bound / 2)) := by
  have sumBound : dualEnergy p h f initial m bound ≤
      2 * loadEnergy p h f m bound + 2 * ‖coupledForm p‖ ^ 2 * formEnergy p h f initial m bound := by
    unfold dualEnergy loadEnergy formEnergy prefixSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let i : Fin n := j.castLE bound
    let w := formState p h f initial i
    have pointBound : ‖dualDerivative p h f initial i‖ ≤ ‖f i‖ + ‖coupledForm p‖ * ‖w‖ := by
      rw [dualDerivative_balance]
      exact (norm_sub_le _ _).trans
        (add_le_add (momentumInsert_norm_le p (f i)) ((coupledForm p).le_opNorm w))
    have square := (sq_le_sq₀ (norm_nonneg (dualDerivative p h f initial i))
      (show 0 ≤ ‖f i‖ + ‖coupledForm p‖ * ‖w‖ by positivity)).2 pointBound
    have pointSquare : ‖dualDerivative p h f initial i‖ ^ 2 ≤
        2 * ‖f i‖ ^ 2 + 2 * ‖coupledForm p‖ ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f i‖ - ‖coupledForm p‖ * ‖w‖)]
    have scaled := mul_le_mul_of_nonneg_left pointSquare (h i).2.le
    change (h i).1 * ‖dualDerivative p h f initial i‖ ^ 2 ≤
      2 * ((h i).1 * ‖f i‖ ^ 2) + 2 * ‖coupledForm p‖ ^ 2 * ((h i).1 * ‖w‖ ^ 2)
    nlinarith
  have full := full_form_bound p h f initial m bound
  have scaled := mul_le_mul_of_nonneg_left full (show 0 ≤ 2 * ‖coupledForm p‖ ^ 2 by positivity)
  linarith

end
end Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory
