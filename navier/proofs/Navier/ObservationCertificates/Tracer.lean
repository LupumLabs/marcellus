import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A cyclic binary register records the next `k + 1` signed tracer moves. A
rotation preserves or negates the outgoing bit when it re-enters the register.
`r` is the difference between the probabilities of these two rotations. -/

namespace Navier.ObservationCertificates.Tracer

open Filter Finset
open scoped Topology

abbrev State (k : ℕ) := Fin (k + 1) → Bool

/-- The two equally likely encodings of a signed unit move. -/
def sign (b : Bool) : ℚ := if b then 1 else -1

@[simp] theorem sign_not (b : Bool) : sign (!b) = - sign b := by cases b <;> rfl
@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

private theorem sign_eq_iff (a b : Bool) : sign a = sign b ↔ a = b := by
  cases a <;> cases b <;> norm_num [sign]

/-- After rotation, the old first bit is either copied or negated. -/
def rotate {k : ℕ} (flip : Bool) (s : State k) : State k :=
  Fin.snoc (Fin.tail s) (if flip then !(s 0) else s 0)

def unrotate {k : ℕ} (flip : Bool) (s : State k) : State k :=
  Fin.cons (if flip then !(s (Fin.last k)) else s (Fin.last k)) (Fin.init s)

def rotation {k : ℕ} (flip : Bool) : State k ≃ State k where
  toFun := rotate flip
  invFun := unrotate flip
  left_inv s := by cases flip <;> simp [rotate, unrotate, Fin.cons_self_tail]
  right_inv s := by cases flip <;> simp [rotate, unrotate, Fin.snoc_init_self]

def transition {k : ℕ} (r : ℚ) (g : State k → ℚ) (s : State k) : ℚ :=
  (1 + r) / 2 * g (rotate false s) + (1 - r) / 2 * g (rotate true s)

/-- The rational weights are genuine probabilities for |r| ≤ 1. -/
theorem probabilities (r : ℚ) (hlo : -1 ≤ r) (hhi : r ≤ 1) :
    0 ≤ (1 + r) / 2 ∧ 0 ≤ (1 - r) / 2 ∧ (1 + r) / 2 + (1 - r) / 2 = 1 := by
  constructor <;> [linarith; constructor <;> linarith]

def mean {k : ℕ} (g : State k → ℚ) : ℚ := (∑ s, g s) / Fintype.card (State k)

theorem stationary {k : ℕ} (r : ℚ) (g : State k → ℚ) :
    mean (transition r g) = mean g := by
  have perm (flip : Bool) : ∑ s, g (rotate flip s) = ∑ s, g s :=
    (rotation flip).sum_comp g
  unfold mean transition
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, perm false, perm true]
  ring

def bit {k : ℕ} (i : Fin (k + 1)) (s : State k) : ℚ := sign (s i)

private theorem signed_word_eq_iff {k : ℕ} (u w : State k) :
    (fun i => bit i u) = (fun i => bit i w) ↔ u = w := by
  constructor
  · intro h
    funext i
    exact (sign_eq_iff _ _).mp (congrFun h i)
  · rintro rfl
    rfl

theorem shift {k : ℕ} (r : ℚ) (i : Fin k) :
    transition r (bit i.castSucc) = bit i.succ := by
  funext s
  simp [transition, bit, rotate, Fin.tail]
  ring

theorem feedback {k : ℕ} (r : ℚ) :
    transition r (bit (Fin.last k)) = fun s : State k => r * bit 0 s := by
  funext s
  simp [transition, bit, rotate]
  ring

/-- A whole published window simply exposes the initial register, independently
of the choices made as it rotates. -/
theorem next_window {k : ℕ} (path : ℕ → State k) (flips : ℕ → Bool)
    (step : ∀ t, path (t + 1) = rotate (flips t) (path t))
    (t : ℕ) (i : Fin (k + 1)) : path (t + i.val) 0 = path t i := by
  induction i using Fin.induction generalizing t with
  | zero => simp
  | succ i ih =>
    have h := ih (t + 1)
    rw [step] at h
    simpa [rotate, Fin.tail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem next_bit {k : ℕ} (r : ℚ) (i : Fin (k + 1)) :
    (transition r)^[i.val] (bit (0 : Fin (k + 1))) = bit i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change (transition r)^[i.val + 1] _ = _
    change (transition r)^[i.val] (bit (0 : Fin (k + 1))) = _ at ih
    rw [Function.iterate_succ_apply', ih, shift]

theorem whole_cycle {k : ℕ} (r : ℚ) :
    (transition r)^[k + 1] (bit (0 : Fin (k + 1))) = fun s => r * bit 0 s := by
  rw [Function.iterate_succ_apply']
  change transition r ((transition r)^[((Fin.last k).val)] (bit 0)) = _
  rw [next_bit, feedback]

theorem transition_scale {k : ℕ} (r c : ℚ) (g : State k → ℚ) :
    transition r (fun s => c * g s) = fun s => c * transition r g s := by
  funext s
  unfold transition
  ring

theorem iterate_scale {k : ℕ} (r c : ℚ) (g : State k → ℚ) (n : ℕ) :
    (transition r)^[n] (fun s => c * g s) = fun s => c * ((transition r)^[n] g) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, transition_scale]

theorem blocks {k : ℕ} (r : ℚ) (q : ℕ) (i : Fin (k + 1)) :
    (transition r)^[q * (k + 1) + i.val] (bit (0 : Fin (k + 1))) =
      fun s => r ^ q * bit i s := by
  induction q with
  | zero => simpa using next_bit r i
  | succ q ih =>
    rw [show (q + 1) * (k + 1) + i.val = (q * (k + 1) + i.val) + (k + 1) by ring]
    rw [Function.iterate_add_apply, whole_cycle, iterate_scale, ih]
    funext s
    simp [pow_succ, mul_comm, mul_assoc]

/-- Flip one coordinate to pair words of opposite sign in the uniform sum. -/
def toggle {k : ℕ} (i : Fin (k + 1)) : State k ≃ State k where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

theorem perm_mean {k : ℕ} (e : State k ≃ State k) (g : State k → ℚ) :
    mean (fun s => g (e s)) = mean g := by
  unfold mean
  rw [e.sum_comp g]

theorem mean_add {k : ℕ} (g f : State k → ℚ) :
    mean (fun s => g s + f s) = mean g + mean f := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_scale {k : ℕ} (c : ℚ) (g : State k → ℚ) :
    mean (fun s => c * g s) = c * mean g := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

@[simp] theorem mean_const {k : ℕ} (c : ℚ) : mean (fun _ : State k => c) = c := by
  simp [mean]

theorem fair {k : ℕ} (i : Fin (k + 1)) : mean (bit i) = 0 := by
  have h := perm_mean (toggle i) (bit i)
  have he : (fun s => bit i (toggle i s)) = fun s => (-1) * bit i s := by
    funext s
    simp [bit, toggle]
  rw [he, mean_scale] at h
  linarith

theorem orthogonal {k : ℕ} (i j : Fin (k + 1)) :
    mean (fun s => bit i s * bit j s) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst j
    simp [bit]
  · have hperm := perm_mean (toggle i) (fun s => bit i s * bit j s)
    have he : (fun s => bit i (toggle i s) * bit j (toggle i s)) =
        fun s => (-1) * (bit i s * bit j s) := by
      funext s
      simp [bit, toggle, h]
    rw [he, mean_scale] at hperm
    linarith

/-- Covariance at lag n in the stationary register chain. -/
def covariance (k : ℕ) (r : ℚ) (n : ℕ) : ℚ :=
  mean (fun s : State k => bit 0 s * ((transition r)^[n] (bit 0)) s)

theorem covariance_blocks {k : ℕ} (r : ℚ) (q : ℕ) (i : Fin (k + 1)) :
    covariance k r (q * (k + 1) + i.val) = if i = 0 then r ^ q else 0 := by
  unfold covariance
  rw [blocks]
  simp only [mul_left_comm (bit 0 _) (r ^ q), mean_scale, orthogonal]
  split_ifs <;> simp

theorem covariance_closed (k : ℕ) (r : ℚ) (n : ℕ) :
    covariance k r n = if n % (k + 1) = 0 then r ^ (n / (k + 1)) else 0 := by
  let i : Fin (k + 1) := ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have h := covariance_blocks r (n / (k + 1)) i
  have hn : n / (k + 1) * (k + 1) + i.val = n := by
    simpa [i, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n (k + 1))
  rw [hn] at h
  have hi : i = 0 ↔ n % (k + 1) = 0 := Fin.ext_iff
  simpa only [hi] using h

theorem first_omitted_lag (k : ℕ) (r : ℚ) : covariance k r (k + 1) = r := by
  simpa using covariance_blocks r 1 (0 : Fin (k + 1))

/-- Enumerate complete Markov paths, accumulate each emitted signed move and
apply the payoff at the stated horizon. -/
def pathPay {k : ℕ} (r : ℚ) (pay : ℚ → ℚ) : ℕ → ℚ → State k → ℚ
  | 0, a, _ => pay a
  | n + 1, a, s => transition r (pathPay r pay n (a + bit 0 s)) s

def first {k : ℕ} (r : ℚ) : ℕ → State k → ℚ
  | 0, _ => 0
  | n + 1, s => bit 0 s + transition r (first r n) s

def second {k : ℕ} (r : ℚ) : ℕ → State k → ℚ
  | 0, _ => 0
  | n + 1, s => bit 0 s * bit 0 s + 2 * (bit 0 s * transition r (first r n) s) +
      transition r (second r n) s

theorem path_moments {k : ℕ} (r : ℚ) (n : ℕ) (a : ℚ) (s : State k) :
    pathPay r id n a s = a + first r n s ∧
    pathPay r (fun z => z * z) n a s = a*a + 2*a*first r n s + second r n s := by
  induction n generalizing a s with
  | zero => simp [pathPay, first, second]
  | succ n ih =>
    constructor <;>
      simp only [pathPay, first, second, transition, fun b y => (ih b y).1,
        fun b y => (ih b y).2] <;> ring

theorem transition_sum {k : ℕ} (r : ℚ) (I : Finset ℕ) (g : ℕ → State k → ℚ)
    (s : State k) : transition r (fun y => ∑ i ∈ I, g i y) s =
      ∑ i ∈ I, transition r (g i) s := by
  simp [transition, Finset.mul_sum, Finset.sum_add_distrib]

theorem mean_sum {k : ℕ} (I : Finset ℕ) (g : ℕ → State k → ℚ) :
    mean (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, mean (g i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem first_series {k : ℕ} (r : ℚ) (n : ℕ) :
    first (k := k) r n = fun s => ∑ j ∈ range n, ((transition r)^[j] (bit 0)) s := by
  induction n with
  | zero => funext s; simp [first]
  | succ n ih =>
    funext s
    simp only [first, ih, transition_sum, Finset.sum_range_succ', Function.iterate_succ_apply',
      Function.iterate_zero_apply, add_comm]

theorem first_centered {k : ℕ} (r : ℚ) (n : ℕ) : mean (first (k := k) r n) = 0 := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    change mean (fun s => bit 0 s + transition r (first r n) s) = 0
    rw [mean_add, stationary, fair, ih, zero_add]

theorem cross {k : ℕ} (r : ℚ) (n : ℕ) :
    mean (fun s : State k => bit 0 s * transition r (first r n) s) =
      ∑ j ∈ range n, covariance k r (j+1) := by
  rw [first_series]
  simp only [transition_sum, Finset.mul_sum, mean_sum, covariance, Function.iterate_succ_apply']

theorem second_step {k : ℕ} (r : ℚ) (n : ℕ) :
    mean (second (k := k) r (n+1)) = 1 + 2 * (∑ j ∈ range n, covariance k r (j+1)) +
      mean (second (k := k) r n) := by
  change mean (fun s : State k => (bit 0 s * bit 0 s +
    2 * (bit 0 s * transition r (first r n) s)) + transition r (second r n) s) = _
  rw [mean_add, mean_add, mean_scale, stationary, orthogonal, cross]
  simp

private theorem triangular_step (C : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), ((n+1 : ℕ) - 1 - j : ℚ) * C (j+1)) =
      (∑ j ∈ range n, ((n : ℚ) - 1 - j) * C (j+1)) + ∑ j ∈ range n, C (j+1) := by
  rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_self, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem second_from_covariances (k : ℕ) (r : ℚ) (n : ℕ) :
    mean (second (k := k) r n) = n + 2 *
      ∑ j ∈ range n, ((n : ℚ) - 1 - j) * covariance k r (j+1) := by
  induction n with
  | zero => simp [second]
  | succ n ih =>
    rw [second_step, ih, triangular_step]
    push_cast
    ring

/-- The variance of the accumulated signed displacement from a uniform register. -/
def variance (k : ℕ) (r : ℚ) (n : ℕ) : ℚ :=
  mean (pathPay (k := k) r (fun z => z * z) n 0) -
    (mean (pathPay (k := k) r id n 0)) ^ 2

@[simp] theorem variance_zero (k : ℕ) (r : ℚ) : variance k r 0 = 0 := by
  simp [variance, pathPay]

theorem variance_from_covariances (k : ℕ) (r : ℚ) (n : ℕ) :
    variance k r n = n + 2 *
      ∑ j ∈ range n, ((n : ℚ) - 1 - j) * covariance k r (j + 1) := by
  have h₁ : pathPay (k := k) r id n 0 = first r n := by
    funext s
    simpa using (path_moments r n 0 s).1
  have h₂ : pathPay (k := k) r (fun z => z * z) n 0 = second r n := by
    funext s
    simpa using (path_moments r n 0 s).2
  rw [variance, h₁, h₂, first_centered, second_from_covariances]
  simp

/-- The variance computed by enumerating every path equals a finite rational sum. -/
theorem lifted_variance (k : ℕ) (r : ℚ) (n : ℕ) :
    mean (pathPay (k := k) r (fun z => z * z) n 0) -
      (mean (pathPay (k := k) r id n 0)) ^ 2 =
      n + 2 * ∑ j ∈ range n, ((n : ℚ) - 1 - j) *
        (if (j + 1) % (k + 1) = 0 then r ^ ((j + 1) / (k + 1)) else 0) := by
  change variance k r n = _
  simp only [variance_from_covariances, covariance_closed]

/-- The ring records the current cell. The payoff in `pathPay` retains the
signed sum before reducing positions modulo the ring size. -/
def stride {k : ℕ} (m : ℕ) (s : State k) : ZMod m := if s 0 then 1 else -1

def ringRotation {k : ℕ} (m : ℕ) (flip : Bool) : ZMod m × State k ≃ ZMod m × State k where
  toFun z := (z.1 + stride m z.2, rotation flip z.2)
  invFun z := (z.1 - stride m ((rotation flip).symm z.2), (rotation flip).symm z.2)
  left_inv := by rintro ⟨x, s⟩; simp
  right_inv := by rintro ⟨x, s⟩; simp

def ringMean {k m : ℕ} [NeZero m] (g : ZMod m × State k → ℚ) : ℚ :=
  (∑ z, g z) / Fintype.card (ZMod m × State k)

/-- Expectation after one ring update. -/
def ringTransition {k m : ℕ} (r : ℚ) (g : ZMod m × State k → ℚ)
    (z : ZMod m × State k) : ℚ :=
  (1 + r) / 2 * g (ringRotation m false z) + (1 - r) / 2 * g (ringRotation m true z)

theorem ring_stationary {k m : ℕ} [NeZero m] (r : ℚ) (g : ZMod m × State k → ℚ) :
    ringMean (ringTransition r g) = ringMean g := by
  unfold ringMean ringTransition
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (ringRotation m false).sum_comp g, (ringRotation m true).sum_comp g]
  ring

private theorem ring_stationary_iterate {k m : ℕ} [NeZero m] (r : ℚ)
    (g : ZMod m × State k → ℚ) (t : ℕ) :
    ringMean ((ringTransition r)^[t] g) = ringMean g := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ring_stationary, ih]

theorem point_mass {k m : ℕ} [NeZero m] (x : ZMod m) (w : State k) :
    ringMean (fun z => if z = (x,w) then 1 else 0) = 1 / ((m : ℚ) * 2^(k+1)) := by
  simp [ringMean, Fintype.card_prod, ZMod.card, State]

theorem cell_resolved_window {m k : ℕ} (path : ℕ → ZMod m × State k) (flips : ℕ → Bool)
    (step : ∀ t, path (t+1) = ringRotation m (flips t) (path t)) (t : ℕ) :
    ((path t).1, fun i : Fin (k+1) => (path (t+i.val)).2 0) = path t := by
  have hs (j : ℕ) : (path (j+1)).2 = rotate (flips j) (path j).2 :=
    congrArg Prod.snd (step j)
  have hw := next_window (fun n => (path n).2) flips hs t
  exact Prod.ext rfl (funext hw)

/-- The signed word exposed along a ring path is the signed initial register. -/
theorem cell_resolved_signed_window {m k : ℕ} (path : ℕ → ZMod m × State k)
    (flips : ℕ → Bool)
    (step : ∀ t, path (t + 1) = ringRotation m (flips t) (path t)) (t : ℕ) :
    ((path t).1, fun i : Fin (k + 1) => bit 0 (path (t + i.val)).2) =
      ((path t).1, fun i : Fin (k + 1) => bit i (path t).2) :=
  congrArg (fun z : ZMod m × State k => (z.1, fun i => bit i z.2))
    (cell_resolved_window path flips step t)

/-- Probability of observing cell `x` and the signed word encoded by `w` at time `t`
under a uniform initial ring state. The pathwise window identity reduces this event
to equality of the cell and register at that time. -/
def observationMass {k m : ℕ} [NeZero m] (r : ℚ) (t : ℕ)
    (x : ZMod m) (w : State k) : ℚ :=
  ringMean ((ringTransition r)^[t] (fun z =>
    if (z.1, fun i => bit i z.2) = (x, fun i => bit i w) then 1 else 0))

theorem observation_mass_uniform {k m : ℕ} [NeZero m] (r : ℚ)
    (t : ℕ) (x : ZMod m) (w : State k) :
    observationMass r t x w = 1 / ((m : ℚ) * 2 ^ (k + 1)) := by
  have event (z : ZMod m × State k) :
      (z.1, fun i => bit i z.2) = (x, fun i => bit i w) ↔ z = (x, w) := by
    rw [Prod.ext_iff, Prod.ext_iff, signed_word_eq_iff]
  unfold observationMass
  simp only [event]
  rw [ring_stationary_iterate, point_mass]

/-- Enumerate the ring paths with an accumulator for the signed lift. -/
def ringPathPay {k m : ℕ} (r : ℚ) (pay : ℚ → ℚ) :
    ℕ → ℚ → ZMod m × State k → ℚ
  | 0, a, _ => pay a
  | n + 1, a, z => ringTransition r (ringPathPay r pay n (a + bit 0 z.2)) z

theorem ring_path_pay_eq {k m : ℕ} (r : ℚ) (pay : ℚ → ℚ)
    (n : ℕ) (a : ℚ) (z : ZMod m × State k) :
    ringPathPay r pay n a z = pathPay r pay n a z.2 := by
  induction n generalizing a z with
  | zero => rfl
  | succ n ih => simp only [ringPathPay, pathPay, ringTransition, transition, ih,
      ringRotation, rotation, Equiv.coe_fn_mk]

private theorem ring_mean_of_register {k m : ℕ} [NeZero m] (g : State k → ℚ) :
    ringMean (fun z : ZMod m × State k => g z.2) = mean g := by
  simp only [ringMean, mean, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ZMod.card]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

/-- The lifted displacement along the stationary ring paths has variance `variance k r n`. -/
theorem ring_lifted_variance {k m : ℕ} [NeZero m] (r : ℚ) (n : ℕ) :
    ringMean (fun z : ZMod m × State k => ringPathPay r (fun y => y * y) n 0 z) -
      (ringMean (fun z : ZMod m × State k => ringPathPay r id n 0 z)) ^ 2 =
      variance k r n := by
  simp only [ring_path_pay_eq, ring_mean_of_register, variance]

/-- Including lag zero in the block sum and doubling counts the diagonal twice. The
subtraction of `n` leaves its single contribution to the variance. -/
private theorem variance_eq_block_sum (k : ℕ) (r : ℚ) (n : ℕ) :
    (variance k r n : ℝ) =
      2 * (∑' j : ℕ, max 0 ((n : ℝ) - (j : ℝ) * (k + 1)) * (r : ℝ) ^ j) - n := by
  let term (h : ℕ) : ℝ := max 0 ((n : ℝ) - h) * (covariance k r h : ℝ)
  have hzero (h : ℕ) (hh : h ∉ range (n + 1)) : term h = 0 := by
    simp only [mem_range, not_lt] at hh
    have hn : (n : ℝ) ≤ h := by exact_mod_cast (show n ≤ h by omega)
    simp [term, max_eq_left (sub_nonpos.mpr hn)]
  have hsum : (∑' h, term h) = (n : ℝ) +
      ∑ j ∈ range n, ((n : ℝ) - 1 - j) * (covariance k r (j + 1) : ℝ) := by
    have hz : term 0 = (n : ℝ) := by
      simp [term, covariance_closed]
    rw [tsum_eq_sum hzero, Finset.sum_range_succ', hz, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.mp hj
    dsimp only [term]
    rw [max_eq_right (sub_nonneg.mpr hjn)]
    push_cast
    ring
  have hsupport : Function.support term ⊆ Set.range (fun j : ℕ => j * (k + 1)) := by
    intro h hh
    have hmod : h % (k + 1) = 0 := by
      by_contra hne
      exact hh (by simp [term, covariance_closed, hne])
    exact ⟨h / (k + 1), by
      simpa [hmod, Nat.mul_comm] using Nat.mod_add_div h (k + 1)⟩
  have hinjective : Function.Injective (fun j : ℕ => j * (k + 1)) :=
    fun _ _ hj => Nat.mul_right_cancel (Nat.succ_pos _) hj
  have hterm (j : ℕ) :
      term (j * (k + 1)) = max 0 ((n : ℝ) - (j : ℝ) * (k + 1)) * (r : ℝ) ^ j := by
    have hcov : covariance k r (j * (k + 1)) = r ^ j :=
      by simpa using covariance_blocks r j (0 : Fin (k + 1))
    simp [term, hcov, Nat.cast_mul, Nat.cast_add]
  have hvar : (variance k r n : ℝ) = (n : ℝ) + 2 *
      ∑ j ∈ range n, ((n : ℝ) - 1 - j) * (covariance k r (j + 1) : ℝ) := by
    rw [variance_from_covariances]
    push_cast
    rfl
  calc
    _ = 2 * (∑' h, term h) - n := by rw [hvar, hsum]; ring
    _ = _ := by rw [← hinjective.tsum_eq hsupport]; simp_rw [hterm]

/-- For positive `n`, the variance of the signed displacement per step in ℝ. -/
noncomputable def normalizedVariance (k : ℕ) (r : ℚ) (n : ℕ) : ℝ :=
  (variance k r n : ℝ) / n

private theorem variance_error (k : ℕ) (r : ℚ) (hr : |(r : ℝ)| < 1) (n : ℕ) :
    |(variance k r n : ℝ) - n * ((1 + (r : ℝ)) / (1 - (r : ℝ)))| ≤
      2 * ((k : ℝ) + 1) * |(r : ℝ)| / (1 - |(r : ℝ)|) ^ 2 := by
  let weight (j : ℕ) := max 0 ((n : ℝ) - (j : ℝ) * (k + 1))
  have hweight_le (j : ℕ) : weight j ≤ (n : ℝ) :=
    max_le (Nat.cast_nonneg n) (sub_le_self _ (by positivity))
  have hgeo := summable_geometric_of_abs_lt_one hr
  have hgeo_abs : Summable (fun j : ℕ => |(r : ℝ)| ^ j) :=
    summable_geometric_of_abs_lt_one (by simpa only [abs_abs] using hr)
  have hw : Summable (fun j : ℕ => weight j * (r : ℝ) ^ j) := by
    apply (hgeo_abs.mul_left (n : ℝ)).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _), abs_pow]
    exact mul_le_mul_of_nonneg_right (hweight_le j) (pow_nonneg (abs_nonneg _) _)
  have hden : (1 - (r : ℝ)) ≠ 0 := ne_of_gt (sub_pos.mpr (abs_lt.mp hr).2)
  have hrate : (1 + (r : ℝ)) / (1 - (r : ℝ)) = 2 * (∑' j : ℕ, (r : ℝ) ^ j) - 1 := by
    rw [tsum_geometric_of_abs_lt_one hr]
    field_simp
    ring
  have hsub :
      (∑' j : ℕ, (weight j - (n : ℝ)) * (r : ℝ) ^ j) =
        (∑' j : ℕ, weight j * (r : ℝ) ^ j) - n * (∑' j : ℕ, (r : ℝ) ^ j) := by
    simp_rw [sub_mul]
    rw [hw.tsum_sub (hgeo.mul_left (n : ℝ)), hgeo.tsum_mul_left]
  have heq : (variance k r n : ℝ) - n * ((1 + (r : ℝ)) / (1 - (r : ℝ))) =
      2 * (∑' j : ℕ, (weight j - (n : ℝ)) * (r : ℝ) ^ j) := by
    rw [hrate, variance_eq_block_sum, hsub]
    dsimp [weight]
    ring
  have habs : ‖|(r : ℝ)|‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have hmoment := (hasSum_coe_mul_geometric_of_norm_lt_one habs).mul_left ((k : ℝ) + 1)
  have hbound (j : ℕ) :
      ‖(weight j - (n : ℝ)) * (r : ℝ) ^ j‖ ≤ ((k : ℝ) + 1) * ((j : ℝ) * |(r : ℝ)| ^ j) := by
    have herr : |weight j - (n : ℝ)| ≤ (j : ℝ) * (k + 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hweight_le j)), neg_sub]
      linarith [le_max_right 0 ((n : ℝ) - (j : ℝ) * (k + 1))]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ ((j : ℝ) * (k + 1)) * |(r : ℝ)| ^ j :=
        mul_le_mul_of_nonneg_right herr (pow_nonneg (abs_nonneg _) _)
      _ = _ := by ring
  have htotal : |∑' j : ℕ, (weight j - (n : ℝ)) * (r : ℝ) ^ j| ≤
      ((k : ℝ) + 1) * (|(r : ℝ)| / (1 - |(r : ℝ)|) ^ 2) := by
    simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hmoment hbound
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (((k : ℝ) + 1) * (|(r : ℝ)| / (1 - |(r : ℝ)|) ^ 2)) :=
      mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = _ := by ring

/-- The finite-horizon error is controlled by the first absolute covariance moment. -/
theorem normalized_variance_error (k : ℕ) (r : ℚ) (hr : |(r : ℝ)| < 1)
    {n : ℕ} (hn : 0 < n) :
    |normalizedVariance k r n - (1 + (r : ℝ)) / (1 - (r : ℝ))| ≤
      (2 * ((k : ℝ) + 1) * |(r : ℝ)| / (1 - |(r : ℝ)|) ^ 2) / n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [normalizedVariance, div_sub' (ne_of_gt hpos), abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (variance_error k r hr n) hpos.le

/-- The signed lifted variance per step converges for every bias strictly between `-1` and `1`. -/
theorem tendsto_normalized_variance (k : ℕ) (r : ℚ) (hlo : -1 < r) (hhi : r < 1) :
    Tendsto (normalizedVariance k r) atTop (𝓝 ((1 + (r : ℝ)) / (1 - (r : ℝ)))) := by
  have hr : |(r : ℝ)| < 1 := abs_lt.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat
      (2 * ((k : ℝ) + 1) * |(r : ℝ)| / (1 - |(r : ℝ)|) ^ 2))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [Real.dist_eq] using normalized_variance_error k r hr hn

theorem limiting_variance_rate_pos (r : ℚ) (hlo : -1 < r) (hhi : r < 1) :
    0 < (1 + (r : ℝ)) / (1 - (r : ℝ)) := by
  have hlo' : (-1 : ℝ) < r := by exact_mod_cast hlo
  have hhi' : (r : ℝ) < 1 := by exact_mod_cast hhi
  exact div_pos (by linarith) (sub_pos.mpr hhi')

/-- Each positive rational rate is realized by a ring tracer with the same
cell-resolved observation law at every start time. -/
theorem exists_tracer_with_variance_rate (k m : ℕ) [NeZero m] (d : ℚ) (hd : 0 < d) :
    ∃ r : ℚ, -1 < r ∧ r < 1 ∧
      (∀ (t : ℕ) (x : ZMod m) (w : State k),
        observationMass r t x w = 1 / ((m : ℚ) * 2 ^ (k + 1))) ∧
      Tendsto (normalizedVariance k r) atTop (𝓝 (d : ℝ)) := by
  let r : ℚ := (d - 1) / (d + 1)
  have hden : 0 < d + 1 := by linarith
  have hlo : -1 < r := (lt_div_iff₀ hden).mpr (by linarith)
  have hhi : r < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hrate : (1 + r) / (1 - r) = d := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hhi))).mpr
    dsimp [r]
    field_simp
    ring
  have hrate_real : (1 + (r : ℝ)) / (1 - (r : ℝ)) = (d : ℝ) := by exact_mod_cast hrate
  exact ⟨r, hlo, hhi, observation_mass_uniform r,
    hrate_real ▸ tendsto_normalized_variance k r hlo hhi⟩

end Navier.ObservationCertificates.Tracer
