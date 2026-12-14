import Max.Arithmetic.FiniteReturnLumping
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stationary finite-history cancellation for calibrated block chains -/

namespace Max.FiniteReturnLumping

open Finset
open scoped BigOperators
set_option autoImplicit false

universe u

/-- A complete record of `n` block labels. In a history the most recent block
is first, so extending an observed prefix adds exactly one head. -/
def Word (B : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => B × Word B n

instance wordFintype {B : Type*} [Fintype B] : (n : ℕ) → Fintype (Word B n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI : Fintype (Word B n) := wordFintype n
    inferInstanceAs (Fintype (B × Word B n))

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem sum_word_cons (n : ℕ) (f : Word B (n+1) → ℚ) :
    ∑ w, f w = ∑ b, ∑ w : Word B n, f (b, w) :=
  Fintype.sum_prod_type f

/-- Probability of observing a future word, in forward chronological order
after a specified hidden start. The start itself is omitted. -/
def future (P : I → I → ℚ) (block : I → B) : (n : ℕ) → I → Word B n → ℚ
  | 0, _, _ => 1
  | n + 1, i, (b, w) => ∑ j with block j = b, P i j * future P block n j w

/-- Forward hidden propagation. This is the joint mass of the preceding word
in reverse order and of ending now at `i`. -/
def pastMass (P : I → I → ℚ) (block : I → B) (μ : I → ℚ) :
    (n : ℕ) → I → Word B n → ℚ
  | 0, i, _ => μ i
  | n + 1, i, (b, w) => ∑ j with block j = b, pastMass P block μ n j w * P j i

/-- True visible path law for `n` transitions. The word contains both endpoints
and each intermediate observation. -/
def historyMass (P : I → I → ℚ) (block : I → B) (μ : I → ℚ)
    (n : ℕ) (w : Word B (n+1)) : ℚ :=
  ∑ i with block i = w.1, pastMass P block μ n i w.2

omit [Fintype B] in
theorem pastMass_eq_reversed (P : I → I → ℚ) (block : I → B) (π : I → ℚ)
    (balance : ∀ i j, π i * P i j = π j * P j i) (n : ℕ) (i : I) (w : Word B n) :
    pastMass P block π n i w = π i * future P block n i w := by
  induction n generalizing i with
  | zero => simp [pastMass, future]
  | succ n ih =>
    rcases w with ⟨b, w⟩
    rw [pastMass, future, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ih]
    calc
      _ = π j * P j i * future P block n j w := by ring
      _ = _ := by rw [balance]; ring

omit [Fintype B] in
theorem future_nonneg (P : I → I → ℚ) (hP : ∀ i j, 0 ≤ P i j) (block : I → B)
    (n : ℕ) (i : I) (w : Word B n) : 0 ≤ future P block n i w := by
  induction n generalizing i with
  | zero => simp [future]
  | succ n ih =>
    rcases w with ⟨b, w⟩
    exact sum_nonneg fun j _ => mul_nonneg (hP i j) (ih j w)

theorem future_sum (P : I → I → ℚ) (norm : ∀ i, ∑ j, P i j = 1) (block : I → B)
    (n : ℕ) (i : I) : ∑ w, future P block n i w = 1 := by
  induction n generalizing i with
  | zero => change (∑ _ : PUnit, (1 : ℚ)) = 1; simp
  | succ n ih =>
    rw [sum_word_cons]
    simp only [future]
    simp_rw [sum_comm (s := (univ : Finset (Word B n))) (t := univ.filter _),
      ← mul_sum, ih, mul_one]
    rw [sum_fiberwise, norm]

theorem future_id_succ (K : B → B → ℚ) (n : ℕ) (a b : B) (w : Word B n) :
    future K id (n+1) a (b, w) = K a b * future K id n b w := by
  simp [future, sum_filter]

omit [Fintype B] in
theorem historyMass_succ (P : I → I → ℚ) (block : I → B) (μ : I → ℚ)
    (n : ℕ) (a b : B) (w : Word B n) :
    historyMass P block μ (n+1) (b, a, w) =
      ∑ i with block i = a, pastMass P block μ n i w * ∑ j with block j = b, P i j := by
  simp only [historyMass, pastMass, mul_sum]
  rw [sum_comm]

theorem historyMass_id_succ (K : B → B → ℚ) (m : B → ℚ)
    (n : ℕ) (a b : B) (w : Word B n) :
    historyMass K id m (n+1) (b, a, w) = historyMass K id m n (a,w) * K a b := by
  simp [historyMass, pastMass, sum_filter]

private theorem sum_group_words {X : Type*} [Fintype X] (block : I → B) (f : I → X → ℚ) :
    ∑ b, ∑ w, ∑ i with block i = b, f i w = ∑ i, ∑ w, f i w := by
  calc
    _ = ∑ b, ∑ i with block i = b, ∑ w, f i w := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_fiberwise univ block _

/-- Reversibility and stochasticity give the total mass of the complete
history measure directly from its reversed conditional words. -/
theorem sum_historyMass_of_balance (P : I → I → ℚ) (block : I → B) (π : I → ℚ)
    (rows : ∀ i, ∑ j, P i j = 1) (balance : ∀ i j, π i * P i j = π j * P j i) (n : ℕ) :
    (∑ w, historyMass P block π n w) = ∑ i, π i := by
  rw [sum_word_cons]
  simp only [historyMass, pastMass_eq_reversed _ _ _ balance, sum_group_words,
    ← mul_sum, future_sum _ rows, mul_one]

omit [Fintype B] in
theorem historyMass_nonneg (P : I → I → ℚ) (hP : ∀ i j, 0 ≤ P i j) (block : I → B)
    (μ : I → ℚ) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) (w : Word B (n+1)) :
    0 ≤ historyMass P block μ n w := by
  have hp (t : ℕ) (i : I) (v : Word B t) : 0 ≤ pastMass P block μ t i v := by
    induction t generalizing i with
    | zero => exact hμ i
    | succ t ih =>
      rcases v with ⟨a,v⟩
      exact sum_nonneg fun j _ => mul_nonneg (ih j v) (hP j i)
  exact sum_nonneg fun i _ => hp n i w.2

namespace Model

variable {S : Type*} [Fintype S] (M : Model S B)

/-- Twice the individual total-variation error. -/
def rowL1 (i : S) : ℚ := ∑ b, |M.e i b|

/-- The `A₂` of theorem U. -/
def meanSquaredRowTV : ℚ := ∑ i, M.pi i * (M.rowL1 i / 2)^2

def step (v : S → ℚ) (i : S) : ℚ := ∑ j, M.P i j * v j

def futureL1 (n : ℕ) (i : S) : ℚ :=
  ∑ w, |future M.P M.block n i w - future M.K id n (M.block i) w|

/-- L1 distance over all complete visible histories at stationarity. -/
def historyL1 (n : ℕ) : ℚ :=
  ∑ w, |historyMass M.P M.block M.pi n w - historyMass M.K id M.m n w|

/-- Total variation of complete visible histories at stationarity. -/
def historyTV (n : ℕ) : ℚ := M.historyL1 n / 2

theorem fine_history_normalized (balance : M.DetailedBalance) (n : ℕ) :
    (∑ w, historyMass M.P M.block M.pi n w) = 1 :=
  (sum_historyMass_of_balance M.P M.block M.pi M.P_sum balance n).trans M.pi_sum

theorem coarse_history_normalized (balance : M.DetailedBalance) (n : ℕ) :
    (∑ w, historyMass M.K id M.m n w) = 1 :=
  (sum_historyMass_of_balance M.K id M.m M.K_sum (M.K_detailedBalance balance) n).trans M.m_sum

theorem historyTV_le_one (balance : M.DetailedBalance) (n : ℕ) : M.historyTV n ≤ 1 := by
  have bound : M.historyL1 n ≤ 1 + 1 := by
    calc
      _ ≤ ∑ w, (historyMass M.P M.block M.pi n w + historyMass M.K id M.m n w) := by
        apply sum_le_sum
        intro w _
        have hf := historyMass_nonneg M.P M.P_nonneg M.block M.pi (fun i => (M.pi_pos i).le) n w
        have hc := historyMass_nonneg M.K M.K_nonneg id M.m (fun a => (M.m_pos a).le) n w
        simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hf, abs_of_nonneg hc] using
          abs_add_le (historyMass M.P M.block M.pi n w) (-historyMass M.K id M.m n w)
      _ = _ := by rw [sum_add_distrib, M.fine_history_normalized balance, M.coarse_history_normalized balance]
  unfold historyTV
  linarith

/-- Any event depending on the complete visible record inherits the bound;
the event may depend on every intermediate time. -/
theorem historyEvent_le_TV (balance : M.DetailedBalance) (n : ℕ)
    (event : Finset (Word B (n+1))) :
    |(∑ w ∈ event, historyMass M.P M.block M.pi n w) -
      ∑ w ∈ event, historyMass M.K id M.m n w| ≤ M.historyTV n := by
  classical
  let d (w : Word B (n+1)) := historyMass M.P M.block M.pi n w - historyMass M.K id M.m n w
  have cancel : ∑ w, d w = 0 := by
    simp only [d, sum_sub_distrib, M.fine_history_normalized balance, M.coarse_history_normalized balance,
      sub_self]
  have complement : ∑ w ∈ eventᶜ, d w = -(∑ w ∈ event, d w) := by
    have h := sum_add_sum_compl event d
    linarith
  have total : |∑ w ∈ event, d w| + |∑ w ∈ eventᶜ, d w| ≤ ∑ w, |d w| := by
    rw [← sum_add_sum_compl event (fun w => |d w|)]
    exact add_le_add (abs_sum_le_sum_abs ..) (abs_sum_le_sum_abs ..)
  rw [complement, abs_neg] at total
  rw [← sum_sub_distrib]
  change |∑ w ∈ event, d w| ≤ (∑ w, |d w|) / 2
  linarith

private theorem future_succ_error (n : ℕ) (i : S) (b : B) (w : Word B n) :
    future M.P M.block (n+1) i (b,w) - future M.K id (n+1) (M.block i) (b,w) =
      (∑ j with M.block j = b, M.P i j *
        (future M.P M.block n j w - future M.K id n (M.block j) w)) +
        M.e i b * future M.K id n b w := by
  rw [future, future_id_succ, e, q, sub_mul, sum_mul]
  have regroup :
      (∑ j with M.block j = b, M.P i j *
        (future M.P M.block n j w - future M.K id n (M.block j) w)) =
      ∑ j with M.block j = b, M.P i j *
        (future M.P M.block n j w - future M.K id n b w) := by
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [regroup]
  simp only [mul_sub, sum_sub_distrib]
  ring

private theorem abs_future_succ_error (n : ℕ) (i : S) (b : B) (w : Word B n) :
    |future M.P M.block (n+1) i (b,w) - future M.K id (n+1) (M.block i) (b,w)| ≤
      (∑ j with M.block j = b, M.P i j *
        |future M.P M.block n j w - future M.K id n (M.block j) w|) +
        |M.e i b| * future M.K id n b w := by
  rw [M.future_succ_error]
  apply (abs_add_le ..).trans
  apply add_le_add
  · refine (abs_sum_le_sum_abs ..).trans ?_
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (M.P_nonneg i j)]
  · rw [abs_mul, abs_of_nonneg (future_nonneg _ M.K_nonneg id n b w)]

/-- Ordinary forward row coupling written as an exact finite-sum inequality;
the input hidden state is arbitrary. -/
theorem futureL1_succ_le (n : ℕ) (i : S) :
    M.futureL1 (n+1) i ≤ M.step (M.futureL1 n) i + M.rowL1 i := by
  unfold futureL1
  rw [sum_word_cons]
  calc
    _ ≤ ∑ b, ∑ w : Word B n, ((∑ j with M.block j = b, M.P i j *
          |future M.P M.block n j w - future M.K id n (M.block j) w|) +
        |M.e i b| * future M.K id n b w) :=
      sum_le_sum fun b _ => sum_le_sum fun w _ => M.abs_future_succ_error n i b w
    _ = _ := by
      simp only [sum_add_distrib, sum_group_words, ← mul_sum, future_sum _ M.K_sum,
        mul_one, step, rowL1]

/-- Exact strong lumpability yields equality of all full histories for any
initial hidden mass vector with the corresponding projected initial law. -/
theorem historyMass_eq_of_lumpable (exactRows : M.Lumpable) (μ : S → ℚ)
    (n : ℕ) (w : Word B (n+1)) :
    historyMass M.P M.block μ n w =
      historyMass M.K id (fun a => ∑ i with M.block i = a, μ i) n w := by
  induction n with
  | zero => rcases w with ⟨a,t⟩; simp [historyMass, pastMass, sum_filter]
  | succ n ih =>
    rcases w with ⟨b,a,w⟩
    rw [historyMass_succ, historyMass_id_succ, ← ih, historyMass, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← q, exactRows, (mem_filter.mp hi).2]

/-- The past/next-leg discrepancy is quadratic in deviations after centering
the reversed prefix on the coarse law. No posterior normalization is used. -/
theorem extension_residual (balance : M.DetailedBalance) (n : ℕ) (a b : B) (w : Word B n) :
    historyMass M.P M.block M.pi (n+1) (b,a,w) -
        historyMass M.P M.block M.pi n (a,w) * M.K a b =
      ∑ i with M.block i = a, M.pi i * M.e i b *
        (future M.P M.block n i w - future M.K id n (M.block i) w) := by
  rw [historyMass_succ, historyMass, sum_mul, ← sum_sub_distrib]
  have cent := congrArg (· * future M.K id n a w) (M.sum_weighted_e a b)
  rw [sum_mul, zero_mul] at cent
  calc
    _ = ∑ i with M.block i = a, M.pi i * M.e i b * future M.P M.block n i w := by
      apply sum_congr rfl
      intro i hi
      change pastMass M.P M.block M.pi n i w * M.q i b -
        pastMass M.P M.block M.pi n i w * M.K a b = _
      rw [pastMass_eq_reversed _ _ _ balance, e, (mem_filter.mp hi).2]
      ring
    _ = _ := by
      conv_rhs =>
        arg 2
        intro i
        rw [mul_sub]
      rw [sum_sub_distrib]
      have replace : (∑ i with M.block i = a,
          M.pi i * M.e i b * future M.K id n (M.block i) w) = 0 := by
        convert cent using 1
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      rw [replace, sub_zero]

private theorem extension_le (balance : M.DetailedBalance) (n : ℕ) (a b : B) (w : Word B n) :
    |historyMass M.P M.block M.pi (n+1) (b,a,w) - historyMass M.K id M.m (n+1) (b,a,w)| ≤
      (∑ i with M.block i = a, M.pi i * |M.e i b| *
        |future M.P M.block n i w - future M.K id n (M.block i) w|) +
      |historyMass M.P M.block M.pi n (a,w) - historyMass M.K id M.m n (a,w)| * M.K a b := by
  have split :
      historyMass M.P M.block M.pi (n+1) (b,a,w) - historyMass M.K id M.m (n+1) (b,a,w) =
      (historyMass M.P M.block M.pi (n+1) (b,a,w) - historyMass M.P M.block M.pi n (a,w) * M.K a b) +
      (historyMass M.P M.block M.pi n (a,w) - historyMass M.K id M.m n (a,w)) * M.K a b := by
    rw [historyMass_id_succ]
    ring
  rw [split, M.extension_residual balance]
  apply (abs_add_le ..).trans
  apply add_le_add
  · refine (abs_sum_le_sum_abs ..).trans ?_
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_mul, abs_of_nonneg (M.pi_pos i).le]
  · rw [abs_mul, abs_of_nonneg (M.K_nonneg a b)]

/-- Extending a genuine prefix costs one centered residual. Continuing it by
the same stochastic coarse kernel preserves its accumulated L1 bound. -/
theorem historyL1_succ_le (balance : M.DetailedBalance) (n : ℕ) :
    M.historyL1 (n+1) ≤ M.historyL1 n + ∑ i, M.pi i * M.rowL1 i * M.futureL1 n i := by
  let err (a : B) (w : Word B n) :=
    |historyMass M.P M.block M.pi n (a,w) - historyMass M.K id M.m n (a,w)|
  let back (i : S) (w : Word B n) :=
    |future M.P M.block n i w - future M.K id n (M.block i) w|
  have carry : (∑ b, ∑ a, ∑ w, err a w * M.K a b) = M.historyL1 n := by
    rw [sum_comm]
    calc
      _ = ∑ a, ∑ w, ∑ b, err a w * M.K a b := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp only [← mul_sum, M.K_sum, mul_one, historyL1, sum_word_cons, err]
  have residual :
      (∑ b, ∑ a, ∑ w, ∑ i with M.block i = a, M.pi i * |M.e i b| * back i w) =
        ∑ i, M.pi i * M.rowL1 i * M.futureL1 n i := by
    simp_rw [sum_group_words M.block, ← mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, ← mul_sum]
    rfl
  rw [historyL1, sum_word_cons]
  simp_rw [sum_word_cons n]
  calc
    _ ≤ ∑ b, ∑ a, ∑ w, ((∑ i with M.block i = a, M.pi i * |M.e i b| * back i w) +
        err a w * M.K a b) := sum_le_sum fun b _ => sum_le_sum fun a _ =>
      sum_le_sum fun w _ => M.extension_le balance n a b w
    _ = _ := by simp only [sum_add_distrib, residual, carry, add_comm]

@[simp] theorem historyL1_zero : M.historyL1 0 = 0 := by
  apply sum_eq_zero
  rintro ⟨a,w⟩ _
  simp [historyMass, pastMass, sum_filter, m]

/-- Stationary calibration matches the first pair even without detailed balance. -/
theorem historyMass_one (a b : B) (w : Word B 0) :
    historyMass M.P M.block M.pi 1 (b,a,w) = historyMass M.K id M.m 1 (b,a,w) := by
  rw [historyMass_succ, historyMass_id_succ]
  change M.flow a b = (∑ i : B with i = a, M.m i) * M.K a b
  simp only [sum_filter, sum_ite_eq', mem_univ, if_true]
  exact (M.m_mul_K a b).symm

@[simp] theorem historyTV_zero : M.historyTV 0 = 0 := by simp [historyTV]

@[simp] theorem historyTV_one : M.historyTV 1 = 0 := by
  have h : M.historyL1 1 = 0 := by
    apply sum_eq_zero
    rintro ⟨b,a,w⟩ _
    simp [M.historyMass_one]
  simp [historyTV, h]

/-- The Gram test concerns the actual three-observation cylinder. -/
theorem historyMass_two_sub_eq_gram (balance : M.DetailedBalance) (a b c : B) (w : Word B 0) :
    historyMass M.P M.block M.pi 2 (c,b,a,w) - historyMass M.K id M.m 2 (c,b,a,w) =
      M.gram b a c := by
  rw [← M.fineTriple_sub_coarseTriple_eq_gram balance a b c, M.fineTriple_eq_incoming,
    historyMass_succ, historyMass_id_succ, historyMass_id_succ]
  simp only [historyMass, pastMass, incoming, q, coarseTriple, sum_filter, id_eq, sum_ite_eq',
    mem_univ, if_true]

theorem historyTV_two_eq_tripleTV (balance : M.DetailedBalance) :
    M.historyTV 2 = M.tripleTV := by
  rw [M.tripleTV_eq_gram balance]
  unfold historyTV historyL1
  apply congrArg (· / (2 : ℚ))
  simp only [sum_word_cons, M.historyMass_two_sub_eq_gram balance]
  change (∑ c, ∑ b, ∑ a, ∑ _ : PUnit, |M.gram b a c|) = _
  simp only [sum_const, univ_unique, card_singleton, one_nsmul]
  calc
    _ = ∑ c, ∑ a, ∑ b, |M.gram b a c| := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ c, ∑ b, |M.gram b a c| := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

@[simp] theorem futureL1_zero (i : S) : M.futureL1 0 i = 0 := by
  apply sum_eq_zero
  intro w _
  simp [future]

/-- Apply the hidden transition kernel `n` times to a state observable. -/
def propagate : ℕ → (S → ℚ) → S → ℚ
  | 0, v => v
  | n+1, v => M.step (propagate n v)

/-- The stationary lagged product of the row total variations. -/
def persistence (n : ℕ) : ℚ :=
  (∑ i, M.pi i * M.rowL1 i * M.propagate n M.rowL1 i) / 4

private theorem rowL1_nonneg (i : S) : 0 ≤ M.rowL1 i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem futureL1_le_propagated (n : ℕ) (i : S) :
    M.futureL1 n i ≤ ∑ s ∈ range n, M.propagate s M.rowL1 i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    apply (M.futureL1_succ_le n i).trans
    apply add_le_add _ le_rfl
    calc
      M.step (M.futureL1 n) i ≤ ∑ j, M.P i j * ∑ s ∈ range n, M.propagate s M.rowL1 j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (M.P_nonneg i j)
      _ = _ := by simp only [mul_sum, propagate, step]; rw [sum_comm]

theorem historyTV_succ_le_persistence (balance : M.DetailedBalance) (n : ℕ) :
    M.historyTV (n+1) ≤ M.historyTV n + 2 * ∑ s ∈ range n, M.persistence s := by
  have h := M.historyL1_succ_le balance n
  have bound :
      (∑ i, M.pi i * M.rowL1 i * M.futureL1 n i) ≤
        ∑ s ∈ range n, ∑ i, M.pi i * M.rowL1 i * M.propagate s M.rowL1 i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.futureL1_le_propagated n i)
      (mul_nonneg (M.pi_pos i).le (M.rowL1_nonneg i))
  have scale : (4 : ℚ) * ∑ s ∈ range n, M.persistence s =
      ∑ s ∈ range n, ∑ i, M.pi i * M.rowL1 i * M.propagate s M.rowL1 i := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by unfold persistence; ring
  unfold historyTV
  linarith

/-- The persistence form of stationary finite-horizon theorem U. Lag `s`
occurs once for each prefix longer than `s` and shorter than `n`. -/
theorem historyTV_le_persistence (balance : M.DetailedBalance) (n : ℕ) :
    M.historyTV n ≤ 2 * ∑ t ∈ range n, ∑ s ∈ range t, M.persistence s := by
  induction n with
  | zero => simp [historyTV]
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    exact (M.historyTV_succ_le_persistence balance n).trans (add_le_add ih le_rfl)

omit [Fintype B] [DecidableEq B] in
private theorem step_square_le (f : S → ℚ) (i : S) :
    (M.step f i)^2 ≤ M.step (fun j => (f j)^2) i := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun j _ => M.P_nonneg i j)
    (fun j _ => mul_nonneg (M.P_nonneg i j) (sq_nonneg (f j)))
    (r := fun j => M.P i j * f j) (fun j _ => le_of_eq (by ring))
  simpa only [step, M.P_sum, one_mul] using h

omit [Fintype B] [DecidableEq B] in
private theorem step_mean (f : S → ℚ) :
    (∑ i, M.pi i * M.step f i) = ∑ i, M.pi i * f i := by
  simp only [step, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, M.stationary]

omit [Fintype B] [DecidableEq B] in
private theorem propagated_square_le (n : ℕ) (f : S → ℚ) :
    (∑ i, M.pi i * (M.propagate n f i)^2) ≤ ∑ i, M.pi i * (f i)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ ≤ ∑ i, M.pi i * M.step (fun j => (M.propagate n f j)^2) i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.step_square_le _ i) (M.pi_pos i).le
      _ ≤ _ := (M.step_mean _).le.trans ih

theorem persistence_le_meanSquaredRowTV (n : ℕ) : M.persistence n ≤ M.meanSquaredRowTV := by
  have prodBound : 2 * (∑ i, M.pi i * M.rowL1 i * M.propagate n M.rowL1 i) ≤
      (∑ i, M.pi i * (M.rowL1 i)^2) + ∑ i, M.pi i * (M.propagate n M.rowL1 i)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (M.pi_pos i).le (sq_nonneg (M.rowL1 i - M.propagate n M.rowL1 i))]
  have scale : (4 : ℚ) * M.meanSquaredRowTV = ∑ i, M.pi i * (M.rowL1 i)^2 := by
    rw [meanSquaredRowTV, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  unfold persistence
  linarith [M.propagated_square_le n M.rowL1]

/-- Uniform quadratic bound in the horizon, valid at every fixed horizon
without a minorization or mixing-rate assumption. -/
theorem historyTV_le_meanSquaredRowTV (balance : M.DetailedBalance) (n : ℕ) :
    M.historyTV n ≤ (n : ℚ) * ((n : ℚ) - 1) * M.meanSquaredRowTV := by
  induction n with
  | zero => simp [historyTV]
  | succ n ih =>
    have lagBound : (∑ s ∈ range n, M.persistence s) ≤ n * M.meanSquaredRowTV := by
      calc
        _ ≤ ∑ _ ∈ range n, M.meanSquaredRowTV := sum_le_sum fun s _ => M.persistence_le_meanSquaredRowTV s
        _ = _ := by simp
    rw [Nat.cast_succ]
    linarith [M.historyTV_succ_le_persistence balance n]

theorem meanSquaredRowTV_le_rowDefect :
    4 * M.meanSquaredRowTV ≤ Fintype.card B * M.rowDefect := by
  rw [meanSquaredRowTV, rowDefect, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have row : (M.rowL1 i)^2 ≤ Fintype.card B * ∑ b, (M.e i b)^2 := by
    simpa [rowL1, sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : B => (1 : ℚ))
      (fun b => |M.e i b|)
  nlinarith only [mul_le_mul_of_nonneg_left row (M.pi_pos i).le]

/-- Theorem U stated directly in terms of the physically measured return gap.
Time counts transitions, including the exact zero- and one-transition cases. -/
theorem historyTV_le_returnGap (balance : M.DetailedBalance) (n : ℕ) :
    M.historyTV n ≤ Fintype.card B * M.returnGap * n * ((n : ℚ) - 1) / 4 := by
  rw [M.returnGap_eq_rowDefect balance]
  have coeff : 0 ≤ (n : ℚ) * ((n : ℚ) - 1) := by
    cases n <;> simp
    positivity
  nlinarith only [M.historyTV_le_meanSquaredRowTV balance n,
    mul_le_mul_of_nonneg_right M.meanSquaredRowTV_le_rowDefect coeff]

end Model

end Max.FiniteReturnLumping
