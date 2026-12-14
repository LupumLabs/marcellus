import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

/-! Signed work at completed macro boundaries of a successful unscaled trajectory.
Each window reserves its entire frozen input before any solve. The deposit is the
actual outgoing work after successful chronological commits. Intermediate receipt
validation and existence of local solves belong to the caller's execution contract. -/

open scoped BigOperators

namespace Navier.Semantics.RadauReserveTail

set_option autoImplicit false

/-- A source recurrence together with the energies of its full incoming proposal and its
accepted outgoing stages. The recurrence includes the accepted history needed by the next plan. -/
structure Source (X K : Type*) [Zero K] [LE K] where
  next : X → X
  reserve : X → K
  deposit : X → K
  reserve_nonneg : ∀ x, 0 ≤ reserve x
  deposit_nonneg : ∀ x, 0 ≤ deposit x

namespace Source

variable {X K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (s : Source X K)

def state (s : Source X K) (initial : X) : ℕ → X
  | 0 => initial
  | n + 1 => s.next (state s initial n)

/-- Work is outgoing minus incoming, using the accepted outgoing stages. -/
def work (x : X) : K := s.deposit x - s.reserve x

/-- Exactly the work from completed windows strictly before the pre-solve boundary. -/
def prefixWork (initial : X) (n : ℕ) : K :=
  ∑ k ∈ Finset.range n, s.work (s.state initial k)

def balance (initial : X) (opening : K) (n : ℕ) : K :=
  opening + s.prefixWork initial n

/-- The recorded demand on the opening reserve at boundary `n`. -/
def required (initial : X) (n : ℕ) : K :=
  s.reserve (s.state initial n) - s.prefixWork initial n

/-- A finite run uses `Set.Iio N` for its `N` pre-solve boundaries. An infinite
run uses `Set.univ`. -/
def Funds (initial : X) (boundaries : Set ℕ) (opening : K) : Prop :=
  0 ≤ opening ∧ ∀ n ∈ boundaries, s.reserve (s.state initial n) ≤ s.balance initial opening n

omit [IsStrictOrderedRing K] in
@[simp] theorem prefixWork_zero (initial : X) : s.prefixWork initial 0 = 0 := by
  simp [prefixWork]

omit [IsStrictOrderedRing K] in
theorem prefixWork_succ (initial : X) (n : ℕ) :
    s.prefixWork initial (n + 1) = s.prefixWork initial n + s.work (s.state initial n) :=
  Finset.sum_range_succ _ _

omit [IsStrictOrderedRing K] in
@[simp] theorem required_zero (initial : X) :
    s.required initial 0 = s.reserve initial := by
  simp [required, state]

omit [IsStrictOrderedRing K] in
/-- At a chronological completed boundary, the actual balance equals the signed prefix. -/
theorem balance_of_commits (initial : X) (opening : K) (actual : ℕ → K) (n : ℕ)
    (start : actual 0 = opening)
    (commit : ∀ k < n, actual (k + 1) = actual k + s.work (s.state initial k)) :
    actual n = s.balance initial opening n := by
  induction n with
  | zero => simpa [balance] using start
  | succ n ih =>
    rw [commit n (Nat.lt_succ_self n), ih (fun k hk => commit k (Nat.lt_succ_of_lt hk))]
    simp only [balance, prefixWork_succ, add_assoc]

theorem funds_iff (initial : X) (boundaries : Set ℕ) (opening : K) :
    s.Funds initial boundaries opening ↔
      0 ≤ opening ∧ ∀ n ∈ boundaries, s.required initial n ≤ opening := by
  simp only [Funds, required, balance, sub_le_iff_le_add]

/-- The full earmark fits with nonnegative unreserved headroom. The completed
boundary applies the accepted withdrawals and deposits. -/
theorem reserve_then_commit {initial : X} {boundaries : Set ℕ} {opening : K}
    (funded : s.Funds initial boundaries opening) {n : ℕ} (hn : n ∈ boundaries) :
    0 ≤ s.balance initial opening n - s.reserve (s.state initial n) ∧
      0 ≤ s.balance initial opening (n + 1) ∧
      s.balance initial opening (n + 1) =
        s.balance initial opening n - s.reserve (s.state initial n) +
          s.deposit (s.state initial n) := by
  have paid := sub_nonneg.mpr (funded.2 n hn)
  have commit : s.balance initial opening (n + 1) =
      s.balance initial opening n - s.reserve (s.state initial n) +
        s.deposit (s.state initial n) := by
    simp only [balance, prefixWork_succ, work]
    ring
  exact ⟨paid, commit ▸ add_nonneg paid (s.deposit_nonneg _), commit⟩

/-- A funded boundary that attains the opening demand is an exact lower witness. -/
theorem least_of_attained {initial : X} {boundaries : Set ℕ} {opening : K}
    (funded : s.Funds initial boundaries opening) {n : ℕ} (hn : n ∈ boundaries)
    (tight : s.required initial n = opening) :
    IsLeast {a | s.Funds initial boundaries a} opening := by
  refine ⟨funded, ?_⟩
  intro a ha
  exact tight ▸ ((s.funds_iff initial boundaries a).mp ha).2 n hn

omit [IsStrictOrderedRing K] in
/-- An exact signed potential telescopes. Its values may be negative. -/
theorem prefixWork_eq_potential (initial : X) (L : X → K)
    (potential : ∀ x, s.work x = L x - L (s.next x)) (n : ℕ) :
    s.prefixWork initial n = L initial - L (s.state initial n) := by
  induction n with
  | zero => simp [state]
  | succ n ih => rw [prefixWork_succ, ih, potential, state]; ring

omit [IsStrictOrderedRing K] in
theorem required_eq_potential (initial : X) (L : X → K)
    (potential : ∀ x, s.work x = L x - L (s.next x)) (n : ℕ) :
    s.required initial n = s.reserve (s.state initial n) + L (s.state initial n) - L initial := by
  rw [required, s.prefixWork_eq_potential initial L potential n]
  ring

/-- A nonincreasing energy and a global pointwise comparison bound a readout on
the entire tail from the single computed state at the cutoff. -/
theorem readout_le_tail (initial : X) (readout G : X → K) (c : K)
    (hc : 0 ≤ c) (decrease : ∀ x, G (s.next x) ≤ G x)
    (compare : ∀ x, readout x ≤ c * G x) {cutoff n : ℕ} (late : cutoff ≤ n) :
    readout (s.state initial n) ≤ c * G (s.state initial cutoff) := by
  have monotone : Antitone (fun k => G (s.state initial k)) :=
    antitone_nat_of_succ_le (fun k => decrease (s.state initial k))
  exact (compare _).trans (mul_le_mul_of_nonneg_left (monotone late) hc)

theorem required_le_tail (initial : X) (L G : X → K) (c : K)
    (potential : ∀ x, s.work x = L x - L (s.next x))
    (hc : 0 ≤ c) (decrease : ∀ x, G (s.next x) ≤ G x)
    (compare : ∀ x, s.reserve x + L x ≤ c * G x) {cutoff n : ℕ} (late : cutoff ≤ n) :
    s.required initial n ≤ c * G (s.state initial cutoff) - L initial := by
  rw [s.required_eq_potential initial L potential]
  exact sub_le_sub_right (s.readout_le_tail initial _ G c hc decrease compare late) _

/-- Boundaries below the cutoff are checked explicitly. The cutoff itself is
included in the analytic tail. -/
theorem funds_of_tail (initial : X) (L G : X → K) (c opening : K) (cutoff : ℕ)
    (potential : ∀ x, s.work x = L x - L (s.next x))
    (hc : 0 ≤ c) (decrease : ∀ x, G (s.next x) ≤ G x)
    (compare : ∀ x, s.reserve x + L x ≤ c * G x)
    (nonneg : 0 ≤ opening)
    (checked : ∀ n < cutoff, s.required initial n ≤ opening)
    (tail : c * G (s.state initial cutoff) - L initial ≤ opening) :
    s.Funds initial Set.univ opening := by
  apply (s.funds_iff initial Set.univ opening).mpr
  refine ⟨nonneg, fun n _ => ?_⟩
  obtain early | late := lt_or_ge n cutoff
  · exact checked n early
  · exact (s.required_le_tail initial L G c potential hc decrease compare late).trans tail

end Source

namespace Source

variable {X : Type*} (s : Source X ℝ)

/-- The least reserve in the extended reals is the supremum of zero and the
signed-prefix demands on the requested boundaries. This includes empty finite runs. -/
noncomputable def optimalReserve (initial : X) (boundaries : Set ℕ) : EReal :=
  sSup (insert 0 ((fun n => (s.required initial n : EReal)) '' boundaries))

theorem optimalReserve_le_iff_funds (initial : X) (boundaries : Set ℕ) (opening : ℝ) :
    s.optimalReserve initial boundaries ≤ (opening : EReal) ↔ s.Funds initial boundaries opening := by
  rw [s.funds_iff, optimalReserve, sSup_le_iff]
  constructor
  · intro h
    exact ⟨EReal.coe_nonneg.mp (h 0 (Set.mem_insert _ _)),
      fun n hn => EReal.coe_le_coe_iff.mp (h _ (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩))⟩
  · rintro ⟨nonneg, bound⟩ q (hq | ⟨n, hn, rfl⟩)
    · rw [hq]
      exact EReal.coe_nonneg.mpr nonneg
    · exact EReal.coe_le_coe (bound n hn)

theorem optimalReserve_eq_of_attained {initial : X} {boundaries : Set ℕ} {opening : ℝ}
    (funded : s.Funds initial boundaries opening) {n : ℕ} (hn : n ∈ boundaries)
    (tight : s.required initial n = opening) :
    s.optimalReserve initial boundaries = (opening : EReal) := by
  refine le_antisymm ((s.optimalReserve_le_iff_funds initial boundaries opening).mpr funded) ?_
  rw [← tight]
  exact le_sSup (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)

theorem optimalReserve_eq_max_sup {initial : X} {boundaries : Set ℕ}
    (nonempty : boundaries.Nonempty) (bounded : BddAbove (s.required initial '' boundaries)) :
    s.optimalReserve initial boundaries =
      ((max 0 (sSup (s.required initial '' boundaries)) : ℝ) : EReal) := by
  have ne : (s.required initial '' boundaries).Nonempty := nonempty.image _
  have bound : ∀ n ∈ boundaries,
      s.required initial n ≤ sSup (s.required initial '' boundaries) :=
    fun n hn => le_csSup bounded ⟨n, hn, rfl⟩
  apply le_antisymm
  · apply (s.optimalReserve_le_iff_funds initial boundaries _).mpr
    exact (s.funds_iff initial boundaries _).mpr
      ⟨le_max_left _ _, fun n hn => (bound n hn).trans (le_max_right _ _)⟩
  · induction h : s.optimalReserve initial boundaries using EReal.rec with
    | bot => exact (not_le_of_gt EReal.bot_lt_zero (h ▸ le_sSup (Set.mem_insert _ _))).elim
    | top => exact le_top
    | coe a =>
      have funds := (s.optimalReserve_le_iff_funds initial boundaries a).mp h.le
      have required := ((s.funds_iff initial boundaries a).mp funds).2
      exact EReal.coe_le_coe (max_le funds.1 (csSup_le ne fun _ ⟨n, hn, eq⟩ => eq ▸ required n hn))

theorem optimalReserve_eq_top_of_unbounded (initial : X) (boundaries : Set ℕ)
    (witness : ∀ opening : ℝ, ∃ n ∈ boundaries, opening < s.required initial n) :
    s.optimalReserve initial boundaries = ⊤ := by
  apply le_antisymm le_top
  induction h : s.optimalReserve initial boundaries using EReal.rec with
  | bot => exact (not_le_of_gt EReal.bot_lt_zero (h ▸ le_sSup (Set.mem_insert _ _))).elim
  | top => exact le_rfl
  | coe a =>
    obtain ⟨n, hn, tooSmall⟩ := witness a
    have fund := (s.optimalReserve_le_iff_funds initial boundaries a).mp h.le
    exact (tooSmall.not_ge (((s.funds_iff initial boundaries a).mp fund).2 n hn)).elim

/-- A positive checked depletion rate forces unbounded funding demand, even for
arbitrarily large finite opening tanks. -/
theorem optimalReserve_eq_top_of_positive_minorant (initial : X) (offset rate : ℝ)
    (positive : 0 < rate)
    (minorant : ∀ n, offset + rate * n ≤ s.required initial n) :
    s.optimalReserve initial Set.univ = ⊤ := by
  apply s.optimalReserve_eq_top_of_unbounded
  intro opening
  obtain ⟨n, hn⟩ := exists_nat_gt ((opening - offset) / rate)
  refine ⟨n, Set.mem_univ n, lt_of_lt_of_le ?_ (minorant n)⟩
  have large := (div_lt_iff₀ positive).mp hn
  linarith

end Source

namespace Controls

/-- Every proposal costs one and every successful window deposits zero. -/
noncomputable def constantDeficit : Source Unit ℝ where
  next := id
  reserve := fun _ => 1
  deposit := fun _ => 0
  reserve_nonneg := fun _ => zero_le_one
  deposit_nonneg := fun _ => le_rfl

theorem constantDeficit_required (n : ℕ) : constantDeficit.required () n = 1 + n := by
  simp [Source.required, Source.prefixWork, Source.work, constantDeficit]

/-- The largest proposal is exactly one and already fails at the second boundary.
The first two boundaries attain the finite optimum two. -/
theorem constantDeficit_two_windows :
    IsGreatest (Set.range fun n => constantDeficit.reserve (constantDeficit.state () n)) 1 ∧
      ¬ constantDeficit.Funds () (Set.Iio 2) 1 ∧
      constantDeficit.optimalReserve () (Set.Iio 2) = ((2 : ℝ) : EReal) := by
  refine ⟨⟨⟨0, rfl⟩, fun _ ⟨n, hn⟩ => hn ▸ le_rfl⟩, ?_, ?_⟩
  · intro funds
    have fail := ((constantDeficit.funds_iff () (Set.Iio 2) 1).mp funds).2 1 (by norm_num)
    norm_num [constantDeficit_required] at fail
  · have funds : constantDeficit.Funds () (Set.Iio 2) 2 := by
      refine (constantDeficit.funds_iff () (Set.Iio 2) 2).mpr ⟨by norm_num, fun n hn => ?_⟩
      rw [constantDeficit_required]
      change n < 2 at hn
      interval_cases n <;> norm_num
    simpa using constantDeficit.optimalReserve_eq_of_attained funds
      (n := 1) (by norm_num) (by norm_num [constantDeficit_required])

theorem constantDeficit_infinite :
    constantDeficit.optimalReserve () Set.univ = ⊤ := by
  apply constantDeficit.optimalReserve_eq_top_of_positive_minorant () 1 1 zero_lt_one
  intro n
  simp [constantDeficit_required]

/-- Each window halves the amplitude and deposits half its proposal energy. -/
noncomputable def decaying : Source ℝ ℝ where
  next := fun x => x / 2
  reserve := fun x => x ^ 2
  deposit := fun x => x ^ 2 / 2
  reserve_nonneg := sq_nonneg
  deposit_nonneg := fun _ => div_nonneg (sq_nonneg _) (by norm_num)

private noncomputable def decayingPotential (x : ℝ) : ℝ := -(2 / 3) * x ^ 2
private noncomputable def decayingEnergy (x : ℝ) : ℝ := x ^ 2

private theorem decaying_potential (x : ℝ) :
    decaying.work x = decayingPotential x - decayingPotential (decaying.next x) := by
  unfold Source.work decaying decayingPotential
  ring

private theorem decaying_energy (x : ℝ) :
    decayingEnergy (decaying.next x) ≤ decayingEnergy x := by
  dsimp [decaying, decayingEnergy]
  nlinarith only [sq_nonneg x]

private theorem decaying_compare (x : ℝ) :
    decaying.reserve x + decayingPotential x ≤ 1 * decayingEnergy x := by
  dsimp [decaying, decayingPotential, decayingEnergy]
  nlinarith only [sq_nonneg x]

/-- The checked prefix is the startup boundary. The energy bound first fits
at boundary one and certifies every subsequent boundary. -/
theorem decaying_optimal :
    decaying.optimalReserve 1 Set.univ = 1 ∧
      IsGreatest (Set.range fun n => decaying.reserve (decaying.state 1 n)) 1 := by
  constructor
  · have funds := decaying.funds_of_tail 1 decayingPotential decayingEnergy 1 1 1
      decaying_potential zero_le_one decaying_energy decaying_compare zero_le_one
      (by intro n h; interval_cases n; norm_num [decaying])
      (by norm_num [Source.state, decaying, decayingPotential, decayingEnergy])
    simpa using decaying.optimalReserve_eq_of_attained funds (Set.mem_univ 0)
      (by norm_num [decaying])
  · refine ⟨⟨0, by norm_num [Source.state, decaying]⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (decaying.readout_le_tail 1 decaying.reserve decayingEnergy 1 zero_le_one
      decaying_energy (by intro x; simp [decaying, decayingEnergy]) (Nat.zero_le n)).trans
        (by norm_num [Source.state, decayingEnergy])

open Filter Topology in
/-- The net signed work is exactly `-2/3`, even though startup suffices. -/
theorem decaying_net_work :
    Tendsto (decaying.prefixWork 1) atTop (𝓝 (-(2 / 3))) := by
  have state_eq (n : ℕ) : decaying.state 1 n = (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [Source.state]
    | succ n ih => rw [Source.state, ih, pow_succ]; dsimp [decaying]; ring
  have amplitude : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have potential := (tendsto_const_nhds (x := -(2 / 3 : ℝ))).mul (amplitude.pow 2)
  have work := (tendsto_const_nhds (x := -(2 / 3 : ℝ))).sub potential
  have formula : decaying.prefixWork 1 =
      fun n => -(2 / 3 : ℝ) - (-(2 / 3 : ℝ)) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
    funext n
    rw [decaying.prefixWork_eq_potential 1 decayingPotential decaying_potential n, state_eq]
    norm_num [decayingPotential]
  rw [formula]
  simpa using work

end Controls

end Navier.Semantics.RadauReserveTail
