import Navier.ObservationCertificates.GuardedVariance.RoutedQuotient
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Lemmas

/-! A checked state potential gives a finite quotient for a literal zero guard
on an unbounded signed integer payoff. The width records the lower bound on
adjusted scores at the supplied starts and after every admitted zero exit. -/

namespace Navier.ObservationCertificates.GuardedVariance

/-- The common adjusted-score floor is `-width`. An upper tail at state `i`
starts at its strictly positive threshold. -/
structure Potential (I : Type*) where
  threshold : I → ℤ
  positive : ∀ i, 0 < threshold i
  width : ℕ

namespace Potential

variable {I : Type*} (p : Potential I)

/-- `none` is the unbounded positive tail. The other labels index consecutive
payoffs above the adjusted-score floor at the current state. -/
abbrev Slot := Option (Fin p.width)

def lower (i : I) : ℤ := p.threshold i - p.width

def Covered (i : I) (b : ℤ) : Prop := p.lower i ≤ b

instance (i : I) (b : ℤ) : Decidable (p.Covered i b) := inferInstanceAs (Decidable (p.lower i ≤ b))

def exactPayoff (i : I) (k : Fin p.width) : ℤ := p.lower i + k.val

/-- The classification relation retains the actual payoff in either case. -/
def Represents (i : I) : p.Slot → ℤ → Prop
  | none, b => p.threshold i ≤ b
  | some k, b => b = p.exactPayoff i k

theorem exact_bounds (i : I) (k : Fin p.width) :
    p.Covered i (p.exactPayoff i k) ∧ p.exactPayoff i k < p.threshold i := by
  have h := k.isLt
  unfold Covered exactPayoff lower
  omega

/-- Classify only payoffs covered by the proved lower floor. -/
def classify (i : I) (b : ℤ) (covered : p.Covered i b) : p.Slot :=
  if below : b < p.threshold i then
    some ⟨(b - p.lower i).toNat, by
      unfold Covered lower at covered
      unfold lower
      omega⟩
  else none

theorem represents_classify (i : I) (b : ℤ) (h : p.Covered i b) :
    p.Represents i (p.classify i b h) b := by
  unfold classify
  split
  · change b = p.lower i + ↑(b - p.lower i).toNat
    change p.lower i ≤ b at h
    omega
  · change p.threshold i ≤ b
    omega

theorem covered_of_represents {i : I} {c : p.Slot} {b : ℤ} (h : p.Represents i c b) :
    p.Covered i b := by
  cases c with
  | none =>
    change p.threshold i ≤ b at h
    unfold Covered lower
    omega
  | some k => exact h ▸ (p.exact_bounds i k).1

theorem represents_unique {i : I} {c e : p.Slot} {b : ℤ}
    (hc : p.Represents i c b) (he : p.Represents i e b) : c = e := by
  cases c with
  | none =>
    cases e with
    | none => rfl
    | some k =>
      change p.threshold i ≤ b at hc
      change b = p.exactPayoff i k at he
      exact False.elim ((he ▸ hc).not_gt (p.exact_bounds i k).2)
  | some k =>
    cases e with
    | none =>
      change p.threshold i ≤ b at he
      change b = p.exactPayoff i k at hc
      exact False.elim ((hc ▸ he).not_gt (p.exact_bounds i k).2)
    | some j =>
      apply congrArg some
      apply Fin.ext
      change b = p.lower i + ↑k.val at hc
      change b = p.lower i + ↑j.val at he
      omega

def zeroBit (i : I) : p.Slot → Bool
  | none => false
  | some k => decide (p.exactPayoff i k = 0)

theorem zeroBit_correct {i : I} {c : p.Slot} {b : ℤ} (h : p.Represents i c b) :
    p.zeroBit i c = decide (b = 0) := by
  cases c with
  | none =>
    change p.threshold i ≤ b at h
    have positive := (p.positive i).trans_le h
    simp [zeroBit, positive.ne']
  | some k =>
    change b = p.exactPayoff i k at h
    rw [h]
    rfl

/-- An admitted zero exit must land above the destination floor. An admitted
nonzero exit cannot decrease the adjusted score `b - threshold i`. -/
def StepOK (i j : I) (zero : Bool) (d : ℤ) : Prop :=
  if zero then p.Covered j d else p.threshold j ≤ p.threshold i + d

instance (i j : I) (zero : Bool) (d : ℤ) : Decidable (p.StepOK i j zero d) := by
  unfold StepOK
  split <;> infer_instance

theorem covered_add {i j : I} {b d : ℤ} (hb : p.Covered i b)
    (ok : p.StepOK i j (decide (b = 0)) d) : p.Covered j (b + d) := by
  by_cases h : b = 0
  · simpa [h, StepOK] using ok
  · simp only [h, decide_false, Bool.false_eq_true, if_false, StepOK] at ok
    unfold Covered lower at hb ⊢
    omega

/-- The branch uses its actual gain. A tail stays a tail without a chosen
representative, and an exact slot reclassifies the integer sum. -/
def advance (i j : I) (d : ℤ) : (c : p.Slot) → p.StepOK i j (p.zeroBit i c) d → p.Slot
  | none, _ => none
  | some k, ok => p.classify j (p.exactPayoff i k + d) (p.covered_add (p.exact_bounds i k).1 ok)

theorem represents_advance {i j : I} {b d : ℤ} {c : p.Slot} (h : p.Represents i c b)
    (ok : p.StepOK i j (p.zeroBit i c) d) :
    p.Represents j (p.advance i j d c ok) (b + d) := by
  cases c with
  | none =>
    change p.threshold i ≤ b at h
    change p.threshold j ≤ p.threshold i + d at ok
    change p.threshold j ≤ b + d
    omega
  | some k =>
    change b = p.exactPayoff i k at h
    subst b
    exact p.represents_classify _ _ (p.covered_add (p.exact_bounds i k).1 ok)

/-- Following the checked class transition equals classifying the genuine
successor. This equality and the guard equality are independent of the payoff
chosen within a class. -/
theorem classify_add {i j : I} {b d : ℤ} (hb : p.Covered i b)
    (ok : p.StepOK i j (decide (b = 0)) d) :
    p.classify j (b + d) (p.covered_add hb ok) =
      p.advance i j d (p.classify i b hb)
        ((p.zeroBit_correct (p.represents_classify i b hb)).symm ▸ ok) :=
  p.represents_unique (p.represents_classify _ _ _) (p.represents_advance (p.represents_classify _ _ _) _)

/-- Total label for a routed table interface. Only covered states enter the
correctness theorems. This label never changes the integer payoff. -/
def classOf (i : I) (b : ℤ) : p.Slot :=
  if h : p.Covered i b then p.classify i b h else none

/-- Total successor-class map. A branch used in the quotient must supply its
corresponding `StepOK` proof. -/
def nextClass (i j : I) (d : ℤ) (c : p.Slot) : p.Slot :=
  if h : p.StepOK i j (p.zeroBit i c) d then p.advance i j d c h else none

theorem classOf_guard {i : I} {b : ℤ} (covered : p.Covered i b) :
    p.zeroBit i (p.classOf i b) = decide (b = 0) := by
  rw [classOf, dif_pos covered]
  exact p.zeroBit_correct (p.represents_classify i b covered)

theorem classOf_outcome {i j : I} {b d : ℤ} (covered : p.Covered i b)
    (ok : p.StepOK i j (decide (b = 0)) d) :
    p.Covered j (b + d) ∧ p.classOf j (b + d) = p.nextClass i j d (p.classOf i b) := by
  have hc := p.covered_add covered ok
  have represented := p.represents_classify i b covered
  have good : p.StepOK i j (p.zeroBit i (p.classify i b covered)) d := (p.zeroBit_correct represented).symm ▸ ok
  refine ⟨hc, ?_⟩
  rw [classOf, dif_pos hc, classOf, dif_pos covered, nextClass, dif_pos good]
  exact p.classify_add covered ok

/-- The finite control state is kept alongside its tail or exact slot. -/
theorem card_classes [Fintype I] :
    Fintype.card (I × p.Slot) = Fintype.card I * (p.width + 1) := by
  simp [Slot]

/-- Reflecting payoff and gain gives the negative-tail certificate with the same
literal zero test and with the signed physical payoff still equal to `b`. -/
theorem reflected_step {i j : I} {b d : ℤ} {c : p.Slot} (h : p.Represents i c (-b))
    (ok : p.StepOK i j (p.zeroBit i c) (-d)) :
    p.zeroBit i c = decide (b = 0) ∧ p.Represents j (p.advance i j (-d) c ok) (-(b + d)) := by
  constructor
  · simpa only [neg_eq_zero] using p.zeroBit_correct h
  · rw [show -(b + d) = -b + -d by omega]
    exact p.represents_advance h ok

/-- Normalize integer difference potentials by one common offset. This yields
positive thresholds even for the empty state type; edge differences are preserved. -/
def positiveThreshold [Fintype I] (height : I → ℤ) (i : I) : ℤ :=
  height i + (Finset.univ.sup fun j => (-height j).toNat : ℕ) + 1

theorem positiveThreshold_pos [Fintype I] (height : I → ℤ) (i : I) : 0 < positiveThreshold height i := by
  have le := Finset.le_sup (f := fun j => (-height j).toNat) (Finset.mem_univ i)
  unfold positiveThreshold
  omega

theorem positiveThreshold_edge [Fintype I] (height : I → ℤ) {i j : I} {d : ℤ}
    (edge : height j ≤ height i + d) : positiveThreshold height j ≤ positiveThreshold height i + d := by
  unfold positiveThreshold
  omega

/-- The checked points are the union of the atoms from both starts and the
destination/payoff pairs of all admitted zero exits. Their largest deficit, or
zero for an empty support, gives the least natural width that covers them. -/
def ofFloorPoints (threshold : I → ℤ) (positive : ∀ i, 0 < threshold i)
    (points : Finset (I × ℤ)) : Potential I where
  threshold := threshold
  positive := positive
  width := points.sup fun v => (threshold v.1 - v.2).toNat

theorem ofFloorPoints_covers (threshold : I → ℤ) (positive : ∀ i, 0 < threshold i)
    (points : Finset (I × ℤ)) {i : I} {b : ℤ} (mem : (i, b) ∈ points) :
    (ofFloorPoints threshold positive points).Covered i b := by
  have le := Finset.le_sup (f := fun v : I × ℤ => (threshold v.1 - v.2).toNat) mem
  change threshold i - (points.sup fun v => (threshold v.1 - v.2).toNat : ℕ) ≤ b
  change (threshold i - b).toNat ≤ _ at le
  omega

theorem ofFloorPoints_width_le_iff (threshold : I → ℤ) (positive : ∀ i, 0 < threshold i)
    (points : Finset (I × ℤ)) (width : ℕ) :
    (ofFloorPoints threshold positive points).width ≤ width ↔
      ∀ v ∈ points, threshold v.1 - (width : ℤ) ≤ v.2 := by
  change points.sup (fun v => (threshold v.1 - v.2).toNat) ≤ width ↔ _
  rw [Finset.sup_le_iff]
  constructor <;> intro all v hv <;> specialize all v hv <;> omega

/-- Finite support coverage of the zero exits and the difference inequalities
on the nonzero exits discharge every branch check for the constructed width. -/
theorem ofFloorPoints_checks {T O : Type*} (threshold : I → ℤ) (positive : ∀ i, 0 < threshold i)
    (points : Finset (I × ℤ)) (branch : T → I → Bool → O → I → ℤ → Prop)
    (zero : ∀ t i o j d, branch t i true o j d → (j, d) ∈ points)
    (nonzero : ∀ t i o j d, branch t i false o j d → threshold j ≤ threshold i + d)
    {t : T} {i j : I} {z : Bool} {o : O} {d : ℤ} (edge : branch t i z o j d) :
    (ofFloorPoints threshold positive points).StepOK i j z d := by
  cases z with
  | false => exact nonzero t i o j d edge
  | true => exact ofFloorPoints_covers threshold positive points (zero t i o j d edge)

/-- The allowed branch relation can include the whole table, its outcome, finite
source and DFA control, and the live-successor and positive-probability tests.
The floor holds along every history of such branches, starting from either
admitted cut atom. -/
theorem covered_history {T O : Type*} (branch : T → I → Bool → O → I → ℤ → Prop)
    (checks : ∀ t i z o j d, branch t i z o j d → p.StepOK i j z d)
    (word : ℕ → T) (outcome : ℕ → O) (state : ℕ → I) (score : ℕ → ℤ) (n : ℕ)
    (start : p.Covered (state 0) (score 0))
    (step : ∀ k < n, ∃ d, branch (word k) (state k) (decide (score k = 0)) (outcome k) (state (k + 1)) d ∧
      score (k + 1) = score k + d) : ∀ k ≤ n, p.Covered (state k) (score k) := by
  intro k hk
  induction k with
  | zero => exact start
  | succ k ih =>
    have hk' : k < n := by omega
    obtain ⟨d, live, update⟩ := step k hk'
    rw [update]
    exact p.covered_add (ih hk'.le) (checks _ _ _ _ _ d live)

/-- Orient the arithmetic test toward one of the two payoff tails. The physical
gain supplied to the lifted stochastic table always retains its original sign. -/
inductive TailDirection
  | positive
  | negative
  deriving DecidableEq

def TailDirection.orient : TailDirection → ℤ → ℤ
  | .positive, b => b
  | .negative, b => -b

theorem TailDirection.orient_zero_iff (dir : TailDirection) (b : ℤ) :
    dir.orient b = 0 ↔ b = 0 := by cases dir <;> simp [TailDirection.orient]

theorem TailDirection.orient_add (dir : TailDirection) (b d : ℤ) :
    dir.orient (b + d) = dir.orient b + dir.orient d := by
  cases dir <;> simp [TailDirection.orient, add_comm]

/-- Check all nonzero-weight outcomes of each declared alphabet row. To restrict
this check to live legal states, supply tables whose state and branch support
already implement the declared live restriction. -/
def TableChecks {T O : Type*} (dir : TailDirection) (tables : T → GuardedTable I O) : Prop :=
  ∀ t i z o, (tables t).probability i z o ≠ 0 →
    p.StepOK i ((tables t).route i z o) z (dir.orient ((tables t).gain i z o))

theorem tableChecks_of_positive {T O : Type*} [Fintype O] (dir : TailDirection)
    (tables : T → GuardedTable I O) (stochastic : ∀ t, (tables t).Stochastic)
    (checks : ∀ t i z o, 0 < (tables t).probability i z o →
      p.StepOK i ((tables t).route i z o) z (dir.orient ((tables t).gain i z o))) :
    p.TableChecks dir tables := by
  intro t i z o nonzero
  exact checks t i z o (lt_of_le_of_ne ((stochastic t).nonneg i z o) nonzero.symm)

/-- The checked potential supplies the semantic finite routed quotient. Its
integer path projection retains the actual physical payoff in every slot,
including both choices of oriented tail. -/
def routedQuotient {T O : Type*} (dir : TailDirection) (tables : T → GuardedTable I O)
    (checks : p.TableChecks dir tables) : GuardQuotient p.Slot tables where
  admitted i b := p.Covered i (dir.orient b)
  classOf i b := p.classOf i (dir.orient b)
  guard := p.zeroBit
  nextClass t i c o :=
    let z := p.zeroBit i c
    p.nextClass i ((tables t).route i z o) (dir.orient ((tables t).gain i z o)) c
  guard_exact i b covered := by
    simpa only [TailDirection.orient_zero_iff, GuardedVariance.zeroBit] using p.classOf_guard covered
  outcome_exact t i b o covered weight := by
    let z := GuardedVariance.zeroBit b
    let j := (tables t).route i z o
    let d := (tables t).gain i z o
    have actual : p.zeroBit i (p.classOf i (dir.orient b)) = z := by
      simpa only [z, GuardedVariance.zeroBit, TailDirection.orient_zero_iff] using p.classOf_guard covered
    have good : p.StepOK i j (decide (dir.orient b = 0)) (dir.orient d) := by
      have orientedZero : decide (dir.orient b = 0) = z := by
        simp only [TailDirection.orient_zero_iff, z, GuardedVariance.zeroBit]
      rw [orientedZero]
      exact checks t i z o weight
    obtain ⟨covered', next⟩ := p.classOf_outcome covered good
    constructor
    · change p.Covered j (dir.orient (b + d))
      rwa [TailDirection.orient_add]
    · change p.nextClass i ((tables t).route i (p.zeroBit i (p.classOf i (dir.orient b))) o)
          (dir.orient ((tables t).gain i (p.zeroBit i (p.classOf i (dir.orient b))) o))
          (p.classOf i (dir.orient b)) = p.classOf j (dir.orient (b + d))
      rw [actual, TailDirection.orient_add]
      exact next.symm

namespace Control

/-- From true both arrivals are fair. From false the arrival is always true.
The accumulation table pays the arrival sign. The probe doubles that sign
when the incoming payoff is exactly zero. -/
def table (probe : Bool) : GuardedTable Bool Bool where
  probability i _ o := if i then 1 / 2 else if o then 1 else 0
  route _ _ o := o
  gain _ z o := (if probe && z then 2 else 1) * (if o then 1 else -1)

theorem stochastic (probe : Bool) : (table probe).Stochastic where
  nonneg i z o := by cases probe <;> cases i <;> cases z <;> cases o <;> decide +kernel
  row_sum i z := by cases probe <;> cases i <;> cases z <;> decide +kernel

def potential : Potential Bool :=
  ofFloorPoints (fun i => if i then 2 else 1) (fun i => by cases i <;> decide +kernel)
    {(true, 0), (true, 1), (true, 2), (false, -1), (false, -2)}

theorem checked : potential.TableChecks .positive table := by
  intro t i z o
  cases t <;> cases i <;> cases z <;> cases o <;> decide +kernel

/-- The negative nonzero edge from true to false is admitted. The positive
tail quotient has eight classes in all, including both finite control states. -/
theorem eight_classes : Fintype.card (Bool × potential.Slot) = 8 ∧ potential.StepOK true false false (-1) := by
  decide +kernel

/-- A positive-probability outcome of the common accumulation table. -/
def supportedStep (v w : Bool × ℤ) : Prop :=
  ∃ o : Bool, 0 < (table false).outcomeWeight v.1 v.2 o ∧
    w = ((table false).destination v.1 v.2 o, (table false).advancePayoff v.1 v.2 o)

/-- Repeating the true outcome of the accumulation table reaches arbitrarily
large actual payoffs from the zero start despite the finite quotient. -/
theorem reachable_nat (n : ℕ) : Relation.ReflTransGen supportedStep (true, 0) (true, n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ih.tail
    refine ⟨true, (by decide +kernel : (0 : ℚ) < 1 / 2), ?_⟩
    simp [GuardedTable.destination, GuardedTable.advancePayoff, table]

/-- Both equally weighted atoms occupy the true state's positive tail. -/
def tailStart : IntegerPaths Bool Bool where
  state _ := true
  payoff a := if a then 5 else 3
  weight _ := 1 / 2

/-- The merged atoms still have initial variance one. An independent signed
accumulation adds one more unit of variance, as computed by the lifted rows. -/
theorem tail_variance :
    let q := potential.routedQuotient .positive table checked
    let replay := fun w : List Bool => (q.projectPaths tailStart).moments.replay (w.map q.liftTable)
    (∀ a, q.project (tailStart.state a) (tailStart.payoff a) = (true, none)) ∧
      (replay []).variancePolynomial = 1 ∧ (replay [false]).variancePolynomial = 2 := by
  let q := potential.routedQuotient .positive table checked
  have admitted : q.Admits tailStart := by
    intro a _
    change potential.Covered (tailStart.state a) (tailStart.payoff a)
    cases a <;> decide +kernel
  have compute (word : List Bool) := q.replay_variance_eq tailStart admitted word
    (fun _ => (by decide +kernel : (0 : ℚ) ≤ 1 / 2)) (by decide +kernel) (fun t _ => stochastic t)
  refine ⟨fun a => by cases a <;> decide +kernel, ?_, ?_⟩
  · exact (compute []).2.trans (by decide +kernel)
  · exact (compute [false]).2.trans (by decide +kernel)

end Control

end Potential

end Navier.ObservationCertificates.GuardedVariance
