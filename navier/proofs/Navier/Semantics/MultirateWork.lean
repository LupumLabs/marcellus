import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Causal work transfer between finite published stage schedules.

Each stage has a scalar value, an earliest publication time, and a positive work weight.
The publication schedule determines availability. Collocation nodes describe evaluation
times, and a schedule may publish the stages together at a later cutoff. Equal-time data
are available at that cutoff. Raw-stage work equality quantifies over independent values
on both clocks. The buffered construction starts empty, splits the weight of each deposit,
and records unused weight at its original amplitude.
-/

namespace Navier.Semantics.MultirateWork

set_option autoImplicit false

variable {I J R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The earliest publication cutoff of each stage and its positive diagonal work weight. -/
structure Clock (I R : Type*) [Zero R] [LT R] where
  time : I → R
  weight : I → R
  weight_pos : ∀ i, 0 < weight i

variable [Fintype I] [Fintype J]

def sample (T : J → I → R) (x : I → R) (j : J) : R := ∑ i, T j i * x i

def work (c : Clock I R) (e f : I → R) : R := ∑ i, c.weight i * e i * f i

def ExactWork (c : Clock I R) (d : Clock J R) (T : J → I → R) (S : I → J → R) : Prop :=
  ∀ e q, work c e (sample S q) = work d (sample T e) q

def Causal (c : Clock I R) (d : Clock J R) (T : J → I → R) : Prop :=
  ∀ j i, d.time j < c.time i → T j i = 0

omit [IsStrictOrderedRing R] in
/-- Testing arbitrary raw stage data is equivalent to the weighted matrix adjoint identity. -/
theorem exactWork_iff_weightedAdjoint (c : Clock I R) (d : Clock J R)
    (T : J → I → R) (S : I → J → R) :
    ExactWork c d T S ↔ ∀ i j, c.weight i * S i j = d.weight j * T j i := by
  classical
  constructor
  · intro h i j
    have hp := h (fun k => if k = i then (1 : R) else 0)
      (fun l => if l = j then (1 : R) else 0)
    simpa [work, sample, mul_ite, ite_mul] using hp
  · intro h e q
    unfold work sample
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    calc
      c.weight i * e i * (S i j * q j) = (c.weight i * S i j) * (e i * q j) := by ring
      _ = d.weight j * (T j i * e i) * q j := by rw [h i j]; ring

omit [IsStrictOrderedRing R] in
/-- Exact work and causality in both directions force both coefficients to vanish off equal times. -/
theorem offClock_zero (c : Clock I R) (d : Clock J R) (T : J → I → R) (S : I → J → R)
    (hw : ExactWork c d T S) (hT : Causal c d T) (hS : Causal d c S)
    (i : I) (j : J) (hne : c.time i ≠ d.time j) : T j i = 0 ∧ S i j = 0 := by
  have h := (exactWork_iff_weightedAdjoint c d T S).mp hw i j
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hs := hS i j hij
    rw [hs, mul_zero, eq_comm] at h
    exact ⟨(mul_eq_zero.mp h).resolve_left (d.weight_pos j).ne', hs⟩
  · have ht := hT j i hji
    rw [ht, mul_zero] at h
    exact ⟨ht, (mul_eq_zero.mp h).resolve_left (c.weight_pos i).ne'⟩

omit [IsStrictOrderedRing R] in
/-- Every forward map supported at common publication times has a causal work adjoint. -/
theorem admits_causal_adjoint_iff (c : Clock I R) (d : Clock J R) (T : J → I → R) :
    (∃ S, ExactWork c d T S ∧ Causal c d T ∧ Causal d c S) ↔
      ∀ i j, c.time i ≠ d.time j → T j i = 0 := by
  constructor
  · rintro ⟨S, hw, hT, hS⟩ i j hne
    exact (offClock_zero c d T S hw hT hS i j hne).1
  · intro hs
    refine ⟨fun i j => d.weight j * T j i / c.weight i, ?_, ?_, ?_⟩
    · apply (exactWork_iff_weightedAdjoint _ _ _ _).mpr
      intro i j
      field_simp [(c.weight_pos i).ne']
    · exact fun j i hij => hs i j (ne_of_gt hij)
    · intro i j hij
      change d.weight j * T j i / c.weight i = 0
      rw [hs i j (ne_of_lt hij), mul_zero, zero_div]

/-- One Radau IIA unit step under a policy that publishes each stage at its collocation node. -/
def radauFullAtNodes : Clock (Fin 2) ℚ where
  time := ![1/3, 1]
  weight := ![3/4, 1/4]
  weight_pos := by decide +kernel

/-- Two Radau IIA half-steps under the same publication policy, in absolute time. -/
def radauHalvesAtNodes : Clock (Fin 4) ℚ where
  time := ![1/6, 1/2, 2/3, 1]
  weight := ![3/8, 1/8, 3/8, 1/8]
  weight_pos := by decide +kernel

theorem radau_common (i : Fin 2) (j : Fin 4) :
    radauFullAtNodes.time i = radauHalvesAtNodes.time j ↔ i = 1 ∧ j = 3 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- With publication at the nodes, the first three fine rows vanish. -/
theorem radau_fineRows_zero (T : Fin 4 → Fin 2 → ℚ) (S : Fin 2 → Fin 4 → ℚ)
    (hw : ExactWork radauFullAtNodes radauHalvesAtNodes T S)
    (hT : Causal radauFullAtNodes radauHalvesAtNodes T)
    (hS : Causal radauHalvesAtNodes radauFullAtNodes S)
    (j : Fin 4) (hj : j ≠ 3) (x : Fin 2 → ℚ) :
    sample T x j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : radauFullAtNodes.time i ≠ radauHalvesAtNodes.time j :=
    fun h => hj ((radau_common i j).mp h).2
  rw [(offClock_zero _ _ _ _ hw hT hS i j hne).1, zero_mul]

theorem radau_cannot_reproduce_constants (T : Fin 4 → Fin 2 → ℚ) (S : Fin 2 → Fin 4 → ℚ)
    (hw : ExactWork radauFullAtNodes radauHalvesAtNodes T S)
    (hT : Causal radauFullAtNodes radauHalvesAtNodes T)
    (hS : Causal radauHalvesAtNodes radauFullAtNodes S) :
    ¬ ∀ j, sample T (fun _ => 1) j = 1 := by
  intro h
  have he := radau_fineRows_zero T S hw hT hS 1 (by decide +kernel) (fun _ => 1)
  exact zero_ne_one (he.symm.trans (h 1))

/-- Publication at the nodes permits a transfer between the two endpoint stages. -/
theorem radau_endpoint_transmits :
    ∃ T S, ExactWork radauFullAtNodes radauHalvesAtNodes T S ∧
      Causal radauFullAtNodes radauHalvesAtNodes T ∧ Causal radauHalvesAtNodes radauFullAtNodes S ∧
      sample T (fun _ => 1) 3 = 1 := by
  let T : Fin 4 → Fin 2 → ℚ := fun j i => if i = 1 ∧ j = 3 then 1 else 0
  have hs : ∀ i j, radauFullAtNodes.time i ≠ radauHalvesAtNodes.time j → T j i = 0 :=
    fun i j hn => if_neg (fun h => hn ((radau_common i j).mpr h))
  obtain ⟨S, hw, hf, hb⟩ := (admits_causal_adjoint_iff _ _ _).mpr hs
  refine ⟨T, S, hw, hf, hb, ?_⟩
  dsimp [T, sample]
  decide +kernel

/-- A unit step publishes both stages together at its endpoint. -/
def radauFullAtEnd : Clock (Fin 2) ℚ :=
  { radauFullAtNodes with time := ![1, 1] }

/-- Each half-step publishes both of its stages together at its endpoint. -/
def radauHalvesAtEnds : Clock (Fin 4) ℚ :=
  { radauHalvesAtNodes with time := ![1/2, 1/2, 1, 1] }

/-- With simultaneous endpoint batches, the third fine stage receives a unit sample.
This control uses the specified shared cutoff and both original quadrature weights. -/
theorem radau_batched_thirdFine_transmits :
    ∃ T S, ExactWork radauFullAtEnd radauHalvesAtEnds T S ∧
      Causal radauFullAtEnd radauHalvesAtEnds T ∧ Causal radauHalvesAtEnds radauFullAtEnd S ∧
      sample T (fun _ => 1) 2 = 1 ∧ S 0 2 = 1/2 := by
  let T : Fin 4 → Fin 2 → ℚ := fun j i => if i = 0 ∧ j = 2 then 1 else 0
  let S : Fin 2 → Fin 4 → ℚ := fun i j => if i = 0 ∧ j = 2 then 1/2 else 0
  refine ⟨T, S, ?_, ?_, ?_, ?_, ?_⟩
  · apply (exactWork_iff_weightedAdjoint _ _ _ _).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · unfold Causal
    decide +kernel
  · unfold Causal
    decide +kernel
  · unfold sample
    decide +kernel
  · decide +kernel

/-- Nonnegative portions use each source deposit at most once. Unfilled target weight has
zero incoming amplitude. The clock condition uses the actual publication times. -/
structure Allocation (c : Clock I R) (d : Clock J R) where
  portion : J → I → R
  nonneg : ∀ j i, 0 ≤ portion j i
  causal : Causal c d portion
  sourceBudget : ∀ i, (∑ j, portion j i) ≤ c.weight i
  targetBudget : ∀ j, (∑ i, portion j i) ≤ d.weight j

namespace Allocation

variable {c : Clock I R} {d : Clock J R}

def Matches (a : Allocation c d) (x : I → R) (y : J → R) : Prop :=
  ∀ j, (∑ i, a.portion j i * x i) = d.weight j * y j

def average (a : Allocation c d) (x : I → R) (j : J) : R :=
  (∑ i, a.portion j i * x i) / d.weight j

omit [IsStrictOrderedRing R] in
theorem average_matches (a : Allocation c d) (x : I → R) : a.Matches x (a.average x) := by
  intro j
  unfold average
  field_simp [(d.weight_pos j).ne']

omit [IsStrictOrderedRing R] in
/-- Computing a matched average at one publication only reads the available source amplitudes. -/
theorem average_congr_published (a : Allocation c d) (x x' : I → R) (j : J)
    (h : ∀ i, c.time i ≤ d.time j → x i = x' i) : a.average x j = a.average x' j := by
  unfold average
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c.time i ≤ d.time j
  · rw [h i hi]
  · rw [a.causal j i (lt_of_not_ge hi), zero_mul, zero_mul]

def mixing (a : Allocation c d) (x : I → R) (y : J → R) (j : J) : R :=
  (∑ i, a.portion j i * (x i - y j)^2) + (d.weight j - ∑ i, a.portion j i) * y j^2

theorem mixing_nonneg (a : Allocation c d) (x : I → R) (y : J → R) (j : J) :
    0 ≤ a.mixing x y j :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (a.nonneg j i) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (a.targetBudget j)) (sq_nonneg _))

omit [IsStrictOrderedRing R] in
/-- The matched first moment makes this a squared-variance identity, including zero fill. -/
theorem row_energy (a : Allocation c d) (x : I → R) (y : J → R) (hm : a.Matches x y) (j : J) :
    (∑ i, a.portion j i * x i^2) = d.weight j * y j^2 + a.mixing x y j := by
  have hex : (∑ i, a.portion j i * x i^2) =
      ∑ i, (a.portion j i * (x i - y j)^2 +
        (a.portion j i * x i) * (2 * y j) - a.portion j i * y j^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hm j]
  unfold mixing
  ring

/-- Only stages whose timestamps are at or before the query time have published. -/
def available (c : Clock I R) (t : R) (i : I) : R := if c.time i ≤ t then c.weight i else 0

def emitted (a : Allocation c d) (t : R) (j : J) (i : I) : R :=
  if d.time j ≤ t then a.portion j i else 0

def balance (a : Allocation c d) (t : R) (i : I) : R :=
  available c t i - ∑ j, a.emitted t j i

theorem balance_nonneg (a : Allocation c d) (t : R) (i : I) : 0 ≤ a.balance t i := by
  by_cases hi : c.time i ≤ t
  · simp only [balance, available, hi, if_true, sub_nonneg]
    apply le_trans _ (a.sourceBudget i)
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : d.time j ≤ t <;> simp [emitted, hj, a.nonneg]
  · have hz (j : J) : a.emitted t j i = 0 := by
      by_cases hj : d.time j ≤ t
      · simp [emitted, hj, a.causal j i (lt_of_le_of_lt hj (lt_of_not_ge hi))]
      · simp [emitted, hj]
    simp [balance, available, hi, hz]

def energy (c : Clock I R) (t : R) (x : I → R) : R :=
  ∑ i, available c t i * x i^2

def stored (a : Allocation c d) (t : R) (x : I → R) : R :=
  ∑ i, a.balance t i * x i^2

def loss (a : Allocation c d) (t : R) (x : I → R) (y : J → R) : R :=
  ∑ j, if d.time j ≤ t then a.mixing x y j else 0

theorem stored_nonneg (a : Allocation c d) (t : R) (x : I → R) : 0 ≤ a.stored t x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (a.balance_nonneg t i) (sq_nonneg _)

theorem loss_nonneg (a : Allocation c d) (t : R) (x : I → R) (y : J → R) :
    0 ≤ a.loss t x y := by
  apply Finset.sum_nonneg
  intro j _
  split <;> simp [a.mixing_nonneg]

/-- Every newly emitted stage adds nonnegative variance, including variance from zero fill. -/
theorem loss_mono (a : Allocation c d) (x : I → R) (y : J → R) :
    Monotone (fun t => a.loss t x y) := by
  intro s t hst
  apply Finset.sum_le_sum
  intro j _
  by_cases hs : d.time j ≤ s
  · simp [hs, hs.trans hst]
  · by_cases ht : d.time j ≤ t <;> simp [hs, ht, a.mixing_nonneg]

omit [IsStrictOrderedRing R] in
/-- Empty initial storage. The exact ledger holds at every real or rational query time. -/
theorem prefix_energy (a : Allocation c d) (t : R) (x : I → R) (y : J → R) (hm : a.Matches x y) :
    energy c t x = a.stored t x + energy d t y + a.loss t x y := by
  have hp : energy c t x = a.stored t x + ∑ j, ∑ i, a.emitted t j i * x i^2 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => a.emitted t j i * x i^2)]
    unfold energy stored
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    unfold balance
    ring
  have hr : (∑ j, ∑ i, a.emitted t j i * x i^2) = energy d t y + a.loss t x y := by
    unfold energy loss
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : d.time j ≤ t
    · simpa [emitted, available, hj] using a.row_energy x y hm j
    · simp [emitted, available, hj]
  rw [hp, hr, add_assoc]

/-- Power of effort u+v with inward flow u-v. The two incoming-flow conventions are local. -/
def portWork (c : Clock I R) (t : R) (u v : I → R) : R :=
  ∑ i, available c t i * (u i + v i) * (u i - v i)

omit [IsStrictOrderedRing R] in
theorem portWork_eq (c : Clock I R) (t : R) (u v : I → R) :
    portWork c t u v = energy c t u - energy c t v := by
  unfold portWork energy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For two independently budgeted directions, net work into the link pays storage and mixing. -/
theorem pair_portWork (a : Allocation c d) (b : Allocation d c) (t : R)
    (u w : I → R) (z v : J → R) (ha : a.Matches u v) (hb : b.Matches z w) :
    portWork c t u w + portWork d t z v =
      a.stored t u + b.stored t z + a.loss t u v + b.loss t z w := by
  rw [portWork_eq, portWork_eq]
  linarith only [a.prefix_energy t u v ha, b.prefix_energy t z w hb]

theorem pair_passive (a : Allocation c d) (b : Allocation d c) (t : R)
    (u w : I → R) (z v : J → R) (ha : a.Matches u v) (hb : b.Matches z w) :
    0 ≤ portWork c t u w + portWork d t z v := by
  rw [a.pair_portWork b t u w z v ha hb]
  exact add_nonneg (add_nonneg (add_nonneg (a.stored_nonneg t u) (b.stored_nonneg t z))
    (a.loss_nonneg t u v)) (b.loss_nonneg t z w)

/-- Subtracting two prefix receipts leaves the exact changes of storage and mixing. -/
theorem interval_portWork (a : Allocation c d) (b : Allocation d c) (s t : R)
    (u w : I → R) (z v : J → R) (ha : a.Matches u v) (hb : b.Matches z w) :
    (portWork c t u w + portWork d t z v) - (portWork c s u w + portWork d s z v) =
      ((a.stored t u + b.stored t z) - (a.stored s u + b.stored s z)) +
      ((a.loss t u v - a.loss s u v) + (b.loss t z w - b.loss s z w)) := by
  rw [a.pair_portWork b t u w z v ha hb, a.pair_portWork b s u w z v ha hb]
  ring

/-- The net work on (s,t] bounds the increase in energy stored by the two directions. -/
theorem interval_storage_le_work (a : Allocation c d) (b : Allocation d c) {s t : R} (hst : s ≤ t)
    (u w : I → R) (z v : J → R) (ha : a.Matches u v) (hb : b.Matches z w) :
    (a.stored t u + b.stored t z) - (a.stored s u + b.stored s z) ≤
      (portWork c t u w + portWork d t z v) - (portWork c s u w + portWork d s z v) := by
  rw [a.interval_portWork b s t u w z v ha hb]
  exact le_add_of_nonneg_right (add_nonneg (sub_nonneg.mpr (a.loss_mono u v hst))
    (sub_nonneg.mpr (b.loss_mono z w hst)))

end Allocation

/-! An exact two-port example on disjoint publication clocks. -/

namespace Example

open Allocation

def left : Clock (Fin 2) ℚ where
  time := ![0, 1]
  weight := ![2, 2]
  weight_pos := by decide +kernel

def right : Clock (Fin 2) ℚ where
  time := ![1/2, 2]
  weight := ![1, 2]
  weight_pos := by decide +kernel

theorem disjoint_times : ∀ i j, left.time i ≠ right.time j := by decide +kernel

/-- One unit from the first left deposit waits for the first right publication. Two mix at the last. -/
def forward : Allocation left right where
  portion := ![![1, 0], ![1, 1]]
  nonneg := by decide +kernel
  causal := by unfold Causal; decide +kernel
  sourceBudget := by decide +kernel
  targetBudget := by decide +kernel

/-- The first right deposit goes to the second left publication with one unit of zero fill. -/
def backward : Allocation right left where
  portion := ![![0, 0], ![1, 0]]
  nonneg := by decide +kernel
  causal := by unfold Causal; decide +kernel
  sourceBudget := by decide +kernel
  targetBudget := by decide +kernel

def leftInput : Fin 2 → ℚ := ![1, 3]
def rightOutput : Fin 2 → ℚ := ![1, 2]
def rightInput : Fin 2 → ℚ := ![2, 4]
def leftOutput : Fin 2 → ℚ := ![0, 1]

theorem forward_moment : forward.Matches leftInput rightOutput := by unfold Matches; decide +kernel

theorem backward_moment : backward.Matches rightInput leftOutput := by unfold Matches; decide +kernel

/-- The first right publication draws on earlier left input only, leaving one unit in storage. -/
theorem first_publication :
    energy left (1/2) leftInput = 2 ∧ forward.stored (1/2) leftInput = 1 ∧
      energy right (1/2) rightOutput = 1 ∧ forward.loss (1/2) leftInput rightOutput = 0 := by
  decide +kernel

/-- At the final time, twenty units deposited leave nine stored, nine output and two mixed. -/
theorem mixing_control :
    energy left 2 leftInput = 20 ∧ forward.stored 2 leftInput = 9 ∧
      energy right 2 rightOutput = 9 ∧ forward.loss 2 leftInput rightOutput = 2 := by decide +kernel

/-- A constant amplitude at both deposits eliminates forward variance on the same allocation. -/
theorem no_mixing_control :
    forward.Matches (fun _ => 2) (fun _ => 2) ∧
      energy left 2 (fun _ => 2) = 16 ∧ forward.stored 2 (fun _ => 2) = 4 ∧
      energy right 2 (fun _ => 2) = 12 ∧ forward.loss 2 (fun _ => 2) (fun _ => 2) = 0 := by
  unfold Matches
  decide +kernel

/-- Both directions transmit. The reverse zero fill contributes two units of the total loss. -/
theorem two_port_control :
    portWork left 2 leftInput leftOutput = 18 ∧
      portWork right 2 rightInput rightOutput = 27 ∧
      backward.stored 2 rightInput = 32 ∧ backward.loss 2 rightInput leftOutput = 2 := by decide +kernel

/-- With a silent reverse input, the last forward release draws ten units from storage.
Eight leave as negative port work and two pay the additional mixing loss. -/
theorem releasing_interval :
    backward.Matches (fun _ => 0) (fun _ => 0) ∧
    (portWork left 2 leftInput (fun _ => 0) + portWork right 2 (fun _ => 0) rightOutput) -
      (portWork left 1 leftInput (fun _ => 0) + portWork right 1 (fun _ => 0) rightOutput) = -8 ∧
    forward.stored 2 leftInput - forward.stored 1 leftInput = -10 ∧
    forward.loss 2 leftInput rightOutput - forward.loss 1 leftInput rightOutput = 2 := by
  unfold Matches
  decide +kernel

theorem all_prefixes :
    ∀ t, 0 ≤ portWork left t leftInput leftOutput + portWork right t rightInput rightOutput :=
  fun t => forward.pair_passive backward t _ _ _ _ forward_moment backward_moment

end Example

namespace RadauBuffered

open Allocation

/-- With publication at the nodes, the first fine stage has no available deposit.
The last fine stage mixes both coarse deposits. -/
def forward : Allocation radauFullAtNodes radauHalvesAtNodes where
  portion := ![![0, 0], ![1/8, 0], ![3/8, 0], ![1/16, 1/16]]
  nonneg := by decide +kernel
  causal := by unfold Causal; decide +kernel
  sourceBudget := by decide +kernel
  targetBudget := by decide +kernel

/-- The buffered link emits nonzero waves at two unmatched fine times.
Its final deposited energy is three, of which one eighth is lost to mixing. -/
theorem control :
    forward.Matches ![1, 3] ![0, 1, 1, 2] ∧
      forward.average ![1, 3] 1 = 1 ∧ forward.average ![1, 3] 2 = 1 ∧
      energy radauFullAtNodes 1 ![1, 3] = 3 ∧ forward.stored 1 ![1, 3] = 15/8 ∧
      energy radauHalvesAtNodes 1 ![0, 1, 1, 2] = 1 ∧
      forward.loss 1 ![1, 3] ![0, 1, 1, 2] = 1/8 := by
  unfold Matches
  decide +kernel

end RadauBuffered

/-- info: 'Navier.Semantics.MultirateWork.exactWork_iff_weightedAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exactWork_iff_weightedAdjoint

/-- info: 'Navier.Semantics.MultirateWork.offClock_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offClock_zero

/-- info: 'Navier.Semantics.MultirateWork.admits_causal_adjoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admits_causal_adjoint_iff

/-- info: 'Navier.Semantics.MultirateWork.radau_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radau_common

/-- info: 'Navier.Semantics.MultirateWork.radau_cannot_reproduce_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radau_cannot_reproduce_constants

/-- info: 'Navier.Semantics.MultirateWork.radau_endpoint_transmits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radau_endpoint_transmits

/-- info: 'Navier.Semantics.MultirateWork.radau_batched_thirdFine_transmits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radau_batched_thirdFine_transmits

/-- info: 'Navier.Semantics.MultirateWork.Allocation.average_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.average_matches

/-- info: 'Navier.Semantics.MultirateWork.Allocation.average_congr_published' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.average_congr_published

/-- info: 'Navier.Semantics.MultirateWork.Allocation.row_energy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.row_energy

/-- info: 'Navier.Semantics.MultirateWork.Allocation.balance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.balance_nonneg

/-- info: 'Navier.Semantics.MultirateWork.Allocation.loss_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.loss_mono

/-- info: 'Navier.Semantics.MultirateWork.Allocation.prefix_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.prefix_energy

/-- info: 'Navier.Semantics.MultirateWork.Allocation.pair_portWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.pair_portWork

/-- info: 'Navier.Semantics.MultirateWork.Allocation.pair_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.pair_passive

/-- info: 'Navier.Semantics.MultirateWork.Allocation.interval_portWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.interval_portWork

/-- info: 'Navier.Semantics.MultirateWork.Allocation.interval_storage_le_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Allocation.interval_storage_le_work

/-- info: 'Navier.Semantics.MultirateWork.Example.mixing_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Example.mixing_control

/-- info: 'Navier.Semantics.MultirateWork.Example.no_mixing_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Example.no_mixing_control

/-- info: 'Navier.Semantics.MultirateWork.Example.two_port_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Example.two_port_control

/-- info: 'Navier.Semantics.MultirateWork.Example.releasing_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Example.releasing_interval

/-- info: 'Navier.Semantics.MultirateWork.Example.all_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Example.all_prefixes

/-- info: 'Navier.Semantics.MultirateWork.RadauBuffered.control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RadauBuffered.control

end Navier.Semantics.MultirateWork
