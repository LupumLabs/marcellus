import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adjacent-terminal exterior plateau

The component witnesses use original edge IDs. They specify the legs, paid
edges and a cut with signed transfer balance. The partition admits the port
counts, the sharper cut bound for a two-edge component, and the matching IDs
that a useful singleton must use. Circuit refusal also requires a parallel
decomposition and dominance of each actual conductance by its supplied
response. The native topology and scalar Gram correspondence must establish
these circuit and geometry premises.
-/

namespace Mhd.ExteriorPortPlateau

open scoped BigOperators

noncomputable section

variable {Edge Part : Type*}

/-- Read an edge current with the sign of the relevant transfer orientation. -/
def oriented (reversed : Edge → Bool) (flow : Edge → ℝ) (e : Edge) : ℝ :=
  if reversed e then -flow e else flow e

private theorem oriented_sq (reversed : Edge → Bool) (flow : Edge → ℝ) (e : Edge) :
    oriented reversed flow e ^ 2 = flow e ^ 2 := by
  unfold oriented
  split <;> ring

private def edgeEnergy (resistance flow : Edge → ℝ) (e : Edge) : ℝ :=
  resistance e * flow e ^ 2

private theorem reciprocal_count_le_energy (edges : Finset Edge)
    (resistance flow : Edge → ℝ) (reversed : Edge → Bool) {n : ℕ}
    (unit : ∑ e ∈ edges, oriented reversed flow e = 1)
    (envelope : ∀ e ∈ edges, 1 ≤ resistance e) (size : edges.card ≤ n) (positive : 0 < n) :
    1 / (n : ℝ) ≤ ∑ e ∈ edges, edgeEnergy resistance flow e := by
  have cauchy := sq_sum_le_card_mul_sum_sq (s := edges) (f := oriented reversed flow)
  rw [unit, one_pow] at cauchy
  simp_rw [oriented_sq] at cauchy
  have squares : 0 ≤ ∑ e ∈ edges, flow e ^ 2 := Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  have sizeReal : (edges.card : ℝ) ≤ n := by exact_mod_cast size
  have nReal : (0 : ℝ) < n := by exact_mod_cast positive
  have weighted : (∑ e ∈ edges, flow e ^ 2) ≤ ∑ e ∈ edges, edgeEnergy resistance flow e :=
    Finset.sum_le_sum fun e member ↦ by
      simpa only [edgeEnergy, one_mul] using
        mul_le_mul_of_nonneg_right (envelope e member) (sq_nonneg (flow e))
  apply (div_le_iff₀ nReal).mpr
  rw [mul_comm]
  exact cauchy.trans ((mul_le_mul_of_nonneg_right sizeReal squares).trans
    (mul_le_mul_of_nonneg_left weighted nReal.le))

private theorem card_pos_of_unit_sum (edges : Finset Edge) (values : Edge → ℝ)
    (unit : ∑ e ∈ edges, values e = 1) : 0 < edges.card := by
  by_contra! empty
  have : edges = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero empty)
  simp [this] at unit

/-- The three independently charged portions of an exterior component. -/
structure Component (Edge : Type*) where
  leftLegs : Finset Edge
  rightLegs : Finset Edge
  paid : Finset Edge
  cut : Finset Edge
  leftRight : Disjoint leftLegs rightLegs
  leftPaid : Disjoint leftLegs paid
  rightPaid : Disjoint rightLegs paid
  cut_paid : cut ⊆ paid

namespace Component

variable (c : Component Edge)

/-- A conductance envelope of one means at least unit resistance on each used row. -/
def UnitEnvelope (resistance : Edge → ℝ) : Prop :=
  ∀ e, e ∈ c.leftLegs ∨ e ∈ c.rightLegs ∨ e ∈ c.paid → 1 ≤ resistance e

def energy (resistance flow : Edge → ℝ) : ℝ :=
  (∑ e ∈ c.leftLegs, edgeEnergy resistance flow e) +
  (∑ e ∈ c.rightLegs, edgeEnergy resistance flow e) +
  (∑ e ∈ c.paid, edgeEnergy resistance flow e)

theorem energy_eq_sum [DecidableEq Edge] (resistance flow : Edge → ℝ) :
    c.energy resistance flow =
      ∑ e ∈ (c.leftLegs ∪ c.rightLegs) ∪ c.paid, resistance e * flow e ^ 2 := by
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨c.leftPaid, c.rightPaid⟩),
    Finset.sum_union c.leftRight]
  rfl

/-- The orientation is chosen separately on each edge. The disjoint legs and
paid cut allow each unit sum to use its own inward or outward convention. -/
structure UnitTransfer where
  flow : Edge → ℝ
  reversed : Edge → Bool
  left_unit : ∑ e ∈ c.leftLegs, oriented reversed flow e = 1
  right_unit : ∑ e ∈ c.rightLegs, oriented reversed flow e = 1
  cut_unit : ∑ e ∈ c.cut, oriented reversed flow e = 1

namespace UnitTransfer

variable {c}

theorem left_pos (transfer : c.UnitTransfer) : 0 < c.leftLegs.card :=
  card_pos_of_unit_sum _ _ transfer.left_unit

theorem right_pos (transfer : c.UnitTransfer) : 0 < c.rightLegs.card :=
  card_pos_of_unit_sum _ _ transfer.right_unit

/-- Cauchy–Schwarz charges the two leg sets and the paid cut once each. -/
theorem resistance_floor (transfer : c.UnitTransfer) {resistance : Edge → ℝ}
    (envelope : c.UnitEnvelope resistance) {m : ℕ} (cutSize : c.cut.card ≤ m) (positive : 0 < m) :
    1 / (c.leftLegs.card : ℝ) + 1 / (c.rightLegs.card : ℝ) + 1 / (m : ℝ) ≤
      c.energy resistance transfer.flow := by
  have left := reciprocal_count_le_energy c.leftLegs resistance transfer.flow transfer.reversed
    transfer.left_unit (fun e member ↦ envelope e (Or.inl member)) le_rfl transfer.left_pos
  have right := reciprocal_count_le_energy c.rightLegs resistance transfer.flow transfer.reversed
    transfer.right_unit (fun e member ↦ envelope e (Or.inr (Or.inl member))) le_rfl transfer.right_pos
  have cut := reciprocal_count_le_energy c.cut resistance transfer.flow transfer.reversed
    transfer.cut_unit (fun e member ↦ envelope e (Or.inr (Or.inr (c.cut_paid member))))
    cutSize positive
  have paid : (∑ e ∈ c.cut, edgeEnergy resistance transfer.flow e) ≤
      ∑ e ∈ c.paid, edgeEnergy resistance transfer.flow e :=
    Finset.sum_le_sum_of_subset_of_nonneg c.cut_paid fun e member _ ↦
      mul_nonneg (zero_le_one.trans (envelope e (Or.inr (Or.inr member)))) (sq_nonneg _)
  exact add_le_add (add_le_add left right) (cut.trans paid)

end UnitTransfer

/-- Cardinality facts supplied by the admitted port geometry. -/
structure PortCounts : Prop where
  paid_nonempty : c.paid.Nonempty
  singleton_legs : c.paid.card = 1 → c.leftLegs.card ≤ 1 ∧ c.rightLegs.card ≤ 1
  nonsingleton_ports : 2 ≤ c.paid.card → c.leftLegs.card + c.rightLegs.card ≤ c.paid.card
  two_edge_cut : c.paid.card = 2 → c.cut.card ≤ 1

/-- A positive response is represented by its normalized electrical transfer.
The power identity identifies this transfer's energy with the reciprocal of
the supplied conductance. Circuit use requires dominance at every entry,
including zero-valued responses. -/
structure Response (resistance : Edge → ℝ) (conductance : ℝ) : Prop where
  nonneg : 0 ≤ conductance
  unitTransfer : 0 < conductance →
    ∃ transfer : c.UnitTransfer, c.energy resistance transfer.flow = 1 / conductance

private theorem conductance_le_one_third_of_counts {c : Component Edge}
    {resistance : Edge → ℝ} {conductance : ℝ} (positive : 0 < conductance)
    (transfer : c.UnitTransfer) (power : c.energy resistance transfer.flow = 1 / conductance)
    (envelope : c.UnitEnvelope resistance)
    (left : c.leftLegs.card = 1) (right : c.rightLegs.card = 1) (cut : c.cut.card ≤ 1) :
    conductance ≤ 1 / 3 := by
  have floor := transfer.resistance_floor envelope cut (by decide : 0 < (1 : ℕ))
  rw [left, right, power] at floor
  norm_num at floor
  have scaled := (le_div_iff₀ positive).mp
    (show (3 : ℝ) ≤ 1 / conductance by simpa only [one_div] using floor)
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith only [scaled])

theorem conductance_le_singleton {c : Component Edge} {resistance : Edge → ℝ} {conductance : ℝ}
    (counts : c.PortCounts) (envelope : c.UnitEnvelope resistance)
    (response : c.Response resistance conductance) (size : c.paid.card = 1) :
    conductance ≤ 1 / 3 := by
  by_cases positive : 0 < conductance
  · obtain ⟨transfer, power⟩ := response.unitTransfer positive
    obtain ⟨left, right⟩ := counts.singleton_legs size
    have cut := Finset.card_le_card c.cut_paid
    exact conductance_le_one_third_of_counts positive transfer power envelope
      (Nat.le_antisymm left transfer.left_pos) (Nat.le_antisymm right transfer.right_pos)
      (by simpa only [size] using cut)
  · linarith only [not_lt.mp positive]

private theorem four_div_le_reciprocal_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  calc
    4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    _ = (1 / a + 1 / b) * (a + b) * (a * b) := by
      field_simp [ha.ne', hb.ne']
      ring

/-- A nonsingleton pays for at least one ID beyond its conductance allowance.
At two paid edges, the cut with at most one crossing is required. -/
theorem conductance_le_nonsingleton {c : Component Edge} {resistance : Edge → ℝ}
    {conductance : ℝ} (counts : c.PortCounts) (envelope : c.UnitEnvelope resistance)
    (response : c.Response resistance conductance) (size : 2 ≤ c.paid.card) :
    conductance ≤ ((c.paid.card : ℝ) - 1) / 3 := by
  have sizeReal : (2 : ℝ) ≤ c.paid.card := by exact_mod_cast size
  by_cases positive : 0 < conductance
  · obtain ⟨transfer, power⟩ := response.unitTransfer positive
    have ports := counts.nonsingleton_ports size
    have left := transfer.left_pos
    have right := transfer.right_pos
    by_cases two : c.paid.card = 2
    · have cap := conductance_le_one_third_of_counts positive transfer power envelope
        (by omega) (by omega) (counts.two_edge_cut two)
      simpa only [two, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] using cap
    · have three : 3 ≤ c.paid.card := by omega
      have threeReal : (3 : ℝ) ≤ c.paid.card := by exact_mod_cast three
      have paidPos : (0 : ℝ) < c.paid.card := by linarith only [threeReal]
      have leftReal : (0 : ℝ) < c.leftLegs.card := by exact_mod_cast left
      have rightReal : (0 : ℝ) < c.rightLegs.card := by exact_mod_cast right
      have portsReal : (c.leftLegs.card : ℝ) + c.rightLegs.card ≤ c.paid.card := by
        exact_mod_cast ports
      have harmonic := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
        (add_pos leftReal rightReal) portsReal).trans (four_div_le_reciprocal_sum leftReal rightReal)
      have floor := transfer.resistance_floor envelope (Finset.card_le_card c.cut_paid)
        (by omega : 0 < c.paid.card)
      rw [power] at floor
      have scaled : (5 / (c.paid.card : ℝ)) * conductance ≤ 1 := by
        apply (le_div_iff₀ positive).mp
        calc
          _ = 4 / (c.paid.card : ℝ) + 1 / (c.paid.card : ℝ) := by ring
          _ ≤ _ := (add_le_add harmonic le_rfl).trans floor
      have cap : conductance ≤ (c.paid.card : ℝ) / 5 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
        calc
          _ = (5 / (c.paid.card : ℝ) * conductance) * c.paid.card := by
            field_simp [paidPos.ne']
          _ ≤ 1 * c.paid.card := mul_le_mul_of_nonneg_right scaled paidPos.le
          _ = _ := one_mul _
      linarith only [cap, threeReal]
  · linarith only [not_lt.mp positive, sizeReal]

theorem conductance_le_paid_thirds {c : Component Edge} {resistance : Edge → ℝ}
    {conductance : ℝ} (counts : c.PortCounts) (envelope : c.UnitEnvelope resistance)
    (response : c.Response resistance conductance) : conductance ≤ (c.paid.card : ℝ) / 3 := by
  have positive := Finset.card_pos.mpr counts.paid_nonempty
  by_cases singleton : c.paid.card = 1
  · simpa only [singleton, Nat.cast_one] using conductance_le_singleton counts envelope response singleton
  · have cap := conductance_le_nonsingleton counts envelope response (by omega)
    linarith only [cap]

end Component

/-- The selected original IDs are partitioned into paid components. `matching`
is the set of original IDs that can supply a useful singleton. -/
structure Partition (Edge Part : Type*) [DecidableEq Edge] where
  parts : Finset Part
  component : Part → Component Edge
  selected : Finset Edge
  matching : Finset Edge
  disjointPaid : (parts : Set Part).PairwiseDisjoint fun i ↦ (component i).paid
  coversPaid : parts.biUnion (fun i ↦ (component i).paid) = selected
  counts : ∀ i ∈ parts, (component i).PortCounts

namespace Partition

variable [DecidableEq Edge] (p : Partition Edge Part)

/-- Conductance evidence for a partition using a common material envelope. -/
structure Response (resistance : Edge → ℝ) (conductance : Part → ℝ) : Prop where
  envelope : ∀ i ∈ p.parts, (p.component i).UnitEnvelope resistance
  component : ∀ i ∈ p.parts, (p.component i).Response resistance (conductance i)
  useful_singleton : ∀ i ∈ p.parts, (p.component i).paid.card = 1 → 0 < conductance i →
    (p.component i).paid ⊆ p.matching

theorem sum_paid_card : (∑ i ∈ p.parts, (p.component i).paid.card) = p.selected.card := by
  rw [← Finset.card_biUnion p.disjointPaid, p.coversPaid]

/-- A nontrivial component saves a third from the budget bound. With only
singletons, each positively conducting component uses a distinct matching ID. -/
theorem excess_conductance_le {resistance : Edge → ℝ} {conductance : Part → ℝ} {q : ℕ}
    (response : p.Response resistance conductance) (within : p.selected.card ≤ q + 1)
    (matchingWithin : p.matching.card ≤ q) :
    (∑ i ∈ p.parts, conductance i) ≤ (q : ℝ) / 3 := by
  classical
  by_cases hasLarger : ∃ i ∈ p.parts, 2 ≤ (p.component i).paid.card
  · obtain ⟨i, member, larger⟩ := hasLarger
    have saving := Component.conductance_le_nonsingleton (p.counts i member)
      (response.envelope i member) (response.component i member) larger
    have remaining := Finset.sum_le_sum (s := p.parts.erase i) fun j hj ↦
      let member := Finset.mem_of_mem_erase hj
      Component.conductance_le_paid_thirds (p.counts j member)
        (response.envelope j member) (response.component j member)
    have paidSum : (∑ j ∈ p.parts, ((p.component j).paid.card : ℝ)) = p.selected.card := by
      exact_mod_cast p.sum_paid_card
    have counts := Finset.sum_erase_add p.parts (fun j ↦ ((p.component j).paid.card : ℝ)) member
    rw [paidSum] at counts
    have budget : (p.selected.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast within
    rw [← Finset.sum_erase_add p.parts conductance member]
    simp only [div_eq_mul_inv, ← Finset.sum_mul] at remaining
    linarith only [saving, remaining, counts, budget]
  · let useful := p.parts.filter fun i ↦ 0 < conductance i
    have usefulSubset : useful ⊆ p.parts := Finset.filter_subset _ _
    have singleton (i : Part) (member : i ∈ p.parts) : (p.component i).paid.card = 1 := by
      have positive := Finset.card_pos.mpr (p.counts i member).paid_nonempty
      have small : ¬ 2 ≤ (p.component i).paid.card := fun larger ↦ hasLarger ⟨i, member, larger⟩
      omega
    have usesMatching : useful.biUnion (fun i ↦ (p.component i).paid) ⊆ p.matching := by
      intro e he
      obtain ⟨i, member, paid⟩ := Finset.mem_biUnion.mp he
      exact response.useful_singleton i (usefulSubset member) (singleton i (usefulSubset member))
        (Finset.mem_filter.mp member).2 paid
    have disjoint := p.disjointPaid.subset (show (useful : Set Part) ⊆ p.parts from usefulSubset)
    have count : (useful.biUnion fun i ↦ (p.component i).paid).card = useful.card := by
      rw [Finset.card_biUnion disjoint, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      exact fun i member ↦ singleton i (usefulSubset member)
    have usefulCount : useful.card ≤ q := by
      rw [← count]
      exact (Finset.card_le_card usesMatching).trans matchingWithin
    have omitZero : (∑ i ∈ useful, conductance i) = ∑ i ∈ p.parts, conductance i := by
      apply Finset.sum_subset usefulSubset
      intro i member outside
      exact le_antisymm (le_of_not_gt (fun positive ↦ outside (Finset.mem_filter.mpr ⟨member, positive⟩)))
        (response.component i member).nonneg
    rw [← omitZero]
    calc
      _ ≤ ∑ _i ∈ useful, (1 / 3 : ℝ) := Finset.sum_le_sum fun i member ↦
        let admitted := usefulSubset member
        Component.conductance_le_singleton (p.counts i admitted) (response.envelope i admitted)
          (response.component i admitted) (singleton i admitted)
      _ = (useful.card : ℝ) / 3 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast usefulCount) (by norm_num)

/-- Parallel resistance for the supplied conductances and a unit direct edge. -/
def resistanceWithUnitDirect (conductance : Part → ℝ) : ℝ :=
  1 / (1 + ∑ i ∈ p.parts, conductance i)

private theorem modeled_resistance_floor {resistance : Edge → ℝ} {conductance : Part → ℝ} {q : ℕ}
    (response : p.Response resistance conductance) (within : p.selected.card ≤ q + 1)
    (matchingWithin : p.matching.card ≤ q) :
    3 / ((q : ℝ) + 3) ≤ p.resistanceWithUnitDirect conductance := by
  have excess := p.excess_conductance_le response within matchingWithin
  have nonneg : 0 ≤ ∑ i ∈ p.parts, conductance i :=
    Finset.sum_nonneg fun i member ↦ (response.component i member).nonneg
  unfold resistanceWithUnitDirect
  calc
    _ = 1 / (1 + (q : ℝ) / 3) := by
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by linarith only [nonneg]) (by linarith only [excess])

/-- The parallel decomposition and pointwise dominance transfer the modeled
floor to the circuit resistance. Dominance charges every component. -/
theorem circuit_resistance_floor {resistance : Edge → ℝ} {supplied actual : Part → ℝ}
    {K : ℝ} {q : ℕ} (response : p.Response resistance supplied)
    (within : p.selected.card ≤ q + 1) (matchingWithin : p.matching.card ≤ q)
    (actualNonneg : ∀ i ∈ p.parts, 0 ≤ actual i)
    (dominance : ∀ i ∈ p.parts, actual i ≤ supplied i)
    (parallel : K = p.resistanceWithUnitDirect actual) : 3 / ((q : ℝ) + 3) ≤ K := by
  have actualSumNonneg := Finset.sum_nonneg (s := p.parts) actualNonneg
  have sumDominance := Finset.sum_le_sum (s := p.parts) dominance
  rw [parallel]
  refine (p.modeled_resistance_floor response within matchingWithin).trans ?_
  unfold resistanceWithUnitDirect
  exact one_div_le_one_div_of_le (by linarith only [actualSumNonneg])
    (by linarith only [sumDominance])

end Partition

/-- The stipulated one-probe heat interval at signed center, budget, weight
and conductance all equal to one. -/
def scalarInterval (K : ℝ) : Set ℝ :=
  Set.Icc (max 0 (1 - Real.sqrt K) ^ 2) ((1 + Real.sqrt K) ^ 2)

private theorem center_mem_scalarInterval (K : ℝ) : 1 ∈ scalarInterval K := by
  have sqrtNonneg := Real.sqrt_nonneg K
  change (max 0 (1 - Real.sqrt K)) ^ 2 ≤ 1 ∧ 1 ≤ (1 + Real.sqrt K) ^ 2
  refine ⟨?_, ?_⟩
  · simpa only [one_pow] using
      (sq_le_sq₀ (le_max_left _ _) (zero_le_one : (0 : ℝ) ≤ 1)).mpr
        (max_le zero_le_one (by linarith only [sqrtNonneg]))
  · simpa only [one_pow] using
      (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) (by positivity)).mpr
        (by linarith only [sqrtNonneg] : 1 ≤ 1 + Real.sqrt K)

private theorem scalarUpper_mem (K : ℝ) : (1 + Real.sqrt K) ^ 2 ∈ scalarInterval K :=
  ⟨(center_mem_scalarInterval K).1.trans (center_mem_scalarInterval K).2, le_rfl⟩

/-- For requests starting at zero, containment is exactly the squared cutoff test. -/
theorem scalar_contained_iff {K ρ : ℝ} (radius : 0 ≤ ρ) :
    scalarInterval K ⊆ Set.Icc 0 ((1 + ρ) ^ 2) ↔ K ≤ ρ ^ 2 := by
  have upperIff : (1 + Real.sqrt K) ^ 2 ≤ (1 + ρ) ^ 2 ↔ K ≤ ρ ^ 2 := by
    rw [sq_le_sq₀ (by positivity) (by positivity), add_le_add_iff_left,
      Real.sqrt_le_iff]
    simp only [radius, true_and]
  refine ⟨fun contained ↦ upperIff.mp (contained (scalarUpper_mem K)).2, ?_⟩
  intro cutoff x hx
  exact ⟨(sq_nonneg _).trans hx.1, hx.2.trans (upperIff.mpr cutoff)⟩

/-- The center certifies overlap and the upper endpoint certifies strict protrusion. -/
theorem scalar_refused_of_cutoff {K ρ : ℝ} (radius : 0 ≤ ρ) (cutoff : ρ ^ 2 < K) :
    1 ∈ scalarInterval K ∩ Set.Icc 0 ((1 + ρ) ^ 2) ∧
      ∃ heat ∈ scalarInterval K, (1 + ρ) ^ 2 < heat := by
  have centerRequest : 1 ∈ Set.Icc (0 : ℝ) ((1 + ρ) ^ 2) := by
    refine ⟨zero_le_one, ?_⟩
    simpa only [one_pow] using
      (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) (by positivity)).mpr
        (by linarith only [radius] : 1 ≤ 1 + ρ)
  refine ⟨⟨center_mem_scalarInterval K, centerRequest⟩,
    (1 + Real.sqrt K) ^ 2, scalarUpper_mem K, ?_⟩
  have sqrtStrict := Real.sqrt_lt_sqrt (sq_nonneg ρ) cutoff
  rw [Real.sqrt_sq radius] at sqrtStrict
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith only [sqrtStrict])

/-- Equality meets the closed request, so the strict cutoff is necessary. -/
theorem scalar_contained_at_cutoff {ρ : ℝ} (radius : 0 ≤ ρ) :
    scalarInterval (ρ ^ 2) ⊆ Set.Icc 0 ((1 + ρ) ^ 2) :=
  (scalar_contained_iff radius).mpr le_rfl

theorem square_refusal {K : ℝ} (floor : 3 / 5 ≤ K) :
    1 ∈ scalarInterval K ∩ Set.Icc 0 (49 / 16) ∧
      ∃ heat ∈ scalarInterval K, 49 / 16 < heat := by
  simpa only [show (1 + 3 / 4 : ℝ) ^ 2 = 49 / 16 by norm_num] using
    scalar_refused_of_cutoff (ρ := 3 / 4) (by norm_num) ((by norm_num : (3 / 4 : ℝ) ^ 2 < 3 / 5).trans_le floor)

theorem three_dimensional_refusal {K : ℝ} (floor : 3 / 7 ≤ K) :
    1 ∈ scalarInterval K ∩ Set.Icc 0 (529 / 196) ∧
      ∃ heat ∈ scalarInterval K, 529 / 196 < heat := by
  simpa only [show (1 + 9 / 14 : ℝ) ^ 2 = 529 / 196 by norm_num] using
    scalar_refused_of_cutoff (ρ := 9 / 14) (by norm_num)
      ((by norm_num : (9 / 14 : ℝ) ^ 2 < 3 / 7).trans_le floor)

theorem square_control : (6 / 11 : ℝ) < 9 / 16 ∧ (9 / 16 : ℝ) < 3 / 5 ∧
    scalarInterval (6 / 11) ⊆ Set.Icc 0 (49 / 16) ∧
    scalarInterval (9 / 16) ⊆ Set.Icc 0 (49 / 16) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simpa only [show (1 + 3 / 4 : ℝ) ^ 2 = 49 / 16 by norm_num] using
      (scalar_contained_iff (K := 6 / 11) (ρ := 3 / 4) (by norm_num)).mpr (by norm_num)
  · simpa only [show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num,
      show (1 + 3 / 4 : ℝ) ^ 2 = 49 / 16 by norm_num] using
      scalar_contained_at_cutoff (ρ := 3 / 4) (by norm_num)

theorem three_dimensional_control : (2 / 5 : ℝ) < 81 / 196 ∧ (81 / 196 : ℝ) < 3 / 7 ∧
    scalarInterval (2 / 5) ⊆ Set.Icc 0 (529 / 196) ∧
    scalarInterval (81 / 196) ⊆ Set.Icc 0 (529 / 196) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simpa only [show (1 + 9 / 14 : ℝ) ^ 2 = 529 / 196 by norm_num] using
      (scalar_contained_iff (K := 2 / 5) (ρ := 9 / 14) (by norm_num)).mpr (by norm_num)
  · simpa only [show (9 / 14 : ℝ) ^ 2 = 81 / 196 by norm_num,
      show (1 + 9 / 14 : ℝ) ^ 2 = 529 / 196 by norm_num] using
      scalar_contained_at_cutoff (ρ := 9 / 14) (by norm_num)

namespace Partition

variable [DecidableEq Edge] (p : Partition Edge Part)
  {resistance : Edge → ℝ} {supplied actual : Part → ℝ} {K : ℝ}

theorem square_plateau_refusal (response : p.Response resistance supplied)
    (within : p.selected.card ≤ 3) (matchingWithin : p.matching.card ≤ 2)
    (actualNonneg : ∀ i ∈ p.parts, 0 ≤ actual i)
    (dominance : ∀ i ∈ p.parts, actual i ≤ supplied i)
    (parallel : K = p.resistanceWithUnitDirect actual) :
    1 ∈ scalarInterval K ∩ Set.Icc 0 (49 / 16) ∧
      ∃ heat ∈ scalarInterval K, 49 / 16 < heat :=
  square_refusal (by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 3 = 5 by norm_num] using
      p.circuit_resistance_floor (q := 2) response within matchingWithin actualNonneg dominance parallel)

theorem three_dimensional_plateau_refusal (response : p.Response resistance supplied)
    (within : p.selected.card ≤ 5) (matchingWithin : p.matching.card ≤ 4)
    (actualNonneg : ∀ i ∈ p.parts, 0 ≤ actual i)
    (dominance : ∀ i ∈ p.parts, actual i ≤ supplied i)
    (parallel : K = p.resistanceWithUnitDirect actual) :
    1 ∈ scalarInterval K ∩ Set.Icc 0 (529 / 196) ∧
      ∃ heat ∈ scalarInterval K, 529 / 196 < heat :=
  three_dimensional_refusal (by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) + 3 = 7 by norm_num] using
      p.circuit_resistance_floor (q := 4) response within matchingWithin actualNonneg dominance parallel)

end Partition

namespace ZeroResponseControl

private def unitDetour (i : Fin 3) : Component (Fin 3 × Fin 3) where
  leftLegs := {(i, 0)}
  rightLegs := {(i, 1)}
  paid := {(i, 2)}
  cut := {(i, 2)}
  leftRight := by simp
  leftPaid := by simp
  rightPaid := by simp
  cut_paid := Finset.Subset.rfl

/-- The zero submission leaves the matching set empty on three unit detours. -/
def detours : Partition (Fin 3 × Fin 3) (Fin 3) where
  parts := Finset.univ
  component := unitDetour
  selected := Finset.univ.biUnion fun i ↦ (unitDetour i).paid
  matching := ∅
  disjointPaid := by
    intro i _ j _ different
    simp [unitDetour, different]
  coversPaid := rfl
  counts := fun i _ ↦ {
    paid_nonempty := by simp [unitDetour]
    singleton_legs := by simp [unitDetour]
    nonsingleton_ports := by simp [unitDetour]
    two_edge_cut := by simp [unitDetour] }

theorem detour_exact_response (i : Fin 3) :
    (detours.component i).Response (fun _ ↦ 1) (1 / 3) ∧
    ∀ transfer : (detours.component i).UnitTransfer,
      3 ≤ (detours.component i).energy (fun _ ↦ 1) transfer.flow := by
  let full : (detours.component i).UnitTransfer := {
    flow := fun _ ↦ 1
    reversed := fun _ ↦ false
    left_unit := by simp [detours, unitDetour, oriented]
    right_unit := by simp [detours, unitDetour, oriented]
    cut_unit := by simp [detours, unitDetour, oriented] }
  refine ⟨⟨by norm_num, fun _ ↦ ⟨full, ?_⟩⟩, ?_⟩
  · norm_num [detours, unitDetour, Component.energy, edgeEnergy, full]
  · intro transfer
    have floor := transfer.resistance_floor (fun _ _ ↦ le_rfl)
      (by simp [detours, unitDetour] : (detours.component i).cut.card ≤ 1) (by decide : 0 < (1 : ℕ))
    norm_num [detours, unitDetour] at floor
    exact floor

/-- The three real responses give resistance one half. The zero submission
passes the modeled response check and gives one, but fails pointwise dominance. -/
theorem three_detours_reject_zero_response :
    let actual : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let supplied : Fin 3 → ℝ := fun _ ↦ 0
    detours.selected.card = 3 ∧ detours.matching.card ≤ 2 ∧
    detours.Response (fun _ ↦ 1) supplied ∧
    detours.resistanceWithUnitDirect actual = 1 / 2 ∧
    detours.resistanceWithUnitDirect supplied = 1 ∧
    ¬ (∀ i ∈ detours.parts, actual i ≤ supplied i) := by
  dsimp only
  refine ⟨?_, by decide, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← detours.sum_paid_card]
    norm_num [detours, unitDetour]
  · exact fun _ _ _ _ ↦ le_rfl
  · exact fun _ _ ↦ ⟨le_rfl, fun positive ↦ (lt_irrefl 0 positive).elim⟩
  · exact fun _ _ _ positive ↦ (lt_irrefl 0 positive).elim
  · norm_num [Partition.resistanceWithUnitDirect, detours]
  · simp [Partition.resistanceWithUnitDirect]
  · intro dominance
    have falseBound := dominance 0 (Finset.mem_univ _)
    norm_num at falseBound

end ZeroResponseControl

namespace NonmatchingControl

/-- The two paid edges join separate left ports to the same right port. -/
def fan : Component (Fin 5) where
  leftLegs := {0, 1}
  rightLegs := {2}
  paid := {3, 4}
  cut := {3, 4}
  leftRight := by decide
  leftPaid := by decide
  rightPaid := by decide
  cut_paid := Finset.Subset.rfl

private def fanFlow (e : Fin 5) : ℝ :=
  if e = 2 then 1 else if e = 4 then -(1 / 2) else 1 / 2

private def fanReversed (e : Fin 5) : Bool := decide (e = 4)

private def fanTransfer : fan.UnitTransfer where
  flow := fanFlow
  reversed := fanReversed
  left_unit := by
    norm_num (config := { decide := true }) [fan, oriented, fanFlow, fanReversed,
      Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
  right_unit := by norm_num (config := { decide := true }) [fan, oriented, fanFlow, fanReversed]
  cut_unit := by
    norm_num (config := { decide := true }) [fan, oriented, fanFlow, fanReversed,
      Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]

/-- The displayed half-currents attain the Cauchy–Schwarz floor of two. -/
theorem fan_exact_response : fan.Response (fun _ ↦ 1) (1 / 2) ∧
    ∀ transfer : fan.UnitTransfer, 2 ≤ fan.energy (fun _ ↦ 1) transfer.flow := by
  constructor
  · refine ⟨by norm_num, fun _ ↦ ⟨fanTransfer, ?_⟩⟩
    norm_num (config := { decide := true }) [Component.energy, edgeEnergy, fan, fanTransfer, fanFlow,
      Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1), Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
  · intro transfer
    have floor := transfer.resistance_floor (fun _ _ ↦ le_rfl)
      (by decide : fan.cut.card ≤ 2) (by decide : 0 < (2 : ℕ))
    have leftSize : fan.leftLegs.card = 2 := by decide
    have rightSize : fan.rightLegs.card = 1 := by decide
    norm_num [leftSize, rightSize] at floor
    exact floor

/-- Three ports at two paid edges can exceed the matching component cap. -/
theorem fan_exceeds_matching_cap : fan.paid.card = 2 ∧
    fan.leftLegs.card + fan.rightLegs.card = 3 ∧ fan.cut.card = 2 ∧
    ((fan.paid.card : ℝ) - 1) / 3 < (1 / 2 : ℝ) := by
  have paidSize : fan.paid.card = 2 := by decide
  exact ⟨paidSize, by decide, by decide, by norm_num [paidSize]⟩

/-- Two parallel paid edges cross between the same left and right ports. -/
def parallelCut : Component (Fin 4) where
  leftLegs := {0}
  rightLegs := {1}
  paid := {2, 3}
  cut := {2, 3}
  leftRight := by decide
  leftPaid := by decide
  rightPaid := by decide
  cut_paid := Finset.Subset.rfl

private def parallelFlow (e : Fin 4) : ℝ := if e < 2 then 1 else 1 / 2

private def parallelTransfer : parallelCut.UnitTransfer where
  flow := parallelFlow
  reversed := fun _ ↦ false
  left_unit := by norm_num (config := { decide := true }) [parallelCut, oriented, parallelFlow]
  right_unit := by norm_num (config := { decide := true }) [parallelCut, oriented, parallelFlow]
  cut_unit := by
    norm_num (config := { decide := true }) [parallelCut, oriented, parallelFlow,
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]

/-- Two ports obey the port count bound. The parallel cut gives an exact
conductance of two fifths, above the two-edge cap of one third. -/
theorem parallel_cut_exceeds_matching_cap : parallelCut.paid.card = 2 ∧
    parallelCut.leftLegs.card + parallelCut.rightLegs.card ≤ parallelCut.paid.card ∧
    parallelCut.cut.card = 2 ∧ parallelCut.Response (fun _ ↦ 1) (2 / 5) ∧
    (∀ transfer : parallelCut.UnitTransfer, 5 / 2 ≤ parallelCut.energy (fun _ ↦ 1) transfer.flow) ∧
    ((parallelCut.paid.card : ℝ) - 1) / 3 < (2 / 5 : ℝ) := by
  have paidSize : parallelCut.paid.card = 2 := by decide
  have cutSize : parallelCut.cut.card = 2 := by decide
  refine ⟨paidSize, by decide, cutSize, ⟨by norm_num, fun _ ↦ ⟨parallelTransfer, ?_⟩⟩,
    ?_, by norm_num [paidSize]⟩
  · norm_num (config := { decide := true }) [Component.energy, edgeEnergy, parallelCut,
      parallelTransfer, parallelFlow, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  · intro transfer
    have floor := transfer.resistance_floor (fun _ _ ↦ le_rfl) cutSize.le (by decide : 0 < (2 : ℕ))
    norm_num [parallelCut] at floor
    exact floor

end NonmatchingControl

end

/-- info: 'Mhd.ExteriorPortPlateau.Component.UnitTransfer.resistance_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Component.UnitTransfer.resistance_floor

/-- info: 'Mhd.ExteriorPortPlateau.Component.conductance_le_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Component.conductance_le_singleton

/-- info: 'Mhd.ExteriorPortPlateau.Component.conductance_le_nonsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Component.conductance_le_nonsingleton

/-- info: 'Mhd.ExteriorPortPlateau.Partition.excess_conductance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Partition.excess_conductance_le

/-- info: 'Mhd.ExteriorPortPlateau.Partition.circuit_resistance_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Partition.circuit_resistance_floor

/-- info: 'Mhd.ExteriorPortPlateau.Partition.square_plateau_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Partition.square_plateau_refusal

/-- info: 'Mhd.ExteriorPortPlateau.Partition.three_dimensional_plateau_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Partition.three_dimensional_plateau_refusal

/-- info: 'Mhd.ExteriorPortPlateau.square_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_control

/-- info: 'Mhd.ExteriorPortPlateau.three_dimensional_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_dimensional_control

/-- info: 'Mhd.ExteriorPortPlateau.ZeroResponseControl.detour_exact_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZeroResponseControl.detour_exact_response

/-- info: 'Mhd.ExteriorPortPlateau.ZeroResponseControl.three_detours_reject_zero_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZeroResponseControl.three_detours_reject_zero_response

/-- info: 'Mhd.ExteriorPortPlateau.NonmatchingControl.fan_exact_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonmatchingControl.fan_exact_response

/-- info: 'Mhd.ExteriorPortPlateau.NonmatchingControl.fan_exceeds_matching_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonmatchingControl.fan_exceeds_matching_cap

/-- info: 'Mhd.ExteriorPortPlateau.NonmatchingControl.parallel_cut_exceeds_matching_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonmatchingControl.parallel_cut_exceeds_matching_cap

end Mhd.ExteriorPortPlateau
