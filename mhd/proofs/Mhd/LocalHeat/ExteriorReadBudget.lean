import Mhd.LocalHeat.LocalAdjointPatch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp

/-!
# A dual energy floor for additional original-edge reads

Feasible flows for any number of signed loads share one set of read edge IDs.
Auxiliary potentials price that union using upper conductance envelopes. The
result bounds the energy attainable at the cap, including when trial
potentials are fixed independently of the auxiliary potentials.
-/

namespace Mhd.ExteriorReadBudget

open LocalHeatAdjoint Matrix
open scoped BigOperators

noncomputable section

variable {Vertex Edge Probe : Type*}

/-- A threshold prices at most `k` distinct optional records. -/
def thresholdBudget (optional : Finset Edge) (k : ℕ) (score : Edge → ℝ)
    (threshold : ℝ) : ℝ :=
  (k : ℝ) * threshold + ∑ e ∈ optional, max 0 (score e - threshold)

/-- The excess sum ranges over the complete eligible set. -/
theorem sum_le_thresholdBudget (optional reads : Finset Edge) (k : ℕ) (score : Edge → ℝ)
    {threshold : ℝ} (nonneg : 0 ≤ threshold) (covered : reads ⊆ optional)
    (within : reads.card ≤ k) :
    (∑ e ∈ reads, score e) ≤ thresholdBudget optional k score threshold := by
  calc
    (∑ e ∈ reads, score e) ≤ ∑ e ∈ reads, (threshold + max 0 (score e - threshold)) := by
      apply Finset.sum_le_sum
      intro e _
      linarith only [le_max_right (0 : ℝ) (score e - threshold)]
    _ = (reads.card : ℝ) * threshold + ∑ e ∈ reads, max 0 (score e - threshold) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ thresholdBudget optional k score threshold :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr within) nonneg)
        (Finset.sum_le_sum_of_subset_of_nonneg covered (fun _ _ _ ↦ le_max_left _ _))

/-- The potential penalty of one edge at an offered conductance. -/
def edgeScore (G : Graph Vertex Edge) (conductance : Edge → ℝ) (q : Vertex → ℝ)
    (e : Edge) : ℝ :=
  conductance e * (q (G.head e) - q (G.tail e)) ^ 2

variable [Fintype Vertex]

private theorem drop_eq (G : Graph Vertex Edge) (q : Vertex → ℝ) (e : Edge) :
    (G.incidenceᵀ *ᵥ q) e = q (G.head e) - q (G.tail e) := by
  classical
  simp [mulVec, dotProduct, Graph.incidence, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem score_eq_gradient_energy (G : Graph Vertex Edge) (q : Vertex → ℝ) (e : Edge) :
    edgeScore G (fun e ↦ (G.resistance e)⁻¹) q e =
      G.resistance e * G.gradient q e * G.gradient q e := by
  rw [edgeScore, Graph.gradient, drop_eq]
  field_simp [(G.resistance_pos e).ne']

variable [Fintype Edge]

/-- Completing the square needs gradient penalties only on the support set. -/
private theorem supported_energy_lower (G : Graph Vertex Edge) (support : Finset Edge)
    (flow : Edge → ℝ) (b q : Vertex → ℝ)
    (feasible : G.divergence flow = b) (zeroOff : ∀ e ∉ support, flow e = 0) :
    2 * (b ⬝ᵥ q) - (∑ e ∈ support, edgeScore G (fun e ↦ (G.resistance e)⁻¹) q e) ≤
      G.energy flow := by
  have edge_bound (e : Edge) :
      2 * (G.resistance e * flow e * G.gradient q e) -
          edgeScore G (fun e ↦ (G.resistance e)⁻¹) q e ≤
        G.resistance e * flow e * flow e := by
    rw [score_eq_gradient_energy]
    have square := mul_nonneg (G.resistance_pos e).le (sq_nonneg (flow e - G.gradient q e))
    nlinarith only [square]
  have work : (∑ e ∈ support, G.resistance e * flow e * G.gradient q e) = b ⬝ᵥ q := by
    calc
      _ = G.energyPair flow (G.gradient q) :=
        Finset.sum_subset (Finset.subset_univ support) (by
          intro e _ outside
          simp [zeroOff e outside])
      _ = b ⬝ᵥ q := by rw [G.pair_gradient, feasible]
  have energy : (∑ e ∈ support, G.resistance e * flow e * flow e) = G.energy flow :=
    Finset.sum_subset (Finset.subset_univ support) (by
      intro e _ outside
      simp [zeroOff e outside])
  have bound := Finset.sum_le_sum (s := support) (fun e _ ↦ edge_bound e)
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, work, energy] at bound

variable [Fintype Probe]

/-- All offered potentials contribute to the price of a single original edge. -/
def weightedEdgeScore (G : Graph Vertex Edge) (weight : Probe → ℝ)
    (conductance : Edge → ℝ) (q : Probe → Vertex → ℝ) (e : Edge) : ℝ :=
  ∑ i, weight i * edgeScore G conductance (q i) e

/-- The base has exact prices. Every original edge outside the base is covered
by the optional threshold sum. -/
def weightedCapEnergyFloor [DecidableEq Edge] (G : Graph Vertex Edge) (base : Finset Edge)
    (k : ℕ) (upper : Edge → ℝ) (weight : Probe → ℝ) (b q : Probe → Vertex → ℝ)
    (threshold : ℝ) : ℝ :=
  (∑ i, weight i * (2 * (b i ⬝ᵥ q i))) -
    (∑ e ∈ base, weightedEdgeScore G weight (fun e ↦ (G.resistance e)⁻¹) q e) -
    thresholdBudget (Finset.univ \ base) k (weightedEdgeScore G weight upper q) threshold

/-- The same extra-read cap applies to all the feasible signed flows. -/
theorem weightedCapEnergyFloor_le_energy [DecidableEq Edge] (G : Graph Vertex Edge)
    (base reads : Finset Edge) (k : ℕ) (upper : Edge → ℝ) (weight : Probe → ℝ)
    (b q : Probe → Vertex → ℝ) (flow : Probe → Edge → ℝ) {threshold : ℝ}
    (nonneg : 0 ≤ threshold) (weightNonneg : ∀ i, 0 ≤ weight i)
    (envelope : ∀ e ∉ base, (G.resistance e)⁻¹ ≤ upper e)
    (within : (reads \ base).card ≤ k) (feasible : ∀ i, G.divergence (flow i) = b i)
    (zeroOff : ∀ i e, e ∉ base ∪ reads → flow i e = 0) :
    weightedCapEnergyFloor G base k upper weight b q threshold ≤
      ∑ i, weight i * G.energy (flow i) := by
  have energy := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left
      (supported_energy_lower G (base ∪ reads) (flow i) (b i) (q i) (feasible i) (zeroOff i))
      (weightNonneg i))
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at energy
  rw [Finset.sum_comm] at energy
  have price (e : Edge) (outside : e ∉ base) :
      weightedEdgeScore G weight (fun e ↦ (G.resistance e)⁻¹) q e ≤
        weightedEdgeScore G weight upper q e := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (envelope e outside) (sq_nonneg _)) (weightNonneg i)
  have covered : reads \ base ⊆ Finset.univ \ base := by
    intro e member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp member).2⟩
  have optional :
      (∑ e ∈ reads \ base, weightedEdgeScore G weight (fun e ↦ (G.resistance e)⁻¹) q e) ≤
        thresholdBudget (Finset.univ \ base) k (weightedEdgeScore G weight upper q)
          threshold :=
    (Finset.sum_le_sum (fun e member ↦ price e (Finset.mem_sdiff.mp member).2)).trans
      (sum_le_thresholdBudget _ _ k _ nonneg covered within)
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff] at energy
  unfold weightedCapEnergyFloor
  simp only [weightedEdgeScore] at optional ⊢
  linarith only [optional, energy]

/-- Adding the fixed represented trial terms gives the floor for the squared
residual energies of the very same supported flows. -/
theorem weightedCapEnergyFloor_le_gap [DecidableEq Edge] (G : Graph Vertex Edge)
    (base reads : Finset Edge) (k : ℕ) (upper : Edge → ℝ) (weight : Probe → ℝ)
    (b q trial : Probe → Vertex → ℝ) (flow : Probe → Edge → ℝ) {threshold : ℝ}
    (nonneg : 0 ≤ threshold) (weightNonneg : ∀ i, 0 ≤ weight i)
    (envelope : ∀ e ∉ base, (G.resistance e)⁻¹ ≤ upper e)
    (within : (reads \ base).card ≤ k) (feasible : ∀ i, G.divergence (flow i) = b i)
    (zeroOff : ∀ i e, e ∉ base ∪ reads → flow i e = 0) :
    weightedCapEnergyFloor G base k upper weight b q threshold +
        (∑ i, weight i * (G.energy (G.gradient (trial i)) - 2 * (b i ⬝ᵥ trial i))) ≤
      ∑ i, weight i * G.energy (flow i - G.gradient (trial i)) := by
  have gap (i : Probe) :
      G.energy (flow i - G.gradient (trial i)) =
        G.energy (flow i) + (G.energy (G.gradient (trial i)) - 2 * (b i ⬝ᵥ trial i)) := by
    simp only [Graph.energy, G.energyPair_sub_left, G.energyPair_sub_right]
    rw [G.energyPair_comm (G.gradient (trial i)) (flow i), G.pair_gradient, feasible i]
    ring
  have energy := weightedCapEnergyFloor_le_energy G base reads k upper weight b q flow
    nonneg weightNonneg envelope within feasible zeroOff
  calc
    _ ≤ (∑ i, weight i * G.energy (flow i)) +
          ∑ i, weight i * (G.energy (G.gradient (trial i)) - 2 * (b i ⬝ᵥ trial i)) :=
      add_le_add energy le_rfl
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [gap, mul_add]

namespace Detour

private def graph (r : Fin 5 → ℝ) (positive : ∀ e, 0 < r e) : Graph (Fin 5) (Fin 5) where
  tail := ![0, 0, 1, 2, 3]
  head := ![4, 1, 2, 3, 4]
  resistance := r
  resistance_pos := positive

def unit : Graph (Fin 5) (Fin 5) := graph (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

def base : Finset (Fin 5) := {0, 1, 4}

def load : Fin 5 → ℝ := ![-1, 0, 0, 0, 1]

private def testPotential : Fin 5 → ℝ := ![0, 1 / 7, 3 / 7, 5 / 7, 6 / 7]

def representedTrial : Fin 5 → ℝ := ![-1 / 3, 0, 0, 0, 1 / 3]

def direct : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

private def branchFlow (branch : ℝ) : Fin 5 → ℝ :=
  ![1 - branch, branch, branch, branch, branch]

private theorem graph_divergence (r : Fin 5 → ℝ) (positive : ∀ e, 0 < r e)
    (flow : Fin 5 → ℝ) :
    (graph r positive).divergence flow =
      ![-flow 0 - flow 1, flow 1 - flow 2, flow 2 - flow 3, flow 3 - flow 4,
        flow 0 + flow 4] := by
  funext v
  fin_cases v <;>
    norm_num (config := { decide := true }) [graph, Graph.divergence, Graph.incidence,
      mulVec, dotProduct, Fin.sum_univ_succ, cons_val, cons_val_two, cons_val_three, cons_val_four,
      head_cons, tail_cons, sub_eq_add_neg] <;> rfl

private theorem branchFlow_feasible (branch : ℝ) : unit.divergence (branchFlow branch) = load := by
  rw [unit, graph_divergence]
  funext v
  fin_cases v <;>
    norm_num [branchFlow, load, cons_val, cons_val_two, cons_val_three, cons_val_four,
      head_cons, tail_cons]

/-- Balance fixes the same current on every detour edge and the remaining
current on the direct edge. It depends only on the common topology. -/
private theorem flow_eq_branchFlow (flow : Fin 5 → ℝ) (feasible : unit.divergence flow = load) :
    flow = branchFlow (flow 1) := by
  rw [unit, graph_divergence] at feasible
  have terminal : -flow 0 - flow 1 = -1 := congrFun feasible (0 : Fin 5)
  have first : flow 1 - flow 2 = 0 := congrFun feasible (1 : Fin 5)
  have middle : flow 2 - flow 3 = 0 := congrFun feasible (2 : Fin 5)
  have last : flow 3 - flow 4 = 0 := congrFun feasible (3 : Fin 5)
  funext e
  fin_cases e
  · change flow 0 = 1 - flow 1
    linarith only [terminal]
  · rfl
  · change flow 2 = flow 1
    linarith only [first]
  · change flow 3 = flow 1
    linarith only [first, middle]
  · change flow 4 = flow 1
    linarith only [first, middle, last]

private theorem test_floor :
    weightedCapEnergyFloor (Probe := Unit) unit base 1 (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ load) (fun _ ↦ testPotential) (4 / 49) = 6 / 7 := by
  have optional : (Finset.univ \ base) = {2, 3} := by decide
  rw [weightedCapEnergyFloor, optional, base,
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ {(1 : Fin 5), (4 : Fin 5)}),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 4), thresholdBudget,
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]
  norm_num [unit, graph, load, testPotential, weightedEdgeScore, edgeScore, dotProduct,
    Fin.sum_univ_succ, cons_val, cons_val_two, cons_val_three, cons_val_four, head_cons, tail_cons]

/-- A topology-complete dual certificate gives the fractional floor at one read. -/
theorem six_sevenths_lower (reads : Finset (Fin 5)) (flow : Fin 5 → ℝ)
    (within : (reads \ base).card ≤ 1) (feasible : unit.divergence flow = load)
    (zeroOff : ∀ e ∉ base ∪ reads, flow e = 0) :
    (6 / 7 : ℝ) ≤ unit.energy flow := by
  have bound := weightedCapEnergyFloor_le_energy (Probe := Unit) unit base reads 1
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ load) (fun _ ↦ testPotential) (fun _ ↦ flow)
    (threshold := 4 / 49) (by norm_num) (fun _ ↦ zero_le_one)
    (by intro e _; simp [unit, graph]) within (fun _ ↦ feasible) (fun _ ↦ zeroOff)
  simpa only [test_floor, one_mul, Finset.univ_unique, Finset.sum_singleton] using bound

private theorem trial_terms :
    unit.energy (unit.gradient representedTrial) - 2 * (load ⬝ᵥ representedTrial) = -2 / 3 := by
  simp only [Graph.energy, Graph.energyPair, Graph.gradient, drop_eq]
  norm_num [unit, graph, load, representedTrial, dotProduct, Fin.sum_univ_succ, cons_val,
    cons_val_two, cons_val_three, cons_val_four, head_cons, tail_cons]

/-- At center and budget one third, any enclosure of the scalar error model
must intersect the request and extend beyond its upper endpoint. -/
theorem scalar_model_unresolved_at_one (reads : Finset (Fin 5)) (flow : Fin 5 → ℝ)
    (within : (reads \ base).card ≤ 1) (feasible : unit.divergence flow = load)
    (zeroOff : ∀ e ∉ base ∪ reads, flow e = 0) (lo hi : ℝ)
    (encloses : ∀ current : ℝ, (current - 1 / 3) ^ 2 ≤
      (1 / 3) * unit.energy (flow - unit.gradient representedTrial) →
      lo ≤ current ^ 2 ∧ current ^ 2 ≤ hi) :
    (lo ≤ 1 / 9 ∧ 1 / 9 ≤ hi) ∧ 1 / 3 < hi := by
  have bound := weightedCapEnergyFloor_le_gap (Probe := Unit) unit base reads 1
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ load) (fun _ ↦ testPotential) (fun _ ↦ representedTrial)
    (fun _ ↦ flow) (threshold := 4 / 49) (by norm_num) (fun _ ↦ zero_le_one)
    (by intro e _; simp [unit, graph]) within (fun _ ↦ feasible) (fun _ ↦ zeroOff)
  simp only [test_floor, trial_terms, one_mul, Finset.univ_unique, Finset.sum_singleton] at bound
  have center := encloses (1 / 3) (by linarith only [bound])
  have outside := encloses (7 / 12) (by norm_num; linarith only [bound])
  norm_num at center outside
  exact ⟨center, by linarith only [outside.2]⟩

private theorem cap_one_flow (reads : Finset (Fin 5)) (flow : Fin 5 → ℝ)
    (within : (reads \ base).card ≤ 1) (feasible : unit.divergence flow = load)
    (zeroOff : ∀ e ∉ base ∪ reads, flow e = 0) : flow = direct := by
  have missing : (2 : Fin 5) ∉ reads ∨ (3 : Fin 5) ∉ reads := by
    by_contra both
    push Not at both
    have pair : ({2, 3} : Finset (Fin 5)) ⊆ reads \ base := by
      intro e member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨both.1, by decide⟩
      · exact Finset.mem_sdiff.mpr ⟨both.2, by decide⟩
    have enough := Finset.card_le_card pair
    have two : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
    omega
  have branch := flow_eq_branchFlow flow feasible
  have stopped : flow 1 = 0 := by
    rcases missing with missing | missing
    · have eq : flow 2 = flow 1 := congrFun branch (2 : Fin 5)
      rw [← eq]
      exact zeroOff 2 (by simp [missing]; decide)
    · have eq : flow 3 = flow 1 := congrFun branch (3 : Fin 5)
      rw [← eq]
      exact zeroOff 3 (by simp [missing]; decide)
  calc
    flow = branchFlow (flow 1) := branch
    _ = direct := by simp [stopped, branchFlow, direct]

/-- With one distinct extra read the four-edge detour is broken. The base flow
attains energy one, so the cap certificate has a genuine integrality gap. -/
theorem integer_optimum_at_one :
    unit.divergence direct = load ∧ (∀ e ∉ base, direct e = 0) ∧ unit.energy direct = 1 ∧
      ∀ (reads : Finset (Fin 5)) (flow : Fin 5 → ℝ),
        (reads \ base).card ≤ 1 → unit.divergence flow = load →
        (∀ e ∉ base ∪ reads, flow e = 0) → unit.energy flow = 1 := by
  have direct_energy : unit.energy direct = 1 := by
    norm_num [unit, graph, direct, Graph.energy, Graph.energyPair, Fin.sum_univ_succ,
      cons_val, head_cons, tail_cons]
  refine ⟨?_, ?_, direct_energy, ?_⟩
  · rw [unit, graph_divergence]
    funext v
    fin_cases v <;> norm_num [direct, load, cons_val, cons_val_two, cons_val_three, cons_val_four,
      head_cons, tail_cons]
  · intro e outside
    fin_cases e <;> first | exact (outside (by decide)).elim | rfl
  · intro reads flow within feasible zeroOff
    rwa [cap_one_flow reads flow within feasible zeroOff]

private def projectedSource : Witness unit (unit.divergence direct) where
  flow := direct
  potential := representedTrial
  feasible := rfl

private theorem marked_load : unit.edgeLoad 0 = load := by
  funext v
  fin_cases v <;>
    norm_num (config := { decide := true }) [Graph.edgeLoad, Graph.incidence, unit, graph, load,
      cons_val, cons_val_two, cons_val_three, cons_val_four, head_cons, tail_cons]

private theorem source_values :
    projectedSource.gapSq = 1 / 3 ∧ projectedSource.edgeTrial 0 representedTrial = 2 / 3 := by
  have load_work : load ⬝ᵥ representedTrial = 2 / 3 := by
    norm_num [load, representedTrial, dotProduct, Fin.sum_univ_succ, cons_val, cons_val_two,
      cons_val_three, cons_val_four, head_cons, tail_cons]
  have gap := projectedSource.gap_eq_energy_interval_width projectedSource.exactCorrection
  change projectedSource.gapSq = unit.energy direct -
    (2 * (unit.divergence direct ⬝ᵥ representedTrial) - unit.energy (unit.gradient representedTrial)) at gap
  have direct_work : unit.divergence direct ⬝ᵥ representedTrial = load ⬝ᵥ representedTrial :=
    congrArg (fun b ↦ b ⬝ᵥ representedTrial) integer_optimum_at_one.1
  rw [direct_work, integer_optimum_at_one.2.2.1] at gap
  have defect_work : projectedSource.loadDefect ⬝ᵥ representedTrial = 0 := by
    change unit.divergence (direct - unit.gradient representedTrial) ⬝ᵥ representedTrial = 0
    rw [unit.divergence_sub, sub_dotProduct, integer_optimum_at_one.1,
      ← unit.pair_gradient (unit.gradient representedTrial) representedTrial]
    change (load ⬝ᵥ representedTrial) - unit.energy (unit.gradient representedTrial) = 0
    linarith only [load_work, trial_terms]
  have marked_work := unit.edgeLoad_work 0 representedTrial
  rw [marked_load, load_work] at marked_work
  change (2 : ℝ) / 3 = 1 * unit.gradient representedTrial 0 at marked_work
  refine ⟨by linarith only [gap, trial_terms], ?_⟩
  rw [Witness.edgeTrial, defect_work, zero_div, add_zero]
  change unit.gradient representedTrial 0 = 2 / 3
  linarith only [marked_work]

/-- The direct unit source with the represented projection has budget and
restored-current center one third for every feasible probe at the same trial. -/
theorem source_restored_current_in_scalar_model (flow : Fin 5 → ℝ)
    (feasible : unit.divergence flow = load) (correction : Correction unit (unit.divergence direct)) :
    (direct 0 - correction.current 0 - 1 / 3) ^ 2 ≤
      (1 / 3) * unit.energy (flow - unit.gradient representedTrial) := by
  let probe : Witness unit (unit.edgeLoad 0) :=
    ⟨flow, representedTrial, feasible.trans marked_load.symm⟩
  let gamma := unit.energy (flow - unit.gradient representedTrial)
  have certified := projectedSource.certified_edge_current 0 probe
    (delta := 1 / 3) (gamma := gamma) source_values.1.le le_rfl
  have center : direct 0 - projectedSource.edgeTrial 0 representedTrial = 1 / 3 := by
    rw [source_values.2]
    norm_num [direct]
  change direct 0 - projectedSource.exactCorrection.current 0 ∈ Set.Icc
    (direct 0 - projectedSource.edgeTrial 0 representedTrial - Real.sqrt ((1 / 3) * gamma) / 1)
    (direct 0 - projectedSource.edgeTrial 0 representedTrial + Real.sqrt ((1 / 3) * gamma) / 1) at certified
  simp only [center, div_one] at certified
  have signed : |direct 0 - projectedSource.exactCorrection.current 0 - 1 / 3| ≤
      Real.sqrt ((1 / 3) * gamma) :=
    abs_le.mpr ⟨by linarith only [certified.1], by linarith only [certified.2]⟩
  have squared := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 signed
  rw [sq_abs, Real.sq_sqrt (mul_nonneg (by norm_num) (unit.energy_nonneg _)),
    projectedSource.exactCorrection.current_unique correction] at squared
  exact squared

/-- Fractional design of the two middle edges. Their active series branch has
resistance `2 + 1/x + 1/y`; the displayed fraction also covers one missing edge. -/
def fractionalResistance (x y : ℝ) : ℝ :=
  if x + y = 0 then 1 else (2 * x * y + x + y) / (3 * x * y + x + y)

theorem fractional_optimum_at_one :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → (6 / 7 : ℝ) ≤ fractionalResistance x y) ∧
      fractionalResistance (1 / 2) (1 / 2) = 6 / 7 := by
  refine ⟨?_, by norm_num [fractionalResistance]⟩
  intro x y x_nonneg y_nonneg within
  unfold fractionalResistance
  split_ifs with zero
  · norm_num
  have sum_nonneg : 0 ≤ x + y := add_nonneg x_nonneg y_nonneg
  have denom_pos : 0 < 3 * x * y + x + y := by
    have sum_pos := lt_of_le_of_ne sum_nonneg (Ne.symm zero)
    nlinarith only [sum_pos, mul_nonneg x_nonneg y_nonneg]
  rw [le_div_iff₀ denom_pos]
  have square_le := mul_le_mul_of_nonneg_left within sum_nonneg
  nlinarith only [square_le, sq_nonneg (x - y)]

/-- Absent edges keep a positive placeholder in the graph representation.
Their currents are constrained to zero by `FractionalFeasible`. -/
private def resistanceAtShare (share : ℝ) : ℝ :=
  if 0 < share then 1 / share else 1

private theorem resistanceAtShare_pos (share : ℝ) : 0 < resistanceAtShare share := by
  unfold resistanceAtShare
  split_ifs with positive
  · exact one_div_pos.mpr positive
  · exact zero_lt_one

/-- The two middle records have conductances equal to their purchased shares
on positive purchases. The three base records stay unit. -/
def fractionalGraph (x y : ℝ) : Graph (Fin 5) (Fin 5) :=
  graph ![1, 1, resistanceAtShare x, resistanceAtShare y, 1] (by
    intro e
    fin_cases e <;> first | exact zero_lt_one | exact resistanceAtShare_pos _)

/-- A feasible purchase has nonnegative shares and a balanced flow with zero
current on each absent record. -/
structure FractionalFeasible (x y : ℝ) (flow : Fin 5 → ℝ) : Prop where
  xNonneg : 0 ≤ x
  yNonneg : 0 ≤ y
  balance : (fractionalGraph x y).divergence flow = load
  zeroOnFirstAbsent : x = 0 → flow 2 = 0
  zeroOnSecondAbsent : y = 0 → flow 3 = 0

theorem negative_purchase_infeasible {x y : ℝ} {flow : Fin 5 → ℝ}
    (negative : x < 0 ∨ y < 0) : ¬ FractionalFeasible x y flow := by
  intro feasible
  rcases negative with neg | neg
  · exact (not_lt_of_ge feasible.xNonneg) neg
  · exact (not_lt_of_ge feasible.yNonneg) neg

private theorem branchFlow_energy (x y branch : ℝ) :
    (fractionalGraph x y).energy (branchFlow branch) =
      (1 - branch) ^ 2 + (2 + resistanceAtShare x + resistanceAtShare y) * branch ^ 2 := by
  norm_num [fractionalGraph, graph, Graph.energy, Graph.energyPair, branchFlow, Fin.sum_univ_succ,
    cons_val, cons_val_two, cons_val_three, cons_val_four, head_cons, tail_cons]
  ring

private theorem fractional_energy (x y : ℝ) (flow : Fin 5 → ℝ) (feasible : unit.divergence flow = load) :
    (fractionalGraph x y).energy flow =
      (1 - flow 1) ^ 2 + (2 + resistanceAtShare x + resistanceAtShare y) * flow 1 ^ 2 := by
  calc
    _ = (fractionalGraph x y).energy (branchFlow (flow 1)) :=
      congrArg (fractionalGraph x y).energy (flow_eq_branchFlow flow feasible)
    _ = _ := branchFlow_energy x y (flow 1)

private theorem fractional_boundary_flow {x y : ℝ} {flow : Fin 5 → ℝ} (missing : x = 0 ∨ y = 0)
    (feasible : FractionalFeasible x y flow) : flow = direct := by
  rcases missing with zero | zero
  · apply cap_one_flow {3} flow (by decide) feasible.balance
    intro e outside
    fin_cases e <;> first | exact (outside (by decide)).elim | exact feasible.zeroOnFirstAbsent zero
  · apply cap_one_flow {2} flow (by decide) feasible.balance
    intro e outside
    fin_cases e <;> first | exact (outside (by decide)).elim | exact feasible.zeroOnSecondAbsent zero

private theorem fractional_boundary_resistance {x y : ℝ} (missing : x = 0 ∨ y = 0) :
    fractionalResistance x y = 1 := by
  rcases missing with rfl | rfl <;> simp [fractionalResistance]

private theorem series_parallel_formula {x y : ℝ} (x_pos : 0 < x) (y_pos : 0 < y) :
    fractionalResistance x y = (2 + 1 / x + 1 / y) / (1 + (2 + 1 / x + 1 / y)) := by
  have sum_pos := add_pos x_pos y_pos
  have numerator_scale_pos : 0 < 3 * x * y + x + y := by
    nlinarith only [sum_pos, mul_pos x_pos y_pos]
  have denominator_pos : 0 < 1 + (2 + 1 / x + 1 / y) := by
    linarith only [one_div_pos.mpr x_pos, one_div_pos.mpr y_pos]
  rw [fractionalResistance, if_neg sum_pos.ne']
  field_simp [x_pos.ne', y_pos.ne', numerator_scale_pos.ne', denominator_pos.ne']
  ring

private theorem branch_square (length branch : ℝ) (denom_pos : 0 < 1 + length) :
    (1 - branch) ^ 2 + length * branch ^ 2 =
      length / (1 + length) + (1 + length) * (branch - 1 / (1 + length)) ^ 2 := by
  field_simp [denom_pos.ne']
  ring

/-- The scalar formula is the attained graph minimum for every nonnegative
purchase pair. At a zero purchase the corresponding singleton cut is enforced. -/
theorem fractional_graph_minimum (x y : ℝ) (x_nonneg : 0 ≤ x) (y_nonneg : 0 ≤ y) :
    (∃ flow, FractionalFeasible x y flow ∧ (fractionalGraph x y).energy flow = fractionalResistance x y) ∧
      ∀ flow, FractionalFeasible x y flow → fractionalResistance x y ≤ (fractionalGraph x y).energy flow := by
  by_cases missing : x = 0 ∨ y = 0
  · have direct_feasible : FractionalFeasible x y direct :=
      ⟨x_nonneg, y_nonneg, integer_optimum_at_one.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have direct_optimal : (fractionalGraph x y).energy direct = fractionalResistance x y := by
      rw [fractional_energy x y direct integer_optimum_at_one.1, fractional_boundary_resistance missing]
      norm_num [direct]
    refine ⟨⟨direct, direct_feasible, direct_optimal⟩, ?_⟩
    intro flow feasible
    rw [fractional_boundary_flow missing feasible, direct_optimal]
  have x_pos := lt_of_le_of_ne x_nonneg (Ne.symm (fun zero ↦ missing (Or.inl zero)))
  have y_pos := lt_of_le_of_ne y_nonneg (Ne.symm (fun zero ↦ missing (Or.inr zero)))
  let length : ℝ := 2 + 1 / x + 1 / y
  have denom_pos : 0 < 1 + length := by
    dsimp [length]
    linarith only [one_div_pos.mpr x_pos, one_div_pos.mpr y_pos]
  have value : fractionalResistance x y = length / (1 + length) :=
    series_parallel_formula x_pos y_pos
  have energy (branch : ℝ) :
      (fractionalGraph x y).energy (branchFlow branch) =
        fractionalResistance x y + (1 + length) * (branch - 1 / (1 + length)) ^ 2 := by
    rw [branchFlow_energy, resistanceAtShare, if_pos x_pos, resistanceAtShare, if_pos y_pos, value]
    exact branch_square length branch denom_pos
  let branch : ℝ := 1 / (1 + length)
  refine ⟨⟨branchFlow branch, ⟨x_nonneg, y_nonneg, branchFlow_feasible branch,
    fun zero ↦ (x_pos.ne' zero).elim, fun zero ↦ (y_pos.ne' zero).elim⟩, ?_⟩, ?_⟩
  · rw [energy]
    simp [branch]
  · intro flow feasible
    calc
      fractionalResistance x y ≤
          fractionalResistance x y + (1 + length) * (flow 1 - 1 / (1 + length)) ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg denom_pos.le (sq_nonneg _))
      _ = (fractionalGraph x y).energy (branchFlow (flow 1)) := (energy (flow 1)).symm
      _ = (fractionalGraph x y).energy flow :=
        congrArg (fractionalGraph x y).energy (flow_eq_branchFlow flow feasible.balance).symm

def halfPurchaseFlow : Fin 5 → ℝ := branchFlow (1 / 7)

/-- At half on each optional record, the direct current is six sevenths and
every detour edge carries one seventh. -/
theorem half_purchase_witness :
    FractionalFeasible (1 / 2) (1 / 2) halfPurchaseFlow ∧
      (fractionalGraph (1 / 2) (1 / 2)).energy halfPurchaseFlow = 6 / 7 := by
  refine ⟨⟨by norm_num, by norm_num, branchFlow_feasible (1 / 7), by norm_num, by norm_num⟩, ?_⟩
  rw [halfPurchaseFlow, branchFlow_energy]
  norm_num [resistanceAtShare]

/-- The closed unit purchase budget has attained fractional graph energy
six sevenths, against the discrete optimum one on the original unit graph. -/
theorem fractional_graph_optimum_at_one :
    (∀ x y : ℝ, x + y ≤ 1 →
      ∀ flow, FractionalFeasible x y flow → (6 / 7 : ℝ) ≤ (fractionalGraph x y).energy flow) ∧
    FractionalFeasible (1 / 2) (1 / 2) halfPurchaseFlow ∧
      (fractionalGraph (1 / 2) (1 / 2)).energy halfPurchaseFlow = 6 / 7 := by
  refine ⟨?_, half_purchase_witness⟩
  intro x y within flow feasible
  exact (fractional_optimum_at_one.1 x y feasible.xNonneg feasible.yNonneg within).trans
    ((fractional_graph_minimum x y feasible.xNonneg feasible.yNonneg).2 flow feasible)

end Detour

namespace SharedCap

/-- Two independent demands on a connected graph, each with a private
parallel optional edge. -/
def graph : Graph (Fin 3) (Fin 4) where
  tail _ := 0
  head := ![1, 2, 1, 2]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

def base : Finset (Fin 4) := {0, 1}

def load (i : Fin 2) : Fin 3 → ℝ := ![![-1, 1, 0], ![-1, 0, 1]] i

private def testPotential (voltage : ℝ) (i : Fin 2) : Fin 3 → ℝ :=
  ![![0, voltage, 0], ![0, 0, voltage]] i

def splitFlow (i : Fin 2) : Fin 4 → ℝ := ![![1 / 2, 0, 1 / 2, 0], ![0, 1 / 2, 0, 1 / 2]] i

def privateReads (i : Fin 2) : Finset (Fin 4) := ![{2}, {3}] i

private theorem optional : (Finset.univ \ base) = {2, 3} := by decide

private theorem common_floor :
    weightedCapEnergyFloor graph base 1 (fun _ ↦ 1) (fun _ ↦ 1) load (testPotential (2 / 3))
      (4 / 9) = 4 / 3 := by
  rw [weightedCapEnergyFloor, optional, base, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    thresholdBudget, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  norm_num [graph, load, testPotential, weightedEdgeScore, edgeScore, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_three, cons_val, cons_val_two, cons_val_three, head_cons, tail_cons]

/-- Summing the optional scores before charging the cap gives a floor
strictly above the sum of the two independently attainable energies. -/
theorem common_energy_lower (reads : Finset (Fin 4)) (flow : Fin 2 → Fin 4 → ℝ)
    (within : (reads \ base).card ≤ 1) (feasible : ∀ i, graph.divergence (flow i) = load i)
    (zeroOff : ∀ i e, e ∉ base ∪ reads → flow i e = 0) :
    (4 / 3 : ℝ) ≤ ∑ i, graph.energy (flow i) := by
  have bound := weightedCapEnergyFloor_le_energy graph base reads 1 (fun _ ↦ 1) (fun _ ↦ 1)
    load (testPotential (2 / 3)) flow (threshold := 4 / 9) (by norm_num) (fun _ ↦ zero_le_one)
    (by intro e _; simp [graph]) within feasible zeroOff
  simpa only [common_floor, one_mul] using bound

theorem separate_attainments (i : Fin 2) :
    (privateReads i \ base).card ≤ 1 ∧ graph.divergence (splitFlow i) = load i ∧
      (∀ e ∉ base ∪ privateReads i, splitFlow i e = 0) ∧ graph.energy (splitFlow i) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · funext v
    fin_cases i <;> fin_cases v <;>
      norm_num (config := { decide := true }) [graph, Graph.divergence, Graph.incidence, splitFlow,
        load, mulVec, dotProduct, Fin.sum_univ_succ, cons_val, cons_val_two, cons_val_three,
        head_cons, tail_cons]
  · intro e outside
    fin_cases i <;> fin_cases e <;> first | exact (outside (by decide)).elim | rfl
  · fin_cases i <;>
      norm_num [graph, Graph.energy, Graph.energyPair, splitFlow, Fin.sum_univ_succ, cons_val,
        cons_val_two, cons_val_three, head_cons, tail_cons]

/-- Keeping ID two alone misses a higher score at original ID three. The
resulting purported lower bound exceeds the energy of a feasible one-read flow. -/
theorem omitted_edge_breaks_guess :
    let q := testPotential (1 / 2) 1
    let score := edgeScore graph (fun _ ↦ 1) q
    score 2 = 0 ∧ score 3 = 1 / 4 ∧
      graph.energy (splitFlow 1) <
        2 * (load 1 ⬝ᵥ q) - (∑ e ∈ base, score e) - (∑ e ∈ ({2} : Finset (Fin 4)), score e) := by
  dsimp only
  rw [(separate_attainments 1).2.2.2, base, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  norm_num [graph, load, testPotential, edgeScore, dotProduct, Fin.sum_univ_three, cons_val,
    cons_val_two, cons_val_three, head_cons, tail_cons]

end SharedCap

end

/-- info: 'Mhd.ExteriorReadBudget.sum_le_thresholdBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_le_thresholdBudget

/-- info: 'Mhd.ExteriorReadBudget.weightedCapEnergyFloor_le_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedCapEnergyFloor_le_energy

/-- info: 'Mhd.ExteriorReadBudget.weightedCapEnergyFloor_le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedCapEnergyFloor_le_gap

/-- info: 'Mhd.ExteriorReadBudget.Detour.six_sevenths_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.six_sevenths_lower

/-- info: 'Mhd.ExteriorReadBudget.Detour.scalar_model_unresolved_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.scalar_model_unresolved_at_one

/-- info: 'Mhd.ExteriorReadBudget.Detour.integer_optimum_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.integer_optimum_at_one

/-- info: 'Mhd.ExteriorReadBudget.Detour.source_restored_current_in_scalar_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.source_restored_current_in_scalar_model

/-- info: 'Mhd.ExteriorReadBudget.Detour.fractional_optimum_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.fractional_optimum_at_one

/-- info: 'Mhd.ExteriorReadBudget.Detour.fractional_graph_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.fractional_graph_minimum

/-- info: 'Mhd.ExteriorReadBudget.Detour.half_purchase_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.half_purchase_witness

/-- info: 'Mhd.ExteriorReadBudget.Detour.fractional_graph_optimum_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Detour.fractional_graph_optimum_at_one

/-- info: 'Mhd.ExteriorReadBudget.SharedCap.common_energy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SharedCap.common_energy_lower

/-- info: 'Mhd.ExteriorReadBudget.SharedCap.omitted_edge_breaks_guess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SharedCap.omitted_edge_breaks_guess

end Mhd.ExteriorReadBudget
