import Navier.LocalVelocity.Certificate

/-! Residual currents and energy bounds from a finite grounded forest. -/

namespace Navier.SharedPrimal

open LocalVelocity
open scoped BigOperators

variable {V E : Type*}

/-- Each active vertex has a parent edge and a finite path to ground. `forward`
specifies whether the graph's orientation of that edge points toward ground. -/
structure GroundedForest (G : GroundedGraph V E) where
  parent : V → Option V
  edge : V → E
  edge_injective : Function.Injective edge
  forward : V → Bool
  connects : ∀ v, if forward v then G.tail (edge v) = v ∧ G.head (edge v) = parent v
    else G.head (edge v) = some v ∧ parent v = some (G.tail (edge v))
  path : V → List V
  path_eq : ∀ v, path v = v :: (parent v).elim [] path

namespace GroundedForest

variable {G : GroundedGraph V E} (T : GroundedForest G)

theorem parent_path_length_lt {v p : V} (h : T.parent v = some p) :
    (T.path p).length < (T.path v).length := by
  rw [T.path_eq v, h]
  simp

theorem parent_ne_self (v : V) : T.parent v ≠ some v :=
  fun h => (lt_irrefl _) (T.parent_path_length_lt h)

private theorem mem_path_length_le (v w : V) (h : w ∈ T.path v) :
    (T.path w).length ≤ (T.path v).length := by
  rw [T.path_eq v, List.mem_cons] at h
  rcases h with rfl | h
  · exact le_rfl
  cases hp : T.parent v with
  | none => simp [hp] at h
  | some p =>
    exact (mem_path_length_le p w (by simpa [hp] using h)).trans
      (T.parent_path_length_lt hp).le
termination_by (T.path v).length
decreasing_by exact T.parent_path_length_lt hp

theorem path_nodup (v : V) : (T.path v).Nodup := by
  rw [T.path_eq v]
  cases hp : T.parent v with
  | none => simp
  | some p =>
    refine List.nodup_cons.mpr ⟨?_, path_nodup p⟩
    exact fun h => (not_le_of_gt (T.parent_path_length_lt hp)) (T.mem_path_length_le p v h)
termination_by (T.path v).length
decreasing_by exact T.parent_path_length_lt hp

/-- The direction of a routed unit relative to its parent edge's graph orientation. -/
def direction (v : V) : ℝ := if T.forward v then 1 else -1

private theorem direction_sq (v : V) : T.direction v ^ 2 = 1 := by
  cases h : T.forward v <;> norm_num [direction, h]

section Finite

variable [DecidableEq V] [DecidableEq E]

/-- The set of graph edges on a vertex's path to ground. -/
def pathEdges (v : V) : Finset E := (T.path v).toFinset.image T.edge

theorem edge_mem_pathEdges {u v : V} : T.edge u ∈ T.pathEdges v ↔ u ∈ T.path v := by
  simp [pathEdges, T.edge_injective.eq_iff]

/-- The actual active subtree below an edge, empty for an unused edge. -/
def subtree [Fintype V] (e : E) : Finset V := Finset.univ.filter fun v => e ∈ T.pathEdges v

def subtreeSize [Fintype V] (e : E) : ℕ := (T.subtree e).card

/-- Sum of resistance times actual subtree size along one path to ground. -/
noncomputable def pathWeight [Fintype V] (v : V) : ℝ :=
  ∑ e ∈ T.pathEdges v, (T.subtreeSize e : ℝ) / G.conductance e

private def edgeUnit (v : V) (e : E) : ℝ := if e = T.edge v then T.direction v else 0

omit [DecidableEq E] in
private theorem incidence_direction (v x : V) :
    G.incidence (T.edge v) x * T.direction v =
      (if v = x then 1 else 0) - (if T.parent v = some x then 1 else 0) := by
  have h := T.connects v
  cases hd : T.forward v <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h
  · rcases h with ⟨head, parent⟩
    simp only [GroundedGraph.incidence, direction, hd, if_false, Bool.false_eq_true, head,
      parent, Option.some.injEq]
    ring
  · rcases h with ⟨tail, head⟩
    simp [GroundedGraph.incidence, direction, hd, tail, head]

private theorem edgeUnit_divergence [Fintype E] (v x : V) :
    G.divergence (T.edgeUnit v) x =
      (if v = x then 1 else 0) - (if T.parent v = some x then 1 else 0) := by
  simp only [GroundedGraph.divergence, edgeUnit, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  exact T.incidence_direction v x

/-- One unit routed from an active vertex to ground, with signs in the graph orientation. -/
noncomputable def unitPath (v : V) (e : E) : ℝ := ∑ u ∈ (T.path v).toFinset, T.edgeUnit u e

private theorem unitPath_step (v : V) (e : E) :
    T.unitPath v e = T.edgeUnit v e + (T.parent v).elim 0 (fun p => T.unitPath p e) := by
  have fresh := List.nodup_cons.mp (T.path_eq v ▸ T.path_nodup v)
  unfold unitPath
  conv_lhs => rw [T.path_eq v]
  cases hp : T.parent v with
  | none => simp
  | some p =>
    simp only [hp, Option.elim] at fresh
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using fresh.1)]
    rfl

/-- The internal vertices cancel and ground absorbs the only other endpoint. -/
theorem unitPath_feasible [Fintype E] (v x : V) :
    G.divergence (T.unitPath v) x = if v = x then 1 else 0 := by
  have step := T.unitPath_step v
  cases hp : T.parent v with
  | none =>
    simp only [hp, Option.elim, add_zero] at step
    simp_rw [GroundedGraph.divergence, step]
    simpa [GroundedGraph.divergence, hp] using T.edgeUnit_divergence v x
  | some p =>
    have rest := unitPath_feasible p x
    simp only [hp, Option.elim] at step
    simp_rw [GroundedGraph.divergence, step, mul_add, Finset.sum_add_distrib]
    change G.divergence (T.edgeUnit v) x + G.divergence (T.unitPath p) x = _
    rw [T.edgeUnit_divergence, rest]
    simp [hp]
termination_by (T.path v).length
decreasing_by exact T.parent_path_length_lt hp

variable [Fintype V]

/-- Superpose the unit paths with the signed residuals as coefficients. -/
noncomputable def treeCurrent (r : V → ℝ) (e : E) : ℝ := ∑ v, T.unitPath v e * r v

/-- On a parent edge the routed current is the sum of exactly the active subtree's loads,
with the sign set by the edge orientation. -/
theorem treeCurrent_edge (r : V → ℝ) (v : V) :
    T.treeCurrent r (T.edge v) = T.direction v * ∑ u ∈ T.subtree (T.edge v), r u := by
  have unit (u : V) : T.unitPath u (T.edge v) = if v ∈ T.path u then T.direction v else 0 := by
    simp [unitPath, edgeUnit, T.edge_injective.eq_iff]
  simp only [treeCurrent, unit, subtree, Finset.sum_filter, edge_mem_pathEdges, ite_mul,
    zero_mul, Finset.mul_sum, mul_ite, mul_zero]

theorem treeCurrent_feasible [Fintype E] (r : V → ℝ) : G.divergence (T.treeCurrent r) = r := by
  funext x
  calc
    _ = ∑ v, G.divergence (T.unitPath v) x * r v := by
      simp only [GroundedGraph.divergence, treeCurrent, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = r x := by simp [T.unitPath_feasible, ite_mul]

private theorem treeCurrent_zero (r : V → ℝ) (e : E) (missing : ∀ v, e ≠ T.edge v) :
    T.treeCurrent r e = 0 := by
  simp [treeCurrent, unitPath, edgeUnit, missing]

/-- Counting the active vertices in a subtree gives one for its root and the counts from
all immediate children. This is conservation of the unit load on the constructed forest. -/
theorem subtreeSize_eq_one_add_children [Fintype E] (v : V) :
    T.subtreeSize (T.edge v) = 1 +
      ∑ w ∈ Finset.univ.filter (fun w => T.parent w = some v), T.subtreeSize (T.edge w) := by
  let one : V → ℝ := fun _ => 1
  have feasible : G.divergence (T.treeCurrent one) v = 1 := congrFun (T.treeCurrent_feasible one) v
  have conservation : (1 : ℝ) = (T.subtreeSize (T.edge v) : ℝ) -
      ∑ w ∈ Finset.univ.filter (fun w => T.parent w = some v), (T.subtreeSize (T.edge w) : ℝ) := by
    calc
      (1 : ℝ) = ∑ e, G.incidence e v * T.treeCurrent one e := feasible.symm
      _ = ∑ w, G.incidence (T.edge w) v * T.treeCurrent one (T.edge w) := by
        rw [← Finset.sum_image (f := fun e => G.incidence e v * T.treeCurrent one e)
          (fun _ _ _ _ h => T.edge_injective h)]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        rw [T.treeCurrent_zero one e (fun w h => he (Finset.mem_image.mpr
          ⟨w, Finset.mem_univ w, h.symm⟩)), mul_zero]
      _ = _ := by
        simp_rw [T.treeCurrent_edge, ← mul_assoc, T.incidence_direction]
        simp only [one, Finset.sum_const, nsmul_eq_mul, mul_one, subtreeSize, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _), Finset.sum_filter]
  have castEq : (T.subtreeSize (T.edge v) : ℝ) = 1 +
      ∑ w ∈ Finset.univ.filter (fun w => T.parent w = some v), (T.subtreeSize (T.edge w) : ℝ) := by
    linarith
  exact_mod_cast castEq

private theorem treeCurrent_sq_le_subtree (r : V → ℝ) (e : E) :
    T.treeCurrent r e ^ 2 ≤ (T.subtreeSize e : ℝ) * ∑ v ∈ T.subtree e, r v ^ 2 := by
  by_cases selected : ∃ v, T.edge v = e
  · obtain ⟨v, rfl⟩ := selected
    rw [T.treeCurrent_edge, mul_pow, T.direction_sq, one_mul]
    have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (T.subtree (T.edge v))
      (r := r) (f := fun _ => (1 : ℝ)) (g := fun u => r u ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [subtreeSize] using cauchy
  · have missing (v : V) : e ≠ T.edge v := fun h => selected ⟨v, h.symm⟩
    rw [T.treeCurrent_zero r e missing, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Apply Cauchy–Schwarz once per subtree and exchange the finite edge and vertex sums. -/
theorem treeEnergy_bound [Fintype E] (r : V → ℝ) :
    G.currentEnergy (T.treeCurrent r) ≤ ∑ v, r v ^ 2 * T.pathWeight v := by
  calc
    _ ≤ ∑ e, ((T.subtreeSize e : ℝ) / G.conductance e) * (∑ v ∈ T.subtree e, r v ^ 2) := by
      apply Finset.sum_le_sum
      intro e _
      rw [div_mul_eq_mul_div, mul_comm (T.subtreeSize e : ℝ)]
      exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using T.treeCurrent_sq_le_subtree r e)
        (G.conductance_pos e).le
    _ = ∑ e, ∑ v, if e ∈ T.pathEdges v then r v ^ 2 * ((T.subtreeSize e : ℝ) / G.conductance e)
        else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [subtree, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_comm (_ / _) (r v ^ 2)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, pathWeight, Finset.mul_sum]
      simp

theorem path_sum_le_sharedBound (r : V → ℝ) (C : ℝ) (bounds : ∀ v, T.pathWeight v ≤ C) :
    (∑ v, r v ^ 2 * T.pathWeight v) ≤ C * ∑ v, r v ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (bounds v) (sq_nonneg _)

/-- A solution's ohmic current attains the minimum energy by `feasible_energy_eq`.
Its energy is bounded by the constructed tree current and then by the shared path bound. -/
theorem minimum_le_sharedBound [Fintype E] (r : V → ℝ) (x : V → ℝ) (solves : G.apply x = r)
    (C : ℝ) (bounds : ∀ v, T.pathWeight v ≤ C) :
    G.potentialEnergy x ≤ G.currentEnergy (T.treeCurrent r) ∧
      G.currentEnergy (T.treeCurrent r) ≤ (∑ v, r v ^ 2 * T.pathWeight v) ∧
      (∑ v, r v ^ 2 * T.pathWeight v) ≤ C * ∑ v, r v ^ 2 := by
  exact ⟨G.potentialEnergy_le_currentEnergy x _ ((T.treeCurrent_feasible r).trans solves.symm),
    T.treeEnergy_bound r, T.path_sum_le_sharedBound r C bounds⟩

end Finite
end GroundedForest
end Navier.SharedPrimal
