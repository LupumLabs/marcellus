import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Power and a primal and dual gap on a closed resistive graph

The incidence convention is net inflow, with a minus sign at the tail and a plus sign at the
head. Conductance is positive and diagonal. The force is the negative transpose of the
velocity-to-emf map in the same coordinate pairing used to compute work. This is an exact
finite model for the closed steady case of the operator in `src/maxwell.rs`.
-/

namespace Navier.Semantics.ResistiveGraph

open scoped BigOperators Matrix

/-- Every endpoint is an internal vertex. The edge conductance includes the face geometry. -/
structure Graph (K Vertex Edge : Type*) [Zero K] [LT K] where
  tail : Edge → Vertex
  head : Edge → Vertex
  conductance : Edge → K
  conductance_pos : ∀ edge, 0 < conductance edge

namespace Graph

variable {K Vertex Edge : Type*} [Field K] [LinearOrder K]
variable (g : Graph K Vertex Edge)

/-- Incidence maps edge currents to net inflows at vertices. -/
def incidence [DecidableEq Vertex] : Matrix Vertex Edge K :=
  fun vertex edge =>
    (if g.head edge = vertex then 1 else 0) - (if g.tail edge = vertex then 1 else 0)

def gradient [DecidableEq Vertex] [Fintype Vertex] (φ : Vertex → K) : Edge → K :=
  g.incidenceᵀ *ᵥ φ

def divergence [DecidableEq Vertex] [Fintype Edge] (i : Edge → K) : Vertex → K :=
  g.incidence *ᵥ i

def voltage [DecidableEq Vertex] [Fintype Vertex] (emf : Edge → K) (φ : Vertex → K) : Edge → K :=
  emf - g.gradient φ

def current [DecidableEq Vertex] [Fintype Vertex] (emf : Edge → K) (φ : Vertex → K) : Edge → K :=
  fun edge => g.conductance edge * g.voltage emf φ edge

def joule [Fintype Edge] (i : Edge → K) : K :=
  ∑ edge, i edge ^ 2 / g.conductance edge

/-- Voltage trial value. The potential may be arbitrary. -/
def upper [DecidableEq Vertex] [Fintype Vertex] [Fintype Edge]
    (emf : Edge → K) (ψ : Vertex → K) : K :=
  ∑ edge, g.conductance edge * g.voltage emf ψ edge ^ 2

/-- Current trial value. A lower bound requires the trial current to have zero divergence. -/
def lower [Fintype Edge] (emf j : Edge → K) : K :=
  2 * (emf ⬝ᵥ j) - g.joule j

section PositivePower

variable [IsStrictOrderedRing K]

theorem joule_nonneg [Fintype Edge] (i : Edge → K) : 0 ≤ g.joule i :=
  Finset.sum_nonneg fun edge _ => div_nonneg (sq_nonneg _) (g.conductance_pos edge).le

theorem joule_eq_zero_iff [Fintype Edge] (i : Edge → K) : g.joule i = 0 ↔ i = 0 := by
  constructor
  · intro zero
    have allZero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun edge (_ : edge ∈ (Finset.univ : Finset Edge)) =>
        div_nonneg (sq_nonneg (i edge)) (g.conductance_pos edge).le)).mp zero
    funext edge
    have sqZero := (div_eq_zero_iff.mp (allZero edge (Finset.mem_univ edge))).resolve_right
      (g.conductance_pos edge).ne'
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using sqZero)
  · rintro rfl
    simp [joule]

end PositivePower

section Potential

variable [DecidableEq Vertex] [Fintype Vertex]

theorem gradient_apply (φ : Vertex → K) (edge : Edge) :
    g.gradient φ edge = φ (g.head edge) - φ (g.tail edge) := by
  simp [gradient, incidence, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem current_add_gauge (emf : Edge → K) (φ shift : Vertex → K)
    (gauge : g.gradient shift = 0) :
    g.current emf (φ + shift) = g.current emf φ := by
  have gradient_eq : g.gradient (φ + shift) = g.gradient φ := by
    simp only [gradient, Matrix.mulVec_add] at gauge ⊢
    rw [gauge, add_zero]
  unfold current voltage
  rw [gradient_eq]

theorem current_eq_zero_iff (emf : Edge → K) (φ : Vertex → K) :
    g.current emf φ = 0 ↔ emf = g.gradient φ := by
  constructor
  · intro zero
    funext edge
    have product : g.conductance edge * (emf edge - g.gradient φ edge) = 0 :=
      congrFun zero edge
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (g.conductance_pos edge).ne')
  · rintro rfl
    funext edge
    change g.conductance edge * (g.gradient φ edge - g.gradient φ edge) = 0
    rw [sub_self, mul_zero]

variable [Fintype Edge]

theorem gradient_pairing (φ : Vertex → K) (i : Edge → K) :
    g.gradient φ ⬝ᵥ i = φ ⬝ᵥ g.divergence i := by
  rw [gradient, divergence, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private theorem voltage_pairing (emf : Edge → K) (φ : Vertex → K) {i : Edge → K}
    (feasible : g.divergence i = 0) :
    g.voltage emf φ ⬝ᵥ i = emf ⬝ᵥ i := by
  rw [voltage, sub_dotProduct, g.gradient_pairing, feasible, dotProduct_zero, sub_zero]

theorem upper_eq_joule_current (emf : Edge → K) (φ : Vertex → K) :
    g.upper emf φ = g.joule (g.current emf φ) := by
  unfold upper joule current
  refine Finset.sum_congr rfl fun edge _ => ?_
  field_simp [(g.conductance_pos edge).ne']

private theorem voltage_power_eq_upper (emf : Edge → K) (φ : Vertex → K) :
    g.voltage emf φ ⬝ᵥ g.current emf φ = g.upper emf φ := by
  unfold dotProduct current upper
  exact Finset.sum_congr rfl fun edge _ => by ring

/-- Net inflow zero eliminates all potential work. -/
theorem emf_power_eq_joule (emf : Edge → K) (φ : Vertex → K)
    (steady : g.divergence (g.current emf φ) = 0) :
    emf ⬝ᵥ g.current emf φ = g.joule (g.current emf φ) := by
  rw [← g.voltage_pairing emf φ steady, g.voltage_power_eq_upper, g.upper_eq_joule_current]

theorem lower_eq_joule_of_steady (emf : Edge → K) (φ : Vertex → K)
    (steady : g.divergence (g.current emf φ) = 0) :
    g.lower emf (g.current emf φ) = g.joule (g.current emf φ) := by
  rw [lower, g.emf_power_eq_joule emf φ steady]
  ring

/-- An arbitrary voltage trial and a feasible current trial differ by the exact residual power. -/
theorem gap (emf : Edge → K) (ψ : Vertex → K) (j : Edge → K)
    (feasible : g.divergence j = 0) :
    g.upper emf ψ - g.lower emf j = g.joule (j - g.current emf ψ) := by
  calc
    _ = g.upper emf ψ - (2 * (g.voltage emf ψ ⬝ᵥ j) - g.joule j) := by
      rw [lower, g.voltage_pairing emf ψ feasible]
    _ = ∑ edge, (g.conductance edge * g.voltage emf ψ edge ^ 2 -
          (2 * (g.voltage emf ψ edge * j edge) - j edge ^ 2 / g.conductance edge)) := by
      simp only [upper, joule, dotProduct, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = _ := by
      unfold joule
      refine Finset.sum_congr rfl fun edge _ => ?_
      simp only [Pi.sub_apply, current]
      field_simp [(g.conductance_pos edge).ne']
      ring

section Bounds

variable [IsStrictOrderedRing K]

theorem lower_le_upper (emf : Edge → K) (ψ : Vertex → K) (j : Edge → K)
    (feasible : g.divergence j = 0) :
    g.lower emf j ≤ g.upper emf ψ := by
  apply sub_nonneg.mp
  rw [g.gap emf ψ j feasible]
  exact g.joule_nonneg _

theorem gap_eq_zero_iff (emf : Edge → K) (ψ : Vertex → K) (j : Edge → K)
    (feasible : g.divergence j = 0) :
    g.upper emf ψ - g.lower emf j = 0 ↔ j = g.current emf ψ := by
  rw [g.gap emf ψ j feasible, g.joule_eq_zero_iff, sub_eq_zero]

/-- The exact potential and current attain the bounds. -/
theorem power_bounds (emf : Edge → K) (φ : Vertex → K)
    (steady : g.divergence (g.current emf φ) = 0) (ψ : Vertex → K) (j : Edge → K)
    (feasible : g.divergence j = 0) :
    g.lower emf j ≤ g.joule (g.current emf φ) ∧
      g.joule (g.current emf φ) ≤ g.upper emf ψ := by
  constructor
  · rw [← g.upper_eq_joule_current emf φ]
    exact g.lower_le_upper emf φ j feasible
  · rw [← g.lower_eq_joule_of_steady emf φ steady]
    exact g.lower_le_upper emf ψ (g.current emf φ) steady

theorem current_unique (emf : Edge → K) (φ ψ : Vertex → K)
    (steadyφ : g.divergence (g.current emf φ) = 0)
    (steadyψ : g.divergence (g.current emf ψ) = 0) :
    g.current emf φ = g.current emf ψ := by
  have leφ := g.lower_le_upper emf ψ (g.current emf φ) steadyφ
  rw [g.lower_eq_joule_of_steady emf φ steadyφ, g.upper_eq_joule_current] at leφ
  have leψ := g.lower_le_upper emf φ (g.current emf ψ) steadyψ
  rw [g.lower_eq_joule_of_steady emf ψ steadyψ, g.upper_eq_joule_current] at leψ
  apply (g.gap_eq_zero_iff emf ψ (g.current emf φ) steadyφ).mp
  rw [g.upper_eq_joule_current, g.lower_eq_joule_of_steady emf φ steadyφ,
    le_antisymm leψ leφ, sub_self]

theorem steady_joule_eq_zero_iff (emf : Edge → K) (φ : Vertex → K)
    (steady : g.divergence (g.current emf φ) = 0) :
    g.joule (g.current emf φ) = 0 ↔ ∃ ψ, emf = g.gradient ψ := by
  rw [g.joule_eq_zero_iff]
  constructor
  · intro zero
    exact ⟨φ, (g.current_eq_zero_iff emf φ).mp zero⟩
  · rintro ⟨ψ, gradientEmf⟩
    have zero := (g.current_eq_zero_iff emf ψ).mpr gradientEmf
    have feasible : g.divergence (g.current emf ψ) = 0 := by
      rw [zero]
      exact Matrix.mulVec_zero _
    exact (g.current_unique emf φ ψ steady feasible).trans zero

end Bounds

variable {Velocity : Type*} [Fintype Velocity]

/-- The negative adjoint of the velocity-to-emf map in the work pairing. -/
def lorentzForce (J : Matrix Edge Velocity K) (i : Edge → K) : Velocity → K :=
  -(Jᵀ *ᵥ i)

theorem lorentz_work_eq_neg_joule (J : Matrix Edge Velocity K) (u : Velocity → K)
    (φ : Vertex → K) (steady : g.divergence (g.current (J *ᵥ u) φ) = 0) :
    u ⬝ᵥ lorentzForce J (g.current (J *ᵥ u) φ) = -g.joule (g.current (J *ᵥ u) φ) := by
  rw [lorentzForce, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    g.emf_power_eq_joule (J *ᵥ u) φ steady]

end Potential
end Graph

namespace RingControl

def graph : Graph ℚ (Fin 4) (Fin 4) where
  tail := id
  head := ![1, 2, 3, 0]
  conductance _ := 1
  conductance_pos _ := zero_lt_one

def gradientPotential : Fin 4 → ℚ := ![0, 1, 2, 1]
def gradientEmf : Fin 4 → ℚ := ![1, 1, -1, -1]
def circulationEmf : Fin 4 → ℚ := ![1, 1, 1, 1]

theorem equal_local_squares :
    ∀ edge, gradientEmf edge ^ 2 = circulationEmf edge ^ 2 := by decide +kernel

theorem gradient_current : graph.current gradientEmf gradientPotential = 0 := by
  funext edge
  exact (show ∀ edge, graph.current gradientEmf gradientPotential edge = 0 by decide +kernel) edge

theorem circulation_current : graph.current circulationEmf 0 = (1 : Fin 4 → ℚ) := by
  funext edge
  exact (show ∀ edge, graph.current circulationEmf 0 edge = 1 by decide +kernel) edge

theorem gradient_steady : graph.divergence (graph.current gradientEmf gradientPotential) = 0 := by
  rw [gradient_current]
  exact Matrix.mulVec_zero _

theorem circulation_steady : graph.divergence (graph.current circulationEmf 0) = 0 := by
  rw [circulation_current]
  funext vertex
  exact (show ∀ vertex, graph.divergence (1 : Fin 4 → ℚ) vertex = 0 by decide +kernel) vertex

theorem gradient_power : graph.joule (graph.current gradientEmf gradientPotential) = 0 := by
  exact (graph.joule_eq_zero_iff _).mpr gradient_current

theorem circulation_power : graph.joule (graph.current circulationEmf 0) = 4 := by
  rw [circulation_current]
  decide +kernel

/-- A voltage trial and a zero-current trial have a positive gap around the true power of four. -/
theorem trial_gap :
    graph.lower circulationEmf 0 = 0 ∧ graph.upper circulationEmf gradientPotential = 8 ∧
      graph.joule (0 - graph.current circulationEmf gradientPotential) = 8 := by decide +kernel

def singleEdge : Fin 4 → ℚ := ![1, 0, 0, 0]

/-- An infeasible trial can give a false lower bound even with an exact upper value of zero. -/
theorem infeasible_trial :
    graph.divergence singleEdge 0 ≠ 0 ∧
      graph.upper gradientEmf gradientPotential = 0 ∧
      graph.lower gradientEmf singleEdge = 1 := by decide +kernel

end RingControl
end Navier.Semantics.ResistiveGraph

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.emf_power_eq_joule' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.emf_power_eq_joule

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.lorentz_work_eq_neg_joule' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.lorentz_work_eq_neg_joule

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.gap

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.power_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.power_bounds

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.current_add_gauge' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.current_add_gauge

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.current_unique' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.current_unique

/-- info: 'Navier.Semantics.ResistiveGraph.Graph.steady_joule_eq_zero_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.Graph.steady_joule_eq_zero_iff

/-- info: 'Navier.Semantics.ResistiveGraph.RingControl.equal_local_squares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.RingControl.equal_local_squares

/-- info: 'Navier.Semantics.ResistiveGraph.RingControl.gradient_power' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.RingControl.gradient_power

/-- info: 'Navier.Semantics.ResistiveGraph.RingControl.circulation_power' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.RingControl.circulation_power

/-- info: 'Navier.Semantics.ResistiveGraph.RingControl.trial_gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.RingControl.trial_gap

/-- info: 'Navier.Semantics.ResistiveGraph.RingControl.infeasible_trial' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ResistiveGraph.RingControl.infeasible_trial
