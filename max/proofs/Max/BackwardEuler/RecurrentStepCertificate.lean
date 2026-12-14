import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! # Vertex metrics for recurrent steps

A legal path carries its actual edges and their endpoints. The step map is
fixed throughout the path, so a modal application must fix the frequency
before using this theorem. Lifting modal estimates to a physical field
requires a separate mass-orthogonal decomposition and spectral coverage.
-/

namespace Max.RecurrentStepCertificate

set_option autoImplicit false

open scoped BigOperators

variable {V X : Type*} {Edge : V → V → Type*}

/-- Appending an edge puts its linear map on the left of the path product. -/
inductive Path (Edge : V → V → Type*) (v : V) : V → Type _ where
  | nil : Path Edge v v
  | snoc {u w : V} : Path Edge v u → Edge u w → Path Edge v w

namespace Path

variable {v w : V}

@[reducible] def length : {w : V} → Path Edge v w → ℕ
  | _, .nil => 0
  | _, .snoc p _ => p.length + 1
termination_by structural _ p => p

/-- The suffix that transports the defect arriving immediately after edge `j`. -/
def suffixAfter : {w : V} → (p : Path Edge v w) → Fin p.length → Σ u, Path Edge u w
  | _, .nil, j => j.elim0
  | w, .snoc p e, j =>
    Fin.lastCases ⟨w, .nil⟩ (fun i => ⟨(p.suffixAfter i).1, .snoc (p.suffixAfter i).2 e⟩) j
termination_by structural _ p => p

@[simp] theorem suffixAfter_last {u : V} (p : Path Edge v u) (e : Edge u w) :
    (p.snoc e).suffixAfter (Fin.last p.length) = ⟨w, .nil⟩ := by
  simp only [suffixAfter, Fin.lastCases_last]

@[simp] theorem suffixAfter_castSucc {u : V} (p : Path Edge v u) (e : Edge u w)
    (i : Fin p.length) :
    (p.snoc e).suffixAfter i.castSucc = ⟨(p.suffixAfter i).1, (p.suffixAfter i).2.snoc e⟩ := by
  simp only [suffixAfter, Fin.lastCases_castSucc]

variable [NormedAddCommGroup X] [Module ℝ X]
variable (step : ∀ v w, Edge v w → X →ₗ[ℝ] X)

def propagate : {w : V} → Path Edge v w → X →ₗ[ℝ] X
  | _, .nil => LinearMap.id
  | w, .snoc p e => (step _ w e).comp (propagate p)
termination_by structural _ p => p

@[simp] theorem propagate_nil (x : X) : (Path.nil : Path Edge v v).propagate step x = x := rfl

/-- A defect is added at the arrival vertex, after that edge has acted. -/
def evolve : {w : V} → (p : Path Edge v w) → (Fin p.length → X) → X → X
  | _, .nil, _, x => x
  | w, .snoc p e, d, x => step _ w e (evolve p (d ∘ Fin.castSucc) x) + d (Fin.last p.length)
termination_by structural _ p => p

theorem evolve_eq_propagate_add_sum (p : Path Edge v w) (d : Fin p.length → X) (x : X) :
    p.evolve step d x =
      p.propagate step x + ∑ j, (p.suffixAfter j).2.propagate step (d j) := by
  induction p with
  | nil => simp [length, evolve]
  | snoc p e ih =>
    simp only [evolve, ih, map_add, map_sum, Function.comp_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [propagate, LinearMap.comp_apply, add_assoc]
    congr 1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · exact congrArg (fun q => q.2.propagate step (d i.castSucc)) (suffixAfter_castSucc p e i).symm
    · exact congrArg (fun q => q.2.propagate step (d (Fin.last p.length))) (suffixAfter_last p e).symm

/-- The error recurrence for a perturbed state and an exact reference with the same path. -/
theorem evolve_sub_propagate (p : Path Edge v w) (d : Fin p.length → X) (x y : X) :
    p.evolve step d x - p.propagate step y = p.evolve step d (x - y) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [evolve, propagate, LinearMap.comp_apply, ← ih, map_sub]
    abel

/-- A single norm gain for all endpoints controls each injected state defect. -/
theorem norm_evolve_le {L : ℝ}
    (bound : ∀ {v w} (q : Path Edge v w) (x : X), ‖q.propagate step x‖ ≤ L * ‖x‖)
    (p : Path Edge v w) (d : Fin p.length → X) (x : X) :
    ‖p.evolve step d x‖ ≤ L * (‖x‖ + ∑ j, ‖d j‖) := by
  rw [evolve_eq_propagate_add_sum, mul_add, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (bound p x) ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => bound (p.suffixAfter j).2 (d j))

theorem norm_evolve_le_radius {L initial total : ℝ} (hL : 0 ≤ L)
    (bound : ∀ {v w} (q : Path Edge v w) (x : X), ‖q.propagate step x‖ ≤ L * ‖x‖)
    (p : Path Edge v w) (d : Fin p.length → X) (x : X)
    (hx : ‖x‖ ≤ initial) (hd : (∑ j, ‖d j‖) ≤ total) :
    ‖p.evolve step d x‖ ≤ L * (initial + total) :=
  (norm_evolve_le step bound p d x).trans (mul_le_mul_of_nonneg_left (add_le_add hx hd) hL)

end Path

variable [NormedAddCommGroup X] [Module ℝ X]
variable (step : ∀ v w, Edge v w → X →ₗ[ℝ] X)

/-- Uniform reference-norm comparisons and edge checks for vertex energies.
For a quadratic metric, `energy v x` is its value on the diagonal. -/
structure Certificate (a b : ℝ) where
  energy : V → X → ℝ
  lower_pos : 0 < a
  lower_le_upper : a ≤ b
  lower : ∀ v x, a * ‖x‖ ^ 2 ≤ energy v x
  upper : ∀ v x, energy v x ≤ b * ‖x‖ ^ 2
  edge_le : ∀ {v w} (e : Edge v w) (x : X), energy w (step v w e x) ≤ energy v x

namespace Certificate

variable {step} {a b : ℝ} (c : Certificate step a b)
variable {v w : V}
include c

theorem energy_propagate_le (p : Path Edge v w) (x : X) :
    c.energy w (p.propagate step x) ≤ c.energy v x := by
  induction p with
  | nil => simp
  | snoc p e ih => exact (c.edge_le e _).trans ih

/-- Only the starting upper comparison and the ending lower comparison are used. -/
theorem squared_norm_propagate_le (p : Path Edge v w) (x : X) :
    ‖p.propagate step x‖ ^ 2 ≤ (b / a) * ‖x‖ ^ 2 := by
  have h := (c.lower w _).trans ((c.energy_propagate_le p x).trans (c.upper v x))
  calc
    ‖p.propagate step x‖ ^ 2 ≤ b * ‖x‖ ^ 2 / a :=
      (le_div_iff₀ c.lower_pos).2 (by rwa [mul_comm (‖p.propagate step x‖ ^ 2) a])
    _ = (b / a) * ‖x‖ ^ 2 := by ring

theorem norm_propagate_le {L : ℝ} (hL : 0 ≤ L) (hLsq : b / a ≤ L ^ 2)
    (p : Path Edge v w) (x : X) :
    ‖p.propagate step x‖ ≤ L * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).1
  rw [mul_pow]
  exact (c.squared_norm_propagate_le p x).trans (mul_le_mul_of_nonneg_right hLsq (sq_nonneg _))

theorem one_le_squared_gain : 1 ≤ b / a :=
  (le_div_iff₀ c.lower_pos).2 (by simpa using c.lower_le_upper)

end Certificate

end Max.RecurrentStepCertificate

/-- info: 'Max.RecurrentStepCertificate.Path.evolve_eq_propagate_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificate.Path.evolve_eq_propagate_add_sum

/-- info: 'Max.RecurrentStepCertificate.Certificate.norm_propagate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificate.Certificate.norm_propagate_le

/-- info: 'Max.RecurrentStepCertificate.Path.norm_evolve_le_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificate.Path.norm_evolve_le_radius
