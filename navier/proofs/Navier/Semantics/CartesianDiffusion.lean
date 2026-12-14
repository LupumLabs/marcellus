import Minerva.Petri.Relaxation
import Mathlib.Tactic.Ring

/-! Uniform-cell Cartesian diffusion as paired first-order Petri transfers.

The face table and stored rates are inputs. This does not identify Rust's face
enumerator, floating evaluation, or rounded geometry with a continuum operator.
-/

namespace Navier.Semantics.CartesianDiffusion

open Finset MinervaOrder.PetriNet
open scoped NNReal

noncomputable section

structure Model (nx ny faces : ℕ) where
  tail : Fin faces → Fin nx × Fin ny
  head : Fin faces → Fin nx × Fin ny
  rate : Fin faces → ℝ≥0

namespace Model

variable {nx ny faces : ℕ} (m : Model nx ny faces)

def source (a : Fin faces × Bool) : Fin nx × Fin ny :=
  if a.2 then m.head a.1 else m.tail a.1

def target (a : Fin faces × Bool) : Fin nx × Fin ny :=
  if a.2 then m.tail a.1 else m.head a.1

def net : Net (Fin nx × Fin ny) (Fin faces × Bool) where
  pre i a := if i = m.source a then 1 else 0
  post i a := if i = m.target a then 1 else 0
  initial _ := 0

theorem balanced (a : Fin faces × Bool) : ∑ i, m.net.pre i a = ∑ i, m.net.post i a := by
  simp [net]

def generator := Minerva.Petri.firstOrder m.net (fun a => (m.rate a.1 : ℝ)) m.source

def rhs (amount : Fin nx × Fin ny → ℝ) (i : Fin nx × Fin ny) : ℝ :=
  ∑ f, ((if i = m.head f then (m.rate f : ℝ) * (amount (m.tail f) - amount (m.head f)) else 0) -
    (if i = m.tail f then (m.rate f : ℝ) * (amount (m.tail f) - amount (m.head f)) else 0))

theorem rhs_eq_generator (amount : Fin nx × Fin ny → ℝ) (i : Fin nx × Fin ny) :
    m.rhs amount i = m.generator amount i := by
  rw [generator, Minerva.Petri.firstOrder_apply]
  simp only [rhs, Fintype.sum_prod_type, Fintype.sum_bool, net, source, target,
    Bool.false_eq_true, ite_false, ite_true, effect, Int.cast_sub, Int.cast_natCast]
  apply sum_congr rfl
  intro f _
  split_ifs <;> norm_num <;> ring

theorem rhs_total (amount : Fin nx × Fin ny → ℝ) : ∑ i, m.rhs amount i = 0 := by
  simp_rw [m.rhs_eq_generator, generator, Minerva.Petri.firstOrder_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [← mul_sum]
  have balance := Minerva.Petri.total_semiflow m.net m.balanced (R := ℝ) a
  simpa using congrArg (fun x : ℝ => (m.rate a.1 : ℝ) * amount (m.source a) * x) balance

theorem rhs_constant (value : ℝ) : m.rhs (fun _ => value) = fun _ => 0 := by
  funext i
  simp [rhs]

theorem dissipation (amount : Fin nx × Fin ny → ℝ) :
    ∑ i, amount i * m.rhs amount i =
      -(∑ f, (m.rate f : ℝ) * (amount (m.tail f) - amount (m.head f)) ^ 2) := by
  simp only [rhs, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro f _
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

def flow (t : ℝ) (initial : Fin nx × Fin ny → ℝ) :=
  NormedSpace.exp (t • m.generator) initial

theorem flow_total (t : ℝ) (initial : Fin nx × Fin ny → ℝ) :
    ∑ i, m.flow t initial i = ∑ i, initial i := by
  simpa [flow, generator] using Minerva.Petri.firstOrder_semiflow m.net
    (fun a => (m.rate a.1 : ℝ)) m.source initial
    (Minerva.Petri.total_semiflow m.net m.balanced (R := ℝ)) t

theorem flow_nonnegative {t : ℝ} (time : 0 ≤ t) (initial : Fin nx × Fin ny → ℝ)
    (nonnegative : ∀ i, 0 ≤ initial i) : ∀ i, 0 ≤ m.flow t initial i := by
  apply Minerva.Petri.firstOrder_nonneg m.net (fun a => (m.rate a.1).property) ?_ time initial nonnegative
  intro a i different
  simp [net, different]

end Model
end
end Navier.Semantics.CartesianDiffusion

/-- info: 'Navier.Semantics.CartesianDiffusion.Model.rhs_eq_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CartesianDiffusion.Model.rhs_eq_generator

/-- info: 'Navier.Semantics.CartesianDiffusion.Model.flow_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CartesianDiffusion.Model.flow_total

/-- info: 'Navier.Semantics.CartesianDiffusion.Model.flow_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CartesianDiffusion.Model.flow_nonnegative
