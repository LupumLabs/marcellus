import Navier.Semantics.CartesianProjection

/-! Signed viscous relaxation with explicit stationary-wall sinks.

The admitted link and wall tables are hypotheses. No constructor, native
arithmetic, pressure solver or continuum correspondence follows from this model.
-/

namespace Navier.Semantics.ChannelViscosity

open Finset MinervaOrder.PetriNet
open scoped NNReal

noncomputable section

structure Model (nodes links walls : ℕ) where
  tail : Fin links → Fin nodes
  head : Fin links → Fin nodes
  rate : Fin links → ℝ≥0
  wallNode : Fin walls → Fin nodes
  wallRate : Fin walls → ℝ≥0

namespace Model

variable {nodes links walls : ℕ} (m : Model nodes links walls)

def source : (Fin links × Bool) ⊕ Fin walls → Fin nodes
  | .inl a => if a.2 then m.head a.1 else m.tail a.1
  | .inr w => m.wallNode w

def coefficient : (Fin links × Bool) ⊕ Fin walls → ℝ
  | .inl a => m.rate a.1
  | .inr w => m.wallRate w

def net : Net (Fin nodes) ((Fin links × Bool) ⊕ Fin walls) where
  pre i a := if i = m.source a then 1 else 0
  post i a := match a with
    | .inl a => if i = (if a.2 then m.tail a.1 else m.head a.1) then 1 else 0
    | .inr _ => 0
  initial _ := 0

def generator := Minerva.Petri.firstOrder m.net m.coefficient m.source

def rhs (u : Fin nodes → ℝ) (i : Fin nodes) : ℝ :=
  (∑ f, ((if i = m.tail f then (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) else 0) -
    (if i = m.head f then (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) else 0))) -
    ∑ w, if i = m.wallNode w then (m.wallRate w : ℝ) * u (m.wallNode w) else 0

theorem rhs_eq_generator (u : Fin nodes → ℝ) (i : Fin nodes) :
    m.rhs u i = m.generator u i := by
  rw [generator, Minerva.Petri.firstOrder_apply]
  simp only [rhs, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    net, source, coefficient, Bool.false_eq_true, ite_false, ite_true, effect,
    Int.cast_sub, Int.cast_natCast]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro f _
    split_ifs <;> norm_num <;> ring
  · apply sum_congr rfl
    intro w _
    split_ifs <;> norm_num

def interiorDissipation (u : Fin nodes → ℝ) : ℝ :=
  ∑ f, (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) ^ 2

def wallDissipation (u : Fin nodes → ℝ) : ℝ :=
  ∑ w, (m.wallRate w : ℝ) * u (m.wallNode w) ^ 2

def dissipation (u : Fin nodes → ℝ) : ℝ :=
  m.interiorDissipation u + m.wallDissipation u

theorem dissipation_nonnegative (u : Fin nodes → ℝ) : 0 ≤ m.dissipation u := by
  exact add_nonneg (sum_nonneg fun f _ => mul_nonneg (m.rate f).property (sq_nonneg _))
    (sum_nonneg fun w _ => mul_nonneg (m.wallRate w).property (sq_nonneg _))

theorem work (u : Fin nodes → ℝ) : ∑ i, u i * m.rhs u i = -m.dissipation u := by
  simp only [rhs, mul_sub, sum_sub_distrib, mul_sum, dissipation, neg_add_rev,
    interiorDissipation, wallDissipation]
  have interior :
      (∑ i, ∑ f, u i * ((if i = m.tail f then (m.rate f : ℝ) *
        (u (m.head f) - u (m.tail f)) else 0) -
        (if i = m.head f then (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) else 0))) =
        -(∑ f, (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) ^ 2) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro f _
    simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  have wall :
      (∑ i, ∑ w, u i * (if i = m.wallNode w then (m.wallRate w : ℝ) * u (m.wallNode w) else 0)) =
        ∑ w, (m.wallRate w : ℝ) * u (m.wallNode w) ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  simp only [mul_sub, sum_sub_distrib] at interior
  rw [interior, wall]
  ring

theorem momentum (u : Fin nodes → ℝ) :
    ∑ i, m.rhs u i = -(∑ w, (m.wallRate w : ℝ) * u (m.wallNode w)) := by
  simp only [rhs, sum_sub_distrib]
  have interior :
      (∑ i, ∑ f, ((if i = m.tail f then (m.rate f : ℝ) *
        (u (m.head f) - u (m.tail f)) else 0) -
        (if i = m.head f then (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) else 0))) = 0 := by
    rw [sum_comm]
    simp
  simp only [sum_sub_distrib] at interior
  rw [interior, sum_comm]
  simp

theorem dissipative (u : Fin nodes → ℝ) : ∑ i, u i * m.rhs u i ≤ 0 := by
  rw [m.work]
  exact neg_nonpos.mpr (m.dissipation_nonnegative u)

theorem forced_work {cells : ℕ} (p : CartesianProjection.Model cells nodes)
    (u force : Fin nodes → ℝ) (pressure : Fin cells → ℝ) :
    (∑ i, u i * (m.rhs u i + force i - p.gradient pressure i)) =
      -m.dissipation u + (∑ i, u i * force i) +
        ∑ j, pressure j * p.divergence u j := by
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, m.work]
  have pairing := p.pairing pressure u
  have commute : (∑ i, u i * p.gradient pressure i) = ∑ i, p.gradient pressure i * u i := by
    apply sum_congr rfl
    intro i _
    ring
  rw [commute]
  linarith

theorem steady_forcing_work {cells : ℕ} (p : CartesianProjection.Model cells nodes)
    (u force : Fin nodes → ℝ) (pressure : Fin cells → ℝ)
    (steady : ∀ i, m.rhs u i + force i - p.gradient pressure i = 0)
    (incompressible : ∀ i, p.divergence u i = 0) :
    ∑ i, u i * force i = m.dissipation u := by
  have balance := m.forced_work p u force pressure
  simp only [steady, incompressible, mul_zero, sum_const_zero, add_zero] at balance
  linarith

end Model
end
end Navier.Semantics.ChannelViscosity

/-- info: 'Navier.Semantics.ChannelViscosity.Model.rhs_eq_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ChannelViscosity.Model.rhs_eq_generator

/-- info: 'Navier.Semantics.ChannelViscosity.Model.steady_forcing_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ChannelViscosity.Model.steady_forcing_work
