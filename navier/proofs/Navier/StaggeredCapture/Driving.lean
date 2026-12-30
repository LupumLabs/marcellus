import Navier.StaggeredCapture.Buoyancy

/-! Work of any finite family of linear drags. A zero rate models an
absent entry. No disjointness of the positive supports is required. -/

namespace Navier.StaggeredCapture

open Finset NavierStaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C D : Type}

/-- The sparse Rust table validates the active rates when sampling. -/
structure Drags (D A C : Type) where
  rate : D → A → C → ℝ
  target : D → A → C → ℝ
  nonneg : ∀ d a i, 0 ≤ rate d a i

namespace Drags

variable (drags : Drags D A C) (u : A → C → ℝ)

def pull (d : D) (a : A) (i : C) : ℝ :=
  difference (drags.rate d a i) (u a i) (drags.target d a i)

theorem pull_spec (d : D) (a : A) (i : C) :
    stencil.difference subReal mulReal (drags.rate d a i) (u a i) (drags.target d a i) =
      Aeneas.Std.Result.ok (drags.pull u d a i) := difference_spec _ _ _

variable [Fintype D]

def force (a : A) (i : C) : ℝ := ∑ d, drags.pull u d a i

/-- On any one face, arbitrary overlaps have a single linear damping rate. -/
theorem force_split (a : A) (i : C) :
    drags.force u a i =
      (∑ d, drags.rate d a i * drags.target d a i) - (∑ d, drags.rate d a i) * u a i := by
  simp only [force, pull, difference, mul_sub, sum_sub_distrib, sum_mul]

variable [Fintype A] [Fintype C]

/-- Exact polynomial used in `Equations::account`. Preserve the two triple
products even when the instantaneous difference would be lost to rounding. -/
def ledger (weight : ℝ) : ℝ :=
  ∑ d, ∑ a, ∑ i,
    ((weight * drags.rate d a i * drags.target d a i -
      weight * drags.rate d a i * u a i) * u a i)

theorem drag_work (weight : ℝ) :
    drags.ledger u weight = weight * work u (drags.force u) := by
  unfold ledger work pairing force
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro d _
  unfold pull difference
  ring

theorem passive (rest : ∀ d a i, drags.target d a i = 0) :
    work u (drags.force u) ≤ 0 := by
  rw [← one_mul (work _ _), ← drag_work]
  refine sum_nonpos fun d _ => sum_nonpos fun a _ => sum_nonpos fun i _ => ?_
  rw [rest]
  have h := drags.nonneg d a i
  have hn : 0 ≤ drags.rate d a i * u a i ^ 2 := by positivity
  calc
    _ = -(drags.rate d a i * u a i ^ 2) := by ring
    _ ≤ 0 := neg_nonpos.mpr hn

end Drags

/-- Work of the combined drive equals the three unrounded ledgers in
exact arithmetic. Floating-point accumulation of the applied acceleration
at a face can round before its contribution to `driven_work`. -/
theorem combined_ledger [Fintype A] [Fintype C] [Fintype D]
    (m : Mesh A C) (walled : A → Bool) (b f : A → ℝ)
    (c : C → ℝ) (neutral weight : ℝ) (u : A → C → ℝ) (drags : Drags D A C) :
    let applied := fun a i => drive m walled b f c neutral a i + drags.force u a i
    let reference := fun a => if walled a then neutral else 0
    weight * work u applied =
      (∑ a, m.axisLedger b c reference u weight a univ) +
        weight * work u (fun a _ => if walled a then 0 else f a) + drags.ledger u weight := by
  dsimp only
  simp only [drive_split, work_add, mul_add, Mesh.axis_ledger, Drags.drag_work]
  simp only [work, pairing, mul_sum]
  congr 2
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

/-- With impermeable free-slip or stationary walls, passive drag cannot
increase kinetic energy in the absence of other forcing. -/
theorem unforced_dissipation [Fintype A] [Fintype C] [Fintype D] [DecidableEq A]
    {m : Mesh A C} (w : Walls m) (ends : Ends A) (nu : ℝ) (hnu : 0 ≤ nu)
    (u : A → C → ℝ) (closed : w.Closed u) (sol : m.Solenoidal u) (p : C → ℝ)
    (drags : Drags D A C) (rest : ∀ d a i, drags.target d a i = 0)
    (stationary : ∀ a, (ends a).1 = .freeSlip ∨ (ends a).1 = .noSlip (fun _ => 0))
    (stationary' : ∀ a, (ends a).2 = .freeSlip ∨ (ends a).2 = .noSlip (fun _ => 0)) :
    work u (w.momentum ends nu u p (drags.force u)) ≤ 0 := by
  have walls : w.wallPower ends nu u = 0 := by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
    unfold Walls.velocityLinks
    split
    · rfl
    split
    · rcases stationary b with lo | lo <;> rcases stationary' b with hi | hi <;>
        simp [lo, hi, Link.power, Boundary.tangent, Side.power]
    · rfl
  apply le_trans (w.energy_dissipates ends nu u closed sol hnu p (drags.force u))
  rw [walls, zero_add]
  exact drags.passive u rest

end
/-- info: 'Navier.StaggeredCapture.potential_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potential_slope

/-- info: 'Navier.StaggeredCapture.drop_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drop_uniform

/-- info: 'Navier.StaggeredCapture.buoyancy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buoyancy_spec

/-- info: 'Navier.StaggeredCapture.Mesh.axis_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.axis_ledger

/-- info: 'Navier.StaggeredCapture.driven_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driven_work

/-- info: 'Navier.StaggeredCapture.Walls.coupled_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.coupled_balance

/-- info: 'Navier.StaggeredCapture.Drags.pull_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Drags.pull_spec

/-- info: 'Navier.StaggeredCapture.Drags.force_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Drags.force_split

/-- info: 'Navier.StaggeredCapture.combined_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combined_ledger

/-- info: 'Navier.StaggeredCapture.unforced_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unforced_dissipation

end Navier.StaggeredCapture
