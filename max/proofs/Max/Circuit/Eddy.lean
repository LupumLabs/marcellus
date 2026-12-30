import Max.Heat.SteadyHeat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A closed resistive circuit on one midpoint interval. Only conducting
links are present. All quantities are exact rationals in SI units. -/

namespace Max.Circuit.Eddy

open Max.CurrentCertificate (Circuit finiteSum)

set_option autoImplicit false

variable {cells links loops : ℕ}

/-- One orientation per physical link, including each periodic seam. -/
structure Interval (cells links : ℕ) where
  dt : ℚ
  duration : 0 < dt
  tail : Fin links → Fin cells
  head : Fin links → Fin cells
  distinct : ∀ e, tail e ≠ head e
  conductance : Fin links → ℚ
  positive : ∀ e, 0 < conductance e
  source : Fin links → ℚ
  induced : Fin links → ℚ
  motion : Fin links → ℚ

namespace Interval

variable (b : Interval cells links)

/-- With only motional voltage, omitting the source and induced voltages. -/
def base : Circuit cells 0 links where
  tail e := .cell (b.tail e)
  head e := .cell (b.head e)
  conductance := b.conductance
  conductance_pos := b.positive
  electrodePotential := Fin.elim0
  motionalVoltage := b.motion
  portInflow _ := 0

def bias (e : Fin links) := b.conductance e * (b.source e + b.induced e)

/-- Equivalent ports can determine the potentials. Their power and the
unadjusted currents are internal to that solve. -/
def equivalent : Circuit cells 0 links :=
  { b.base with portInflow := fun v => -b.base.outflow b.bias v }

def current (p : Fin cells → ℚ) (e : Fin links) :=
  b.base.replay p e + b.bias e

theorem law (p : Fin cells → ℚ) (e : Fin links) :
    b.current p e = b.conductance e *
      (p (b.tail e) - p (b.head e) + b.source e + b.induced e + b.motion e) := by
  change b.conductance e * (p (b.tail e) - p (b.head e) + (b.motion e + (0 - 0))) +
    b.conductance e * (b.source e + b.induced e) = _
  ring

theorem feasible (p : Fin cells → ℚ) :
    b.equivalent.Steady p ↔ b.base.Feasible (b.current p) := by
  apply forall_congr'
  intro v
  change b.base.outflow (b.base.replay p) v = -b.base.outflow b.bias v ↔
    b.base.outflow (b.current p) v = 0
  simp only [current, Circuit.outflow, finiteSum, List.sum_ofFn, mul_add, Finset.sum_add_distrib]
  exact eq_neg_iff_add_eq_zero

/-- With the three voltages fixed, every floating component has a
balanced port pattern. Gauges may vary, but the physical current cannot. -/
theorem current_existsUnique :
    ∃! i : Fin links → ℚ, b.base.Feasible i ∧ ∃ p, b.current p = i := by
  have witness : b.equivalent.Feasible (fun e => -b.bias e) := by
    intro v
    change b.base.outflow (fun e => -b.bias e) v = -b.base.outflow b.bias v
    simp only [Circuit.outflow, finiteSum, List.sum_ofFn, mul_neg, Finset.sum_neg_distrib]
  obtain ⟨p, hp⟩ := b.equivalent.steady_exists_of_feasible witness
  refine ⟨b.current p, ⟨(b.feasible p).mp hp, p, rfl⟩, ?_⟩
  rintro _ ⟨closed, q, rfl⟩
  have same : b.base.replay q = b.base.replay p :=
    b.equivalent.steadyReplay_eq ((b.feasible q).mpr closed) hp
  funext e
  simp only [current, same]

def work (i voltage : Fin links → ℚ) := b.dt * ∑ e, i e * voltage e

def heat (i : Fin links → ℚ) (e : Fin links) := b.dt * b.base.faceHeat i e

theorem nonnegative (i : Fin links → ℚ) (e : Fin links) : 0 ≤ b.heat i e :=
  mul_nonneg b.duration.le (b.base.faceHeat_nonneg i e)

/-- A periodic cell receives half of each incident link's heat. -/
def cellHeat (i : Fin links → ℚ) (v : Fin cells) :=
  ∑ e, ((if b.tail e = v then b.heat i e / 2 else 0) +
    (if b.head e = v then b.heat i e / 2 else 0))

theorem counted_once (i : Fin links → ℚ) :
    ∑ v, b.cellHeat i v = ∑ e, b.heat i e := by
  unfold cellHeat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  simp

theorem electrical_balance (p : Fin cells → ℚ) (balanced : b.base.Feasible (b.current p)) :
    let i := b.current p
    b.work i b.source + b.work i b.induced + b.work i b.motion = ∑ e, b.heat i e := by
  intro i
  have green := b.base.green p i
  have zero (v : Fin cells) : b.base.outflow i v = 0 := balanced v
  simp only [finiteSum, List.sum_ofFn, zero, mul_zero, Finset.sum_const_zero] at green
  have each (e : Fin links) :
      i e * b.source e + i e * b.induced e + i e * b.motion e =
      b.base.faceHeat i e - b.base.gradient p e * i e := by
    have pos := b.positive e
    change _ = i e ^ 2 / b.conductance e - (p (b.tail e) - p (b.head e)) * i e
    have law := b.law p e
    dsimp only [i]
    rw [law]
    field_simp
    ring
  unfold work heat
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [each, Finset.sum_sub_distrib, green, sub_zero]
  exact Finset.mul_sum ..

end Interval

/-- A reciprocal, nonnegative inductance form. The winding map takes
oriented loop currents to links. Its transpose takes voltages back. -/
structure Magnetics (links loops : ℕ) where
  winding : Fin links → Fin loops → ℚ
  inductance : Fin loops → Fin loops → ℚ
  reciprocal : ∀ a b, inductance a b = inductance b a
  passive : ∀ x : Fin loops → ℚ, 0 ≤ ∑ a, x a * ∑ c, inductance a c * x c

namespace Magnetics

variable (m : Magnetics links loops)

def flux (x : Fin loops → ℚ) (a : Fin loops) := ∑ c, m.inductance a c * x c

def stored (x : Fin loops → ℚ) := (∑ a, x a * m.flux x a) / 2

theorem stored_nonneg (x : Fin loops → ℚ) : 0 ≤ m.stored x :=
  div_nonneg (m.passive x) (by decide)

theorem symmetry (x y : Fin loops → ℚ) :
    ∑ a, x a * m.flux y a = ∑ a, y a * m.flux x a := by
  simp only [flux, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [m.reciprocal a c]
  ring

def midpoint (x y : Fin loops → ℚ) (a : Fin loops) := (x a + y a) / 2

theorem change (x y : Fin loops → ℚ) :
    m.stored y - m.stored x =
      ∑ a, midpoint x y a * (m.flux y a - m.flux x a) := by
  have twice (a : Fin loops) : midpoint x y a * (m.flux y a - m.flux x a) =
      (x a * m.flux y a - y a * m.flux x a + (y a * m.flux y a - x a * m.flux x a)) / 2 := by
    unfold midpoint
    ring
  simp only [twice, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    m.symmetry x y, sub_self, zero_add, stored]
  ring

def linksAtMidpoint (x y : Fin loops → ℚ) (e : Fin links) :=
  ∑ a, m.winding e a * midpoint x y a

/-- Each unit loop must close on this circuit, even if its current is zero. -/
def Closed (b : Interval cells links) :=
  ∀ a, b.base.Feasible (fun e => m.winding e a)

def checkClosed (b : Interval cells links) : Bool :=
  decide (∀ a, b.base.checkFeasible (fun e => m.winding e a) = true)

theorem checkClosed_iff (b : Interval cells links) : m.checkClosed b = true ↔ m.Closed b := by
  simp [checkClosed, Closed, Circuit.checkFeasible_iff]

theorem continuity {b : Interval cells links} (h : m.Closed b) (x y : Fin loops → ℚ) :
    b.base.Feasible (m.linksAtMidpoint x y) := by
  intro v
  have column (a : Fin loops) : ∑ e, b.base.incidence v e * m.winding e a = 0 := by
    simpa only [Circuit.outflow, finiteSum, List.sum_ofFn] using
      (show b.base.outflow (fun e => m.winding e a) v = 0 from h a v)
  change b.base.outflow (m.linksAtMidpoint x y) v = 0
  simp only [Circuit.outflow, finiteSum, List.sum_ofFn, linksAtMidpoint, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, column, zero_mul, Finset.sum_const_zero]

def Faraday (b : Interval cells links) (x y : Fin loops → ℚ) :=
  ∀ a, m.flux y a - m.flux x a = -b.dt * ∑ e, m.winding e a * b.induced e

/-- The induced work equals the negative change in magnetic storage. -/
theorem magnetic_balance (b : Interval cells links) (x y : Fin loops → ℚ)
    (h : m.Faraday b x y) :
    m.stored y - m.stored x = -b.work (m.linksAtMidpoint x y) b.induced := by
  unfold Faraday at h
  rw [m.change]
  simp only [h, Interval.work, linksAtMidpoint, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Magnetics

/-- The two heat views represent the same energy. -/
structure Receipt (cells links : ℕ) where
  current : Fin links → ℚ
  linkHeat : Fin links → ℚ
  cellHeat : Fin cells → ℚ
  source : ℚ
  mechanical : ℚ
  magnetic : ℚ

variable (b : Interval cells links) (m : Magnetics links loops)
  (p : Fin cells → ℚ) (x y : Fin loops → ℚ)

def receipt : Receipt cells links :=
  let i := b.current p
  ⟨i, b.heat i, b.cellHeat i, b.work i b.source, -b.work i b.motion, m.stored y - m.stored x⟩

def publish : Option (Receipt cells links) :=
  if m.checkClosed b &&
     decide (∀ e, b.current p e = m.linksAtMidpoint x y e) &&
     decide (∀ a, m.flux y a - m.flux x a = -b.dt * ∑ e, m.winding e a * b.induced e)
  then some (receipt b m p x y)
  else none

theorem accepted (out : Receipt cells links) :
    publish b m p x y = some out ↔
    m.Closed b ∧ b.current p = m.linksAtMidpoint x y ∧
      m.Faraday b x y ∧ receipt b m p x y = out := by
  simp [publish, Magnetics.Faraday, Magnetics.checkClosed_iff, and_assoc, ← funext_iff]

/-- Continuity follows on every cell, including gauges, before publication. -/
theorem feasible {out : Receipt cells links} (hit : publish b m p x y = some out) :
    b.base.Feasible out.current := by
  obtain ⟨closed, coupled, _, rfl⟩ := (accepted b m p x y out).mp hit
  change b.base.Feasible (b.current p)
  rw [coupled]
  exact m.continuity closed x y

theorem balance {out : Receipt cells links} (hit : publish b m p x y = some out) :
    out.source = out.magnetic + out.mechanical + ∑ e, out.linkHeat e ∧
    (∀ e, 0 ≤ out.linkHeat e) ∧ (∑ v, out.cellHeat v) = ∑ e, out.linkHeat e := by
  obtain ⟨_, coupled, law, rfl⟩ := (accepted b m p x y out).mp hit
  refine ⟨?_, b.nonnegative _, b.counted_once _⟩
  have field := m.magnetic_balance b x y law
  rw [← coupled] at field
  have currents := b.electrical_balance p (feasible b m p x y hit)
  dsimp only [receipt] at *
  linarith only [currents, field]

end Max.Circuit.Eddy

/-- info: 'Max.Circuit.Eddy.Interval.current_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Interval.current_existsUnique

/-- info: 'Max.Circuit.Eddy.feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.feasible

/-- info: 'Max.Circuit.Eddy.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.balance
