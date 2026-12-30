import Max.Generated.SeriesSource
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A signed implicit midpoint interval for a closed series RLC circuit. -/

namespace Max.Experiment.Series

open Aeneas Aeneas.Std Result
open MaxSeriesSource.experiment.series.kernel

set_option autoImplicit false

private def copy : core.marker.Copy ℚ := ⟨{ clone := ok }⟩
private def byte : core.convert.From ℚ U8 := ⟨fun n => ok n.val⟩
private def add : MaxSeriesSource.core.ops.arith.Add ℚ ℚ ℚ := ⟨fun x y => ok (x+y)⟩
private def sub : MaxSeriesSource.core.ops.arith.Sub ℚ ℚ ℚ := ⟨fun x y => ok (x-y)⟩
private def mul : MaxSeriesSource.core.ops.arith.Mul ℚ ℚ ℚ := ⟨fun x y => ok (x*y)⟩
private def div : MaxSeriesSource.core.ops.arith.Div ℚ ℚ ℚ := ⟨fun x y => ok (x/y)⟩

def update (r l c dt i₀ v₀ u : ℚ) := do
  let terms ← impedances copy byte add div r l c dt
  let step ← advance copy add sub mul div terms (i₀, v₀) u
  ok (step.midpoint, step.end)

def stored := energy copy byte mul add div
def transfer := exchange copy mul

/-- Midpoint current and voltage, the loop voltage law and capacitor charge. -/
structure Interval (r l c dt i₀ v₀ u i v i₁ v₁ : ℚ) : Prop where
  current : i = (i₀+i₁)/2
  voltage : v = (v₀+v₁)/2
  loop : l * (i₁-i₀) = dt * (u - r*i - v)
  charge : c * (v₁-v₀) = dt * i

variable {r l c dt : ℚ}

theorem midpoint (hr : 0 ≤ r) (hl : 0 < l) (hc : 0 < c) (hd : 0 < dt) (i₀ v₀ u : ℚ) :
    ∃ i v i₁ v₁, update r l c dt i₀ v₀ u = ok ((i,v), (i₁,v₁)) ∧
      Interval r l c dt i₀ v₀ u i v i₁ v₁ := by
  let s := l/dt + l/dt
  let z := dt/c/2
  let i := (u - v₀ + s*i₀) / (r + s + z)
  let rise := z*i
  have pos : 0 < r + s + z := by unfold s z; positivity
  have law : i * (r + s + z) = u - v₀ + s*i₀ := div_mul_cancel₀ _ pos.ne'
  have scale : dt*s = l+l := by unfold s; field_simp
  refine ⟨i, v₀ + rise, i + (i-i₀), v₀ + (rise+rise), ?_, ?_⟩
  · rfl
  constructor
  · ring
  · ring
  · calc
      _ = dt*s * (i-i₀) := by rw [scale]; ring
      _ = _ := by rw [mul_assoc]; congr 1; unfold rise; linarith only [law]
  · unfold rise z
    field_simp
    ring

/-- A balanced drive reverses the current with no source work or heat. -/
theorem reversal (hd : 0 < dt) (r l c i₀ v₀ u : ℚ)
    (cancel : dt*(u-v₀) + 2*l*i₀ = 0) :
    update r l c dt i₀ v₀ u = ok ((0,v₀),(-i₀,v₀)) ∧ transfer r u 0 dt = ok (0,0) := by
  let s := l/dt + l/dt
  let i := (u-v₀+s*i₀)/(r+s+dt/c/2)
  let rise := dt/c/2*i
  have scale : dt*s = l+l := by unfold s; rw [mul_add, mul_div_cancel₀ _ hd.ne']
  have law : dt*(u-v₀+s*i₀) = 0 := by
    rw [mul_add, ← mul_assoc, scale]
    simpa only [two_mul] using cancel
  have zero : i = 0 := by
    unfold i
    rw [(mul_eq_zero.mp law).resolve_left hd.ne', zero_div]
  constructor
  · change ok ((i, v₀+rise), (i+(i-i₀), v₀+(rise+rise))) = _
    simp [rise, zero]
  · change ok (dt*u*0, dt*(r*0)*0) = _
    simp

def total (l c i v : ℚ) := l*i^2/2 + c*v^2/2

theorem energy_value (l c i v : ℚ) : stored l c i v = ok (total l c i v) := by
  change ok ((l*i/2)*i + (c*v/2)*v) = _
  congr 1
  unfold total
  ring

theorem Interval.balance {i₀ v₀ u i v i₁ v₁ : ℚ}
    (h : Interval r l c dt i₀ v₀ u i v i₁ v₁) :
    total l c i₁ v₁ - total l c i₀ v₀ + dt * r * i^2 = dt * u * i := by
  calc
    _ = l * (i₁-i₀) * i + c * (v₁-v₀) * v + dt*r*i^2 := by
      rw [h.current, h.voltage]
      unfold total
      ring
    _ = _ := by rw [h.loop, h.charge]; ring

/-- The captured meters read work and heat once. The sign of work is unrestricted. -/
theorem account (hr : 0 ≤ r) (hl : 0 < l) (hc : 0 < c) (hd : 0 < dt) (i₀ v₀ u : ℚ) :
    ∃ i v i₁ v₁ before after work heat,
      update r l c dt i₀ v₀ u = ok ((i,v), (i₁,v₁)) ∧
      stored l c i₀ v₀ = ok before ∧ stored l c i₁ v₁ = ok after ∧
      transfer r u i dt = ok (work,heat) ∧ 0 ≤ heat ∧
      after - before + heat = work ∧ (u = 0 → after ≤ before) := by
  obtain ⟨i, v, i₁, v₁, run, h⟩ := midpoint hr hl hc hd i₀ v₀ u
  have loss : 0 ≤ dt*r*i^2 := by positivity
  refine ⟨i, v, i₁, v₁, _, _, dt*u*i, dt*r*i^2, run, energy_value .., energy_value ..,
    ?_, loss, h.balance, ?_⟩
  · change ok (dt*u*i, dt*(r*i)*i) = _
    congr 2
    ring
  · intro idle
    have eq := h.balance
    rw [idle, mul_zero, zero_mul] at eq
    linarith only [loss, eq]

end Max.Experiment.Series

/-- info: 'Max.Experiment.Series.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Series.midpoint

/-- info: 'Max.Experiment.Series.account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Series.account

/-- info: 'Max.Experiment.Series.reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Series.reversal
