import Navier.RK3Capture.ProjectedEnergy
import Navier.RK3Capture.Inviscid

/-! Scheduling, inviscid flow and exact rate evaluation in the projected energy bound. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64

variable {A C : Type} {m : Mesh A C} {w : Walls m} {x y : Projection A C} {dt : Sample}

namespace Binary64.Projection

/-- Physical input words shared by two runs. Scratch and normal
rates can differ on pinned faces. -/
structure SameInputs (x y : Projection A C) (w : Walls m) : Prop where
  base : ∀ a i, ¬w.cut a i → (x.field a).sample .First i = (y.field a).sample .First i
  rates : ∀ s a i, ¬w.cut a i → (x.field a).rate s i = (y.field a).rate s i
  potential : x.potential = y.potential
  inverse : x.inverse = y.inverse

theorem SameInputs.steps (same : x.SameInputs y w) (hx : x.Run w dt) (hy : y.Run w dt) :
    x.step w dt = y.step w dt := by
  obtain ⟨samples, after⟩ := hx.agree hy same.base same.rates same.potential same.inverse
  funext a
  rw [step, step, Step.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext s i
    simp only [Field.step, samples]
  · funext s i
    rw [Walls.moving, Walls.moving]
    split
    · rfl
    · rename_i moving
      simp only [Field.step, same.rates s a i moving, Mesh.gradient, pressure, same.potential]
  · simp only [Field.step, after]

end Binary64.Projection

namespace EnergyWord

variable [Fintype A] [Fintype C] [DecidableEq A]
  {ends : Ends A} {nu volume : Sample} {f : Stage → A → C → ℝ}
  {t u : Reduction nu volume} {r q : EnergyWord} (h : Projected x w ends dt f t r)
include h

/-- The moving inputs and forcing fix the inviscid ledger. Otherwise
the two extended stage rates must also agree across assignments. -/
theorem Projected.agree (other : Projected y w ends dt f u q)
    (same : x.SameInputs y w) (rates : nu.value ≠ 0 → t.rates = u.rates) :
    r.before.bits = q.before.bits ∧ r.after.bits = q.after.bits ∧
    r.driven.bits = q.driven.bits ∧ r.dissipated.bits = q.dissipated.bits ∧
    r.wall.bits = q.wall.bits ∧
    ∃ word, ∀ a b, Ledger.read r.terms a = ok word ∧ Ledger.read q.terms b = ok word := by
  have eq : t.rates = u.rates := by
    by_cases zero : nu.value = 0
    · rw [t.zero_rates zero, u.zero_rates zero]
    · exact rates zero
  apply h.recorded.agree
  rw [same.steps h.run other.run, eq]
  exact other.recorded

/-- At zero viscosity the two rate fields are positive zeros. The
state allowance remains in addition to the four conversions. -/
theorem Projected.inviscid (zero : nu.value = 0)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    let center := x.center w dt volume ends nu f (x.divergence w dt)
    let v := x.step w dt
    let cost := errorBound r.remainder + (kineticBounds v volume + errorBound (pushWork v f dt volume))
    r.dissipated.bits = 0#u64 ∧ r.wall.bits = 0#u64 ∧
      center - (cost + x.lowerCost w dt volume) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume) := by
  obtain ⟨loss, wall⟩ := h.recorded.inviscid zero h.time
  exact ⟨loss, wall, h.run.enclose h.time h.final h.vol (ends := ends) (nu := nu) (f := f)
    (inviscid_error (ends := ends) zero h.run.closed (x.pressure dt) h.time h.recorded actual finite)⟩

/-- Solenoidal samples and exact nonpressure rates remove the signed
spatial term. The step and pressure subtractions may still round. -/
theorem Projected.exact_rates
    (sol : ∀ s, m.Solenoidal (velocity (x.step w dt) s))
    (exact : ∀ s a i, x.rateError w dt ends nu.value f s a i = 0)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    |realValue word - defectEnergy (x.step w dt) dt.value volume.value| ≤
      errorBound r.remainder + projectionCost x w dt f t + x.lowerCost w dt volume := by
  have bound := h.error actual finite
  simpa only [Projection.center, Projection.spatial, x.zero_divergence w dt sol,
    Projection.rateWork, work, pairing, exact, integrate, mul_zero, Finset.sum_const_zero,
    add_zero, zero_div] using bound

end EnergyWord

/-- info: 'Navier.RK3Capture.Binary64.Projection.SameInputs.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.SameInputs.steps

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.agree

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.inviscid

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.exact_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.exact_rates

end
end Navier.RK3Capture
