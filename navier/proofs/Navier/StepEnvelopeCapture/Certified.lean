import Navier.StepEnvelopeCapture.Spatial
import Navier.StepEnvelopeCapture.Injection
import Navier.StepEnvelopeCapture.Overlap

/-! From field measurements and the ordered drag streams to the
finite steps admitted by the binary64 return word. The mode statements
use frozen transport and the homogeneous part of each operator. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.StepLimit Navier.StaggeredCapture Navier.RK3Capture

set_option autoImplicit false

/-- Each drag supplies an ordered stream for damping and a peak scan
per axis for acceleration. The latter uses the current velocity. -/
structure Inputs (n : ℕ) (α : Type) where
  fields : Fields n
  driving : Change.Driving n
  observations : Change.Drags n
  body : Option (Spatial.Field n) := none
  streams : Fin observations.length → List (Drag.Entry α)
  components : Fin n → Flux.Component
  walls : Fin n → Option Flux.Charge
  source : Option Magnitude := none

namespace Inputs

noncomputable section

variable {n : ℕ} {α C : Type} [LinearOrder α] (q : Inputs n α)

/-- The scan for K can be cached until the drag set changes. -/
def evaluate (h : Hints) (order : List (Drag.Entry α)) : Result U64 := do
  let cached ← Drag.scan h order
  let g ← Spatial.compute q.fields.axes q.driving q.observations q.body h
  let f ← Flux.compute q.source h q.fields.axes q.components q.walls
  let c ← q.fields.assemble h cached.rates.peak g f
  step h c

variable [Fintype α] [Nonempty α] (m : Mesh (Fin n) C)

def damping := viscous m q.fields.viscosity.coefficient + Drag.highest q.streams

def transport := advective m (fun i => (q.fields.speed i).value)

def acceleration := Spatial.value q.fields.axes q.driving q.observations q.body

def flux := Flux.value q.source q.fields.axes q.components q.walls

def inverseLimit : ℝ :=
  let v := max (q.damping m) (viscous m q.fields.diffusivity.coefficient)
  Real.sqrt ((v / reach)^2 + (q.transport m + Real.sqrt (10 * (q.acceleration + q.flux^2)))^2 / 3)

def Stable (dt : U64) (x y : ℝ) : Prop :=
  ∀ z : Mode, normSq (response (seconds dt * x) (seconds dt * y) z) ≤ normSq z

def Safe (dt : U64) : Prop :=
  seconds dt * q.inverseLimit m ≤ 1 ∧
  ∀ x y : ℝ, InBox (q.damping m) (q.transport m) x y ∨
    InBox (viscous m q.fields.diffusivity.coefficient) (q.transport m) x y → Stable dt x y

/-- A finite return word never overstates the exact limit. At zero
rate the reciprocal is unbounded. An infinite return leaves strict
slack for every finite step, including the largest binary64. -/
structure Conservative (r : ℝ) (bound : U64) : Prop where
  valid : bound.val ≤ infinity
  finite : bound.val < infinity → 0 < r → seconds bound ≤ 1 / r
  unlimited : bound.val = infinity → ∀ dt : U64, dt.val < infinity → seconds dt * r < 1

theorem conservative (a : Amount) {r : ℝ} (ha : Covers a r) :
    limit a ⦃ bound => Conservative r bound ⦄ := by
  obtain ⟨b, run, fits⟩ := spec_imp_exists (accepts a r ha)
  rw [run, spec_ok]
  have finite (live : b.val < infinity) (pos : 0 < r) : seconds b ≤ 1 / r :=
    (le_div_iff₀ pos).mpr (fits b live le_rfl)
  induction a with
  | zero =>
    simp only [limit, Result.ok.injEq] at run
    subst b
    refine ⟨le_rfl, finite, fun _ dt _ => ?_⟩
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (duration_nonneg dt) ha) zero_lt_one
  | overflow =>
    simp only [limit, Result.ok.injEq] at run
    subst b
    exact ⟨by decide, finite, fun impossible => False.elim ((by decide : (0#u64).val ≠ infinity) impossible)⟩
  | finite x =>
    obtain ⟨w, code, valid, floor⟩ := reciprocal_floor x.sig x.exp x.m x.norm
    have eq : b = w := Result.ok.inj (run.symm.trans code)
    subst b
    refine ⟨valid, finite, fun infinite dt live => ?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show r ≤ rate x.m x.exp.val from ha) (duration_nonneg dt)) ((floor dt live).2 infinite)

theorem admitted (h : Hints) {order : List (Drag.Entry α)} (trace : Drag.Merge q.streams order)
    (spacing : ∀ i, m.g i = 1 / (q.fields.axes i).spacing.value) :
    q.evaluate h order ⦃ bound => Conservative (q.inverseLimit m) bound ∧
      ∀ dt : U64, dt.val < infinity → dt.val ≤ bound.val → q.Safe m dt ⦄ := by
  obtain ⟨t, scan, k, peak, hk⟩ := spec_imp_exists (Drag.peak h trace)
  obtain ⟨u, change, g, root, hg⟩ := spec_imp_exists
    (Spatial.measurement q.fields.axes q.driving q.observations q.body h)
  obtain ⟨v, inject, f, stored, hf⟩ := spec_imp_exists
    (Flux.measurement q.source h q.fields.axes q.components q.walls)
  let d : Driving := ⟨k, g, f⟩
  have run : q.evaluate h order = q.fields.compute d h := by
    simp only [evaluate, scan, change, inject, bind_tc_ok, Fields.compute, Fields.channels,
      d, peak, root, stored]
  rw [run]
  have val : (q.fields.rates d m).inverseLimit = q.inverseLimit m := by
    simp only [Fields.rates, Rates.inverseLimit, Rates.wave, weight, inverseLimit, damping,
      acceleration, transport, flux, d, hg, hf, hk]
  obtain ⟨l, result, safe⟩ := spec_imp_exists (q.fields.admitted d m h spacing)
  rw [result, spec_ok]
  have certificate : Conservative (q.inverseLimit m) l := by
    obtain ⟨c, build, bounds⟩ := spec_imp_exists (q.fields.enclosed d m h spacing)
    obtain ⟨a, invert, covered⟩ := spec_imp_exists (policy h bounds)
    simp only [Fields.compute, step, build, invert, bind_tc_ok] at result
    have proof := conservative a covered
    rw [result, spec_ok, val] at proof
    exact proof
  refine ⟨certificate, ?_⟩
  intro dt finite fits
  obtain ⟨bound, modes⟩ := safe dt finite fits
  rw [val] at bound
  refine ⟨bound, ?_⟩
  simp only [Fields.rates, d, hk] at modes
  exact modes


variable [Fintype C] (w : Walls m) (u : Fin n → C → ℝ)
  (sol : m.Solenoidal u) (hu : ∀ j i, |u j i| ≤ (q.fields.speed j).value)

private theorem coefficient_nonneg (k : Diffusion n) : 0 ≤ k.coefficient := by
  cases k with
  | zero => exact le_rfl
  | active k _ | overflow k => exact k.nonneg

include sol hu in
theorem scalar {dt : U64} (safe : q.Safe m dt)
    (sides : Fin n → Side × Side) (x y : C → ℝ) (a b : ℝ) (nonzero : 0 < mass x y)
    (eq : ∀ i, modeEq a b (x i) (y i)
      (w.scalarRate sides q.fields.diffusivity.coefficient u x i -
        w.scalarRate sides q.fields.diffusivity.coefficient u 0 i)
      (w.scalarRate sides q.fields.diffusivity.coefficient u y i -
        w.scalarRate sides q.fields.diffusivity.coefficient u 0 i)) :
    Stable dt a b := by
  exact safe.2 a b (.inr (scalar_box w u (fun i => (q.fields.speed i).value) sol hu
    sides _ (coefficient_nonneg _) x y a b nonzero eq))

include sol hu in
theorem velocity {dt : U64} (safe : q.Safe m dt) (ends : Ends (Fin n))
    (drags : Drags (Fin q.observations.length) (Fin n) C) (key : Fin n → C → α)
    (entries : ∀ d j i, drags.rate d j i = Drag.load (key j i) (q.streams d))
    (x y : Fin n → C → ℝ) (px py : C → ℝ) (a b : ℝ)
    (xc : w.Closed x) (yc : w.Closed y) (xs : m.Solenoidal x) (ys : m.Solenoidal y)
    (nonzero : 0 < ∑ j, mass (x j) (y j))
    (eq : ∀ j i, modeEq a b (x j i) (y j i)
      (projected w u ends q.fields.viscosity.coefficient drags x px j i)
      (projected w u ends q.fields.viscosity.coefficient drags y py j i)) :
    Stable dt a b := by
  have hd (j i) : ∑ d, drags.rate d j i ≤ Drag.highest q.streams := by
    simp only [entries]
    exact Drag.component_le q.streams _
  exact safe.2 a b (.inl (velocity_box w u (fun i => (q.fields.speed i).value) sol hu ends _ drags
    (coefficient_nonneg _) _ hd x y px py a b xc yc xs ys nonzero eq))

end
/-- info: 'Navier.StepEnvelopeCapture.Inputs.conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conservative

/-- info: 'Navier.StepEnvelopeCapture.Inputs.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admitted

/-- info: 'Navier.StepEnvelopeCapture.Inputs.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar

/-- info: 'Navier.StepEnvelopeCapture.Inputs.velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms velocity

end Inputs
end Navier.StepEnvelopeCapture
