import Navier.RK3Capture.BinaryRow

/-! Compose three captured word updates for any assignment of scalar slabs. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Binary64

/-- A worker may read a longer committed suffix. Rates and scratch
only have to cover that worker's part. -/
structure Slab (dt : U64) where
  base : Slice U64
  scratch : Slice U64
  rate : Stage → Slice U64
  committed : scratch.val.length ≤ base.val.length
  covers : ∀ s, scratch.val.length ≤ (rate s).val.length
  first : Slice U64
  second : Slice U64
  last : Slice U64
  euler : update .First dt scratch base (rate .First) = ok first
  quarter : update .Second dt first base (rate .Second) = ok second
  final : update .Third dt second base (rate .Third) = ok last

namespace Slab

variable {dt : U64}

/-- Total for covering buffers, even when empty or when the output
is nonfinite. The latter has no real error estimate. -/
theorem run (base scratch : Slice U64) (rate : Stage → Slice U64)
    (start : scratch.val.length ≤ base.val.length)
    (covers : ∀ s, scratch.val.length ≤ (rate s).val.length) :
    ∃ r : Slab dt, r.base = base ∧ r.scratch = scratch ∧ r.rate = rate ∧
      r.last.val.length = scratch.val.length := by
  obtain ⟨a, one, la, _⟩ := spec_imp_exists
    (update_spec .First dt scratch base (rate .First) start (covers _))
  obtain ⟨b, two, lb, _⟩ := spec_imp_exists
    (update_spec .Second dt a base (rate .Second) (by omega) (by rw [la]; exact covers _))
  obtain ⟨c, three, lc, _⟩ := spec_imp_exists
    (update_spec .Third dt b base (rate .Third) (by omega) (by rw [lb, la]; exact covers _))
  exact ⟨⟨base, scratch, rate, start, covers, a, b, c, one, two, three⟩, rfl, rfl, rfl,
    lc.trans (lb.trans la)⟩

variable (r : Slab dt)

def field : Field (Fin r.scratch.val.length) where
  sample s i := match s with
    | .First => r.base.val[i.val]!
    | .Second => r.first.val[i.val]!
    | .Third => r.second.val[i.val]!
  rate s i := (r.rate s).val[i.val]!
  after i := r.last.val[i.val]!

theorem scalar : r.field.Scalar dt := by
  have start := r.committed
  have a := update_spec .First dt r.scratch r.base (r.rate .First) start (r.covers _)
  rw [r.euler, spec_ok] at a
  have la := a.1
  have b := update_spec .Second dt r.first r.base (r.rate .Second)
    (by omega) (by rw [la]; exact r.covers _)
  rw [r.quarter, spec_ok] at b
  have lb := b.1.trans la
  intro s i
  cases s with
  | First =>
    exact ⟨_, _, _, _, i.val, start, r.covers _, r.euler, i.isLt, rfl, Or.inl rfl, rfl, rfl⟩
  | Second =>
    exact ⟨r.first, r.base, r.rate .Second, _, i.val, by omega, by rw [la]; exact r.covers _,
      r.quarter, by omega, rfl, Or.inr rfl, rfl, rfl⟩
  | Third =>
    exact ⟨r.second, r.base, r.rate .Third, _, i.val, by omega, by rw [lb]; exact r.covers _,
      r.final, by omega, rfl, Or.inr rfl, rfl, rfl⟩

variable {W C : Type} (rows : W → Slab dt) (owner : C → W)
  (slot : ∀ i, Fin (rows (owner i)).scratch.val.length)

/-- Follow the same scalar slot through the three writes. The
adapter supplies a location for every physical grid cell. -/
def gather : Field C where
  sample s i := (rows (owner i)).field.sample s (slot i)
  rate s i := (rows (owner i)).field.rate s (slot i)
  after i := (rows (owner i)).field.after (slot i)

theorem gathered : (gather rows owner slot).Scalar dt := by
  intro s i
  cases s <;> exact (rows (owner i)).scalar _ (slot i)

end Slab
end Binary64

/-- info: 'Navier.RK3Capture.Binary64.Slab.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Slab.run

/-- info: 'Navier.RK3Capture.Binary64.Slab.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Slab.scalar

/-- info: 'Navier.RK3Capture.Binary64.Slab.gathered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Slab.gathered

end
end Navier.RK3Capture
