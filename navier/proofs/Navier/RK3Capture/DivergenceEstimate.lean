import Navier.RK3Capture.ProjectionMean

/-! Observed rows for the three velocity samples of a projected step. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted BinaryDivergence

/-- The observed field determines divergence up to one constant.
A different offset per cell would invalidate the work bound. -/
structure DivergenceEstimate {C : Type} (d : C → ℝ) where
  reading : C → ℝ
  radius : C → ℝ
  error : ∃ k : ℝ, ∀ i, |d i - (reading i + k)| ≤ radius i

namespace DivergenceEstimate

variable {A C : Type} [Fintype A] {m : Mesh A C} {g : A → U64} {u : A → C → U64}
  (r : Evaluation m g u)

def sampled (finite : r.Finite) :
    DivergenceEstimate (m.divergence (fun a i => realValue (u a i))) where
  reading := r.value
  radius := r.cost
  error := ⟨0, fun i => by rw [add_zero, abs_sub_comm]; exact r.error finite i⟩

def maximum {p : U64} (peak : Maximum r.word p) (finite : exponent p < 2047) :
    DivergenceEstimate (m.divergence (fun a i => realValue (u a i))) where
  reading := fun _ => 0
  radius := fun i => realValue p + r.cost i
  error := ⟨0, fun i => by rw [add_zero, sub_zero]; exact r.cell_bound peak finite i⟩

end DivergenceEstimate

namespace Binary64.Projection

variable {A C : Type} [Fintype A] {m : Mesh A C} {w : Walls m}
  {x : Projection A C} {dt : Sample}

namespace Stencil

variable {s : Stage} (t : x.Stencil w s) (run : x.Run w dt) (last : x.Finite)

def decoded (finite : t.Finite) : DivergenceEstimate (x.projected (m := m) s) where
  reading := t.residual
  radius := t.cost
  error := ⟨0, fun i => by rw [add_zero]; exact t.error run last finite i⟩

def measured (level : Sample) (live : ∀ i, exponent (t.report level i) < 2047) :
    DivergenceEstimate (x.projected (m := m) s) where
  reading i := realValue (t.report level i)
  radius := t.allowance level
  error := ⟨level.value, t.comparison level run last live⟩

/-- The work estimate needs just one peak, without a bound on the
discarded level or a second charge for the mean. -/
def maximum (level : Sample) {p : U64} (peak : Maximum (t.report level) p)
    (finite : exponent p < 2047) : DivergenceEstimate (x.projected (m := m) s) where
  reading := fun _ => 0
  radius i := realValue p + t.allowance level i
  error := ⟨level.value, fun i => by rw [zero_add]; exact t.diagnostic level run last peak finite i⟩

end Stencil

abbrev Samples (x : Projection A C) (w : Walls m) (dt : Sample) :=
  ∀ s, DivergenceEstimate (x.divergence w dt s)

def faces (x : Projection A C) (s : Stage) (a : A) := (x.field a).sample s

/-- The initial field is committed. Each later sample is the
previous projection. The final projection is not sampled again. -/
def stages (initial : DivergenceEstimate (x.divergence w dt .First))
    (first : DivergenceEstimate (x.projected (m := m) .First))
    (second : DivergenceEstimate (x.projected (m := m) .Second)) : x.Samples w dt
  | .First => initial
  | .Second => first
  | .Third => second

def direct (x : Projection A C) (w : Walls m) (dt : Sample)
    (rows : ∀ s, Evaluation m x.factors (x.faces s)) (live : ∀ s, (rows s).Finite) :
    x.Samples w dt :=
  fun s => DivergenceEstimate.sampled (rows s) (live s)

/-- Three independent measurements. The first two potentials
determine the correction probes, even if the solver is inaccurate. -/
structure Readings (x : Projection A C) (w : Walls m) where
  initial : Evaluation m x.factors (x.faces .First)
  first : x.Stencil w .First
  second : x.Stencil w .Second

namespace Readings

variable (r : x.Readings w) (run : x.Run w dt) (last : x.Finite)

def decoded (initial : r.initial.Finite) (first : r.first.Finite) (second : r.second.Finite) :
    x.Samples w dt :=
  stages (DivergenceEstimate.sampled r.initial initial)
    (r.first.decoded run last first) (r.second.decoded run last second)

def signed (a b : Sample) (initial : r.initial.Finite)
    (first : ∀ i, exponent (r.first.report a i) < 2047)
    (second : ∀ i, exponent (r.second.report b i) < 2047) : x.Samples w dt :=
  stages (DivergenceEstimate.sampled r.initial initial)
    (r.first.measured run last a first) (r.second.measured run last b second)

structure Peaks (r : x.Readings w) (a b : Sample) where
  initial : Sample
  first : Sample
  second : Sample
  base : Maximum r.initial.word initial.bits
  one : Maximum (r.first.report a) first.bits
  two : Maximum (r.second.report b) second.bits

def peaks {a b : Sample} (p : r.Peaks a b) : x.Samples w dt :=
  stages (DivergenceEstimate.maximum r.initial p.base p.initial.finite)
    (r.first.maximum run last a p.one p.first.finite)
    (r.second.maximum run last b p.two p.second.finite)

end Readings

end Binary64.Projection

end
end Navier.RK3Capture
