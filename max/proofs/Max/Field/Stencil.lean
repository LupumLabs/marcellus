import Max.Field.Energy

/-! Cancellation between the two curls, assembled from oriented grid lines. -/

namespace Max.Field.Stencil

open Max.Field.Boundary Max.Field.Energy
open MaxFieldFrameSource.field.domain
open Aeneas.Std.Result
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {E F L : Type}

def read (u : E → ℝ) (atPlane : Option E) := (atPlane.map u).getD 0

/-- Sum contributions addressed to the same edge or face. -/
def gather (n : Nat) (index : Nat → Option E) (value : Nat → ℝ) (i : E) :=
  ∑ k ∈ Finset.range n, if index k = some i then value k else 0

private theorem pair [Fintype E] (n : Nat) (index : Nat → Option E)
    (value : Nat → ℝ) (u : E → ℝ) :
    ∑ i, gather n index value i * u i =
      ∑ k ∈ Finset.range n, value k * read u (index k) := by
  simp only [gather, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases index k <;> simp [read, ite_mul]

/-- A line of faces and their bounding edges in one difference direction.
The endpoints of a periodic line share a single stored plane. -/
structure Line (E F : Type) where
  ends : Ends
  cells : Nat
  positive : 0 < cells
  edge : Nat → Option E
  omitted : ∀ i, edge i = none ↔ ¬Active ends true cells i
  face : Nat → F
  length : ℝ
  across : ℝ
  length_pos : 0 < length
  across_pos : 0 < across
  reverse : Bool

namespace Line

def sign (l : Line E F) : ℝ := if l.reverse then -1 else 1

def area (l : Line E F) := l.length * l.across

/-- Time-integrated forward difference, before Faraday's minus sign. -/
def ahead (l : Line E F) (dt : ℝ) (u : E → ℝ) :=
  gather l.cells (fun k => some (l.face k)) fun k =>
    l.sign * dt * l.length * (read u (l.edge (top l.ends l.cells k)) - read u (l.edge k))

/-- The component swap reverses the sign of the backward difference. -/
def behind (l : Line E F) (H : F → ℝ) :=
  gather (l.cells + 1) l.edge fun i =>
    l.sign * (1 / (l.area * l.across)) *
      (sample (H ∘ l.face) (below l.ends l.cells i) - sample (H ∘ l.face) (above l.cells i))

theorem ahead_add (l : Line E F) (dt : ℝ) (u v : E → ℝ) (j : F) :
    l.ahead dt (fun i => u i + v i) j = l.ahead dt u j + l.ahead dt v j := by
  have add (a : Option E) : read (fun i => u i + v i) a = read u a + read v a := by
    cases a <;> simp [read]
  unfold ahead gather
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [add]
  split <;> ring

variable [Fintype E] [Fintype F]

/-- The same face can occur in two lines. Its coefficient must match both. -/
def Matches (l : Line E F) (volume : ℝ) (f : F → Face) (reluctivity : F → ℝ) :=
  ∀ k < l.cells, (f (l.face k)).weight =
    (1/2) * volume / (l.area * l.area) * reluctivity (l.face k)

theorem exchange (l : Line E F) (dt volume : ℝ) (u : E → ℝ) (f : F → Face)
    (r : F → ℝ) (fit : l.Matches volume f r) :
    ∑ j, l.ahead dt u j * (f j).intensity =
    ∑ i, 2 * (dt * volume / 4) * l.behind (fun j => r j * (f j).middle) i * u i := by
  let v := fun i => read u (l.edge i)
  have wall (i : Nat) (hi : ¬Active l.ends true l.cells i) : v i = 0 := by
    simp [v, (l.omitted i).mpr hi, read]
  have line := line_exchange l.ends l.positive v ((fun j => r j * (f j).middle) ∘ l.face) wall
    (l.sign * dt) volume l.length l.across l.length_pos l.across_pos
  dsimp only at line
  simp only [mul_assoc (2 * (dt * volume / 4)), ← Finset.mul_sum]
  unfold ahead behind
  rw [pair, pair, Finset.mul_sum]
  refine Eq.trans ?_ (line.trans ?_)
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [read, Face.intensity, fit k (Finset.mem_range.mp hk), v, area, mul_assoc]
  · exact Finset.sum_congr rfl fun _ _ => by unfold v area; ring

end Line

variable [Fintype E] [Fintype F] [Fintype L]

def curl (lines : L → Line E F) (H : F → ℝ) (i : E) :=
  ∑ l, (lines l).behind H i

def circulation (lines : L → Line E F) (dt : ℝ) (u : E → ℝ) (j : F) :=
  ∑ l, (lines l).ahead dt u j

theorem transpose (lines : L → Line E F) (dt volume : ℝ) (u : E → ℝ)
    (f : F → Face) (r : F → ℝ) (fit : ∀ l, (lines l).Matches volume f r) :
    ∑ j, circulation lines dt u j * (f j).intensity =
    ∑ i, 2 * (dt * volume / 4) * curl lines (fun j => r j * (f j).middle) i * u i := by
  simp only [circulation, curl, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (γ := E)]
  exact Finset.sum_congr rfl fun l _ => (lines l).exchange dt volume u f r (fit l)

/-- Exact residual for arbitrary edge and flux updates. This separates errors
in the edge equation, the magnetic drive and the two Faraday sweeps. -/
theorem residual_identity (lines : L → Line E F) (dt volume : ℝ)
    (e : E → Step) (f : F → Face) (r : F → ℝ)
    (fit : ∀ l, (lines l).Matches volume f r) :
    let s := dt * volume / 4
    let H := fun j => r j * (f j).middle
    total s e f = ok
      ((∑ i, ((e i).defect s + (2*s*(e i).curl - 2*s*curl lines H i) * (e i).twice)) +
       ∑ j, ((f j).next - (f j).previous + circulation lines dt (fun i => (e i).twice) j) *
        (f j).intensity) := by
  intro s H
  unfold total
  rw [ledger]
  congr 1
  have edges := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (e i).exchange s)
  have faces := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ =>
    ((f j).exchange).trans (mul_comm _ _))
  have adj := transpose lines dt volume (fun i => (e i).twice) f r fit
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at edges faces
  simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [sub_mul, Finset.sum_sub_distrib] at faces
  rw [adj]
  change _ = _ + (_ + ∑ i, 2*s*curl lines H i * (e i).twice)
  linarith only [edges, faces]

/-- The gain in staggered energy plus Joule heat and outward sheet flux
equals the work of the antenna. Both sweeps use the same oriented lines. -/
theorem poynting (lines : L → Line E F) (dt volume : ℝ)
    (e : E → Step) (f : F → Face) (r : F → ℝ)
    (fit : ∀ l, (lines l).Matches volume f r)
    (step : ∀ i, (e i).Realized)
    (ampere : ∀ i, (e i).curl = curl lines (fun j => r j * (f j).middle) i)
    (old : ∀ j, (f j).middle - (f j).previous = -circulation lines dt (fun i => (e i).old) j)
    (new : ∀ j, (f j).next - (f j).middle = -circulation lines dt (fun i => (e i).new) j) :
    total (dt * volume / 4) e f = ok 0 := by
  have faraday (j : F) : (f j).next - (f j).previous +
      circulation lines dt (fun i => (e i).twice) j = 0 := by
    have sums (i : E) := (Step.equation (step i)).1
    have add : circulation lines dt (fun i => (e i).twice) j =
        circulation lines dt (fun i => (e i).old) j +
        circulation lines dt (fun i => (e i).new) j := by
      simp only [circulation, sums, Line.ahead_add, Finset.sum_add_distrib]
    linarith only [old j, new j, add]
  have exactStep (i : E) := Step.defect_zero (step i) (dt * volume / 4)
  rw [residual_identity lines dt volume e f r fit]
  simp [exactStep, ampere, faraday]

end
end Max.Field.Stencil

/-- info: 'Max.Field.Stencil.residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Stencil.residual_identity

/-- info: 'Max.Field.Stencil.poynting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Stencil.poynting
