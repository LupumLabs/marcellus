import Navier.Hall.Sample
import Navier.Hall.Witness
import Navier.Hall.BlockCheck

/-!
# Replay of the 300 Hall rows

Each row uses the same two polynomials. The check records the width of
the final words too, so the Rust comparison needs no narrowing assumption.
-/

namespace Navier.Analysis.Hall.Witness

open BlockCheck Grid Necessity Finset

set_option autoImplicit false

structure Row where
  sl : ℕ
  su : ℕ
  a : Gain.Bounds
  b : Gain.Bounds

def row (j : ℕ) : Row :=
  ⟨lo j, hi j, low.bounds lo hi j, high.bounds lo hi j⟩

namespace Row

variable (p : Row)

def outer : Words := left p.sl p.a.lower p.a.upper p.b.lower p.b.upper
def inner : Words := right p.sl p.a.lower p.a.upper p.b.lower p.b.upper

def fits (w : Words) : Bool := decide (w.x < 2 ^ 64 ∧ w.y < 2 ^ 64 ∧ w.r < 2 ^ 64)

def valid : Bool :=
  p.a.valid && p.b.valid && fits p.outer && fits p.inner &&
    check p.sl p.su p.a.lower p.a.upper p.b.lower p.b.upper

end Row

/- Splitting the grid bounds the work of each kernel reduction. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem run (block : Fin 10) :
    ∀ i : Fin 30, (row (30 * block.val + i.val + 1)).valid = true := by
  fin_cases block <;> decide +kernel

theorem valid {j : ℕ} (hj : j ∈ Icc 1 300) : (row j).valid = true := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hj
  have h := run ⟨(j - 1) / 30, by omega⟩ ⟨(j - 1) % 30, by omega⟩
  dsimp only at h
  rwa [show 30 * ((j - 1) / 30) + (j - 1) % 30 + 1 = j by omega] at h

theorem verified {j : ℕ} (hj : j ∈ Icc 1 300) :
    (row j).outer.ok ∧ (row j).inner.ok ∧ Row.fits (row j).outer ∧ Row.fits (row j).inner ∧
    Enclosed (row j).outer (row j).inner (sample j) (low.polynomial.eval (sample j ^ 2))
      (high.polynomial.eval (sample j ^ 2)) := by
  have h := valid hj
  simp only [Row.valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨va, vb⟩, smallA⟩, smallB⟩, ok⟩ := h
  have bounds := enclose (sample_bounds hj) (low.enclose Grid.bounds j va)
    (high.enclose Grid.bounds j vb) ok
  simp only [check, Bool.and_eq_true] at ok
  exact ⟨ok.1.2, ok.2, smallA, smallB, bounds⟩

theorem rows (j : ℕ) (hj : j ∈ Icc 1 300) :
    Radius.Row442 (sample j) (low.polynomial.eval (sample j ^ 2))
      (high.polynomial.eval (sample j ^ 2)) := by
  have h := valid hj
  simp only [Row.valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨va, vb⟩, _⟩, _⟩, ok⟩ := h
  exact sound (sample_bounds hj) (low.enclose Grid.bounds j va) (high.enclose Grid.bounds j vb) ok

end Navier.Analysis.Hall.Witness

/-- info: 'Navier.Analysis.Hall.Witness.valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Witness.valid

/-- info: 'Navier.Analysis.Hall.Witness.verified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Witness.verified

/-- info: 'Navier.Analysis.Hall.Witness.rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Witness.rows
