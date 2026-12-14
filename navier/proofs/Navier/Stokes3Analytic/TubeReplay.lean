import Navier.Stokes3Analytic.TubeVerdict

/-! The per-cell replay of the tube certificate, without Mathlib.

A `TubeData` holds the node values of the Rust tube record: the `L^2` envelope `D c` (the upper of
`D(t_c)`, `c ≤ C`) and the base tail `W c` (the upper of `W(t_c)`), with the cell count, the width,
the rate `a` and the conversion constant `Cq ≥ C(L_0)` the envelopes used. `checkTube R T` checks,
on every cell `c < C` of the Bernstein record `R`, with `ε_c = R.epsC c`, `λ = ν L_0^2 - S L_0 - H =
606/5`, `p = (S L_0 + H) Cq = 110 Cq`, `q = L_0 R_c^2 = 68 (7/500)^2` and the enclosures `expLoA`,
`expUpA` of `e^(-a h)` and `e^(-λ h)`:
* step: `ε/a + (D c - ε/a) e^(-a h) ≤ D (c + 1)` by the sign of `D c - ε/a`;
* jump: `A + B e^(-a h) + (W c - A - B) e^(-λ h) ≤ W (c + 1)`, `A = (q + p ε/a)/λ`, `B = p (D c -
  ε/a)/(λ - a)`, by the signs of `B` and `W c - A - B` (for every `c < C`, so also at `b`);
* guard: `Cq max(D c, D (c + 1)) + max(W c, (p max(D c, D (c + 1)) + q)/λ) < 7/500`;
and `0 ≤ ε_c`, `0 ≤ D c`, the shape (`C = R.cells > 0`, `h = R.h > 0`, `a = 1/4`,
`0 ≤ Cq`, `C + 1` nodes). -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-- The node values of the tube record. -/
structure TubeData where
  cells : Nat
  h : Rat
  a : Rat
  Cq : Rat
  D : Array Rat
  W : Array Rat

/-- `λ = 1/20 · 68^2 - 11/10 · 68 - 176/5`. -/
def tubeLam : Rat := 606 / 5

/-- `q = 68 (7/500)^2`. -/
def tubeQ : Rat := 68 * (7 / 500) ^ 2

/-- `c e` bounded above from `lo ≤ e ≤ up` by the sign of `c`. -/
def enclUp (c lo up : Rat) : Rat := if 0 ≤ c then c * up else c * lo

namespace TubeData

variable (T : TubeData)

/-- `D c`. -/
def d (c : Nat) : Rat := T.D.getD c 0

/-- `W c`. -/
def w (c : Nat) : Rat := T.W.getD c 0

/-- `p = 110 Cq`. -/
def p : Rat := 110 * T.Cq

/-- The upper of `dEnv` at the end of cell `c` with `ε`. -/
def dEnd (ε : Rat) (c : Nat) : Rat :=
  ε / T.a + enclUp (T.d c - ε / T.a) (expLoA (T.a * T.h)) (expUpA (T.a * T.h))

/-- `A = (q + p ε/a)/λ`. -/
def wA (ε : Rat) : Rat := (tubeQ + T.p * (ε / T.a)) / tubeLam

/-- `B = p (D c - ε/a)/(λ - a)`. -/
def wB (ε : Rat) (c : Nat) : Rat := T.p * (T.d c - ε / T.a) / (tubeLam - T.a)

/-- The upper of `wEnv` at the end of cell `c` with `ε`. -/
def wEnd (ε : Rat) (c : Nat) : Rat :=
  T.wA ε + enclUp (T.wB ε c) (expLoA (T.a * T.h)) (expUpA (T.a * T.h)) +
    enclUp (T.w c - T.wA ε - T.wB ε c) (expLoA (tubeLam * T.h)) (expUpA (tubeLam * T.h))

/-- `Cq max(D c, D (c + 1)) + max(W c, (p max(D c, D (c + 1)) + q)/λ)`. -/
def load (c : Nat) : Rat :=
  let m := max (T.d c) (T.d (c + 1))
  T.Cq * m + max (T.w c) ((T.p * m + tubeQ) / tubeLam)

/-- Cell `c` with `ε`: signs, step, jump, guard. -/
def cellOk (ε : Rat) (c : Nat) : Bool :=
  decide (0 ≤ ε) && decide (0 ≤ T.d c) && decide (T.dEnd ε c ≤ T.d (c + 1)) &&
    decide (T.wEnd ε c ≤ T.w (c + 1)) && decide (T.load c < 7 / 500)

end TubeData

/-- The shape of the record against `R`. -/
def tubeShape (R : BRecord) (T : TubeData) : Bool :=
  T.cells == R.cells && T.h == R.h && T.a == 1 / 4 && decide (0 ≤ T.Cq) &&
    T.D.size == R.cells + 1 && T.W.size == R.cells + 1 &&
    (decide (0 < R.cells) && decide (0 < R.h))

/-- The tube replay: the shape and every cell. -/
def checkTube (R : BRecord) (T : TubeData) : Bool :=
  tubeShape R T && (List.range R.cells).all fun c => T.cellOk (R.epsC c) c

/-- A positive replay verdict supplies the positive-width premise of the tube theorem. -/
theorem tube_width_pos {R : BRecord} {T : TubeData} (ok : checkTube R T = true) : 0 < R.h := by
  simp only [checkTube, tubeShape, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.2.2

/-- `⌈q 2^128⌉/2^128` for `q ≥ 0`, an upper of `q`. -/
def up128 (q : Rat) : Rat := (upNat q (2 ^ 128) : Rat) / (2 ^ 128 : Nat)

/-- The entry gate of the handoff on node `n`: `D n + j ≤ δ`. -/
def entryOk (T : TubeData) (n : Nat) (j δ : Rat) : Bool := decide (T.d n + j ≤ δ)

/-- One propagated cell: push the rounded-up node values of cell `c`. -/
def propStep (R : BRecord) (T : TubeData) (c : Nat) : TubeData :=
  ⟨T.cells, T.h, T.a, T.Cq, T.D.push (up128 (T.dEnd (R.epsC c) c)),
    T.W.push (up128 (T.wEnd (R.epsC c) c))⟩

/-- The tube record propagated in Lean from `R`: `D 0 = W 0 = 0` and the node values `dEnd`,
`wEnd` of each cell rounded up, so every step and jump holds by construction. -/
def propagate (R : BRecord) (Cq : Rat) : TubeData :=
  (List.range R.cells).foldl (propStep R) ⟨R.cells, R.h, 1 / 4, Cq, #[0], #[0]⟩

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkTube
