import Navier.Analysis.ShearColumnTicks
import Lean

/-!
# Disposable trial nodes for the two-roll replay

Explicit Euler at the center proposes two arrays of ticks per knot.
Elaboration inserts literal witnesses. The proof never needs to trust
the integrator, its precision, or the code that packs these arrays.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false

namespace Proposal

abbrev Vec := Array ℤ

private def get (x : Vec) (j : ℤ) : ℤ :=
  if j.natAbs ≤ 6 then x[(j+6).toNat]! else 0

private def tabulate (f : ℤ → ℤ) : Vec :=
  (Array.range 13).map fun (i : ℕ) => f ((i : ℤ)-6)

private def mul (x y : ℤ) := x * y / scale

private def advance (i : ℕ) (dual : Bool) (x : Vec) : Vec :=
  let e : ℤ := (decay (cells-i)).pos
  let a := mul 1800000000000 e
  let b := mul (-530000000000) (mul (mul e e) (mul e e))
  let src : ℤ := 3 * (decay i).pos
  tabulate fun j =>
    let v := mul a (get x (j+1) - get x (j-1)) + mul b (get x (j+2) - get x (j-2))
    let f := if dual then (if j = 0 then src else 0) - v else v
    get x j + mul width.pos (f - j*j*get x j)

private def pack (x p : Vec) : ℕ :=
  (x ++ p).foldr (fun (v : ℤ) z => (v + (bias:ℤ)).toNat + radix*z) 0

def nodes : Array ℕ := Id.run do
  let mut x := #[tabulate fun j => if j = 1 then scale else 0]
  for i in [:cells] do
    x := x.push (advance i false x.back!)
  let mut p := tabulate fun j =>
    (if j = 0 then (3 * (decay cells).pos : ℤ) else 0) + mul 356071259874 (get x.back! j)
  let mut words := #[pack x.back! p]
  for i in [:cells] do
    p := advance (cells-i) true p
    words := words.push (pack x[cells-i-1]! p)
  return words.reverse

/-- Balanced lookup keeps reduction independent of the time index. -/
def tree (a : Array ℕ) (i : Lean.Expr) : Lean.Expr :=
  let rec build (l : ℕ) : ℕ → Lean.Expr
    | 0 => Lean.mkRawNatLit (a[l]?.getD 0)
    | d+1 =>
      let k := l + 2^d
      let test := Lean.mkApp2 (.const ``Nat.blt []) i (Lean.mkRawNatLit k)
      Lean.mkApp4 (.const ``cond [.succ .zero]) (.const ``Nat []) test (build l d) (build k d)
  build 0 11

end Proposal

def word : ℕ → ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `propose fun _ _ =>
      pure (.lam `i (.const ``Nat []) (Proposal.tree Proposal.nodes (.bvar 0)) .default)

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay
