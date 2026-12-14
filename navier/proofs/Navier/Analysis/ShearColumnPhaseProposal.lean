import Navier.Analysis.ShearColumnPhaseCurves

/-!
# Disposable witnesses for a family of moving trials

The imaginary correction uses the tangent of vertical translation
scaled by 0.65. Its interpolation is checked just like the real paths.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false

namespace Nodes

private def tab (f : ℤ → ℤ) := (Array.range 13).map fun (i : ℕ) => f ((i:ℤ)-6)

private def mul (x y : ℤ) := x*y/scale

private def step (dual : Bool) (i : ℕ) (v : Array ℤ) :=
  let x := fun j : ℤ => if j.natAbs ≤ 6 then v[(j+6).toNat]! else 0
  let e : ℤ := (decay (4*(count-i))).pos
  let a := mul 1720000000000 e
  let b := mul (-530000000000) (mul (mul e e) (mul e e))
  let src : ℤ := 3 * (decay (4*i)).pos
  tab fun j =>
    let k := mul a (x (j+1) - x (j-1)) + mul b (x (j+2) - x (j-2))
    let rhs := if dual then (if j = 0 then src else 0) - k else k
    x j + mul dt.pos (rhs - j*j*x j)

private def pack (i : ℕ) (x p : Array ℤ) : ℕ :=
  let q := x.map (mul (mul 650000000000 (dt.pos*i)))
  (x ++ p ++ q).foldr (fun (v : ℤ) z => (v + (bias:ℤ)).toNat + radix*z) 0

def data : Array ℕ := Id.run do
  let mut x := #[tab fun j => if j = 1 then scale else 0]
  for i in [:count] do
    x := x.push (step false i x.back!)
  let mut p := tab fun j =>
    (if j = 0 then (3 * (decay cells).pos : ℤ) else 0) +
      mul 356071259874 x.back![(j+6).toNat]!
  let mut words := #[pack count x.back! p]
  for i in [:count] do
    p := step true (count-i) p
    words := words.push (pack (count-i-1) x[count-i-1]! p)
  return words.reverse

end Nodes

private def heatWord : ℕ → ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `propose fun _ _ =>
      pure (.lam `i (.const ``Nat []) (Proposal.tree Nodes.data (.bvar 0)) .default)

inductive Trial where
  | high | mid | left

def packed : Trial → ℕ → ℕ
  | .high => heatWord
  | .mid => Curves.midWord
  | .left => Curves.leftWord

variable (trial : Trial)

def contribution (i : ℕ) (k : Term) := dt * cellCoeff i (packed trial i) (packed trial (i+1)) k

def block (n : ℕ) (k : Term) := total (fun i => contribution trial (16*n+i) k) 16

def cost (k : Term) :=
  endCoeff (packed trial count) k + total (fun n => block trial n k) 16 - penalty k

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
