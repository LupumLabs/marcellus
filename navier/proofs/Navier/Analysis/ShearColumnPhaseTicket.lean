import Navier.Analysis.ShearColumnPhaseProposal
import Mathlib.Tactic.IntervalCases

/-!
# Exact block checks

The proposed block sums are ordinary data. The kernel compares all
three components for every monomial, sixteen time cells at a time.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false

def terms : List Term :=
  [.unit, .a, .b, .aa, .bb, .ab, .dd, .cd, .cc, .add,
    .bdd, .acd, .bcd, .aadd, .bbdd, .abdd, .dddd, .cddd, .ccdd]

abbrev Ticket := List (List (ℕ × ℕ × ℕ))

def propose (trial : Trial) : Ticket :=
  (List.range 16).map fun n => terms.map fun k =>
    let z := block trial n k
    (z.pos,z.neg,z.rad)

def Ticket.read (ticket : Ticket) (n : ℕ) (k : Term) : Ball :=
  let (p,m,r) := ((ticket[n]?.getD [])[terms.idxOf k]?).getD (0,0,0)
  ⟨p,m,r⟩

def matchesBlock (trial : Trial) (ticket : Ticket) (n : ℕ) :=
  terms.all fun k =>
    let x := block trial n k
    let y := ticket.read n k
    x.pos == y.pos && x.neg == y.neg && x.rad == y.rad

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
