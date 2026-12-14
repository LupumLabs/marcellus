import Navier.Stokes3Analytic.DefectRecord
import Navier.Stokes3Analytic.SchurSparseDef

/-! The reference checker of the per-cell Bernstein defect bound, without Mathlib.

`checkCellRef B c` computes the integers `Zp`, `T`, `E` of `DefectSpec.lean` with `Int` and `List`
sums in the specification's order: the admitted pairs `pairsL` once per cell, per output the pairs
`hitsL` with sum `l`, per coefficient `j` the three components of `Z` once. The outputs are the
candidate list without repetitions (`nub`). A slot is `x(pi) = α + β pi + γ pi^2` with the
rationals `α = (6/h) T`, `β = Zp sigma/(D |n|^2)`, `γ = ν |n|^2 E/D^2`; it is enclosed to first
order in the width of the pinned `pi`, `|x(pi)| <= |x(piLo)| + (|β| + 2 |γ| piHi)(piHi - piLo)`,
so the cancellation inside `x` survives, and rounded up to `U = ceil (2^32 bound)`. The check is
`2 |T| sigma^2 sum U^2 <= eps_c^2 C(12, j)^2 2^64` for every `j`, in `Rat`, with `c < C`,
`eps_c >= 0` and `solOk`. It is one-way: acceptance implies `DefectSpec` (`DefectRefSound.lean`),
no equality with the Rust dyadic verdict is claimed.

`cellSumsRef B c` gives, per `j`, the six exact `pi`-free sums over outputs and components,
`S_ZZ = sum Zp^2/|n|^4`, `S_ZT = sum Zp T/|n|^2`, `S_ZE = sum Zp E`, `S_TT = sum T^2`,
`S_TE = sum T E |n|^2`, `S_EE = sum E^2 |n|^4`, so that `sum x^2 = (sigma/D)^2 pi^2 S_ZZ +
2 (sigma/D)(6/h) pi S_ZT + 2 (sigma/D)(ν/D^2) pi^3 S_ZE + (6/h)^2 S_TT + 2 (6/h)(ν/D^2) pi^2 S_TE +
(ν/D^2)^2 pi^4 S_EE`. It is a diagnostic for the Rust oracle, not used by the check. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open SchurReplay (piLo piHi)

/-- The list of `0, ..., n - 1` mapped and summed. -/
def sumR {α : Type} [Add α] [Zero α] (n : Nat) (f : Nat → α) : α := ((List.range n).map f).sum

/-- `derivT` by lists. -/
def derivL (m : Nat → Int) (j : Nat) : Int :=
  sumR 6 fun k => sumR 8 fun t => if k + t = j then b5 k * b7 t * (m (k + 1) - m k) else 0

/-- `elev` by lists. -/
def elevL (m : Nat → Int) (j : Nat) : Int :=
  sumR 7 fun i => sumR 7 fun k => if i + k = j then b6 i * b6 k * m i else 0

/-- The list without repetitions, first occurrences kept. -/
def nubAux : List Z3 → List Z3 → List Z3
  | acc, [] => acc.reverse
  | acc, x :: xs => if x ∈ acc then nubAux acc xs else nubAux (x :: acc) xs

/-- The list without repetitions. -/
def nub (xs : List Z3) : List Z3 := nubAux [] xs

/-- `|q|`. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/-- `2^e/d` as a rational. -/
def sigmaQ (e : Int) (d : Nat) : Rat :=
  if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) / (d : Rat) else 1 / ((2 ^ (-e).toNat * d : Nat) : Rat)

/-- The slot rationals `(α, β, γ)` of `(Zp, T, E)` at an output with `|n|^2 = n2`. -/
def slotPoly (h σ : Rat) (n2 : Int) (x : Int × Int × Int) : Rat × Rat × Rat :=
  (6 / h * x.2.1, x.1 * σ / ((problem.D : Rat) * n2),
    problem.ν * n2 / ((problem.D : Rat) * (problem.D : Rat)) * x.2.2)

/-- The first-order enclosure of `|α + β pi + γ pi^2|`. -/
def slotBound (p : Rat × Rat × Rat) : Rat :=
  qabs (p.1 + p.2.1 * piLo + p.2.2 * (piLo * piLo)) +
    (qabs p.2.1 + 2 * qabs p.2.2 * piHi) * (piHi - piLo)

/-- `ceil (2^32 bound)`. -/
def slotU (p : Rat × Rat × Rat) : Nat := (((2 : Rat) ^ 32) * slotBound p).ceil.toNat

namespace BRecord

variable (B : BRecord)

/-- `conv` by lists. -/
def convL (c p q j a : Nat) : Int :=
  sumR 7 fun i => sumR 7 fun k => if i + k = j then B.dd c p q i * B.y c q k a else 0

/-- The admitted ordered signed pairs. -/
def pairsL : List (Nat × Nat) :=
  (List.range (2 * B.R)).flatMap fun p => ((List.range (2 * B.R)).filter (B.pairOk p)).map (p, ·)

/-- The pairs of `ps` with sum `l`. -/
def hitsL (ps : List (Nat × Nat)) (l : Z3) : List (Nat × Nat) :=
  ps.filter fun pq => decide (add3 (B.sig pq.1) (B.sig pq.2) = l)

/-- `Z` over a list of pairs. -/
def zL (c : Nat) (hs : List (Nat × Nat)) (j a : Nat) : Int :=
  (hs.map fun pq => B.convL c pq.1 pq.2 j a).sum

/-- `T` by lists. -/
def tL (c : Nat) (l : Z3) (j a : Nat) : Int :=
  sumR B.R fun r => if B.row r = l then derivL (fun k => B.mant c k r a) j else 0

/-- `E` by lists. -/
def eL (c : Nat) (l : Z3) (j a : Nat) : Int :=
  sumR B.R fun r =>
    if B.row r = l then elevL (fun k => B.mant c k r a) j - b12 j * B.mant 0 0 r a else 0

/-- `(Zp, T, E)` of output `l`, `j`-major, from the pair list `ps`. -/
def slots (c : Nat) (ps : List (Nat × Nat)) (l : Z3) : List (List (Int × Int × Int)) :=
  let hs := B.hitsL ps l
  let w := wave l
  let n2 := nn l
  (List.range 13).map fun j =>
    let zs := (List.range 3).map fun b => B.zL c hs j b
    let zn := sumR 3 fun b => cmp w b * zs.getD b 0
    (List.range 3).map fun a => (n2 * zs.getD a 0 - cmp w a * zn, B.tL c l j a, B.eL c l j a)

/-- Every output with its slots. -/
def table (c : Nat) : List (Z3 × List (List (Int × Int × Int))) :=
  let ps := B.pairsL
  (nub B.outList).map fun l => (l, B.slots c ps l)

/-- `sum_(l, a) U^2` at coefficient `j`. -/
def jSum (σ : Rat) (tb : List (Z3 × List (List (Int × Int × Int)))) (j : Nat) : Nat :=
  (tb.map fun ls => ((ls.2.getD j []).map fun x => slotU (slotPoly B.h σ (nn ls.1) x) ^ 2).sum).sum

/-- The reference checker of cell `c`. -/
def checkCellRef (c : Nat) : Bool :=
  let tb := B.table c
  let σ := sigmaQ B.e B.d
  let ε := B.epsC c
  decide (c < B.cells) && decide (0 ≤ ε) && B.solOk c &&
    (List.range 13).all fun j =>
      decide (2 * problem.vol * (σ * σ) * (B.jSum σ tb j : Rat) ≤
        ε * ε * ((b12 j : Rat) * (b12 j : Rat)) * (2 : Rat) ^ 64)

/-- The six `pi`-free sums of coefficient `j`. -/
def cellSumsRef (c : Nat) : List (Rat × Rat × Rat × Rat × Rat × Rat) :=
  let tb := B.table c
  (List.range 13).map fun j =>
    tb.foldl (fun acc ls =>
      let n2 : Rat := nn ls.1
      (ls.2.getD j []).foldl (fun acc x =>
        let z : Rat := x.1
        let t : Rat := x.2.1
        let e : Rat := x.2.2
        (acc.1 + z * z / (n2 * n2), acc.2.1 + z * t / n2, acc.2.2.1 + z * e,
          acc.2.2.2.1 + t * t, acc.2.2.2.2.1 + t * e * n2, acc.2.2.2.2.2 + e * e * (n2 * n2))) acc)
      (0, 0, 0, 0, 0, 0)

end BRecord

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef
