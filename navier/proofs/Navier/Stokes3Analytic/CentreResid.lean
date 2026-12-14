import Navier.Stokes3Analytic.CentreFacts
import Navier.Stokes3Analytic.AnchorRecord0

/-! The residual check of the steady centre, without Mathlib.

The centre `z` and the datum `U` are the sine fields of row lists. `signedRows rs` lists the
signed rows, `(-l, -v)` reversed and then `(l, v)`: the field is `-(i/2) w(m)` at every mode,
`w(m) = sum` of the signed vectors at `m` (`wAt`), whatever the rows. At an output `t` the
convolution is `-(i/4)(pi/15) Z(t)`, `Z(t) = sum_m (n_m . w(t - m)) w_m` over the signed rows;
`zAt` joins the shifted signed rows `t - m` with the signed rows (`joinF`, both sorted, which the
check verifies), so each hit `t - m = p` costs one product. With `Pi c = c - n (n . c)/|n|^2`
(`projQ`), `n = n(t)`, the residual `ν A z + B(z, z) - ν A U` at `t` is `-i (pi^2 γ + pi β)`,
`γ = |n|^2 (w_z - w_U)/9000` (`ν/450`), `β = Pi Z/60` (`slots`). Each component is enclosed by
`slotBound (0, β, γ)` of `DefectRef.lean` and its square rounded up over `wD = 2^128`.

The outputs are the signed keys of both lists and every sum `m + p` of two signed keys of `z`:
`outputs` merges the translates `m + keys` one at a time (`unionF`), sorted and without repeats
when the keys are sorted, so no merge is longer than the outputs; repeats would only enlarge the
sum. `residOk C B`: the signed rows of
`C` are strictly sorted, every shifted list is nondecreasing, and `480000000 sum_t U(t) <= wD`,
so `E(r_z) <= 1/480000000 = (1/4000)^2/30`. `CentreResidSound.lean` proves it; the executable
`centrecheck` runs it. -/

namespace Navier.Stokes3Analytic.CentreFacts

open SchurReplay (Z3 Q3 qdot)
open SchurSparse (lt3 eq3 strict nondec joinF negT add3z sub3z)
open BernsteinDefect (wave nn upNat wD slotBound)

/-- The signed rows: `(-l, -v)` reversed, then `(l, v)`. -/
def signedRows (rs : List (Z3 × Q3)) : List (Z3 × Q3) :=
  (rs.map fun x => (negT x.1, negQ x.2)).reverse ++ rs

/-- `a + b`. -/
def addQ (a b : Q3) : Q3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- `c v`. -/
def smulQ (c : Rat) (v : Q3) : Q3 := (c * v.1, c * v.2.1, c * v.2.2)

/-- The sum of a list of triples. -/
def sumQ (l : List Q3) : Q3 := l.foldr addQ (0, 0, 0)

/-- The signed vector at `t`. -/
def wAt (ys : List (Z3 × Q3)) (t : Z3) : Q3 :=
  sumQ (ys.map fun y => if y.1 = t then y.2 else (0, 0, 0))

/-- The signed rows shifted to `t - m`, keyed by the shift. -/
def shifted (sc : List (Z3 × Q3)) (t : Z3) : List (Z3 × (Z3 × Q3)) :=
  sc.reverse.map fun m => (sub3z t m.1, m)

/-- `Z(t) = sum_(m + p = t) (n_m . v_p) v_m` over the signed rows, by one join. -/
def zAt (sc : List (Z3 × Q3)) (t : Z3) : Q3 :=
  let xs := shifted sc t
  sumQ ((joinF Prod.fst Prod.fst (xs.length + sc.length) xs sc).map fun pr =>
    smulQ (qdot (wave pr.1.2.1) pr.2.2) pr.1.2.2)

/-- `Pi c = c - n (n . c)/|n|^2`. -/
def projQ (n : Z3) (q : Q3) : Q3 :=
  let c := qdot n q / ((n.1 * n.1 + n.2.1 * n.2.1 + n.2.2 * n.2.2 : Int) : Rat)
  (q.1 - n.1 * c, q.2.1 - n.2.1 * c, q.2.2 - n.2.2 * c)

/-- The three slots `(0, β, γ)` of the residual at `t`. -/
def slots (sc sb : List (Z3 × Q3)) (t : Z3) : List (Rat × Rat × Rat) :=
  let n2 : Rat := nn t
  let d := subQ (wAt sc t) (wAt sb t)
  let p := projQ (wave t) (zAt sc t)
  [(0, p.1 / 60, n2 * d.1 / 9000), (0, p.2.1 / 60, n2 * d.2.1 / 9000),
    (0, p.2.2 / 60, n2 * d.2.2 / 9000)]

/-- `sum_a ⌈slotBound^2 wD⌉` at `t`. -/
def outTerm (sc sb : List (Z3 × Q3)) (t : Z3) : Nat :=
  ((slots sc sb t).map fun s => upNat (slotBound s * slotBound s) wD).sum

/-- The union of two sorted key lists, repeats merged, with fuel. -/
def unionF : Nat → List Z3 → List Z3 → List Z3
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if lt3 x y then x :: unionF n xs (y :: ys)
    else if lt3 y x then y :: unionF n (x :: xs) ys
    else x :: unionF n xs ys

/-- `acc` united with the keys of `ys`. -/
def unite (acc : List Z3) (ys : List Z3) : List Z3 := unionF (acc.length + ys.length) acc ys

/-- The outputs: the signed keys of both lists and every `m + p`. -/
def outputs (sc sb : List (Z3 × Q3)) : List Z3 :=
  sc.foldl (fun acc m => unite acc (sc.map fun p => add3z m.1 p.1))
    (unite (sc.map Prod.fst) (sb.map Prod.fst))

/-- The data of one run. -/
structure ResidReport where
  sorted : Bool
  shifts : Bool
  outs : Nat
  total : Nat

/-- The run on the rows `C` of the centre and `B` of the datum. -/
def residReport (C B : List (Z3 × Q3)) : ResidReport :=
  let sc := signedRows C
  let sb := signedRows B
  let os := outputs sc sb
  ⟨strict Prod.fst sc, os.all (fun t => nondec Prod.fst (shifted sc t)), os.length,
    (os.map (outTerm sc sb)).sum⟩

/-- The verdict of a report: `480000000 sum U <= wD`. -/
def ResidReport.ok (r : ResidReport) : Bool :=
  r.sorted && r.shifts && decide (r.total * 480000000 ≤ wD)

/-- The residual check: `E(r_z) <= (1/4000)^2/30`. -/
def residOk (C B : List (Z3 × Q3)) : Bool := (residReport C B).ok

end Navier.Stokes3Analytic.CentreFacts

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residOk
