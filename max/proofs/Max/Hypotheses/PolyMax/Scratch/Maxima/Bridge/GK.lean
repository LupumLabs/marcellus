/-! # Float check of the hypothesis (GK) of the bridge (Lean `Float`, evidence only)

`gk` (no arguments; any given are ignored): twelve configurations from the fixed seed 12345,
sites a = (-1, 0), b = (1, 0) and 1, 2 or 3 random positive charges below the line ab (trial t
has 1 + t % 3 of them). For each it computes the charge map F of `Chart.chargeAt` by the Cramer
formula on a grid of 90 × 45 points of the upper half-plane, the region
{y > 0, trace H < 0, det H > 0} for the charges F(z), and prints the number of grid points of
the region, the largest relative value of V_{F(z)}(z') - V_{F(z)}(z) over pairs of them (the
hypothesis `support` of `Chart.one_sided` and `Chart.charge_injOn` asks that it be ≤ 0) and the
least component of F on the region.

Claims backed: the reviewer's non-vacuity check of (GK) in `reports/ChartCheck.txt` (11 of 12
configurations have a nonempty region of 27 to 306 points, F > 0 on it, largest value 0).
Written by the reviewer of round two (`gk/GK.lean` of
`/Volumes/helio-clytie/scratch/max/tmp/max.DM8sVN6I`, fifteenth session); moved here with a
namespace, the old `main` renamed `trials`, a top-level `main` that calls it and the unused
bindings `X`, `Y` of the pair loop in `run` written `_` (the linter warned on them).

The original header comment of the program:

Check (GK) in the exact form of Chart.charge_injOn: sites a = (-1,0), b = (1,0),
positives below the line (eta < 0). F by Cramer with the Gram matrix of x - a, x - b,
region = {y > 0, trace H < 0, det H > 0} for the charges F(x). Report the largest value of
V_{F(z)}(z') - V_{F(z)}(z) over grid pairs of the region, and min F components on K.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/gk.c Max/Hypotheses/PolyMax/Scratch/Maxima/Bridge/GK.lean` and
`leanc -O2 $TMPDIR/gk.c -o $TMPDIR/gk` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.GK

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def unif (s : UInt64) : Float := (s >>> 11).toFloat / 9007199254740992.0

-- field of positives at (X,Y): sum q (x - p)/r^3
def fieldP (ps : Array Site) (X Y : Float) : Float × Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  for s in ps do
    let dx := X - s.x
    let dy := Y - s.y
    let r := Float.sqrt (dx*dx + dy*dy)
    let r3 := r*r*r
    gx := gx + s.q * dx / r3
    gy := gy + s.q * dy / r3
  return (gx, gy)

def potP (ps : Array Site) (X Y : Float) : Float := Id.run do
  let mut v := 0.0
  for s in ps do
    let dx := X - s.x
    let dy := Y - s.y
    v := v + s.q / Float.sqrt (dx*dx + dy*dy)
  return v

def chargeF (ps : Array Site) (X Y : Float) : Float × Float :=
  let (gx, gy) := fieldP ps X Y
  let ax := X + 1.0
  let ay := Y
  let bx := X - 1.0
  let by_ := Y
  let aa := ax*ax + ay*ay
  let bb := bx*bx + by_*by_
  let ab := ax*bx + ay*by_
  let ga := gx*ax + gy*ay
  let gb := gx*bx + gy*by_
  let den := aa*bb - ab*ab
  let s := (ga*bb - gb*ab) / den
  let t := (gb*aa - ga*ab) / den
  let ra := Float.sqrt aa
  let rb := Float.sqrt bb
  (s * ra*ra*ra, t * rb*rb*rb)

-- planar Hessian of sum c/r at (X,Y)
def hess (cs : Array Site) (X Y : Float) : Float × Float × Float := Id.run do
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  for s in cs do
    let dx := X - s.x
    let dy := Y - s.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r*r2
    let r5 := r3*r2
    hxx := hxx + s.q * (3.0*dx*dx/r5 - 1.0/r3)
    hxy := hxy + s.q * (3.0*dx*dy/r5)
    hyy := hyy + s.q * (3.0*dy*dy/r5 - 1.0/r3)
  return (hxx, hxy, hyy)

def run (ps : Array Site) (N : Nat) : String := Id.run do
  let lo := -4.0
  let hi := 4.0
  let h := (hi - lo) / N.toFloat
  let mut pts : Array (Float × Float × Float × Float × Float) := #[]
  let mut minF := 1.0e9
  for i in [0:N] do
    for j in [1:N/2+1] do
      let X := lo + (i.toFloat + 0.5) * h
      let Y := (j.toFloat - 0.5) * h
      let (al, be) := chargeF ps X Y
      let cs := ps.push ⟨-1.0, 0.0, -al⟩ |>.push ⟨1.0, 0.0, -be⟩
      let (a, bxy, c) := hess cs X Y
      if a + c < 0.0 && a*c - bxy*bxy > 0.0 then
        let v := potP ps X Y - al / Float.sqrt ((X+1.0)*(X+1.0)+Y*Y)
          - be / Float.sqrt ((X-1.0)*(X-1.0)+Y*Y)
        pts := pts.push (X, Y, al, be, v)
        minF := min minF (min al be)
  let mut worst := -1.0e9
  for z in pts do
    let (_, _, al, be, v) := z
    for z' in pts do
      let (X', Y', _, _, _) := z'
      let v' := potP ps X' Y' - al / Float.sqrt ((X'+1.0)*(X'+1.0)+Y'*Y')
        - be / Float.sqrt ((X'-1.0)*(X'-1.0)+Y'*Y')
      let d := (v' - v) / (Float.abs v + 1.0)
      if d > worst then worst := d
  return s!"K points {pts.size}  worst rel V(z')-V(z) {worst}  min F on K {minF}"

def trials : IO Unit := do
  let mut s : UInt64 := 12345
  for trial in [0:12] do
    let m := 1 + trial % 3
    let mut ps : Array Site := #[]
    for _ in [0:m] do
      s := lcg s
      let x := 4.0 * unif s - 2.0
      s := lcg s
      let y := -(0.1 + 2.0 * unif s)
      s := lcg s
      let q := 0.2 + 2.0 * unif s
      ps := ps.push ⟨x, y, q⟩
    IO.println s!"trial {trial} m {m}: {run ps 90}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.GK

def main (_args : List String) : IO Unit := Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.GK.trials
