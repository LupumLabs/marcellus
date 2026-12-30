/-! # (GK) in the D4 model of a one-sided lobe (Lean `Float`, evidence only)

`gkmodel N`: the model f_l(z) = Re(z³) + (w/2)|z|² + l.z with w = -6 (so K is the unit disc);
for z1, z2 on an N x N polar grid of the disc each, the (GK) value
f_{l(z1)}(z2) - f_{l(z1)}(z1), by the formula and directly; prints the largest value, where it
is attained, and the largest discrepancy between the two evaluations.

Claim backed: F-5 (report 4.1, `gkmodel 60`: the largest value is 0, at z1 = z2). The checker
proved it (its F-4 verdict, under P-2): the difference is a Re(d² (2 z1 + z2)) + (w/2)|d|² < 0
for d = z2 - z1 ≠ 0 in the open disc.

Built by the hunter from `GKModelMain.lean` of `max.uSr7SBPg` (binary `gkmodel`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/g.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/GKModel.lean` and
`leanc -O2 $TMPDIR/g.c -o $TMPDIR/gkmodel` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.GKModel

-- D4 model of a near-collinear one-sided lobe:  f_l(z) = Re(z^3) + (w/2)|z|^2 + l.z,  w = -6 (K =
-- unit disc).
-- GK value for z1, z2 in the disc: (1/2) d^T (Hess Re z^3 (z1) + w I) d + Re(d^3),  d = z2 - z1.
def cube (x y : Float) : Float := x*x*x - 3.0*x*y*y
def gkv (x1 y1 x2 y2 : Float) : Float :=
  let dx := x2 - x1; let dy := y2 - y1
  -- Hess Re z^3 at (x,y) = 6 [[x, -y], [-y, -x]]
  let q := 6.0*(x1*dx*dx - 2.0*y1*dx*dy - x1*dy*dy) - 6.0*(dx*dx + dy*dy)
  0.5*q + cube dx dy
-- direct evaluation as a check: f_{l1}(z2) - f_{l1}(z1) with l1 = -grad Re z^3 (z1) - w z1
def fl (lx ly x y : Float) : Float := cube x y - 3.0*(x*x + y*y) + lx*x + ly*y
def run (args : List String) : IO Unit := do
  let n := args[0]!.toNat!
  let mut best := -1e300; let mut arg := (0.0,0.0,0.0,0.0); let mut err := 0.0
  for i in [0:n] do
    for k in [0:n] do
      let r1 := Float.sqrt ((i.toFloat + 0.5)/n.toFloat) * 0.999999
      let t1 := 2.0*3.141592653589793*(k.toFloat)/n.toFloat
      let x1 := r1*Float.cos t1; let y1 := r1*Float.sin t1
      let lx := -(3.0*(x1*x1 - y1*y1)) + 6.0*x1
      let ly := -(-6.0*x1*y1) + 6.0*y1
      for a in [0:n] do
        for b in [0:n] do
          let r2 := Float.sqrt ((a.toFloat + 0.5)/n.toFloat) * 0.999999
          let t2 := 2.0*3.141592653589793*(b.toFloat)/n.toFloat
          let x2 := r2*Float.cos t2; let y2 := r2*Float.sin t2
          let v := gkv x1 y1 x2 y2
          let v2 := fl lx ly x2 y2 - fl lx ly x1 y1
          if (v - v2).abs > err then err := (v - v2).abs
          if v > best then best := v; arg := (x1, y1, x2, y2)
  IO.println (s!"max GK value over the disc pairs: {best} "
      ++ s!"at {arg.1} {arg.2.1} | {arg.2.2.1} {arg.2.2.2}; "
      ++ s!"check |formula - direct| <= {err}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.GKModel

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.GKModel in
/-- Entry point: `GKModel.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
