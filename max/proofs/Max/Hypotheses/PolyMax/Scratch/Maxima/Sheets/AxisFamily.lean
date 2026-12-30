/-! # The axis family against C3 (Lean `Float`, evidence only)

The verifier's search for maxima on both sides of line ab (a refutation of conjecture C3 of the
sheets report). Symmetric family: a = (-1,0), b = (1,0), α = β = 1, positive sites on the axis
ξ = 0 at heights y_k. On the axis grad f is along the axis and the Hessian is diagonal:
g(η) = Σ q_k/|η - y_k| - 2/√(1+η²), H_ηη = g''(η) = Σ 2 q_k/|η - y_k|³ + 2(1 - 2η²)/(1+η²)^(5/2),
H_ξξ = -Σ q_k/|η - y_k|³ - 2(2 - η²)/(1+η²)^(5/2). Each sample draws η1 > 0 > η2, M sites (the
first above, the second below the line, the others on a random side) and solves g'(η1) = g'(η2)
= 0 for the first two charges; a sample with both charges positive and the four second
derivatives negative has maxima on both sides. Usage `axisfamily N SEED M` (defaults 1000000, 1,
2): prints at most 12 `FOUND` lines and a summary with the number of positive solutions, the
number with maxima on both sides and the best margin (positive means found). Backs C3 (search 1).

Written in the fifteenth session; see `README.md` in this directory. Compile from `proofs/` to a
binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/ax.c Max/Hypotheses/PolyMax/Scratch/Maxima/Sheets/AxisFamily.lean` and
`leanc -O2 $TMPDIR/ax.c -o $TMPDIR/axisfamily` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.AxisFamily

@[inline] def rstep (g : UInt64) : UInt64 :=
  let g := g ^^^ (g >>> 12)
  let g := g ^^^ (g <<< 25)
  g ^^^ (g >>> 27)
@[inline] def rfl01 (g : UInt64) : Float :=
  ((g * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

def coef (eta y : Float) : Float :=
  let d := eta - y
  (if d > 0.0 then -1.0 else 1.0)/(d*d)
def rhs (eta : Float) : Float := -2.0*eta/Float.pow (1.0+eta*eta) 1.5
def hee (qs ys : Array Float) (eta : Float) : Float := Id.run do
  let mut s := 2.0*(1.0-2.0*eta*eta)/Float.pow (1.0+eta*eta) 2.5
  for i in [0:qs.size] do
    let d := Float.abs (eta - ys[i]!)
    s := s + 2.0*qs[i]!/(d*d*d)
  return s
def hxx (qs ys : Array Float) (eta : Float) : Float := Id.run do
  let mut s := -2.0*(2.0-eta*eta)/Float.pow (1.0+eta*eta) 2.5
  for i in [0:qs.size] do
    let d := Float.abs (eta - ys[i]!)
    s := s - qs[i]!/(d*d*d)
  return s

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.AxisFamily

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.AxisFamily in
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 1000000
  let seed := (args[1]? >>= String.toNat?).getD 1
  let m := (args[2]? >>= String.toNat?).getD 2
  let mut g : UInt64 := (seed.toUInt64 + 3) * 0x9E3779B97F4A7C15
  let mut found := 0
  let mut posq := 0
  let mut best := -1.0e300
  for _ in [0:n] do
    g := rstep g
    let e1 := Float.exp (-1.5 + 3.5*rfl01 g)
    g := rstep g
    let e2 := -(Float.exp (-1.5 + 3.5*rfl01 g))
    -- sites: first in H+, second in H-, others random side; heights log-uniform 0.05 .. 30
    let mut ys : Array Float := #[]
    let mut qs : Array Float := #[]
    for k in [0:m] do
      g := rstep g
      let h := Float.exp (-3.0 + 6.4*rfl01 g)
      g := rstep g
      let sg := if k == 0 then 1.0 else if k == 1 then -1.0
        else (if rfl01 g < 0.5 then 1.0 else -1.0)
      ys := ys.push (sg*h)
      g := rstep g
      qs := qs.push (Float.exp (-4.0 + 8.0*rfl01 g))
    -- solve for q_0, q_1 from g'(e1) = g'(e2) = 0 (others fixed)
    let mut r1 := rhs e1
    let mut r2 := rhs e2
    for k in [2:m] do
      r1 := r1 - qs[k]!*coef e1 ys[k]!
      r2 := r2 - qs[k]!*coef e2 ys[k]!
    let a11 := coef e1 ys[0]!
    let a12 := coef e1 ys[1]!
    let a21 := coef e2 ys[0]!
    let a22 := coef e2 ys[1]!
    let det := a11*a22 - a12*a21
    if det == 0.0 then continue
    let q0 := (r1*a22 - a12*r2)/det
    let q1 := (a11*r2 - a21*r1)/det
    if q0 > 0.0 && q1 > 0.0 then
      posq := posq + 1
      qs := qs.set! 0 q0
      qs := qs.set! 1 q1
      let h1 := hee qs ys e1
      let h2 := hee qs ys e2
      let x1 := hxx qs ys e1
      let x2 := hxx qs ys e2
      let worst := max (max h1 h2) (max x1 x2)
      if -worst > best then best := -worst
      if h1 < 0.0 && h2 < 0.0 && x1 < 0.0 && x2 < 0.0 then
        found := found + 1
        if found <= 12 then
          IO.println s!"FOUND eta1={e1} eta2={e2} ys={ys} qs={qs}  Hee=({h1},{h2}) Hxx=({x1},{x2})"
  IO.println (s!"axis: m={m} samples={n} seed={seed}: positive solutions {posq};" ++
    s!" with maxima on both sides: {found}; best margin (>0 means found) {best}")
