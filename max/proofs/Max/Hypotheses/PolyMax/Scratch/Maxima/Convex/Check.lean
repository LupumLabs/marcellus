/-! # Checks of the closed forms (C2), (C3) and of (N1) (Lean `Float`, evidence only)

`check NTRIAL SEED`: (a) the four identities of (C2) on random pairs of shapes (A, B); (b) g = 4
at A = (π - B)/2 and the smallest g met at random points; (c) the fourth derivatives d⁴P/du_b⁴ and
d⁴P/du_a⁴ of the potential of q = 2500 at (±50, -1) at u = (0.4, 0.45).

Claims backed: (C2), (C3) (`check 200000 1`: the identities hold to rounding on 106816 pairs,
min g found 4.000019) and the refutation of (N1) (d⁴P/du_b⁴ = -3015.5, d⁴P/du_a⁴ = -5527.3).

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source:
`Check.lean` of the prover directory, the concatenation of the parts `Jet`, `Lib`, `CheckMain` (in
this order) that its `build.sh` compiled to the binary `check`. Moved here with a namespace, the
name `run` for the old `main`, a top-level `main` that calls it and wrapped lines; what it computes
and prints is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/check.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/Check.lean` and
`leanc -O2 $TMPDIR/check.c -o $TMPDIR/check` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Check

-- Jet.lean: truncated Taylor arithmetic in two variables, total degree <= 4 (15 coefficients).
-- index of the monomial X^i Y^j : d(d+1)/2 + j with d = i + j.
def c0 : Float := 0.0
def c1 : Float := 1.0
def c2 : Float := 2.0
def c3 : Float := 3.0
def c4 : Float := 4.0
def chalf : Float := 0.5
def cquart : Float := 0.25

abbrev Jet := FloatArray

@[inline] def jix (d j : Nat) : Nat := d*(d+1)/2 + j

def jzero : Jet := FloatArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def jconst (a : Float) : Jet := jzero.set! 0 a
def jvarX (a : Float) : Jet := (jzero.set! 0 a).set! 1 c1
def jvarY (a : Float) : Jet := (jzero.set! 0 a).set! 2 c1

def jadd (a b : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (a[i]! + b[i]!)
  return r

def jsub (a b : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (a[i]! - b[i]!)
  return r

def jscale (s : Float) (a : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (s * a[i]!)
  return r

def jaddc (a : Jet) (s : Float) : Jet := a.set! 0 (a[0]! + s)

def jmul (a b : Jet) : Jet := Id.run do
  let mut r := jzero
  for d1 in [0:5] do
    for j1 in [0:d1+1] do
      let x := a[jix d1 j1]!
      if x != c0 then
        for d2 in [0:5-d1] do
          for j2 in [0:d2+1] do
            let k := jix (d1+d2) (j1+j2)
            r := r.set! k (r[k]! + x * b[jix d2 j2]!)
  return r

-- composition with a scalar function given by its Taylor coefficients g0..g4 at a[0]
def jcomp (a : Jet) (g0 g1 g2 g3 g4 : Float) : Jet :=
  let h := a.set! 0 c0
  let r := jconst g4
  let r := jaddc (jmul r h) g3
  let r := jaddc (jmul r h) g2
  let r := jaddc (jmul r h) g1
  jaddc (jmul r h) g0

def jpow (a : Jet) (r : Float) : Jet :=
  let a0 := a[0]!
  let g0 := Float.pow a0 r
  let g1 := g0 * r / a0
  let g2 := g1 * (r - 1.0) / (2.0 * a0)
  let g3 := g2 * (r - 2.0) / (3.0 * a0)
  let g4 := g3 * (r - 3.0) / (4.0 * a0)
  jcomp a g0 g1 g2 g3 g4

def jsqrt (a : Jet) : Jet := jpow a 0.5
def jinv (a : Jet) : Jet := jpow a (-1.0)

def jlog (a : Jet) : Jet :=
  let a0 := a[0]!
  let i := 1.0 / a0
  jcomp a (Float.log a0) i (-(i*i)/2.0) (i*i*i/3.0) (-(i*i*i*i)/4.0)

-- partial derivatives (result valid to one order less)
def jdx (a : Jet) : Jet := Id.run do
  let mut r := jzero
  for d in [0:4] do
    for j in [0:d+1] do
      -- coefficient of X^(d-j) Y^j in da/dX is (d-j+1) * a[X^(d-j+1) Y^j]
      r := r.set! (jix d j) ((d - j + 1).toFloat * a[jix (d+1) j]!)
  return r

def jdy (a : Jet) : Jet := Id.run do
  let mut r := jzero
  for d in [0:4] do
    for j in [0:d+1] do
      r := r.set! (jix d j) ((j + 1).toFloat * a[jix (d+1) (j+1)]!)
  return r

-- random numbers
structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def fmt (x : Float) : String := toString x
-- Lib.lean: the positive potential P in the chart u = (1/r_a, 1/r_b), a = (-1,0), b = (1,0), and
-- its 4-jet.
structure Cfg where
  px : FloatArray
  py : FloatArray
  q : FloatArray

def cm2 : Float := -2.0
def cmhalf : Float := -0.5

def uOf (x y : Float) : Float × Float :=
  (1.0 / Float.sqrt ((x+1.0)*(x+1.0) + y*y), 1.0 / Float.sqrt ((x-1.0)*(x-1.0) + y*y))

def xOf (ua ub : Float) : Option (Float × Float) :=
  if ua > 0.0 && ub > 0.0 then
    let sa := 1.0/(ua*ua)
    let sb := 1.0/(ub*ub)
    let xi := (sa - sb)/4.0
    let y2 := sa - (xi+1.0)*(xi+1.0)
    if y2 > 0.0 then some (xi, Float.sqrt y2) else none
  else none

-- 4-jet of P at the point (ua, ub) of the u-chart (the point must be in the image of H+)
def pjet (c : Cfg) (ua ub : Float) : Jet := Id.run do
  let A := jvarX ua
  let B := jvarY ub
  let sa := jpow A cm2
  let sb := jpow B cm2
  let xi := jscale cquart (jsub sa sb)
  let xi1 := jaddc xi c1
  let y2 := jsub sa (jmul xi1 xi1)
  let y := jsqrt y2
  let mut p := jzero
  for k in [0:c.px.size] do
    let dx := jaddc xi (-(c.px[k]!))
    let dy := jaddc y (-(c.py[k]!))
    let d2 := jadd (jmul dx dx) (jmul dy dy)
    p := jadd p (jscale (c.q[k]!) (jpow d2 cmhalf))
  return p

structure Pt where
  pxx : Float
  pxy : Float
  pyy : Float
  phi : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
deriving Inhabited

def ptOf (p : Jet) : Pt :=
  let jxx := jdx (jdx p)
  let jxy := jdx (jdy p)
  let jyy := jdy (jdy p)
  let ph := jsub (jmul jxx jyy) (jmul jxy jxy)
  { pxx := jxx[0]!, pxy := jxy[0]!, pyy := jyy[0]!, phi := ph[0]!, gx := ph[1]!, gy := ph[2]!,
    hxx := 2.0*ph[3]!, hxy := ph[4]!, hyy := 2.0*ph[5]! }

def Pt.inK (t : Pt) : Bool := t.pxx + t.pyy < 0.0 && t.phi > 0.0

def evalU (c : Cfg) (ua ub : Float) : Option Pt :=
  match xOf ua ub with
  | some _ => some (ptOf (pjet c ua ub))
  | none => none

def inKU (c : Cfg) (ua ub : Float) : Bool :=
  match evalU c ua ub with
  | some t => t.inK
  | none => false

-- frontier data at a point of the frontier, in the u-chart and in the log chart
structure Fr where
  ua : Float
  ub : Float
  kU : Float      -- curvature in the u-chart (positive: K locally convex)
  kLog : Float    -- curvature in the chart (log ua, log ub)
  cV : Float      -- T1 T2 (T2 - T1) for the unit tangent of the log chart
  t1 : Float
  t2 : Float
deriving Inhabited

def frOf (ua ub : Float) (t : Pt) : Fr :=
  let g := Float.sqrt (t.gx*t.gx + t.gy*t.gy)
  let nx := t.gx / g
  let ny := t.gy / g
  let tx := ny
  let ty := -nx
  let k := -(t.hxx*tx*tx + 2.0*t.hxy*tx*ty + t.hyy*ty*ty) / g
  -- log chart
  let v1 := tx/ua
  let v2 := ty/ub
  let a1 := -(tx*tx)/(ua*ua) + k*nx/ua
  let a2 := -(ty*ty)/(ub*ub) + k*ny/ub
  let sp := Float.sqrt (v1*v1 + v2*v2)
  let kl := (v1*a2 - v2*a1)/(sp*sp*sp)
  let t1 := v1/sp
  let t2 := v2/sp
  { ua, ub, kU := k, kLog := kl, cV := t1*t2*(t2 - t1), t1, t2 }

-- first exit from K along the ray from the interior point (ua0, ub0) in the direction (dx, dy) of
-- the u-chart
def exitRay (c : Cfg) (ua0 ub0 dx dy h0 : Float) : Option (Float × Float) := Id.run do
  -- march with step h0, growing slowly, until outside
  let mut s := 0.0
  let mut h := h0
  let mut found := false
  let mut lo := 0.0
  let mut hi := 0.0
  for _ in [0:4000] do
    let s1 := s + h
    if inKU c (ua0 + s1*dx) (ub0 + s1*dy) then
      s := s1
      h := h * 1.05
    else
      lo := s
      hi := s1
      found := true
      break
  if !found then return none
  for _ in [0:60] do
    let mid := 0.5*(lo+hi)
    if inKU c (ua0 + mid*dx) (ub0 + mid*dy) then lo := mid else hi := mid
  let sf := 0.5*(lo+hi)
  return some (ua0 + sf*dx, ub0 + sf*dy)
-- CheckMain: numerical checks of the closed forms of the report.
--  (a) g_B(A) = sum_k sin B_k/(sin(A_k+B_k) sin A_i sin A_j) = tau1 tau2 tau3 (1/z1+1/z2+1/z3) = 4
--  cosh^2 d(x, c)
--      with c_k = a_i a_j / sqrt(a1 a2 a3), a_k = z_k tau_k / L;  e2(c) = 1;  Xi = c/B(x,c) - x.
--  (b) g = 4 at A = (pi - B)/2 and g > 4 at random other points.
--  (c) the fourth derivative of the potential of a far charge along e_b is negative (candidate C4
--  fails).
-- usage: check NTRIAL SEED
def cpi : Float := 3.141592653589793
def cot (t : Float) : Float := Float.cos t / Float.sin t

def randTri (g : Rng) : (Float × Float × Float) × Rng :=
  let (u1, g1) := g.next
  let (u2, g2) := g1.next
  let (s, t) := if u1 + u2 > 1.0 then (1.0 - u1, 1.0 - u2) else (u1, u2)
  let a := 0.02 + 0.94*s
  let b := 0.02 + 0.94*t
  ((cpi*a, cpi*b, cpi*(1.0 - a - b)), g2)

def gAng (a1 a2 a3 b1 b2 b3 : Float) : Float :=
  Float.sin b1/(Float.sin (a1+b1) * Float.sin a2 * Float.sin a3)
  + Float.sin b2/(Float.sin (a2+b2) * Float.sin a1 * Float.sin a3)
  + Float.sin b3/(Float.sin (a3+b3) * Float.sin a1 * Float.sin a2)

def run (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nTrial := geti 0 100000
  let seed := geti 1 1
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 3)⟩
  let mut n := 0
  let mut e1 := 0.0   -- max rel |g_ang - g_z|
  let mut e2 := 0.0   -- max rel |g - 4 B(x,c)^2|
  let mut e3 := 0.0   -- max |e2(c) - 1|
  let mut e4 := 0.0   -- max |Xi - (c/B - x)|
  let mut e5 := 0.0   -- max |g(centre) - 4|
  let mut gmin := 1.0e30
  let mut e6 := 0.0   -- max | |Xi|^2 - (1 - 4/g) |
  for _ in [0:nTrial] do
    let ((b1, b2, b3), g1) := randTri g
    let ((a1, a2, a3), g2) := randTri g1
    g := g2
    let gc := gAng (0.5*(cpi-b1)) (0.5*(cpi-b2)) (0.5*(cpi-b3)) b1 b2 b3
    if Float.abs (gc - 4.0) > e5 then e5 := Float.abs (gc - 4.0)
    if a1 + b1 < cpi - 0.01 && a2 + b2 < cpi - 0.01 && a3 + b3 < cpi - 0.01 then
      n := n + 1
      let x1 := cot a1
      let x2 := cot a2
      let x3 := cot a3
      let z1 := x1 + cot b1
      let z2 := x2 + cot b2
      let z3 := x3 + cot b3
      let t1 := x2 + x3
      let t2 := x1 + x3
      let t3 := x1 + x2
      let l := z1*z2 + z2*z3 + z3*z1
      let gz := t1*t2*t3*(1.0/z1 + 1.0/z2 + 1.0/z3)
      let ga := gAng a1 a2 a3 b1 b2 b3
      if Float.abs (ga - gz)/ga > e1 then e1 := Float.abs (ga - gz)/ga
      if ga < gmin then gmin := ga
      let q1 := z1*t1/l
      let q2 := z2*t2/l
      let q3 := z3*t3/l
      let s := Float.sqrt (q1*q2*q3)
      let c1 := q2*q3/s
      let c2 := q1*q3/s
      let c3 := q1*q2/s
      let bb := 0.5*(t1*c1 + t2*c2 + t3*c3)
      if Float.abs (ga - 4.0*bb*bb)/ga > e2 then e2 := Float.abs (ga - 4.0*bb*bb)/ga
      if Float.abs (c1*c2 + c2*c3 + c3*c1 - 1.0) > e3 then
        e3 := Float.abs (c1*c2 + c2*c3 + c3*c1 - 1.0)
      let k1 := 2.0*z2*z3/(l*t1) - x1
      let k2 := 2.0*z1*z3/(l*t2) - x2
      let k3 := 2.0*z1*z2/(l*t3) - x3
      let d := Float.abs (k1 - (c1/bb - x1)) + Float.abs (k2 - (c2/bb - x2)) +
          Float.abs (k3 - (c3/bb - x3))
      let sc := Float.abs x1 + Float.abs x2 + Float.abs x3
      if d/sc > e4 then e4 := d/sc
      let nrm := -(k1*k2 + k2*k3 + k3*k1)
      if Float.abs (nrm - (1.0 - 4.0/ga)) > e6 then e6 := Float.abs (nrm - (1.0 - 4.0/ga))
  IO.println (s!"points {n}: max rel |g_ang - g_z| = {e1}; max rel |g - 4 B(x,c)^2| = {e2}; max " ++
      s!"|e2(c) - 1| = {e3}; max |Xi - (c/B - x)|/|x| = {e4}; max ||Xi|^2 - (1 - 4/g)| = {e6}")
  IO.println (s!"max |g((pi - B)/2) - 4| over {nTrial} shapes B = {e5}; min g over the random " ++
      s!"points = {gmin}")
  -- (c) candidate C4: fourth derivative along e_b of the potential of the charge (50, -1) at u =
  -- (0.4, 0.45)
  let c : Cfg :=
      { px := FloatArray.mk #[50.0], py := FloatArray.mk #[-1.0], q := FloatArray.mk #[2500.0] }
  let j := pjet c 0.4 0.45
  IO.println (s!"C4: charge 2500 at (50,-1), u = (0.4, 0.45): d^4 P/du_b^4 = {24.0*j[14]!}, d^4 " ++
      s!"P/du_a^4 = {24.0*j[10]!}")
  let c' : Cfg :=
      { px := FloatArray.mk #[-50.0], py := FloatArray.mk #[-1.0], q := FloatArray.mk #[2500.0] }
  let j' := pjet c' 0.4 0.45
  IO.println (s!"C4: charge 2500 at (-50,-1), u = (0.4, 0.45): d^4 P/du_b^4 = {24.0*j'[14]!}, " ++
      s!"d^4 P/du_a^4 = {24.0*j'[10]!}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Check

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Check in
/-- Entry point: `Check.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
