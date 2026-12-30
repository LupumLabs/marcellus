/-! # One chord of the u-chart in detail (Lean `Float`, evidence only)

`cex PX PY UA1 UB1 UA2 UB2` (decimal numbers): one charge at (PX, PY), PY < 0; along the u-chord
from (UA1, UB1) to (UA2, UB2) prints, point by point, membership in K (det/tr² of Hess_u P), P''
along the chord and the (GK) defect.

Claim backed: the (U1) evidence of section 8 of the report: `cex 1 -0.1 0.449204 0.293747
0.584990 0.334461`, a chord that leaves K (det/tr² from +0.0128 down to -0.0071 and back to
+0.0061) while P'' stays negative and the (GK) defect is <= 0.

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source: `Cex.lean`
of the prover directory, the concatenation of the parts `Jet`, `Lib`, `Fast`, `CexMain` (in this
order) that its `build.sh` compiled to the binary `cex`. Moved here with a namespace, the name `run`
for the old `main`, a top-level `main` that calls it and wrapped lines; what it computes and prints
is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/cex.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/Cex.lean` and
`leanc -O2 $TMPDIR/cex.c -o $TMPDIR/cex` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Cex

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
-- Fast.lean: cheap membership test for K (Hessian of f in the plane at the charges F(x)).
def fK0 : Float := 0.0
def fK1 : Float := 1.0
def fK3 : Float := 3.0

structure Ev where
  al : Float
  be : Float
  tr : Float
  det : Float
deriving Inhabited

partial def evAcc (px py q : FloatArray) (x y : Float) (k : Nat)
    (gx gy hxx hxy hyy : Float) : Ev :=
  if k < px.size then
    let dx := x - px[k]!
    let dy := y - py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    let c := q[k]!
    evAcc px py q x y (k+1) (gx - c * dx / r3) (gy - c * dy / r3)
      (hxx + c * (fK3*dx*dx - r2) / r5) (hxy + c * (fK3*dx*dy) / r5)
      (hyy + c * (fK3*dy*dy - r2) / r5)
  else
    let ax := x + fK1
    let bx := x - fK1
    let ra2 := ax*ax + y*y
    let rb2 := bx*bx + y*y
    let ra := Float.sqrt ra2
    let rb := Float.sqrt rb2
    let ra3 := ra2*ra
    let rb3 := rb2*rb
    let Ax := -ax/ra3
    let Ay := -y/ra3
    let Bx := -bx/rb3
    let By := -y/rb3
    let d := Ax*By - Ay*Bx
    let al := (gx*By - gy*Bx)/d
    let be := (Ax*gy - Ay*gx)/d
    let ra5 := ra3*ra2
    let rb5 := rb3*rb2
    let hxx := hxx - al*(fK3*ax*ax - ra2)/ra5 - be*(fK3*bx*bx - rb2)/rb5
    let hxy := hxy - al*(fK3*ax*y)/ra5 - be*(fK3*bx*y)/rb5
    let hyy := hyy - al*(fK3*y*y - ra2)/ra5 - be*(fK3*y*y - rb2)/rb5
    { al, be, tr := hxx + hyy, det := hxx*hyy - hxy*hxy }

def ev (c : Cfg) (x y : Float) : Ev := evAcc c.px c.py c.q x y 0 fK0 fK0 fK0 fK0 fK0

def Ev.inK (e : Ev) : Bool := e.tr < fK0 && e.det > fK0

def inKfast (c : Cfg) (ua ub : Float) : Bool :=
  match xOf ua ub with
  | some (x, y) => (ev c x y).inK
  | none => false

-- first exit from K along a ray of the u-chart, cheap test
def exitFast (c : Cfg) (ua0 ub0 dx dy h0 : Float) : Option (Float × Float) := Id.run do
  let mut s := 0.0
  let mut h := h0
  let mut found := false
  let mut lo := 0.0
  let mut hi := 0.0
  for _ in [0:3000] do
    let s1 := s + h
    if inKfast c (ua0 + s1*dx) (ub0 + s1*dy) then
      s := s1
      h := h * 1.1
    else
      lo := s
      hi := s1
      found := true
      break
  if !found then return none
  for _ in [0:55] do
    let mid := 0.5*(lo+hi)
    if inKfast c (ua0 + mid*dx) (ub0 + mid*dy) then lo := mid else hi := mid
  let sf := 0.5*(lo+hi)
  return some (ua0 + sf*dx, ub0 + sf*dy)

-- trace the frontier by rays from an interior point; returns the frontier data
def traceFr (c : Cfg) (ua0 ub0 : Float) (nRay : Nat) : Array Fr := Id.run do
  let mut pts : Array Fr := #[]
  let h0 := 2.0e-4 * Float.sqrt (ua0*ua0 + ub0*ub0)
  for r in [0:nRay] do
    let th := 6.283185307179586 * (r.toFloat + 0.37) / nRay.toFloat
    match exitFast c ua0 ub0 (Float.cos th) (Float.sin th) h0 with
    | some (ua, ub) =>
      match evalU c ua ub with
      | some t => pts := pts.push (frOf ua ub t)
      | none => pure ()
    | none => pure ()
  return pts

structure Stat where
  n : Nat
  diam : Float
  kmin : Float     -- min of kU * diam
  klmin : Float    -- min of kLog
  pm : Float       -- p_-  (max over cV < 0 of kLog / cV)
  pp : Float       -- p_+  (min over cV > 0 of kLog / cV)
  cx : Float       -- centroid of the frontier points
  cy : Float
deriving Inhabited

def statOf (pts : Array Fr) : Stat := Id.run do
  let mut diam := 0.0
  let mut sx := 0.0
  let mut sy := 0.0
  for a in pts do
    sx := sx + a.ua
    sy := sy + a.ub
    for b in pts do
      let d := Float.sqrt ((a.ua-b.ua)*(a.ua-b.ua) + (a.ub-b.ub)*(a.ub-b.ub))
      if d > diam then diam := d
  let mut kmin := 1.0e30
  let mut klmin := 1.0e30
  let mut pm := -1.0e30
  let mut pp := 1.0e30
  for f in pts do
    if f.kU * diam < kmin then kmin := f.kU * diam
    if f.kLog < klmin then klmin := f.kLog
    if f.cV < -1.0e-9 then
      let r := f.kLog / f.cV
      if r > pm then pm := r
    if f.cV > 1.0e-9 then
      let r := f.kLog / f.cV
      if r < pp then pp := r
  let n := pts.size
  return { n, diam, kmin, klmin, pm, pp, cx := sx / n.toFloat, cy := sy / n.toFloat }
-- CexMain: explicit check of a chord of the u-chart for one charge at (px, py).
-- usage: cex PX PY UA1 UB1 UA2 UB2   (decimal numbers)
def parseF (s : String) : Float :=
  let cs := s.toList
  let neg := cs.head? == some '-'
  let cs := if neg then cs.tail else cs
  let (ip, fp) := (cs.takeWhile (· != '.'), (cs.dropWhile (· != '.')).drop 1)
  let digs := ip ++ fp
  let n := digs.foldl (fun acc ch => acc * 10 + (ch.toNat - '0'.toNat)) 0
  let v := Float.ofScientific n true fp.length
  if neg then -v else v

def run (args : List String) : IO Unit := do
  let a := args.toArray.map parseF
  let px := a[0]!
  let py := a[1]!
  let c : Cfg := { px := FloatArray.mk #[px], py := FloatArray.mk #[py], q := FloatArray.mk #[1.0] }
  let ua1 := a[2]!
  let ub1 := a[3]!
  let ua2 := a[4]!
  let ub2 := a[5]!
  let ex := ua2 - ua1
  let ey := ub2 - ub1
  IO.println (s!"charge q = 1 at ({px}, {py}); a = (-1,0), b = (1,0); chord of the u-chart from " ++
      s!"({ua1}, {ub1}) to ({ua2}, {ub2})")
  let p1 := pjet c ua1 ub1
  let mut gk := 0.0
  for i in [0:11] do
    let t := i.toFloat / 10.0
    let ua := ua1 + t*ex
    let ub := ub1 + t*ey
    match xOf ua ub with
    | some (x, y) =>
      let e := ev c x y
      let j := pjet c ua ub
      let pt := ptOf j
      let d2 := pt.pxx*ex*ex + 2.0*pt.pxy*ex*ey + pt.pyy*ey*ey
      -- (GK): P(u_t) - P(u_1) - <F(u_1), u_t - u_1>
      gk := j[0]! - p1[0]! - (p1[1]! * (ua - ua1) + p1[2]! * (ub - ub1))
      IO.println (s!"t={t}: x=({x}, {y}) alpha={e.al} beta={e.be} | planar Hessian: tr={e.tr} " ++
          s!"det/tr^2={e.det/(e.tr*e.tr)} | u-Hessian: tr={pt.pxx+pt.pyy} " ++
          s!"det/tr^2={pt.phi/((pt.pxx+pt.pyy)*(pt.pxx+pt.pyy))} | P''(chord)={d2} | GK " ++
          s!"defect={gk}")
    | none => IO.println s!"t={t}: outside the image of H+"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Cex

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Cex in
/-- Entry point: `Cex.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
