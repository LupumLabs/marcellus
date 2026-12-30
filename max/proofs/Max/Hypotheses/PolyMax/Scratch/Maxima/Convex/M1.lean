/-! # One far charge on a grid of shapes B (Lean `Float`, evidence only)

`m1 NB NA NRAY [verbose]`: shapes B of the triangle (a, b, p*) on a grid of mesh NB, for each
the closed form (C1) against the Hessian from 4-jets on a grid of mesh NA in the shapes A, the
grid minimiser of g and the curvature of the frontier of K (NRAY rays) in the u-chart and the log
chart.

Claims backed: B-hessian, remark (iv) (`m1 8 120 90 1`: 0 mismatches at 8526 grid points), (C3)
(`m1 24 240 360 1`: the grid minimiser of g is A = ((180 - B_1)/2, (180 - B_2)/2), g/(9/2) =
0.888889) and U-refuted-finite (the same run: 69 of 253 shapes B give a lobe not u-convex).

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source: `M1.lean`
of the prover directory, the concatenation of the parts `Jet`, `Lib`, `M1Main` (in this order) that
its `build.sh` compiled to the binary `m1`. Moved here with a namespace, the name `run` for the old
`main`, a top-level `main` that calls it and wrapped lines; what it computes and prints is
unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/m1.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/M1.lean` and
`leanc -O2 $TMPDIR/m1.c -o $TMPDIR/m1` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.M1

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
-- M1Main: one far charge. Universal coordinates: B = angles of the triangle (a, b, p*) at (b, a,
-- p*),
-- A = angles of the triangle (a, b, x) at (b, a, x).  Checks the closed form (F1) against the jets
-- and measures the curvature of the frontier of K in the u-chart and in the log chart.
-- usage: m1 NB NA NRAY [verbose]
def cpi : Float := 3.141592653589793

def cot (t : Float) : Float := Float.cos t / Float.sin t

def apex (t1 t2 : Float) : Float × Float :=
  let h := 2.0 / (cot t1 + cot t2)
  (-1.0 + h * cot t2, h)

-- (F1): ratio g/(4.5 prod sin A); x in K iff all A_k + B_k < pi and ratio < 1
def f1 (a1 a2 a3 b1 b2 b3 : Float) : Float :=
  if a1 + b1 >= cpi || a2 + b2 >= cpi || a3 + b3 >= cpi then 1.0e30 else
  let g := 1.0/(cot a1 + cot b1) + 1.0/(cot a2 + cot b2) + 1.0/(cot a3 + cot b3)
  g / (4.5 * Float.sin a1 * Float.sin a2 * Float.sin a3)

def run (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nB := geti 0 12
  let nA := geti 1 240
  let nRay := geti 2 180
  let verbose := geti 3 0
  let mut mism := 0
  let mut tested := 0
  let mut nK := 0
  let mut gpm := -1.0e30   -- global max of p_-
  let mut gpp := 1.0e30    -- global min of p_+
  let mut gkmin := 1.0e30  -- global min of kU * diam
  let mut gbad := 0
  for i in [1:nB] do
    for j in [1:nB - i] do
      let b1 := cpi * i.toFloat / nB.toFloat
      let b2 := cpi * j.toFloat / nB.toFloat
      let b3 := cpi - b1 - b2
      let (xp, yp) := apex b1 b2
      let c : Cfg :=
          { px := FloatArray.mk #[xp], py := FloatArray.mk #[-yp], q := FloatArray.mk #[1.0] }
      -- grid over A
      let mut best := 1.0e30
      let mut ba1 := 0.0
      let mut ba2 := 0.0
      for k in [1:nA] do
        for l in [1:nA - k] do
          let a1 := cpi * k.toFloat / nA.toFloat
          let a2 := cpi * l.toFloat / nA.toFloat
          let a3 := cpi - a1 - a2
          let r := f1 a1 a2 a3 b1 b2 b3
          if r < best then
            best := r
            ba1 := a1
            ba2 := a2
          -- compare with jets on a subgrid
          if (k % 4 == 0) && (l % 4 == 0) then
            let (x, y) := apex a1 a2
            let (ua, ub) := uOf x y
            let t := ptOf (pjet c ua ub)
            tested := tested + 1
            if t.inK != (r < 1.0) then
              -- ignore points extremely close to the frontier
              if Float.abs (r - 1.0) > 1.0e-6 then mism := mism + 1
      if best < 1.0 then
        nK := nK + 1
        let (x0, y0) := apex ba1 ba2
        let (ua0, ub0) := uOf x0 y0
        let mut pm := -1.0e30
        let mut pp := 1.0e30
        let mut kmin := 1.0e30
        let mut klmin := 1.0e30
        let mut pts : Array Fr := #[]
        let h0 := 1.0e-3 * Float.sqrt (ua0*ua0 + ub0*ub0)
        for r in [0:nRay] do
          let th := 2.0 * cpi * r.toFloat / nRay.toFloat
          match exitRay c ua0 ub0 (Float.cos th) (Float.sin th) h0 with
          | some (ua, ub) =>
            match evalU c ua ub with
            | some t => pts := pts.push (frOf ua ub t)
            | none => pure ()
          | none => pure ()
        -- diameter
        let mut diam := 0.0
        for a in pts do
          for b in pts do
            let d := Float.sqrt ((a.ua-b.ua)*(a.ua-b.ua) + (a.ub-b.ub)*(a.ub-b.ub))
            if d > diam then diam := d
        for f in pts do
          if f.kU * diam < kmin then kmin := f.kU * diam
          if f.kLog < klmin then klmin := f.kLog
          if f.cV < -1.0e-9 then
            let r := f.kLog / f.cV
            if r > pm then pm := r
          if f.cV > 1.0e-9 then
            let r := f.kLog / f.cV
            if r < pp then pp := r
        if pm > gpm then gpm := pm
        if pp < gpp then gpp := pp
        if kmin < gkmin then gkmin := kmin
        if kmin < 0.0 then gbad := gbad + 1
        if verbose > 0 then
          IO.println (s!"B=({b1*180.0/cpi},{b2*180.0/cpi},{b3*180.0/cpi}) best={best} " ++
              s!"A0=({ba1*180.0/cpi},{ba2*180.0/cpi}) n={pts.size} diam={diam} kU*diam " ++
              s!"min={kmin} kLog min={klmin} p-={pm} p+={pp}")
  IO.println (s!"SUMMARY nB={nB} nA={nA}: F1 mismatches {mism} of {tested}; lobes {nK}; " ++
      s!"nonconvex {gbad}; min kU*diam {gkmin}; max p- {gpm}; min p+ {gpp}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.M1

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.M1 in
/-- Entry point: `M1.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
