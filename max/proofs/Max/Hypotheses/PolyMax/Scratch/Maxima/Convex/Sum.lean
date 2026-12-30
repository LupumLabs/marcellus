/-! # Sums: the frontier of K in three charts, cusps, turning, (U1), (GK) (Lean `Float`, evidence)

`sum M NCFG SEED NRAY MODE NGK [verbose]`: NCFG random one-sided configurations of M positive
charges (MODE 0: uniform in [-3,3] x [-3,-0.05]; 1: x in [-4,4], heights log-uniform in [1e-3,
3.2]; 4: every positive near a or b; 5: one near b, the others as in mode 0), frontier with NRAY
rays; prints the lobes that are not convex in the u-chart, the angle chart or the log chart, the
turn failures, the cusp histogram, p_-, p_+, Lam and S at the cusps, and the chord test of (U),
(U1), (GK) on NGK frontier points per lobe.

Claims backed: section 9 of the report (the nine runs `sum 1 60 2 360 0 48`, `sum 1 60 3 360 4
48`, `sum 2 60 4 360 0 48`, `sum 2 60 5 360 4 48`, `sum 2 60 6 360 5 48`, `sum 3 60 7 360 0 48`,
`sum 3 60 8 360 5 48`, `sum 5 40 9 360 0 48`, `sum 5 40 10 360 1 48` of `sum_runs.txt`): (U)
fails for sums near a site, 0 failures of (U1) and (GK) on 1114464 chords, angle-convex-sums and
rim-data-sums (the cusp counts 2 and 4 of this program are artefacts, see the checker), p-range
(inf p_+ = 18.3 for m = 5).

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source: `Sum.lean`
of the prover directory, the concatenation of the parts `Jet`, `Lib`, `Fast`, `ScanLib`, `GkLib`,
`SumLib`, `SumMain` (in this order) that its `build.sh` compiled to the binary `sum`. Moved here
with a namespace, the name `run` for the old `main`, a top-level `main` that calls it and wrapped
lines; what it computes and prints is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/sum.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/Sum.lean` and
`leanc -O2 $TMPDIR/sum.c -o $TMPDIR/sum` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Sum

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
-- ScanMain: one charge at (px, -h): table of p_-, p_+ and min curvature over a grid of positions.
-- usage: scan NX NH NRAY X0 X1(x100) H0exp H1exp(x100, powers of ten)
def findK (c : Cfg) (seed : Nat) (wide : Bool) : Option (Float × Float) := Id.run do
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 11)⟩
  for _ in [0:200000] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    g := g2
    let x := if wide then 80.0*u1 - 40.0 else 14.0*u1 - 7.0
    let y := Float.exp (Float.log 10.0 * (-4.0 + (if wide then 6.0 else 5.0)*u2))
    if (ev c x y).inK then return some (x, y)
  return none

def lobeStat (c : Cfg) (nRay : Nat) (seed : Nat) : Option Stat :=
  match findK c seed false with
  | none => none
  | some (x0, y0) =>
    let (ua0, ub0) := uOf x0 y0
    let s0 := statOf (traceFr c ua0 ub0 24)
    let (ua1, ub1) := if inKfast c s0.cx s0.cy then (s0.cx, s0.cy) else (ua0, ub0)
    let s1 := statOf (traceFr c ua1 ub1 48)
    let (ua2, ub2) := if inKfast c s1.cx s1.cy then (s1.cx, s1.cy) else (ua1, ub1)
    some (statOf (traceFr c ua2 ub2 nRay))

-- GkLib: high-power tests of (U1) (P concave along chords of the u-chart with both ends in K) and
-- (GK) on pairs of points close to the frontier of K.
structure GkStat where
  nPair : Nat
  nU : Nat          -- chords with a point outside K (failure of (U))
  nU1 : Nat         -- chords with P'' > 0 somewhere (failure of (U1))
  nGK : Nat         -- pairs with P(u2) > T_{u1}(u2) (failure of (GK))
  worstU1 : Float   -- max of P''(chord) / (|tr H| |e|^2)
  worstGK : Float   -- max of the GK defect / (|tr H(u1)| |e|^2)
deriving Inhabited

-- frontier points (shrunk towards the centre by the factor shrink), ordered by the angle of the ray
def frontierPts (c : Cfg) (ua0 ub0 : Float) (nRay : Nat) (shrink : Float) :
    Array (Float × Float) := Id.run do
  let mut pts : Array (Float × Float) := #[]
  let h0 := 2.0e-4 * Float.sqrt (ua0*ua0 + ub0*ub0)
  for r in [0:nRay] do
    let th := 6.283185307179586 * (r.toFloat + 0.37) / nRay.toFloat
    match exitFast c ua0 ub0 (Float.cos th) (Float.sin th) h0 with
    | some (ua, ub) => pts := pts.push (ua0 + shrink*(ua - ua0), ub0 + shrink*(ub - ub0))
    | none => pure ()
  return pts

def gkTest (c : Cfg) (pts : Array (Float × Float)) (nT : Nat) (stride : Nat) : GkStat := Id.run do
  let n := pts.size
  -- jets at the points
  let mut js : Array Jet := #[]
  for (ua, ub) in pts do
    js := js.push (pjet c ua ub)
  let mut st : GkStat :=
      { nPair := 0, nU := 0, nU1 := 0, nGK := 0, worstU1 := -1.0e30, worstGK := -1.0e30 }
  for i in [0:n] do
    let (a1, a2) := pts[i]!
    let j1 := js[i]!
    let tr1 := Float.abs (2.0*j1[3]! + 2.0*j1[5]!)
    let mut k := 1
    while k < n do
      let i2 := (i + k) % n
      let (b1, b2) := pts[i2]!
      let j2 := js[i2]!
      let ex := b1 - a1
      let ey := b2 - a2
      let e2 := ex*ex + ey*ey
      -- (GK) from point i to point i2
      let gk := j2[0]! - j1[0]! - (j1[1]!*ex + j1[2]!*ey)
      let gkn := gk / (tr1 * e2)
      let mut badU := false
      let mut badU1 := false
      let mut w := -1.0e30
      for t in [1:nT] do
        let s := t.toFloat / nT.toFloat
        let ua := a1 + s*ex
        let ub := a2 + s*ey
        match xOf ua ub with
        | some (x, y) =>
          if !(ev c x y).inK then badU := true
          let j := pjet c ua ub
          let d2 := 2.0*j[3]!*ex*ex + 2.0*j[4]!*ex*ey + 2.0*j[5]!*ey*ey
          let tr := Float.abs (2.0*j[3]! + 2.0*j[5]!)
          let r := d2 / (tr * e2)
          if r > w then w := r
          if d2 > 0.0 then badU1 := true
        | none => badU := true
      st := { st with nPair := st.nPair + 1,
                      nU := st.nU + (if badU then 1 else 0),
                      nU1 := st.nU1 + (if badU1 then 1 else 0),
                      nGK := st.nGK + (if gk > 0.0 then 1 else 0),
                      worstU1 := if w > st.worstU1 then w else st.worstU1,
                      worstGK := if gkn > st.worstGK then gkn else st.worstGK }
      k := k + stride
  return st
-- SumLib: frontier data for a general one-sided configuration: curvature in the u-chart, the log
-- chart and the angle chart (A1, A2) = (angle at b, angle at a) of the triangle (a, b, x); cusps;
-- the turning quantity.
def jatan2 (a : Jet) : Jet :=   -- arctan, valid to second order only
  let t := a[0]!
  let d := 1.0 + t*t
  jcomp a (Float.atan t) (1.0/d) (-t/(d*d)) 0.0 0.0

structure Sd where
  ua : Float
  ub : Float
  kU : Float       -- curvature in the u-chart
  kLog : Float
  cV : Float
  kAng : Float     -- curvature in the angle chart
  c3 : Float
  c2 : Float
  c1 : Float
  hww : Float
  q4 : Float
  vx : Float
  vy : Float
deriving Inhabited

def sdOf (c : Cfg) (ua ub : Float) : Sd :=
  let j := pjet c ua ub
  let t := ptOf j
  let fr := frOf ua ub t
  let (vx, vy) := if Float.abs t.pxx > Float.abs t.pyy then (t.pxy, -t.pxx) else (t.pyy, -t.pxy)
  let n := Float.sqrt (vx*vx + vy*vy)
  let vx := vx / n
  let vy := vy / n
  let wx := -vy
  let wy := vx
  let pxxx := 6.0*j[6]!
  let pxxy := 2.0*j[7]!
  let pxyy := 2.0*j[8]!
  let pyyy := 6.0*j[9]!
  let pxxxx := 24.0*j[10]!
  let pxxxy := 6.0*j[11]!
  let pxxyy := 4.0*j[12]!
  let pxyyy := 6.0*j[13]!
  let pyyyy := 24.0*j[14]!
  let cub (ax ay bx by' cx cy : Float) : Float :=
    pxxx*ax*bx*cx + pxxy*(ax*bx*cy + ax*by'*cx + ay*bx*cx) +
      pxyy*(ax*by'*cy + ay*bx*cy + ay*by'*cx) + pyyy*ay*by'*cy
  let c3 := cub vx vy vx vy vx vy
  let c2 := cub vx vy vx vy wx wy
  let c1 := cub vx vy wx wy wx wy
  let q4 := pxxxx*vx*vx*vx*vx + 4.0*pxxxy*vx*vx*vx*vy + 6.0*pxxyy*vx*vx*vy*vy +
      4.0*pxyyy*vx*vy*vy*vy + pyyyy*vy*vy*vy*vy
  let hww := t.pxx*wx*wx + 2.0*t.pxy*wx*wy + t.pyy*wy*wy
  -- angle chart: jets of A1 = pi/2 - atan((1 - xi)/y), A2 = pi/2 - atan((xi + 1)/y)
  let A := jvarX ua
  let B := jvarY ub
  let sa := jpow A (-2.0)
  let sb := jpow B (-2.0)
  let xi := jscale 0.25 (jsub sa sb)
  let xi1 := jaddc xi 1.0
  let y := jsqrt (jsub sa (jmul xi1 xi1))
  let yi := jinv y
  let a1 := jscale (-1.0) (jatan2 (jmul (jaddc (jscale (-1.0) xi) 1.0) yi))
  let a2 := jscale (-1.0) (jatan2 (jmul xi1 yi))
  -- tangent and normal in the u-chart
  let g := Float.sqrt (t.gx*t.gx + t.gy*t.gy)
  let nx := t.gx / g
  let ny := t.gy / g
  let tx := ny
  let ty := -nx
  let k := fr.kU
  let d1 (f : Jet) (ex ey : Float) : Float := f[1]!*ex + f[2]!*ey
  let d2 (f : Jet) (ex ey : Float) : Float := 2.0*f[3]!*ex*ex + 2.0*f[4]!*ex*ey + 2.0*f[5]!*ey*ey
  let v1 := d1 a1 tx ty
  let v2 := d1 a2 tx ty
  let ac1 := d2 a1 tx ty + k * d1 a1 nx ny
  let ac2 := d2 a2 tx ty + k * d1 a2 nx ny
  let sp := Float.sqrt (v1*v1 + v2*v2)
  let detJ := a1[1]!*a2[2]! - a1[2]!*a2[1]!
  let kA := (v1*ac2 - v2*ac1)/(sp*sp*sp) * (if detJ > 0.0 then 1.0 else -1.0)
  { ua, ub, kU := k, kLog := fr.kLog, cV := fr.cV, kAng := kA, c3, c2, c1, hww, q4, vx, vy }

def traceSd (c : Cfg) (ua0 ub0 : Float) (nRay : Nat) : Array Sd := Id.run do
  let mut pts : Array Sd := #[]
  let h0 := 2.0e-4 * Float.sqrt (ua0*ua0 + ub0*ub0)
  for r in [0:nRay] do
    let th := 6.283185307179586 * (r.toFloat + 0.37) / nRay.toFloat
    match exitFast c ua0 ub0 (Float.cos th) (Float.sin th) h0 with
    | some (ua, ub) =>
      match xOf ua ub with
      | some _ => pts := pts.push (sdOf c ua ub)
      | none => pure ()
    | none => pure ()
  return pts

structure SStat where
  n : Nat
  diam : Float
  kUmin : Float      -- min kU * diam
  kAmin : Float      -- min kAng (unnormalised sign only matters) times angular diameter
  kLmin : Float
  pm : Float
  pp : Float
  cusps : Nat
  turnBad : Nat      -- frontier points where c2^2 - c1 c3 <= 0
  turnMin : Float    -- min of (c2^2 - c1 c3)/(c2^2 + c3^2 + c1^2)
  lamMin : Float     -- min over cusps of (q4 + 2 c2^2/|hww|)/(c2^2/|hww|)
  shMin : Float      -- min over cusps of (q4 + 3 c2^2/|hww|)/(c2^2/|hww|)
  cx : Float
  cy : Float
deriving Inhabited

def sstatOf (pts : Array Sd) : SStat := Id.run do
  let n := pts.size
  let mut diam := 0.0
  let mut sx := 0.0
  let mut sy := 0.0
  for a in pts do
    sx := sx + a.ua
    sy := sy + a.ub
    for b in pts do
      let d := Float.sqrt ((a.ua-b.ua)*(a.ua-b.ua) + (a.ub-b.ub)*(a.ub-b.ub))
      if d > diam then diam := d
  let mut kUmin := 1.0e30
  let mut kAmin := 1.0e30
  let mut kLmin := 1.0e30
  let mut pm := -1.0e30
  let mut pp := 1.0e30
  let mut cusps := 0
  let mut turnBad := 0
  let mut turnMin := 1.0e30
  let mut lamMin := 1.0e30
  let mut shMin := 1.0e30
  for i in [0:n] do
    let f := pts[i]!
    let b := pts[(i+1) % n]!
    if f.kU * diam < kUmin then kUmin := f.kU * diam
    if f.kAng < kAmin then kAmin := f.kAng
    if f.kLog < kLmin then kLmin := f.kLog
    if f.cV < -1.0e-9 then
      let r := f.kLog / f.cV
      if r > pm then pm := r
    if f.cV > 1.0e-9 then
      let r := f.kLog / f.cV
      if r < pp then pp := r
    let tq := (f.c2*f.c2 - f.c1*f.c3)/(f.c1*f.c1 + f.c2*f.c2 + f.c3*f.c3)
    if tq < turnMin then turnMin := tq
    if tq <= 0.0 then turnBad := turnBad + 1
    let dot := f.vx*b.vx + f.vy*b.vy
    let c3b := if dot < 0.0 then -b.c3 else b.c3
    if f.c3 * c3b < 0.0 then
      cusps := cusps + 1
      -- take the endpoint with the smaller |c3|
      let e := if Float.abs f.c3 < Float.abs b.c3 then f else b
      let w := e.c2*e.c2/Float.abs e.hww
      let lam := (e.q4 + 2.0*w)/w
      let sh := (e.q4 + 3.0*w)/w
      if lam < lamMin then lamMin := lam
      if sh < shMin then shMin := sh
  return { n, diam, kUmin, kAmin, kLmin, pm, pp, cusps, turnBad, turnMin, lamMin, shMin,
           cx := sx/n.toFloat, cy := sy/n.toFloat }
-- SumMain: random one-sided configurations; the frontier of K in three charts; cusps; turning;
-- (U1), (GK).
-- usage: sum M NCFG SEED NRAY MODE NGK [verbose]
-- MODE 0: positives uniform in [-3,3] x [-3,-0.05]; 1: heights log-uniform in [1e-3,3], x in
-- [-4,4];
-- MODE 4: every positive within 0.6 of a or b (below the line); MODE 5: one positive near b, the
-- others anywhere
def run (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let m := geti 0 2
  let nCfg := geti 1 30
  let seed := geti 2 1
  let nRay := geti 3 240
  let mode := geti 4 0
  let nGk := geti 5 0
  let verbose := geti 6 0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 11)⟩
  let mut nK := 0
  let mut nUbad := 0
  let mut nAbad := 0
  let mut nLbad := 0
  let mut nTurn := 0
  let mut cuspHist : Array Nat := #[0,0,0,0,0,0,0,0,0,0]
  let mut gpm := -1.0e30
  let mut gpp := 1.0e30
  let mut gkU := 1.0e30
  let mut gkA := 1.0e30
  let mut gturn := 1.0e30
  let mut glam := 1.0e30
  let mut gsh := 1.0e30
  let mut nU1 := 0
  let mut nGKf := 0
  let mut nPairs := 0
  let mut nUch := 0
  let mut wU1 := -1.0e30
  let mut wGK := -1.0e30
  for t in [0:nCfg] do
    let mut pxl : Array Float := #[]
    let mut pyl : Array Float := #[]
    let mut ql : Array Float := #[]
    for k in [0:m] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      let (u4, g4) := g3.next
      g := g4
      if mode == 0 then
        pxl := pxl.push (6.0*u1 - 3.0)
        pyl := pyl.push (-(0.05 + 2.95*u2))
      else if mode == 1 then
        pxl := pxl.push (8.0*u1 - 4.0)
        pyl := pyl.push (-(Float.exp (Float.log 10.0 * (-3.0 + 3.5*u2))))
      else if mode == 4 || (mode == 5 && k == 0) then
        let sgn := if mode == 5 then 1.0 else (if u4 < 0.5 then -1.0 else 1.0)
        pxl := pxl.push (sgn + 0.6*(u1 - 0.5))
        pyl := pyl.push (-(0.01 + 0.6*u2))
      else
        pxl := pxl.push (6.0*u1 - 3.0)
        pyl := pyl.push (-(0.05 + 2.95*u2))
      ql := ql.push (Float.exp (Float.log 10.0 * (-1.5 + 2.0*u3)))
    let c : Cfg := { px := FloatArray.mk pxl, py := FloatArray.mk pyl, q := FloatArray.mk ql }
    match findK c (t+1+seed*1000) false with
    | none => pure ()
    | some (x0, y0) =>
      nK := nK + 1
      let (ua0, ub0) := uOf x0 y0
      let s0 := statOf (traceFr c ua0 ub0 24)
      let (ua1, ub1) := if inKfast c s0.cx s0.cy then (s0.cx, s0.cy) else (ua0, ub0)
      let s1 := statOf (traceFr c ua1 ub1 48)
      let (ua2, ub2) := if inKfast c s1.cx s1.cy then (s1.cx, s1.cy) else (ua1, ub1)
      let pts := traceSd c ua2 ub2 nRay
      let s := sstatOf pts
      if s.kUmin < 0.0 then nUbad := nUbad + 1
      if s.kAmin < 0.0 then nAbad := nAbad + 1
      if s.kLmin < 0.0 then nLbad := nLbad + 1
      if s.turnBad > 0 then nTurn := nTurn + 1
      cuspHist := cuspHist.set! (if s.cusps < 9 then s.cusps else 9)
        (cuspHist[if s.cusps < 9 then s.cusps else 9]! + 1)
      if s.pm > gpm then gpm := s.pm
      if s.pp < gpp then gpp := s.pp
      if s.kUmin < gkU then gkU := s.kUmin
      if s.kAmin < gkA then gkA := s.kAmin
      if s.turnMin < gturn then gturn := s.turnMin
      if s.lamMin < glam then glam := s.lamMin
      if s.shMin < gsh then gsh := s.shMin
      let mut line := (s!"cfg {t}: n={s.n} kU*d={s.kUmin} kAng={s.kAmin} kLog={s.kLmin} " ++
          s!"p-={s.pm} p+={s.pp} cusps={s.cusps} turnBad={s.turnBad} turnMin={s.turnMin} " ++
          s!"lamMin={s.lamMin} shMin={s.shMin}")
      if nGk > 0 then
        let fp := frontierPts c ua2 ub2 nGk 0.9995
        let st := gkTest c fp 6 1
        nPairs := nPairs + st.nPair
        nUch := nUch + st.nU
        nU1 := nU1 + st.nU1
        nGKf := nGKf + st.nGK
        if st.worstU1 > wU1 then wU1 := st.worstU1
        if st.worstGK > wGK then wGK := st.worstGK
        line := line ++ s!" | chords {st.nPair}: U {st.nU} U1 {st.nU1} GK {st.nGK}"
      if verbose > 0 || s.kAmin < 0.0 || s.turnBad > 0 || s.cusps != 3 then
        IO.println (line ++ s!" px={pxl} py={pyl} q={ql}")
  IO.println (s!"SUMMARY m={m} mode={mode} seed={seed}: lobes {nK}/{nCfg}; u-nonconvex {nUbad}; " ++
      s!"angle-nonconvex {nAbad}; log-nonconvex {nLbad}; turn failures {nTurn}; cusps histogram " ++
      s!"{cuspHist}")
  IO.println (s!"   min kU*diam {gkU}; min kAng {gkA}; max p- {gpm}; min p+ {gpp}; min turn " ++
      s!"{gturn}; min lam at cusps {glam}; min sharp at cusps {gsh}")
  if nGk > 0 then
    IO.println (s!"   chords {nPairs}: (U) fails {nUch}, (U1) fails {nU1}, (GK) fails {nGKf}; " ++
        s!"worst P''/(|tr||e|^2) {wU1}; worst GK/(|tr||e|^2) {wGK}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Sum

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Sum in
/-- Entry point: `Sum.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
