/-! # The checker's independent computations (Lean `Float`, evidence only)

Charges F(x) and the Hessian from the Cartesian formulas, the frontier found by bisection of the
largest eigenvalue on rays from a point of K, the frame jets of the report computed separately and
compared against finite differences. Subcommands (positive charges `x y q`, a = (-1, 0), b = (1, 0);
beds `x y z q` with the two negative sites first, sent to a and b by a similarity; FLIP 1 reflects
the bed in the line ab):

- `v one NP P x y q ...`: the loop with NP rays and the gauge p = P (1 none, 0 logarithms): total
  and backward turning of the cokernel direction, T_c, the formula-free count of sign changes,
  cusps, self-crossings, the cusps with gc and T_c, the ratio to the polynomial of `Moment.Anti`,
  the check of the hypothesis `line` at each cusp.
- `v chord NP NS x y q ...`: chords of the chart u with NS samples (C-CC, R-convex-u).
- `v convs NP NS x y q ...`: convexity in the chart s = (r_a², r_b²) and in the x-plane, with a
  witness of non-convexity.
- `v g X Y x y q ...`: the value g = lmax / |lmin| at (X, Y) (K = {g < 0}).
- `v cusp NP HX HY x y q ...`: the loop from the hint (HX, HY) and its cusps.
- `v local M NCFG SEED MODE`: the local laws T1c (i) to (iii), A3, A4 at random fold points.
- `v bedlocal FLIP x y z q ...`, `v bedone FLIP NP x y z q ...`: `local`, `one` on a bed.
- `v batch M NCFG SEED MODE NP NCH NS VERB`: loops of random configurations (MODE 0 one-sided
  generic, 1 a shallow charge just inside each end, 2 two-sided, 3 near a or b, 4 far charges, 5
  wide log ranges, 6 perturbations of B2), with chords on NCH points and NS samples.
- `v adv OBJ M NREST NITER SEED MODE NP`: hill-climbing on objective OBJ (0 least T_c, 1 chords in
  the middle of long chords, 2 (gc - T_c) / (gc + T_c) at cusps, 3 all chords, 4 gc / (3 f122²)).
- `v cone M NSAMP SEED NCLIMB`: random fold points of positive combinations of M sites.
- `v b1 DEPTH`: the limit configuration B1 at depth DEPTH, 13 values of s.

Claims backed (see `README.md`): the checks of R-turns, B1-exact, T1c, A-frame, Gauge, F-m2,
F-survive (and its refutation of C8), F-anti, C-CC, R-convex-u, C-cusp, S-lines. Written by the
checker of `max.oLBHV4sy` (fifteenth session, round two) as `V.lean`; this is the final source
(binary `v11` there). The binaries `v` and `v6` of the source were builds of earlier states of the
same file (before `cusp`, `cone`, `convs` and `g` were added); their commands are run with `v`.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree: `lake env lean -c $TMPDIR/v.c
Max/Hypotheses/PolyMax/Scratch/Maxima/Rim/Verify.lean` and `leanc -O2 $TMPDIR/v.c -o $TMPDIR/v` with
the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Verify

-- V.lean: independent verifier programs for the report max.NIYItRdl (angle: rim).
-- Negative sites a = (-1,0), b = (1,0). Positive sites (px, py; q). x in H+ = {y > 0}.
-- Everything is computed from the Cartesian formulas for the gradient and the Hessian; the frame
-- jets of the report (A2) are evaluated separately and compared against finite differences.

@[noinline] def k0 : Float := 0.0
@[noinline] def k1 : Float := 1.0
@[noinline] def k2 : Float := 2.0
@[noinline] def k3 : Float := 3.0
@[noinline] def k4 : Float := 4.0
@[noinline] def k6 : Float := 6.0
@[noinline] def k8 : Float := 8.0
@[noinline] def k9 : Float := 9.0
@[noinline] def k12 : Float := 12.0
@[noinline] def k24 : Float := 24.0
@[noinline] def kh : Float := 0.5
@[noinline] def kPi : Float := 3.141592653589793
@[noinline] def kBig : Float := 1e30
@[noinline] def kGrow : Float := 1.1
@[noinline] def kTiny : Float := 1e-300
@[noinline] def kLn10 : Float := 2.302585092994046
@[noinline] def k45 : Float := 0.7853981633974483
@[noinline] def c03 : Float := 0.3
@[noinline] def c1em13 : Float := 1e-13
@[noinline] def cm6 : Float := -6.0
@[noinline] def c005 : Float := 0.05
@[noinline] def cm5 : Float := -5.0
@[noinline] def c00625 : Float := 0.0625
@[noinline] def c02 : Float := 0.2
@[noinline] def c08 : Float := 0.8
@[noinline] def c09 : Float := 0.9
@[noinline] def c105 : Float := 1.05
@[noinline] def c1em7 : Float := 1e-7
@[noinline] def c1em9 : Float := 1e-9
@[noinline] def c1em6 : Float := 1e-6

structure Cfg where
  px : Array Float
  py : Array Float
  q : Array Float
  deriving Inhabited

structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def Rng.ofSeed (seed : Nat) : Rng := Id.run do
  let mut g : Rng := ⟨UInt64.ofNat (seed * 104729 + 71)⟩
  for _ in [0:7] do g := (g.next).2
  return g

def Rng.gauss (g : Rng) : Float × Rng :=
  let (a, g1) := g.next
  let (b, g2) := g1.next
  let a := if a < 1e-300 then 1e-300 else a
  ((Float.sqrt (-2.0 * Float.log a)) * Float.cos (2.0 * 3.141592653589793 * b), g2)

def fmt (x : Float) : String :=
  if x.isNaN then "nan" else if x.isInf then (if x > 0.0 then "inf" else "-inf") else
  if x == 0.0 then "0" else
  let a := x.abs
  let e := (Float.log10 a).floor
  let m := a / Float.pow 10.0 e
  let mi := (m * 100000.0).round
  let (mi, e) := if mi >= 1000000.0 then (mi / 10.0, e + 1.0) else (mi, e)
  let n := mi.toUInt64.toNat
  let cs := (toString n).toList
  (if x < 0.0 then "-" else "") ++ String.ofList (cs.take 1) ++ "." ++ String.ofList (cs.drop 1) ++
      "e" ++
    toString (e.toInt64.toInt)

def fmtL (x : Float) : String :=
  if x.isNaN then "nan" else if x.isInf then "inf" else
  if x == 0.0 then "0" else
  let a := x.abs
  let e := (Float.log10 a).floor
  let m := a / Float.pow 10.0 e
  let mi := (m * 1e12).round
  let (mi, e) := if mi >= 1e13 then (mi / 10.0, e + 1.0) else (mi, e)
  let n := mi.toUInt64.toNat
  let cs := (toString n).toList
  (if x < 0.0 then "-" else "") ++ String.ofList (cs.take 1) ++ "." ++ String.ofList (cs.drop 1) ++
      "e" ++
    toString (e.toInt64.toInt)

def parseNat' (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n => if c.isDigit then some (10 * n + (c.toNat -
      '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat' (ip ++ fp) | return (0.0/0.0)
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat' d).map fun n => -(n : Int)
      | '+' :: d => (parseNat' d).map fun n => (n : Int)
      | d => (parseNat' d).map fun n => (n : Int)
  let some ex := ex | return (0.0/0.0)
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return (if neg then -v else v)

-- ------------------------------------------------------------------ the point data
structure Pt where
  x : Float
  y : Float
  al : Float
  be : Float
  hxx : Float
  hxy : Float
  hyy : Float
  lmax : Float
  lmin : Float
  deriving Inhabited

/-- charges F(x) = (alpha, beta) making x critical, and the Cartesian Hessian of f with these
    charges. -/
def evalPt (c : Cfg) (x y : Float) : Pt := Id.run do
  let mut gx := k0
  let mut gy := k0
  let mut hxx := k0
  let mut hxy := k0
  let mut hyy := k0
  for k in [0:c.q.size] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    let r := r2.sqrt
    let r3 := r2*r
    let r5 := r3*r2
    let qk := c.q[k]!
    gx := gx + qk*dx/r3
    gy := gy + qk*dy/r3
    hxx := hxx + qk*(k3*dx*dx - r2)/r5
    hxy := hxy + qk*k3*dx*dy/r5
    hyy := hyy + qk*(k3*dy*dy - r2)/r5
  let ax := x + k1
  let bx := x - k1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := ra2.sqrt
  let rb := rb2.sqrt
  let ra3 := ra2*ra
  let rb3 := rb2*rb
  -- al (ax, y)/ra3 + be (bx, y)/rb3 = (gx, gy)
  let det := (ax*y - bx*y)/(ra3*rb3)
  let al := (gx*y/rb3 - bx/rb3*gy)/det
  let be := (ax/ra3*gy - y/ra3*gx)/det
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  hxx := hxx - al*(k3*ax*ax - ra2)/ra5 - be*(k3*bx*bx - rb2)/rb5
  hxy := hxy - al*k3*ax*y/ra5 - be*k3*bx*y/rb5
  hyy := hyy - al*(k3*y*y - ra2)/ra5 - be*(k3*y*y - rb2)/rb5
  let tr := hxx + hyy
  let disc := ((hxx-hyy)*(hxx-hyy) + k4*hxy*hxy).sqrt
  return { x, y, al, be, hxx, hxy, hyy, lmax := kh*(tr+disc), lmin := kh*(tr-disc) }

def inside (c : Cfg) (x y : Float) : Bool :=
  if y <= k0 then false else (evalPt c x y).lmax < k0

def gfun (c : Cfg) (x y : Float) : Float :=
  let p := evalPt c x y
  p.lmax / p.lmin.abs

def rho (c : Cfg) (x y : Float) : Float :=
  if y <= k0 then kBig else
  let p := evalPt c x y
  let tr := p.lmax + p.lmin
  if tr < k0 then (p.lmax - p.lmin)/(-tr) else kBig

def kernelOf (p : Pt) : Float × Float :=
  let a1 := p.hxy
  let a2 := p.lmax - p.hxx
  let b1 := p.lmax - p.hyy
  let b2 := p.hxy
  let na := a1*a1 + a2*a2
  let nb := b1*b1 + b2*b2
  if na >= nb then
    let n := na.sqrt
    (a1/n, a2/n)
  else
    let n := nb.sqrt
    (b1/n, b2/n)

-- ------------------------------------------------------------------ frame jets of the report (A2,
--   A4)
structure Jet where
  f11 : Float
  f12 : Float
  f22 : Float
  f222 : Float
  f122 : Float
  f112 : Float
  f2222 : Float
  g22 : Float
  g12 : Float
  l1 : Float
  l3 : Float
  tc : Float
  gc : Float
  xa : Float
  ya : Float
  xb : Float
  yb : Float
  ma : Float
  mb : Float
  dab : Float
  gx : Float
  t3 : Float
  deriving Inhabited

/-- kernel direction kappa = (kx, ky), frame v = -i kappa, c_j = v/(x - p_j) = X_j + i Y_j, m_j =
    charge_j / r_j. -/
def jets (c : Cfg) (p : Pt) (kx ky : Float) : Jet := Id.run do
  let vx := ky
  let vy := -kx
  let mut f11 := k0
  let mut f12 := k0
  let mut f22 := k0
  let mut f222 := k0
  let mut f122 := k0
  let mut f112 := k0
  let mut f2222 := k0
  let n := c.q.size
  let mut xa := k0
  let mut ya := k0
  let mut xb := k0
  let mut yb := k0
  let mut ma := k0
  let mut mb := k0
  let mut s30 := k0
  let mut s12 := k0
  let mut s21 := k0
  let mut s03 := k0
  for k in [0:n+2] do
    let sx := if k < n then c.px[k]! else if k == n then -k1 else k1
    let sy := if k < n then c.py[k]! else k0
    let ch := if k < n then c.q[k]! else if k == n then -p.al else -p.be
    let dx := p.x - sx
    let dy := p.y - sy
    let r2 := dx*dx + dy*dy
    let X := (vx*dx + vy*dy)/r2
    let Y := (vy*dx - vx*dy)/r2
    let m := ch/r2.sqrt
    let X2 := X*X
    let Y2 := Y*Y
    f11 := f11 + m*(k2*X2 - Y2)
    f12 := f12 - m*k3*X*Y
    f22 := f22 + m*(k2*Y2 - X2)
    f222 := f222 + m*(k6*Y2*Y - k9*X2*Y)
    f122 := f122 + m*(k3*X2*X - k12*X*Y2)
    f112 := f112 + m*(k12*X2*Y - k3*Y2*Y)
    f2222 := f2222 + m*k3*(k8*Y2*Y2 - k24*X2*Y2 + k3*X2*X2)
    s30 := s30 + m*X2*X
    s12 := s12 + m*X*Y2
    s21 := s21 + m*X2*Y
    s03 := s03 + m*Y2*Y
    if k == n then
      xa := X
      ya := Y
      ma := m
    if k == n+1 then
      xb := X
      yb := Y
      mb := m
  let dab := xa*yb - xb*ya
  let la := -yb/dab
  let lb := ya/dab
  let g22 := la*(k2*ya*ya - xa*xa) + lb*(k2*yb*yb - xb*xb)
  let g12 := -k3*(la*xa*ya + lb*xb*yb)
  let l1 := f122 - f11*g22
  let l3 := f112 - k2*f11*g12
  return { f11, f12, f22, f222, f122, f112, f2222, g22, g12, l1, l3,
           tc := l1*l1 - f222*l3, gc := k3*f122*f122 - f11*f2222, xa, ya, xb, yb, ma, mb, dab,
           gx := -(f11*f11*f222*ya*yb*(ma*ya + mb*yb))/(ma*mb*dab*dab),
           t3 := (s30 - k6*s12)*(s30 - k6*s12) + k4*(k3*s21 - k2*s03)*(s21 - s03) }

def Jet.tcn (j : Jet) : Float := j.tc / (j.l1*j.l1 + (j.f222*j.l3).abs + kTiny)

def Jet.tpn (j : Jet) (p : Float) : Float :=
  (j.tc + (k1 - p)*j.gx) / (j.l1*j.l1 + (j.f222*j.l3).abs + ((k1 - p)*j.gx).abs + kTiny)

-- ------------------------------------------------------------------ the chart u
/-- inverse of u = (1/r_a, 1/r_b) on u(H+); none if the point is outside u(H+). -/
def uInv (u1 u2 : Float) : Option (Float × Float) :=
  if u1 <= k0 || u2 <= k0 then none else
  let ra := k1/u1
  let rb := k1/u2
  let x := (ra*ra - rb*rb)/k4
  let y2 := ra*ra - (x+k1)*(x+k1)
  if y2 > k0 then some (x, y2.sqrt) else none

/-- rows of J = Du at (x,y): (j11, j12) = grad u_a, (j21, j22) = grad u_b. -/
def jac (x y : Float) : Float × Float × Float × Float :=
  let ax := x + k1
  let bx := x - k1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra3 := ra2*ra2.sqrt
  let rb3 := rb2*rb2.sqrt
  (-ax/ra3, -y/ra3, -bx/rb3, -y/rb3)

/-- Hess_u P at the point x as a matrix (h11, h12, h22): J^-T Hess_x J^-1. -/
def hessU (p : Pt) : Float × Float × Float :=
  let (j11, j12, j21, j22) := jac p.x p.y
  let det := j11*j22 - j12*j21
  let e1x := j22/det
  let e1y := -j21/det
  let e2x := -j12/det
  let e2y := j11/det
  let h := fun (ax ay bx by' : Float) => p.hxx*ax*bx + p.hxy*(ax*by' + ay*bx) + p.hyy*ay*by'
  (h e1x e1y e1x e1y, h e1x e1y e2x e2y, h e2x e2y e2x e2y)

-- ------------------------------------------------------------------ a point of K, the loop by rays
def compass (c : Cfg) (x0 y0 : Float) : Float × Float × Float := Id.run do
  let mut x := x0
  let mut y := y0
  let mut r := rho c x y
  let mut h := c03 * y
  for _ in [0:400] do
    if h < c1em13 * y then break
    let mut moved := false
    for d in [0:8] do
      let an := k45 * d.toFloat
      let xn := x + h * Float.cos an
      let yn := y + h * Float.sin an
      let rn := rho c xn yn
      if rn < r then
        x := xn
        y := yn
        r := rn
        moved := true
    if !moved then h := h * kh
  return (x, y, r)

/-- a point of K in H+ with small rho (close to the zero of Xi), or none. -/
def findCentre (c : Cfg) : Option (Float × Float × Float) := Id.run do
  let mut bx := k0
  let mut by' := k1
  let mut br := kBig
  for i in [0:241] do
    for j in [0:113] do
      let x := cm6 + c005 * i.toFloat
      let y := Float.exp (kLn10 * (cm5 + c00625 * j.toFloat))
      let r := rho c x y
      if r < br then
        bx := x
        by' := y
        br := r
  -- local polar grids round a, b and the mirror images of the positive sites
  let n := c.q.size
  for k in [0:n+2] do
    let sx := if k < n then c.px[k]! else if k == n then -k1 else k1
    let sc := if k < n then c.py[k]!.abs else k1
    for i in [0:33] do
      for j in [1:24] do
        let rr := sc * Float.exp (kLn10 * (cm5 + c02 * i.toFloat))
        let an := kPi * j.toFloat / k24
        let x := sx + rr * Float.cos an
        let y := rr * Float.sin an
        let r := rho c x y
        if r < br then
          bx := x
          by' := y
          br := r
  if br >= k1 then return none
  let (x, y, r) := compass c bx by'
  return some (x, y, r)

/-- first exit from K along the ray from (x0, y0); `tg` is a guess (0 = none). Returns t or -1. -/
def rayHit (c : Cfg) (x0 y0 dx dy tg : Float) : Float := Id.run do
  let mut tin := k0
  let mut tout := k0
  let mut found := false
  if tg > k0 then
    let mut t := c09 * tg
    -- shrink until inside
    for _ in [0:200] do
      if inside c (x0 + t*dx) (y0 + t*dy) then break
      t := t * c08
    tin := t
    for _ in [0:400] do
      t := t * c105
      if inside c (x0 + t*dx) (y0 + t*dy) then
        tin := t
      else
        tout := t
        found := true
        break
  else
    let mut t := c1em7 * y0
    for _ in [0:500] do
      if inside c (x0 + t*dx) (y0 + t*dy) then
        tin := t
        t := t * kGrow
      else
        tout := t
        found := true
        break
  if !found then return -k1
  for _ in [0:56] do
    let tm := kh*(tin + tout)
    if inside c (x0 + tm*dx) (y0 + tm*dy) then tin := tm else tout := tm
  return kh*(tin + tout)

structure LP where
  x : Float
  y : Float
  al : Float
  be : Float
  kx : Float
  ky : Float
  u1 : Float
  u2 : Float
  w1 : Float
  w2 : Float
  th : Float
  j : Jet
  deriving Inhabited

def mkLP (c : Cfg) (x y ox oy : Float) : LP :=
  let p := evalPt c x y
  let (kx0, ky0) := kernelOf p
  let sgn := if kx0*ox + ky0*oy < k0 then -k1 else k1
  let kx := sgn*kx0
  let ky := sgn*ky0
  let ax := x + k1
  let bx := x - k1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := ra2.sqrt
  let rb := rb2.sqrt
  let w1 := -(ax*kx + y*ky)/(ra2*ra)
  let w2 := -(bx*kx + y*ky)/(rb2*rb)
  { x, y, al := p.al, be := p.be, kx, ky, u1 := k1/ra, u2 := k1/rb, w1, w2, th := Float.atan2 w2 w1,
    j := jets c p kx ky }

/-- frontier points on np rays from the centre; empty if a ray fails. kappa oriented continuously.
    -/
def traceLoop (c : Cfg) (cx cy : Float) (np : Nat) (full : Bool) : Array LP := Id.run do
  let mut out : Array LP := Array.mkEmpty np
  let mut tg := k0
  let mut ox := k1
  let mut oy := k0
  for i in [0:np] do
    let an := k2 * kPi * i.toFloat / np.toFloat
    let dx := Float.cos an
    let dy := Float.sin an
    let t := rayHit c cx cy dx dy (if full then k0 else tg)
    if t <= k0 then return #[]
    tg := t
    let lp := mkLP c (cx + t*dx) (cy + t*dy) ox oy
    ox := lp.kx
    oy := lp.ky
    out := out.push lp
  return out

def wrapPi (d : Float) : Float := d - kPi * Float.round (d / kPi)

structure Stat where
  total : Float
  back : Float
  backSteps : Nat
  minTc : Float
  maxTc : Float
  iMin : Nat
  nNeg : Nat
  mism : Nat
  cusps : Nat
  minAl : Float
  minBe : Float
  maxCount : Nat
  nBadDir : Nat
  cross : Nat
  convexX : Bool
  deriving Inhabited

/-- gauge of the target: p = 1 identity, p = 0 logarithms, else powers. -/
def gauge (p a : Float) : Float :=
    if p == k1 then a else if p == k0 then Float.log a else Float.pow a p

def loopStat (lp : Array LP) (p : Float) (doCross : Bool) : Stat := Id.run do
  let n := lp.size
  let mut total := k0
  let mut pos := k0
  let mut neg := k0
  let mut npos := 0
  let mut nneg := 0
  -- cokernel direction of the gauged map: M^-T k~ with M = diag(al^(p-1), be^(p-1))
  let mut th : Array Float := Array.mkEmpty n
  let mut n1 : Array Float := Array.mkEmpty n
  let mut n2 : Array Float := Array.mkEmpty n
  let mut g1 : Array Float := Array.mkEmpty n
  let mut g2 : Array Float := Array.mkEmpty n
  for i in [0:n] do
    let a := lp[i]!
    let c1 := if p == k1 then a.w1 else a.w1 * Float.pow a.al (k1 - p)
    let c2 := if p == k1 then a.w2 else a.w2 * Float.pow a.be (k1 - p)
    n1 := n1.push c1
    n2 := n2.push c2
    th := th.push (Float.atan2 c2 c1)
    g1 := g1.push (gauge p a.al)
    g2 := g2.push (gauge p a.be)
  let mut inc : Array Float := Array.mkEmpty n
  for i in [0:n] do
    let d := wrapPi (th[(i+1) % n]! - th[i]!)
    inc := inc.push d
    total := total + d
    if d > k0 then
      pos := pos + d
      npos := npos + 1
    if d < k0 then
      neg := neg + d
      nneg := nneg + 1
  let sg := if total >= k0 then k1 else -k1
  let back := if total >= k0 then neg else -pos
  let backSteps := if total >= k0 then nneg else npos
  let mut minTc := kBig
  let mut maxTc := -kBig
  let mut iMin := 0
  let mut nNeg := 0
  let mut mism := 0
  let mut cusps := 0
  let mut minAl := kBig
  let mut minBe := kBig
  for i in [0:n] do
    let a := lp[i]!
    let b := lp[(i+1) % n]!
    let t := a.j.tpn p
    if t < minTc then
      minTc := t
      iMin := i
    if t > maxTc then maxTc := t
    if t < k0 then nNeg := nNeg + 1
    if a.al < minAl then minAl := a.al
    if a.be < minBe then minBe := a.be
    -- sign of f222 with kappa carried continuously from a to b
    let s := if a.kx*b.kx + a.ky*b.ky < k0 then -k1 else k1
    if a.j.f222 * (s * b.j.f222) < k0 then cusps := cusps + 1
    let tb := b.j.tpn p
    if t.abs > c1em6 && tb.abs > c1em6 && t*tb > k0 then
      if t * (sg * inc[i]!) < k0 then mism := mism + 1
  -- formula-free count: for n_j = cokernel direction at point j, sign changes of n_j . (G_{i+1} -
  --   G_i)
  let mut d1 : Array Float := Array.mkEmpty n
  let mut d2 : Array Float := Array.mkEmpty n
  for i in [0:n] do
    d1 := d1.push (g1[(i+1) % n]! - g1[i]!)
    d2 := d2.push (g2[(i+1) % n]! - g2[i]!)
  let mut maxCount := 0
  let mut nBadDir := 0
  for j in [0:n] do
    let a1 := n1[j]!
    let a2 := n2[j]!
    let mut cnt := 0
    let mut prev := a1*d1[n-1]! + a2*d2[n-1]!
    for i in [0:n] do
      let s := a1*d1[i]! + a2*d2[i]!
      if s * prev < k0 then cnt := cnt + 1
      if s != k0 then prev := s
    if cnt > maxCount then maxCount := cnt
    if cnt > 4 then nBadDir := nBadDir + 1
  -- self-crossings of the image polygon
  let mut cross := 0
  if doCross then
    for i in [0:n] do
      let ax := g1[i]!
      let ay := g2[i]!
      let bx := g1[(i+1) % n]!
      let by' := g2[(i+1) % n]!
      for j in [i+2:n] do
        if !(i == 0 && j == n-1) then
          let cx := g1[j]!
          let cy := g2[j]!
          let dx := g1[(j+1) % n]!
          let dy := g2[(j+1) % n]!
          let o1 := (bx-ax)*(cy-ay) - (by'-ay)*(cx-ax)
          let o2 := (bx-ax)*(dy-ay) - (by'-ay)*(dx-ax)
          let o3 := (dx-cx)*(ay-cy) - (dy-cy)*(ax-cx)
          let o4 := (dx-cx)*(by'-cy) - (dy-cy)*(bx-cx)
          if o1*o2 < k0 && o3*o4 < k0 then cross := cross + 1
  -- convexity of the polygon in the x-plane
  let mut cp := 0
  let mut cn := 0
  for i in [0:n] do
    let a := lp[i]!
    let b := lp[(i+1) % n]!
    let d := lp[(i+2) % n]!
    let z := (b.x-a.x)*(d.y-b.y) - (b.y-a.y)*(d.x-b.x)
    if z > k0 then cp := cp + 1
    if z < k0 then cn := cn + 1
  return { total, back, backSteps, minTc, maxTc, iMin, nNeg, mism, cusps, minAl, minBe, maxCount,
           nBadDir,
           cross, convexX := (cp == 0 || cn == 0) }

-- ------------------------------------------------------------------ chords in the chart u
structure ChordStat where
  maxVal : Float      -- largest Hess_u P(d,d) / (|lmin| |dx|^2) over all samples
  leaves : Nat        -- samples outside u(H+)
  outK : Nat          -- samples outside the closure of K
  nSamp : Nat
  ci : Nat
  cj : Nat
  ct : Float
  maxMid : Float      -- same, chords at least n/6 apart, 0.2 < t < 0.8
  maxOut : Float      -- largest lmax/|lmin| over the samples
  oi : Nat
  oj : Nat
  ot : Float
  deriving Inhabited

def chordStat (c : Cfg) (lp : Array LP) (ns : Nat) : ChordStat := Id.run do
  let n := lp.size
  let mut maxVal := -kBig
  let mut maxMid := -kBig
  let mut leaves := 0
  let mut outK := 0
  let mut nSamp := 0
  let mut ci := 0
  let mut cj := 0
  let mut ct := k0
  let mut maxOut := -kBig
  let mut oi := 0
  let mut oj := 0
  let mut ot := k0
  for i in [0:n] do
    for j in [i+1:n] do
      let a := lp[i]!
      let b := lp[j]!
      let d1 := b.u1 - a.u1
      let d2 := b.u2 - a.u2
      let far := (j - i) * 6 >= n && (n - (j - i)) * 6 >= n
      for s in [1:ns+1] do
        let t := s.toFloat / (ns.toFloat + k1)
        nSamp := nSamp + 1
        match uInv (a.u1 + t*d1) (a.u2 + t*d2) with
        | none => leaves := leaves + 1
        | some (x, y) =>
          let p := evalPt c x y
          let (j11, j12, j21, j22) := jac x y
          let det := j11*j22 - j12*j21
          let dx := (j22*d1 - j12*d2)/det
          let dy := (-j21*d1 + j11*d2)/det
          let v := (p.hxx*dx*dx + k2*p.hxy*dx*dy + p.hyy*dy*dy) / (p.lmin.abs * (dx*dx + dy*dy))
          if p.lmax > c1em9 * p.lmin.abs then outK := outK + 1
          if p.lmax / p.lmin.abs > maxOut then
            maxOut := p.lmax / p.lmin.abs
            oi := i
            oj := j
            ot := t
          if v > maxVal then
            maxVal := v
            ci := i
            cj := j
            ct := t
          if far && t > c02 && t < c08 && v > maxMid then maxMid := v
  return { maxVal, leaves, outK, nSamp, ci, cj, ct, maxMid, maxOut, oi, oj, ot }

-- ------------------------------------------------------------------ cusps: refinement on the ray
--   angle
/-- f222 at the frontier point on the ray of angle an, kappa oriented along (ox, oy). -/
def cuspF (c : Cfg) (cx cy an tg ox oy : Float) : LP :=
  let dx := Float.cos an
  let dy := Float.sin an
  let t := rayHit c cx cy dx dy tg
  mkLP c (cx + t*dx) (cy + t*dy) ox oy

/-- the cusps of a traced loop, refined by bisection: returns the LP at each cusp. -/
def cuspsOf (c : Cfg) (cx cy : Float) (lp : Array LP) : Array LP := Id.run do
  let n := lp.size
  let mut out : Array LP := #[]
  for i in [0:n] do
    let a := lp[i]!
    let b := lp[(i+1) % n]!
    let s := if a.kx*b.kx + a.ky*b.ky < k0 then -k1 else k1
    if a.j.f222 * (s * b.j.f222) < k0 then
      let mut lo := k2 * kPi * i.toFloat / n.toFloat
      let mut hi := k2 * kPi * (i.toFloat + k1) / n.toFloat
      let tg := ((a.x-cx)*(a.x-cx) + (a.y-cy)*(a.y-cy)).sqrt
      let flo := a.j.f222
      let mut mid := a
      for _ in [0:44] do
        let am := kh*(lo + hi)
        mid := cuspF c cx cy am tg a.kx a.ky
        if mid.j.f222 * flo > k0 then lo := am else hi := am
      out := out.push mid
  return out

-- ------------------------------------------------------------------ random configurations
def lg (x : Float) : Float := Float.exp (2.302585092994046 * x)

/-- mode 0 one-sided generic; 1 one-sided, a shallow charge just inside each end, others deep;
    2 two-sided generic; 3 one-sided near a or b; 4 one-sided with far charges; 5 one-sided wide log
    ranges;
    6 perturbations of the report's B2. -/
def genCfg (g : Rng) (m mode : Nat) : Cfg × Rng := Id.run do
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [0:m] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (d, g3) := g2.next
    let (e, g4) := g3.next
    g := g4
    if mode == 0 then
      px := px.push (6.0*a - 3.0)
      py := py.push (-(lg (-2.0 + 2.7*b)))
      q := q.push (lg (2.0*d - 1.0))
    else if mode == 1 then
      if k < 2 then
        let eps := lg (-3.0 + 2.5*a)
        px := px.push (if k == 0 then 1.0 - eps else -1.0 + eps)
        py := py.push (-(lg (-4.0 + 2.5*b)))
        q := q.push (lg (-0.7 + 1.4*d))
      else
        px := px.push (6.0*a - 3.0)
        py := py.push (-(lg (-0.5 + 2.0*b)))
        q := q.push (lg (-0.5 + 2.0*d))
    else if mode == 2 then
      px := px.push (6.0*a - 3.0)
      py := py.push ((if e < 0.5 then 1.0 else -1.0) * lg (-1.5 + 2.0*b))
      q := q.push (lg (2.0*d - 1.0))
    else if mode == 3 then
      px := px.push ((if e < 0.5 then 1.0 else -1.0) + 0.6*a - 0.3)
      py := py.push (-(lg (-2.5 + 2.5*b)))
      q := q.push (lg (2.0*d - 1.0))
    else if mode == 4 then
      px := px.push (60.0*a - 30.0)
      py := py.push (-(lg (-1.0 + 2.5*b)))
      q := q.push (lg (3.0*d - 1.0))
    else if mode == 5 then
      px := px.push ((if e < 0.5 then 1.0 else -1.0) * lg (-2.0 + 3.5*a))
      py := py.push (-(lg (-4.0 + 5.5*b)))
      q := q.push (lg (4.0*d - 2.0))
    else
      if k == 0 then
        px := px.push (0.6*a - 0.3)
        py := py.push (-1.7320508 * Float.exp (0.6*b - 0.3))
        q := q.push (3.4641 * Float.exp (d - 0.5))
      else if k < 3 then
        px := px.push ((if k == 1 then 1.0 else -1.0) * (0.9322 + 0.12*a - 0.06))
        py := py.push (-(lg (-3.0 + 2.0*b)))
        q := q.push (2.1146 * Float.exp (0.8*d - 0.4))
      else
        px := px.push (5.0*a - 2.5)
        py := py.push (-(lg (-0.7 + 1.2*b)))
        q := q.push (0.3 * Float.exp (2.0*d - 1.0))
  return ({ px, py, q }, g)

def cfgStr (c : Cfg) : String := Id.run do
  let mut s := ""
  for k in [0:c.q.size] do
    s := s ++ fmt c.px[k]! ++ " " ++ fmt c.py[k]! ++ " " ++ fmt c.q[k]! ++ " "
  return s

def cfgStrL (c : Cfg) : String := Id.run do
  let mut s := ""
  for k in [0:c.q.size] do
    s := s ++ fmtL c.px[k]! ++ " " ++ fmtL c.py[k]! ++ " " ++ fmtL c.q[k]! ++ " "
  return s

def cfgOfArgs (a : List String) : Cfg := Id.run do
  let v := (a.map parseFloat).toArray
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [0:v.size/3] do
    px := px.push v[3*k]!
    py := py.push v[3*k+1]!
    q := q.push v[3*k+2]!
  return { px, py, q }

/-- a bed "x y z q ..." with the two negative sites first: similarity sending them to (-1,0), (1,0).
    -/
def cfgOfBed (a : List String) (flip : Bool) : Cfg := Id.run do
  let v := (a.map parseFloat).toArray
  let ax := v[0]!
  let ay := v[1]!
  let bx := v[4]!
  let by' := v[5]!
  let mx := 0.5*(ax+bx)
  let my := 0.5*(ay+by')
  let ex := 0.5*(bx-ax)
  let ey := 0.5*(by'-ay)
  let h2 := ex*ex + ey*ey
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [2:v.size/4] do
    let zx := v[4*k]! - mx
    let zy := v[4*k+1]! - my
    -- (z)(conj e)/|e|^2
    let X := (zx*ex + zy*ey)/h2
    let Y := (zy*ex - zx*ey)/h2
    px := px.push X
    py := py.push (if flip then -Y else Y)
    q := q.push v[4*k+3]!
  return { px, py, q }

-- ------------------------------------------------------------------ local test of T1c, A3, A4
structure Loc where
  rTheta : Float    -- measured / predicted turning rate of the kernel in the chart u
  cosT : Float      -- |cos| between the frontier tangent in u and t = P_kkn k - P_kkk n
  rImg : Float      -- measured / predicted speed of the image
  cosImg : Float    -- |cos| between the image tangent and n
  rLam : Float      -- lambda (trace of Hess_u P) / (f11 |k~|^2 / det J^2)
  rTc : Float       -- T det J^2 |k~|^2 / T_c
  e222 : Float      -- relative error of D^3_u P(k~,k~,k~) (finite differences) against f222
  e1 : Float        -- ... D^3_u P(k~,k~,n~) against L1
  e3 : Float        -- ... D^3_u P(k~,n~,n~) against L3
  tcn : Float
  f11 : Float
  deriving Inhabited

def huAt (c : Cfg) (u1 u2 : Float) : Float × Float × Float :=
  match uInv u1 u2 with
  | none => (0.0/0.0, 0.0/0.0, 0.0/0.0)
  | some (x, y) => hessU (evalPt c x y)

def localTest (c : Cfg) (zx zy scale dfac : Float) : Loc := Id.run do
  let p := evalPt c zx zy
  let (kx, ky) := kernelOf p
  let jt := jets c p kx ky
  let (j11, j12, j21, j22) := jac zx zy
  let detJ := j11*j22 - j12*j21
  let w1 := j11*kx + j12*ky
  let w2 := j21*kx + j22*ky
  let wn := (w1*w1 + w2*w2).sqrt
  let ku1 := w1/wn
  let ku2 := w2/wn
  let nu1 := -ku2
  let nu2 := ku1
  -- n~ = J nu, nu = (ky, -kx)
  let m1 := j11*ky - j12*kx
  let m2 := j21*ky - j22*kx
  let s := m1*nu1 + m2*nu2
  let cc := m1*ku1 + m2*ku2
  let pkkk := jt.f222/(wn*wn*wn)
  let pkkn := (jt.l1/(wn*wn) - cc*pkkk)/s
  let pknn := (jt.l3/wn - 2.0*s*cc*pkkn - cc*cc*pkkk)/(s*s)
  let T := pkkn*pkkn - pkkk*pknn
  let t1 := pkkn*ku1 - pkkk*nu1
  let t2 := pkkn*ku2 - pkkk*nu2
  let tn := (t1*t1 + t2*t2).sqrt
  let (h11, _, h22) := hessU p
  let lam := h11 + h22
  let rLam := lam / (jt.f11*wn*wn/(detJ*detJ))
  let rTc := T*detJ*detJ*wn*wn/jt.tc
  -- third derivatives of P in the chart by central differences of Hess_u P
  let u01 := 1.0/((zx+1.0)*(zx+1.0) + zy*zy).sqrt
  let u02 := 1.0/((zx-1.0)*(zx-1.0) + zy*zy).sqrt
  let un := (u01*u01 + u02*u02).sqrt
  let quad := fun (h : Float × Float × Float) (a1 a2 b1 b2 : Float) =>
    h.1*a1*b1 + h.2.1*(a1*b2 + a2*b1) + h.2.2*a2*b2
  let ek := 2e-5 * un / wn
  let hp := huAt c (u01 + ek*w1) (u02 + ek*w2)
  let hm := huAt c (u01 - ek*w1) (u02 - ek*w2)
  let d222 := (quad hp w1 w2 w1 w2 - quad hm w1 w2 w1 w2)/(2.0*ek)
  let d3 := (quad hp m1 m2 m1 m2 - quad hm m1 m2 m1 m2)/(2.0*ek)
  let mn := (m1*m1 + m2*m2).sqrt
  let en := 2e-5 * un / mn
  let hp2 := huAt c (u01 + en*m1) (u02 + en*m2)
  let hm2 := huAt c (u01 - en*m1) (u02 - en*m2)
  let d1 := (quad hp2 w1 w2 w1 w2 - quad hm2 w1 w2 w1 w2)/(2.0*en)
  let sc3 := jt.f222.abs + jt.l1.abs + jt.l3.abs
  let e222 := (d222 - jt.f222).abs / sc3
  let e1 := (d1 - jt.l1).abs / sc3
  let e3 := (d3 - jt.l3).abs / sc3
  -- two neighbours on the frontier
  let h := 1e-6 * scale
  let gx := (gfun c (zx+h) zy - gfun c (zx-h) zy)/(2.0*h)
  let gy := (gfun c zx (zy+h) - gfun c zx (zy-h))/(2.0*h)
  let gn := (gx*gx + gy*gy).sqrt
  let ex := gx/gn
  let ey := gy/gn
  let tx := -ey
  let ty := ex
  let delta := dfac * scale
  let proj := fun (ax ay : Float) => Id.run do
    let mut s0 := 0.0
    let mut g0 := gfun c ax ay
    let mut s1 := -g0/gn
    for _ in [0:12] do
      let g1 := gfun c (ax + s1*ex) (ay + s1*ey)
      if g1 == g0 || g1 == 0.0 then break
      let s2 := s1 - g1*(s1 - s0)/(g1 - g0)
      s0 := s1
      g0 := g1
      s1 := s2
    return (ax + s1*ex, ay + s1*ey)
  let (ax, ay) := proj (zx + delta*tx) (zy + delta*ty)
  let (bx, by') := proj (zx - delta*tx) (zy - delta*ty)
  let la := mkLP c ax ay kx ky
  let lb := mkLP c bx by' kx ky
  let du1 := la.u1 - lb.u1
  let du2 := la.u2 - lb.u2
  let ds := (du1*du1 + du2*du2).sqrt
  let dth := wrapPi (la.th - lb.th)
  let dot := du1*t1 + du2*t2
  let sgn := if dot >= 0.0 then 1.0 else -1.0
  let pred := sgn * T/(lam.abs*tn)
  let rTheta := (dth/ds)/pred
  let cosT := dot.abs/(ds*tn)
  let dF1 := la.al - lb.al
  let dF2 := la.be - lb.be
  let dFn := (dF1*dF1 + dF2*dF2).sqrt
  let rImg := (dFn/ds)/(lam.abs*pkkk.abs/tn)
  let cosImg := (dF1*nu1 + dF2*nu2).abs/dFn
  return { rTheta, cosT, rImg, cosImg, rLam, rTc, e222, e1, e3, tcn := jt.tcn, f11 := jt.f11 }

/-- value of g = lmax/|lmin| at the middle of the u-chord between the frontier points on the rays at
    angle(z) -+ da from the centre: negative iff u(K) is locally convex at the frontier point z. -/
def cuspConvex (c : Cfg) (cx cy : Float) (z : LP) (da : Float) : Float :=
  let an := Float.atan2 (z.y - cy) (z.x - cx)
  let tg := ((z.x-cx)*(z.x-cx) + (z.y-cy)*(z.y-cy)).sqrt
  let a := cuspF c cx cy (an - da) tg z.kx z.ky
  let b := cuspF c cx cy (an + da) tg z.kx z.ky
  match uInv (0.5*(a.u1 + b.u1)) (0.5*(a.u2 + b.u2)) with
  | none => 0.0/0.0
  | some (mx, my) => gfun c mx my

-- ------------------------------------------------------------------ commands
def cmdOne (np : Nat) (p : Float) (c : Cfg) : IO Unit := do
  match findCentre c with
  | none => IO.println "no point of K found"
  | some (cx, cy, r) =>
    IO.println s!"centre ({fmt cx}, {fmt cy}) rho {fmt r}"
    let lp := traceLoop c cx cy np true
    if lp.size == 0 then
      IO.println "ray failed"
    else
      let st := loopStat lp p true
      IO.println (s!"gauge p = {fmt p}: total turning of the cokernel direction {fmt st.total}, " ++
          s!"backward {fmt st.back} in {st.backSteps} steps")
      IO.println (s!"T_c/scale min {fmt st.minTc} max {fmt st.maxTc}; points with T_c<0: " ++
          s!"{st.nNeg} of {np}; sign mismatches {st.mism}")
      let a := lp[st.iMin]!
      IO.println (s!"at min: x = ({fmt a.x}, {fmt a.y}) F = ({fmt a.al}, {fmt a.be}) k~ = " ++
          (s!"({fmt a.w1}, {fmt a.w2}) f11 {fmt a.j.f11} f222 {fmt a.j.f222} L1 {fmt a.j.l1} L3 " ++
          s!"{fmt a.j.l3}"))
      IO.println (s!"cusps (sign changes of f222) {st.cusps}; min alpha {fmt st.minAl} min beta " ++
          s!"{fmt st.minBe}")
      IO.println (s!"formula-free: max number of sign changes of n_j.dG over j: {st.maxCount}; " ++
          s!"directions with more than 4: {st.nBadDir}")
      IO.println (s!"self-crossings of the image polygon {st.cross}; polygon convex in x: " ++
          s!"{st.convexX}")
      let cu := cuspsOf c cx cy lp
      for z in cu do
        IO.println (s!"  cusp x = ({fmt z.x}, {fmt z.y}) F = ({fmt z.al}, {fmt z.be}) f222 " ++
            (s!"{fmt z.j.f222} gc {fmt z.j.gc} T_c {fmt z.j.tc} (gc-Tc)/(gc+Tc) " ++
            (s!"{fmt ((z.j.gc - z.j.tc)/(z.j.gc + z.j.tc))} gc/(3 f122^2) " ++
            s!"{fmt (z.j.gc/(3.0*z.j.f122*z.j.f122))}")))
      -- three-atom polynomial against T_c
      let mut rmin := 1e300
      let mut rmax := -1e300
      for a in lp do
        let r := a.j.tc / a.j.t3
        if r < rmin then rmin := r
        if r > rmax then rmax := r
      IO.println (s!"ratio T_c / (three-atom polynomial T of Moment.Anti on the raw moments): " ++
          s!"min {fmt rmin} max {fmt rmax}")
      -- hypothesis `line`: for a cusp C, no line through C whose normal is met more than once meets
      --   F(K)
      let n := lp.size
      for z in cu do
        let mut bad := 0
        let mut nb := 0
        for j in [0:n] do
          let a1 := lp[j]!.w1
          let a2 := lp[j]!.w2
          -- is the direction n_j met at another parameter?  count sign changes of n_j . dF
          let mut cnt := 0
          let mut prev := a1*(lp[0]!.al - lp[n-1]!.al) + a2*(lp[0]!.be - lp[n-1]!.be)
          let mut lo := 0.0
          let mut hi := 0.0
          for i in [0:n] do
            let b := lp[i]!
            let d := lp[(i+1) % n]!
            let s := a1*(d.al - b.al) + a2*(d.be - b.be)
            if s * prev < 0.0 then cnt := cnt + 1
            if s != 0.0 then prev := s
            let v := a1*(b.al - z.al) + a2*(b.be - z.be)
            if v < lo then lo := v
            if v > hi then hi := v
          if cnt > 4 then
            nb := nb + 1
            let sc := if hi > -lo then hi else -lo
            if lo < -1e-9*sc && hi > 1e-9*sc then bad := bad + 1
        IO.println (s!"  line check at cusp F = ({fmt z.al}, {fmt z.be}): normals met more than " ++
            (s!"once {nb}; of these, lines through the cusp image that cut the image loop " ++
            s!"{bad}; local u-convexity g at the chord middle {fmt (cuspConvex c cx cy z 0.01)}"))

def cmdChord (np ns : Nat) (c : Cfg) : IO Unit := do
  match findCentre c with
  | none => IO.println "no point of K found"
  | some (cx, cy, _) =>
    let lp := traceLoop c cx cy np true
    if lp.size == 0 then
      IO.println "ray failed"
    else
      let cs := chordStat c lp ns
      IO.println (s!"chords {np*(np-1)/2} samples {cs.nSamp}: leave u(H+) {cs.leaves}; outside " ++
          (s!"closure K {cs.outK}; max normalised Hess_u P(d,d) {fmt cs.maxVal} at " ++
          (s!"({cs.ci},{cs.cj}) t {fmt cs.ct}; mid/far max {fmt cs.maxMid}; largest lmax/|lmin| " ++
          s!"on a chord {fmt cs.maxOut}")))
      let a := lp[cs.oi]!
      let b := lp[cs.oj]!
      let e := 1e-4
      let ax := cx + (1.0 - e)*(a.x - cx)
      let ay := cy + (1.0 - e)*(a.y - cy)
      let bx := cx + (1.0 - e)*(b.x - cx)
      let by' := cy + (1.0 - e)*(b.y - cy)
      let ua1 := 1.0/((ax+1.0)*(ax+1.0) + ay*ay).sqrt
      let ua2 := 1.0/((ax-1.0)*(ax-1.0) + ay*ay).sqrt
      let ub1 := 1.0/((bx+1.0)*(bx+1.0) + by'*by').sqrt
      let ub2 := 1.0/((bx-1.0)*(bx-1.0) + by'*by').sqrt
      match uInv (ua1 + cs.ot*(ub1-ua1)) (ua2 + cs.ot*(ub2-ua2)) with
      | none => IO.println "  witness leaves u(H+)"
      | some (mx, my) =>
        IO.println (s!"  witness of non-convexity in u: x1 = ({fmt ax}, {fmt ay}) g " ++
            (s!"{fmt (gfun c ax ay)}; x2 = ({fmt bx}, {fmt by'}) g {fmt (gfun c bx by')}; point " ++
            (s!"at t = {fmt cs.ot} of the u-chord: ({fmt mx}, {fmt my}) g {fmt (gfun c mx my)}  " ++
            s!" (g = lmax/|lmin|, K = [g < 0])")))

/-- random fold points: quantitative test of T1c (i)-(iii), A3, A4. -/
def cmdLocal (m ncfg seed mode : Nat) (bed : Option Cfg) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut nt := 0
  let mut wTheta := 0.0
  let mut wCos := 0.0
  let mut wImg := 0.0
  let mut wCosI := 0.0
  let mut wLam := 0.0
  let mut wTc := 0.0
  let mut w222 := 0.0
  let mut w1 := 0.0
  let mut w3 := 0.0
  let mut nBadTheta := 0
  let mut nNegTc := 0
  let mut nSkip := 0
  let mut nRef := 0
  for _ in [0:ncfg] do
    let (c, g1) := match bed with
      | some b => (b, g)
      | none => genCfg g m mode
    g := g1
    match findCentre c with
    | none => nSkip := nSkip + 1
    | some (cx, cy, _) =>
      for _ in [0:8] do
        let (a, g2) := g.next
        g := g2
        let an := 6.283185307179586 * a
        let t := rayHit c cx cy (Float.cos an) (Float.sin an) 0.0
        if t > 0.0 then
          let zx := cx + t*Float.cos an
          let zy := cy + t*Float.sin an
          let l0 := localTest c zx zy t 2e-4
          let mut l := l0
          if l0.f11 < 0.0 && ((l0.rTheta - 1.0).abs > 1e-4 || 1.0 - l0.cosT > 1e-4 ||
              (l0.rImg - 1.0).abs > 1e-4 || 1.0 - l0.cosImg > 1e-4) then
            nRef := nRef + 1
            let l2 := localTest c zx zy t 2e-5
            let l3 := localTest c zx zy t 2e-6
            l := l3
            if l3.tcn.abs > 1e-2 && ((l3.rTheta - 1.0).abs > 1e-3 || 1.0 - l3.cosT > 1e-3) then
              IO.println (s!"  outlier at ({fmt zx}, {fmt zy}) tcn {fmt l.tcn}: rTheta " ++
                  (s!"{fmt l.rTheta} -> {fmt l2.rTheta} -> {fmt l3.rTheta}; 1-cos " ++
                  (s!"{fmt (1.0 - l.cosT)} -> {fmt (1.0 - l2.cosT)} -> {fmt (1.0 - l3.cosT)}; " ++
                  s!"rImg {fmt l.rImg} -> {fmt l3.rImg}; cfg {cfgStr c}")))
          -- skip points too close to a cusp or to an inflection for the ratio tests
          if l.f11 < 0.0 then
            nt := nt + 1
            if l.tcn < 0.0 then nNegTc := nNegTc + 1
            let eT := (l.rTheta - 1.0).abs
            if l.tcn.abs > 1e-2 then
              if eT > wTheta then wTheta := eT
              if eT > 1e-3 then nBadTheta := nBadTheta + 1
            if 1.0 - l.cosT > wCos then wCos := 1.0 - l.cosT
            if (l.rImg - 1.0).abs > wImg then wImg := (l.rImg - 1.0).abs
            if 1.0 - l.cosImg > wCosI then wCosI := 1.0 - l.cosImg
            if (l.rLam - 1.0).abs > wLam then wLam := (l.rLam - 1.0).abs
            if l.tcn.abs > 1e-6 && (l.rTc - 1.0).abs > wTc then wTc := (l.rTc - 1.0).abs
            if l.e222 > w222 then w222 := l.e222
            if l.e1 > w1 then w1 := l.e1
            if l.e3 > w3 then w3 := l.e3
  IO.println (s!"local m={m} mode={mode} seed={seed}: fold points {nt} (configs without K: " ++
      s!"{nSkip}; refined with a smaller step: {nRef}); T_c<0 at {nNegTc}")
  IO.println (s!"  worst |measured/predicted - 1|: turning rate {fmt wTheta} (bad > 1e-3: " ++
      s!"{nBadTheta}), image speed {fmt wImg}, lambda {fmt wLam}, T vs T_c {fmt wTc}")
  IO.println s!"  worst 1 - |cos|: tangent vs t {fmt wCos}, image tangent vs n {fmt wCosI}"
  IO.println (s!"  worst relative error of D^3_u P by differences: kkk vs f222 {fmt w222}, kkn " ++
      s!"vs L1 {fmt w1}, knn vs L3 {fmt w3}")

structure Agg where
  nLoop : Nat := 0
  nSkip : Nat := 0
  nNegTc : Nat := 0
  nBadDir : Nat := 0
  nBoth : Nat := 0
  nCuspNot3 : Nat := 0
  nCross : Nat := 0
  nNonConvU : Nat := 0
  nLeave : Nat := 0
  nPosChord : Nat := 0
  nNonConvX : Nat := 0
  nNegCharge : Nat := 0
  minTc : Float := 1e30
  maxChord : Float := -1e30
  maxMid : Float := -1e30
  minCusp : Float := 1e30
  minGc : Float := 1e30
  nCuspBad : Nat := 0
  nConvAgree : Nat := 0
  nConvDis : Nat := 0
  nCuspConcave : Nat := 0
  rmin : Float := 1e300
  rmax : Float := -1e300

def cmdBatch (m ncfg seed mode np nch ns : Nat) (verb : Bool) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut A : Agg := {}
  for _ in [0:ncfg] do
    let (c, g1) := genCfg g m mode
    g := g1
    match findCentre c with
    | none => A := { A with nSkip := A.nSkip + 1 }
    | some (cx, cy, _) =>
      let lp := traceLoop c cx cy np false
      if lp.size == 0 then
        A := { A with nSkip := A.nSkip + 1 }
      else
        let st := loopStat lp 1.0 true
        let neg := st.nNeg > 0
        let bad := st.nBadDir > 0
        A := { A with nLoop := A.nLoop + 1 }
        if neg then A := { A with nNegTc := A.nNegTc + 1 }
        if bad then A := { A with nBadDir := A.nBadDir + 1 }
        if neg && bad then A := { A with nBoth := A.nBoth + 1 }
        if st.cusps != 3 then A := { A with nCuspNot3 := A.nCuspNot3 + 1 }
        if st.cross > 0 then A := { A with nCross := A.nCross + 1 }
        if !st.convexX then
          A := { A with nNonConvX := A.nNonConvX + 1 }
          if verb then IO.println s!"  nonconvex-x flag: centre ({fmt cx}, {fmt cy}) cfg {cfgStr c}"
        if st.minAl <= 0.0 || st.minBe <= 0.0 then A := { A with nNegCharge := A.nNegCharge + 1 }
        if st.minTc < A.minTc then A := { A with minTc := st.minTc }
        if verb && (neg || bad || st.cusps != 3 || st.cross > 0) then
          IO.println (s!"  flag: Tc<0 pts {st.nNeg} minTc {fmt st.minTc} badDir {st.nBadDir} " ++
              (s!"maxCount {st.maxCount} cusps {st.cusps} cross {st.cross} back " ++
              s!"{fmt st.back}/{st.backSteps} cfg {cfgStr c}"))
        for z in cuspsOf c cx cy lp do
          let v := (z.j.gc - z.j.tc)/(z.j.gc + z.j.tc)
          let w := z.j.gc/(3.0*z.j.f122*z.j.f122)
          if v < A.minCusp then A := { A with minCusp := v }
          if w < A.minGc then A := { A with minGc := w }
          if v <= 0.0 || z.j.gc <= 0.0 then
            A := { A with nCuspBad := A.nCuspBad + 1 }
            if verb then IO.println s!"  cusp flag: gc {fmt z.j.gc} Tc {fmt z.j.tc} cfg {cfgStr c}"
          let gm := cuspConvex c cx cy z 0.004
          let conv := gm < 0.0
          let pred := z.j.gc > z.j.tc
          if !pred then A := { A with nCuspConcave := A.nCuspConcave + 1 }
          if conv == pred then A := { A with nConvAgree := A.nConvAgree + 1 } else
            A := { A with nConvDis := A.nConvDis + 1 }
            if verb then IO.println (s!"  convexity disagreement: g mid {fmt gm} gc " ++
                s!"{fmt z.j.gc} Tc {fmt z.j.tc} cfg {cfgStr c}")
        for a in lp do
          let r := a.j.tc / a.j.t3
          if r < A.rmin then A := { A with rmin := r }
          if r > A.rmax then A := { A with rmax := r }
        if nch > 0 then
          -- subsample the loop for the chords
          let mut sub : Array LP := #[]
          for i in [0:nch] do
            sub := sub.push lp[(i*np)/nch]!
          let cs := chordStat c sub ns
          if cs.outK > 0 then A := { A with nNonConvU := A.nNonConvU + 1 }
          if cs.leaves > 0 then A := { A with nLeave := A.nLeave + 1 }
          if cs.maxVal > 0.0 then
            A := { A with nPosChord := A.nPosChord + 1 }
            if verb then IO.println (s!"  CHORD flag: max {fmt cs.maxVal} at ({cs.ci},{cs.cj}) " ++
                s!"t {fmt cs.ct} cfg {cfgStr c}")
          if cs.maxVal > A.maxChord then A := { A with maxChord := cs.maxVal }
          if cs.maxMid > A.maxMid then A := { A with maxMid := cs.maxMid }
  IO.println (s!"batch m={m} mode={mode} seed={seed} np={np}: loops {A.nLoop} (skipped " ++
      (s!"{A.nSkip}); T_c<0 on {A.nNegTc}; formula-free bad direction on {A.nBadDir}; both " ++
      s!"{A.nBoth}; min T_c/scale {fmt A.minTc}"))
  IO.println (s!"  cusps != 3: {A.nCuspNot3}; image self-crossing: {A.nCross}; non-convex in x: " ++
      s!"{A.nNonConvX}; alpha or beta <= 0: {A.nNegCharge}")
  IO.println (s!"  cusps: min (gc-Tc)/(gc+Tc) {fmt A.minCusp}, min gc/(3 f122^2) {fmt A.minGc}, " ++
      s!"flagged {A.nCuspBad}")
  IO.println (s!"  cusp convexity in u against sign(gc - Tc): agree {A.nConvAgree}, disagree " ++
      (s!"{A.nConvDis}; cusps with gc < Tc: {A.nCuspConcave}; ratio T_c/T3 in [{fmt A.rmin}, " ++
      s!"{fmt A.rmax}]"))
  if nch > 0 then
    IO.println (s!"  chords ({nch} pts, {ns} samples): loops with a sample outside closure K " ++
        (s!"(u-nonconvex) {A.nNonConvU}; leaving u(H+) {A.nLeave}; loops with Hess_u P(d,d) > 0 " ++
        s!"somewhere {A.nPosChord}; max {fmt A.maxChord}; mid/far max {fmt A.maxMid}"))

/-- objectives for the adversarial search. 0: min T_c/scale on the loop; 1: -(max mid/far chord
    value);
    2: min over cusps of (gc - T_c)/(gc + T_c); 3: -(max chord value, all chords); 4: min gc/(3
    f122^2) at cusps. -/
def centreHint (c : Cfg) (hx hy : Float) : Option (Float × Float × Float) :=
  if hy > 0.0 && rho c hx hy < 1.0 then some (compass c hx hy) else findCentre c

def objective (obj np : Nat) (c : Cfg) (hx hy : Float) : Float × Float × Float :=
  match centreHint c hx hy with
  | none => (1e30, 0.0, 0.0)
  | some (cx, cy, _) =>
    let lp := traceLoop c cx cy np false
    if lp.size == 0 then (1e30, 0.0, 0.0) else
    let v :=
      if obj == 0 then
        Id.run do
          let mut mn := 1e30
          for a in lp do
            if a.j.tcn < mn then mn := a.j.tcn
          return mn
      else if obj == 1 then
        let cs := chordStat c lp 9
        if cs.leaves > 0 then -1e3 else -cs.maxMid
      else if obj == 3 then
        let cs := chordStat c lp 9
        if cs.leaves > 0 then -1e3 else -cs.maxVal
      else
        Id.run do
          let mut mn := 1e30
          let cu := cuspsOf c cx cy lp
          if cu.size != 3 then return 1e29
          for z in cu do
            let v := if obj == 2 then (z.j.gc - z.j.tc)/(z.j.gc +
                z.j.tc.abs) else z.j.gc/(3.0*z.j.f122*z.j.f122)
            if v < mn then mn := v
          return mn
    (v, cx, cy)

def perturb (g : Rng) (c : Cfg) (sig : Float) : Cfg × Rng := Id.run do
  let mut g := g
  let mut px := c.px
  let mut py := c.py
  let mut q := c.q
  for k in [0:c.q.size] do
    let (a, g1) := g.gauss
    let (b, g2) := g1.gauss
    let (d, g3) := g2.gauss
    g := g3
    let nx := c.px[k]! + sig * a * (0.3 + c.py[k]!.abs)
    let ny := -(c.py[k]!.abs * Float.exp (sig * b))
    let nq := c.q[k]! * Float.exp (sig * d)
    px := px.set! k (if nx > 40.0 then 40.0 else if nx < -40.0 then -40.0 else nx)
    py := py.set! k (if ny < -60.0 then -60.0 else if ny > -1e-6 then -1e-6 else ny)
    q := q.set! k nq
  return ({ px, py, q }, g)

def cmdAdv (obj m nrest niter seed mode np : Nat) : IO Unit := do
  let mut g := Rng.ofSeed seed
  for r in [0:nrest] do
    -- best of 30 random starts
    let mut best : Cfg := default
    let mut bv := 1e30
    let mut hx := 0.0
    let mut hy := -1.0
    for _ in [0:12] do
      let (c, g1) := genCfg g m mode
      g := g1
      let (v, x, y) := objective obj np c 0.0 (-1.0)
      if v < bv then
        bv := v
        best := c
        hx := x
        hy := y
    let mut sig := 0.3
    for it in [0:niter] do
      let (c, g1) := perturb g best sig
      g := g1
      let (v, x, y) := objective obj np c hx hy
      if v < bv then
        bv := v
        best := c
        hx := x
        hy := y
      else if it % 40 == 39 then
        sig := if sig > 0.003 then sig * 0.8 else 0.3
    IO.println (s!"adv obj={obj} m={m} mode={mode} restart {r}: value {fmtL bv} centre " ++
        s!"{fmtL hx} {fmtL hy} cfg {cfgStrL best}")
    (← IO.getStdout).flush

/-- the exact limit B1: x = (0, sqrt 3), charge 2 sqrt 3 at (0, -sqrt 3), charges q at (+-p,
    -depth). -/
def cmdB1 (depth : Float) : IO Unit := do
  let s3 := Float.sqrt 3.0
  for i in [0:13] do
    let s := 0.505 + 0.04 * i.toFloat
    let p := s3 * Float.sqrt ((1.0 - s)/(1.0 + s))
    -- hyy at x is affine in q: solve hyy = 0
    let mk := fun (q : Float) => ({ px := #[0.0, p, -p], py := #[-s3, -depth, -depth],
                                    q := #[2.0*s3, q, q] } : Cfg)
    let h0 := (evalPt (mk 0.0) 0.0 s3).hyy
    let h1 := (evalPt (mk 1.0) 0.0 s3).hyy
    let q := -h0/(h1 - h0)
    let c := mk q
    let pt := evalPt c 0.0 s3
    let (kx, ky) := kernelOf pt
    let jt := jets c pt kx ky
    let l2 := 15.0/4.0 + (5.0/4.0)*(2.0*s - 1.0)
    let l3 := 1.0/4.0 - (5.0/4.0)*(2.0*s - 1.0)
    let l3ab := -5.0/4.0 - (5.0/4.0)*(2.0*s - 1.0)
    let mdisc := 1.0/(6.0*(2.0*s - 1.0)*(s + 1.0))
    let ta := jt.tc - jt.f222*jt.f11*jt.ya
    let tb := jt.tc - jt.f222*jt.f11*jt.yb
    IO.println (s!"s {fmt s} p {fmt p} q {fmt q} q/(2 sqrt3 mdisc) {fmt (q/(2.0*s3*mdisc))} | " ++
        (s!"hxx {fmt pt.hxx} hxy {fmt pt.hxy} hyy {fmt pt.hyy} kappa ({fmt kx},{fmt ky}) al " ++
        (s!"{fmt pt.al} | f222 {fmt jt.f222} L1 {fmt jt.l1} L3 {fmt jt.l3} Tc {fmt jt.tc} | " ++
        (s!"f222/l2 {fmt (jt.f222/l2)} L3/l3 {fmt (jt.l3/l3)} Tc/(-l2 l3) " ++
        (s!"{fmt (jt.tc/(-l2*l3))} | Ta {fmt ta} Tb {fmt tb} (-f11 Ya)/l3ab-ish " ++
        s!"{fmt ((jt.l3 - jt.f11*jt.ya)/l3ab)}")))))

/-- convexity of K in the chart s = (r_a^2, r_b^2): largest g on the s-chords between frontier
    points. -/
def cmdConvS (np ns : Nat) (c : Cfg) : IO Unit := do
  match findCentre c with
  | none => IO.println "no point of K found"
  | some (cx, cy, _) =>
    let lp := traceLoop c cx cy np true
    let n := lp.size
    let mut mx := -1e30
    let mut out := 0
    let mut tot := 0
    for i in [0:n] do
      for j in [i+1:n] do
        let a := lp[i]!
        let b := lp[j]!
        let a1 := (a.x+k1)*(a.x+k1) + a.y*a.y
        let a2 := (a.x-k1)*(a.x-k1) + a.y*a.y
        let b1 := (b.x+k1)*(b.x+k1) + b.y*b.y
        let b2 := (b.x-k1)*(b.x-k1) + b.y*b.y
        for s in [1:ns+1] do
          let t := s.toFloat / (ns.toFloat + k1)
          let s1 := a1 + t*(b1 - a1)
          let s2 := a2 + t*(b2 - a2)
          let x := (s1 - s2)/k4
          let y2 := s1 - (x+k1)*(x+k1)
          tot := tot + 1
          if y2 > k0 then
            let g := gfun c x y2.sqrt
            if g > mx then mx := g
            if g > c1em9 then out := out + 1
          else
            out := out + 1
    IO.println (s!"s-chart: samples {tot}, outside closure K {out}, largest g = lmax/|lmin| on " ++
        s!"an s-chord {fmt mx}")
    let mut mxx := -1e30
    let mut outx := 0
    let mut wi := 0
    let mut wj := 0
    let mut wt := 0.0
    for i in [0:n] do
      for j in [i+1:n] do
        let a := lp[i]!
        let b := lp[j]!
        for s in [1:ns+1] do
          let t := s.toFloat / (ns.toFloat + k1)
          let g := gfun c (a.x + t*(b.x - a.x)) (a.y + t*(b.y - a.y))
          if g > mxx then
            mxx := g
            wi := i
            wj := j
            wt := t
          if g > c1em9 then outx := outx + 1
    let a := lp[wi]!
    let b := lp[wj]!
    IO.println (s!"x-plane: outside closure K {outx}, largest g on an x-chord {fmt mxx} between " ++
        (s!"({fmt a.x}, {fmt a.y}) and ({fmt b.x}, {fmt b.y}) at t = {fmt wt}; centre " ++
        s!"({fmt cx}, {fmt cy})"))
    let pull := fun (p : LP) =>
      let dx := cx - p.x
      let dy := cy - p.y
      let d := (dx*dx + dy*dy).sqrt
      (p.x + 1e-6*dx/d, p.y + 1e-6*dy/d)
    let (ax, ay) := pull a
    let (bx, by') := pull b
    let wx := ax + wt*(bx - ax)
    let wy := ay + wt*(by' - ay)
    IO.println (s!"  witness (x-plane): x1 = ({fmtL ax}, {fmtL ay}) g {fmt (gfun c ax ay)}; x2 " ++
        (s!"= ({fmtL bx}, {fmtL by'}) g {fmt (gfun c bx by')}; x1 + t (x2 - x1), t = {fmtL wt}: " ++
        s!"({fmtL wx}, {fmtL wy}) g {fmt (gfun c wx wy)}"))

-- ------------------------------------------------------------------ fold cone at a given point (no
--   loop)
/-- unit-charge jets (f12, f22) of site k at (x, y) in the frame with kernel angle phi. -/
def unitJet (sx sy x y phi : Float) : Float × Float :=
  let c : Cfg := { px := #[sx], py := #[sy], q := #[k1] }
  let j := jets c (evalPt c x y) (Float.cos phi) (Float.sin phi)
  (j.f12, j.f22)

/-- smallest T_c/scale over the fold points at (x, y) of positive combinations of the given sites
    (2 sites: roots in phi of the 2x2 determinant; 3 sites: every phi where the cross product is
    positive). -/
def coneMin (sx sy : Array Float) (x y : Float) (nphi : Nat) : Float × Cfg := Id.run do
  let m := sx.size
  let mut best := kBig
  let mut bc : Cfg := default
  let evalAt := fun (phi : Float) (q : Array Float) =>
    let c : Cfg := { px := sx, py := sy, q := q }
    let j := jets c (evalPt c x y) (Float.cos phi) (Float.sin phi)
    (j, c)
  if m == 2 then
    let dfun := fun (phi : Float) =>
      let (a1, a2) := unitJet sx[0]! sy[0]! x y phi
      let (b1, b2) := unitJet sx[1]! sy[1]! x y phi
      a1*b2 - b1*a2
    let mut prev := dfun k0
    for i in [0:nphi] do
      let p0 := kPi * i.toFloat / nphi.toFloat
      let p1 := kPi * (i.toFloat + k1) / nphi.toFloat
      let d1 := dfun p1
      if prev * d1 < k0 then
        let mut lo := p0
        let mut hi := p1
        let mut flo := prev
        for _ in [0:46] do
          let mid := kh*(lo + hi)
          let fm := dfun mid
          if fm * flo > k0 then
            lo := mid
            flo := fm
          else hi := mid
        let phi := kh*(lo + hi)
        let (a1, a2) := unitJet sx[0]! sy[0]! x y phi
        let (b1, b2) := unitJet sx[1]! sy[1]! x y phi
        -- q1 (a1, a2) + q2 (b1, b2) = 0
        let (q1, q2) := if a2.abs + b2.abs > a1.abs + b1.abs then (b2, -a2) else (b1, -a1)
        if q1 * q2 > k0 then
          let (j, c) := evalAt phi #[q1.abs, q2.abs]
          if j.f11 < k0 && j.f12.abs + j.f22.abs < c1em6 * j.f11.abs then
            if j.tcn < best then
              best := j.tcn
              bc := c
      prev := d1
  else
    for i in [0:nphi] do
      let phi := kPi * i.toFloat / nphi.toFloat
      let (a1, a2) := unitJet sx[0]! sy[0]! x y phi
      let (b1, b2) := unitJet sx[1]! sy[1]! x y phi
      let (c1, c2) := unitJet sx[2]! sy[2]! x y phi
      let q1 := b1*c2 - b2*c1
      let q2 := c1*a2 - c2*a1
      let q3 := a1*b2 - a2*b1
      if q1*q2 > k0 && q2*q3 > k0 then
        let (j, c) := evalAt phi #[q1.abs, q2.abs, q3.abs]
        if j.f11 < k0 && j.f12.abs + j.f22.abs < c1em6 * j.f11.abs then
          if j.tcn < best then
            best := j.tcn
            bc := c
  return (best, bc)

def cmdCone (m nsamp seed nclimb : Nat) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut best := 1e30
  let mut bsx : Array Float := #[]
  let mut bsy : Array Float := #[]
  let mut bx := 0.0
  let mut by' := 1.0
  let mut bc : Cfg := default
  let mut nfold := 0
  let mut nneg := 0
  for _ in [0:nsamp] do
    let mut sx : Array Float := #[]
    let mut sy : Array Float := #[]
    for _ in [0:m] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (d, g3) := g2.next
      let (e, g4) := g3.next
      g := g4
      let px := if a < 0.4 then 6.0*b - 3.0 else
        (if e < 0.5 then 1.0 else -1.0) * (1.0 + (if a < 0.8 then -1.0 else 1.0) * lg (-3.0 +
            2.8*b))
      sx := sx.push px
      sy := sy.push (-(lg (-5.0 + 6.0*d)))
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let x := 6.0*a - 3.0
    let y := lg (-2.5 + 3.2*b)
    let (v, c) := coneMin sx sy x y 48
    if v < 1e29 then
      nfold := nfold + 1
      if v < 0.0 then nneg := nneg + 1
      if v < best then
        best := v
        bsx := sx
        bsy := sy
        bx := x
        by' := y
        bc := c
  IO.println (s!"cone m={m} seed={seed}: samples {nsamp}, with a fold point {nfold}, with T_c<0 " ++
      s!"{nneg}; min T_c/scale {fmtL best} at x = ({fmtL bx}, {fmtL by'}) cfg {cfgStrL bc}")
  -- hill climbing from the best sample
  let mut sig := 0.2
  for it in [0:nclimb] do
    let mut sx := bsx
    let mut sy := bsy
    for k in [0:m] do
      let (a, g1) := g.gauss
      let (b, g2) := g1.gauss
      g := g2
      sx := sx.set! k (bsx[k]! + sig * a * (0.05 + bsy[k]!.abs))
      let ny := -(bsy[k]!.abs * Float.exp (sig * b))
      sy := sy.set! k (if ny > -1e-7 then -1e-7 else ny)
    let (a, g1) := g.gauss
    let (b, g2) := g1.gauss
    g := g2
    let x := bx + sig * a * by'
    let y := by' * Float.exp (sig * b)
    if y > 1e-4 && y < 20.0 && x.abs < 20.0 then
      let (v, c) := coneMin sx sy x y 96
      if v < best then
        best := v
        bsx := sx
        bsy := sy
        bx := x
        by' := y
        bc := c
      else if it % 50 == 49 then
        sig := if sig > 0.002 then sig * 0.8 else 0.2
  IO.println (s!"  after {nclimb} climbing steps: min T_c/scale {fmtL best} at x = ({fmtL bx}, " ++
      s!"{fmtL by'}) cfg {cfgStrL bc}")

def natArg (a : List String) (i : Nat) : Nat := (a.getD i "0").toNat!

def run (args : List String) : IO Unit := do
  match args with
  | "one" :: np :: p :: rest => cmdOne np.toNat! (parseFloat p) (cfgOfArgs rest)
  | "g" :: x :: y :: rest => IO.println (s!"g({x}, {y}) = " ++
      s!"{fmt (gfun (cfgOfArgs rest) (parseFloat x) (parseFloat y))}")
  | "cusp" :: np :: hx :: hy :: rest =>
    let c := cfgOfArgs rest
    match centreHint c (parseFloat hx) (parseFloat hy) with
    | none => IO.println "no point of K found"
    | some (cx, cy, r) =>
      IO.println s!"centre ({fmtL cx}, {fmtL cy}) rho {fmt r}"
      let lp := traceLoop c cx cy np.toNat! true
      let st := loopStat lp 1.0 true
      IO.println (s!"cusps {st.cusps}; T_c/scale min {fmt st.minTc}; self-crossings {st.cross}; " ++
          s!"max count {st.maxCount}; min alpha {fmt st.minAl} min beta {fmt st.minBe}")
      for z in cuspsOf c cx cy lp do
        IO.println (s!"  cusp x = ({fmtL z.x}, {fmtL z.y}) f222 {fmt z.j.f222} f11 " ++
            (s!"{fmt z.j.f11} f122 {fmt z.j.f122} f2222 {fmt z.j.f2222} gc/(3 f122^2) " ++
            (s!"{fmtL (z.j.gc/(3.0*z.j.f122*z.j.f122))} (gc-Tc)/(gc+Tc) " ++
            s!"{fmtL ((z.j.gc - z.j.tc)/(z.j.gc + z.j.tc))}")))
  | "cone" :: rest => cmdCone (natArg rest 0) (natArg rest 1) (natArg rest 2) (natArg rest 3)
  | "chord" :: np :: ns :: rest => cmdChord np.toNat! ns.toNat! (cfgOfArgs rest)
  | "convs" :: np :: ns :: rest => cmdConvS np.toNat! ns.toNat! (cfgOfArgs rest)
  | "local" :: rest => cmdLocal (natArg rest 0) (natArg rest 1) (natArg rest 2) (natArg rest 3) none
  | "bedlocal" :: flip :: rest => cmdLocal 0 6 1 0 (some (cfgOfBed rest (flip == "1")))
  | "bedone" :: flip :: np :: rest => cmdOne np.toNat! 1.0 (cfgOfBed rest (flip == "1"))
  | "batch" :: rest =>
    cmdBatch (natArg rest 0) (natArg rest 1) (natArg rest 2) (natArg rest 3) (natArg rest 4)
      (natArg rest 5) (natArg rest 6) (natArg rest 7 == 1)
  | "adv" :: rest =>
    cmdAdv (natArg rest 0) (natArg rest 1) (natArg rest 2) (natArg rest 3) (natArg rest 4)
      (natArg rest 5) (natArg rest 6)
  | "b1" :: d :: _ => cmdB1 (parseFloat d)
  | _ => IO.println ("usage: one NP P x y q ... | chord NP NS x y q ... | local M NCFG SEED " ++
      ("MODE | bedlocal FLIP x y z q ... | batch M NCFG SEED MODE NP NCH NS VERB | adv OBJ M " ++
      "NREST NITER SEED MODE NP | b1 DEPTH"))

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Verify

open Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Verify in
/-- Entry point: `Verify.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
