/-! # The frontier loop and its image, with tests that do not use the formula (Lean `Float`)

Evidence only. `dent one NPSI VERB x1 y1 q1 ...` (defaults 1440 1): one configuration (positive
charges q_k at (x_k, y_k), y_k < 0; a = (-1, 0), b = (1, 0)); traces the frontier loop with NPSI
points and prints the cusps and their images, the least T_c / scale, T_a, T_b and the log and
inverse gauges, the turning of the kernel direction (formula) and of the secant direction of the
image polygon (no formula) with the backward steps, the sign changes of the support function
relative to each cusp, the self-crossings of the image polygon and the least (gc - T_c) / (gc + T_c)
at the cusps; VERB 2 prints every point. `dent batch M NCFG SEED MODE NPSI`: NCFG random
configurations of M charges (MODE 0 to 3 of `randCfg`, 4 to 7 of `genCfg2`), one summary block.

Claims backed (see `README.md`): R-turns (B2, B3, B4, B5), F-survive (C3, C4, C5, C6), C-cusp (C10).
Written by the prover of `max.NIYItRdl` (fifteenth session, round two), built by its `build.sh` from
the parts `Base.lean`, `Homo.lean`, `Parse.lean`, `Gen.lean`, `Dent3.lean` (the program
`Dent3B.lean` of the source, binary `dent3`), inlined in that order. It is the final version of
`dent` and `dent2`: `dent2` took the generator of modes 4 to 7 from `Gen.lean` (the same
configurations as the modes 4 and 5 of `dent`), `dent3` added the least (gc - T_c) / (gc + T_c) at
the cusps to two output lines; nothing else changed.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree: `lake env lean -c
$TMPDIR/dent.c Max/Hypotheses/PolyMax/Scratch/Maxima/Rim/Dent.lean` and `leanc -O2 $TMPDIR/dent.c -o
$TMPDIR/dent` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Dent

-- Base: one-sided configurations and the Kelvin frame at a point of H+.
-- Negative sites a = (-1,0), b = (1,0); positive sites (px_k, py_k) with py_k < 0, charges q_k > 0.
-- At x in H+ the charges (alpha, beta) = F(x) are the unique pair making x critical.
-- Kelvin frame at x with unit vector v: c_j = v / (x - p_j), mass m_j = charge_j / r_j.  Then, for
--   frozen charges,
--   f(x + v d) = sum_j m_j / |1 + d c_j|          (d complex, d = d1 + i d2).
-- S = sum m c^2, N = sum m |c|^2 = W, Xi = v^2 conj(S) / N; Hess f (d,d) = (3/2) Re(d^2 S) + (1/2)
--   |d|^2 N.

@[noinline] def f0 : Float := 0.0
@[noinline] def f1 : Float := 1.0
@[noinline] def f2 : Float := 2.0
@[noinline] def f3 : Float := 3.0
@[noinline] def f4 : Float := 4.0
@[noinline] def f5 : Float := 5.0
@[noinline] def f6 : Float := 6.0
@[noinline] def f8 : Float := 8.0
@[noinline] def f9 : Float := 9.0
@[noinline] def f12 : Float := 12.0
@[noinline] def f24 : Float := 24.0
@[noinline] def fHalf : Float := 0.5
@[noinline] def fThird : Float := 1.0 / 3.0
@[noinline] def fNinth : Float := 1.0 / 9.0
@[noinline] def f15 : Float := 1.5
@[noinline] def f25 : Float := 2.5
@[noinline] def fPi : Float := 3.141592653589793
@[noinline] def fTwoPi : Float := 6.283185307179586
@[noinline] def fBig : Float := 1e300

def fin (x : Float) : Bool := !(x.isNaN || x.isInf)

structure Cfg where
  px : Array Float
  py : Array Float
  q : Array Float
  deriving Inhabited

def Cfg.m (c : Cfg) : Nat := c.q.size

-- ---------------------------------------------------------------- rng
structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def Rng.mk' (seed : Nat) : Rng := Id.run do
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 17)⟩
  for _ in [0:5] do g := (g.next).2
  return g

-- ---------------------------------------------------------------- output
def fmt (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x.isInf then return (if x > 0.0 then "inf" else "-inf")
  if x == 0.0 then return "0"
  let neg := x < 0.0
  let a := Float.abs x
  let mut ee : Int := (Float.floor (Float.log a / Float.log 10.0)).toInt64.toInt
  let mut m := a / Float.pow 10.0 (Float.ofInt ee)
  if m >= 10.0 then m := m / 10.0; ee := ee + 1
  if m < 1.0 then m := m * 10.0; ee := ee - 1
  let mi := (Float.round (m * 1e5)).toUInt64.toNat
  let (mi, e) := if mi >= 1000000 then (mi / 10, ee + 1) else (mi, ee)
  let s := toString mi
  let body := s!"{s.take 1}.{s.drop 1}e{e}"
  return (if neg then "-" else "") ++ body

def cfgLine (c : Cfg) : String := Id.run do
  let mut s := "CFG"
  for k in [0:c.m] do
    s := s ++ s!" ({fmt c.px[k]!},{fmt c.py[k]!};{fmt c.q[k]!})"
  return s

-- random one-sided configuration.
-- mode 0: x in [-4,4], depth in [0.05,4] (log), q over 3 decades
-- mode 1: x in [-4,4], depth in [1e-3,1] (log)
-- mode 2: x in [-10,10], depth in [0.01,10] (log), q over 4 decades
-- mode 3: x in [-1.5,1.5], depth in [0.02,2]
def randCfg (g : Rng) (m mode : Nat) : Cfg × Rng := Id.run do
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for _ in [0:m] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    let (xr, lo, hi, dec) :=
      if mode == 0 then (4.0, 0.05, 4.0, 3.0)
      else if mode == 1 then (4.0, 1e-3, 1.0, 3.0)
      else if mode == 2 then (10.0, 0.01, 10.0, 4.0)
      else (1.5, 0.02, 2.0, 2.0)
    px := px.push (xr * (2.0 * a - 1.0))
    py := py.push (-(Float.exp (Float.log lo + b * (Float.log hi - Float.log lo))))
    q := q.push (Float.exp (Float.log 10.0 * dec * c))
  return ({ px, py, q }, g)

-- ---------------------------------------------------------------- second moments at a point (frame
--   v = 1)
structure Quad where
  al : Float
  be : Float
  h : Float
  sr : Float     -- S = sum m c^2  (v = 1)
  si : Float
  n : Float      -- N = sum m |c|^2 = W
  ok : Bool
  deriving Inhabited

-- positive field G = sum q P / r^3, P = x - p; A = alpha / ra^3, B = beta / rb^3 with G = A Pa + B
--   Pb.
@[inline] def quad (c : Cfg) (x y : Float) : Quad := Id.run do
  let mut gx := f0
  let mut gy := f0
  let mut h := f0
  let mut sr := f0
  let mut si := f0
  let mut n := f0
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let mk := c.q[k]! / r
    gx := gx + mk * dx / r2
    gy := gy + mk * dy / r2
    h := h + mk
    -- c = conj(P)/r2 ; c^2 = (dx - i dy)^2 / r2^2
    sr := sr + mk * (dx*dx - dy*dy) / (r2*r2)
    si := si - mk * (f2*dx*dy) / (r2*r2)
    n := n + mk / r2
  let ax := x + f1
  let bx := x - f1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  -- A = -Im(G conj Pb)/(2y), B = Im(G conj Pa)/(2y)
  let A := -(gy*bx - gx*y) / (f2*y)
  let B := (gy*ax - gx*y) / (f2*y)
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let al := A * ra2 * ra
  let be := B * rb2 * rb
  let ma := -al / ra
  let mb := -be / rb
  h := h + ma + mb
  sr := sr + ma * (ax*ax - y*y) / (ra2*ra2) + mb * (bx*bx - y*y) / (rb2*rb2)
  si := si - ma * (f2*ax*y) / (ra2*ra2) - mb * (f2*bx*y) / (rb2*rb2)
  n := n + ma / ra2 + mb / rb2
  return { al, be, h, sr, si, n, ok := fin al && fin be && fin n }

-- margin mu = 1/9 - |Xi|^2 (positive in K when N < 0)
@[inline] def Quad.mu (u : Quad) : Float := fNinth - (u.sr*u.sr + u.si*u.si) / (u.n*u.n)
@[inline] def Quad.inK (u : Quad) : Bool := u.ok && u.n < f0 && u.mu > f0
-- Xi = conj(S)/N
@[inline] def Quad.xr (u : Quad) : Float := u.sr / u.n
@[inline] def Quad.xi (u : Quad) : Float := -u.si / u.n

-- ---------------------------------------------------------------- full frame data
structure Frame where
  n : Nat
  X : Array Float      -- index 0 = a, 1 = b, 2.. positives
  Y : Array Float
  m : Array Float
  al : Float
  be : Float
  h : Float
  ra : Float
  rb : Float
  deriving Inhabited

-- frame with unit vector v = (vr, vi): c_j = v conj(P_j) / r_j^2
def frame (c : Cfg) (x y vr vi : Float) : Frame := Id.run do
  let u := quad c x y
  let n := c.m + 2
  let mut X : Array Float := Array.replicate n f0
  let mut Y : Array Float := Array.replicate n f0
  let mut m : Array Float := Array.replicate n f0
  let ax := x + f1
  let bx := x - f1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  X := X.set! 0 ((vr*ax + vi*y) / ra2)
  Y := Y.set! 0 ((vi*ax - vr*y) / ra2)
  m := m.set! 0 (-u.al / ra)
  X := X.set! 1 ((vr*bx + vi*y) / rb2)
  Y := Y.set! 1 ((vi*bx - vr*y) / rb2)
  m := m.set! 1 (-u.be / rb)
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    X := X.set! (k+2) ((vr*dx + vi*dy) / r2)
    Y := Y.set! (k+2) ((vi*dx - vr*dy) / r2)
    m := m.set! (k+2) (c.q[k]! / Float.sqrt r2)
  return { n, X, Y, m, al := u.al, be := u.be, h := u.h, ra, rb }

-- moment sum m X^i Y^j
def Frame.mom (F : Frame) (i j : Nat) : Float := Id.run do
  let mut s := f0
  for k in [0:F.n] do
    s := s + F.m[k]! * Float.pow F.X[k]! i.toFloat * Float.pow F.Y[k]! j.toFloat
  return s

structure Jets where
  f11 : Float
  f12 : Float
  f22 : Float
  f111 : Float
  f112 : Float
  f122 : Float
  f222 : Float
  f2222 : Float
  g22 : Float     -- ghat_22
  g12 : Float     -- ghat_12
  ya : Float
  yb : Float
  xa : Float
  xb : Float
  h : Float
  w : Float
  deriving Inhabited

def Frame.jets (F : Frame) : Jets := Id.run do
  let m20 := F.mom 2 0
  let m11 := F.mom 1 1
  let m02 := F.mom 0 2
  let m30 := F.mom 3 0
  let m21 := F.mom 2 1
  let m12 := F.mom 1 2
  let m03 := F.mom 0 3
  let m40 := F.mom 4 0
  let m22 := F.mom 2 2
  let m04 := F.mom 0 4
  let xa := F.X[0]!
  let ya := F.Y[0]!
  let xb := F.X[1]!
  let yb := F.Y[1]!
  let D := xa*yb - xb*ya
  let la := -yb / D
  let lb := ya / D
  let g22 := la * (f2*ya*ya - xa*xa) + lb * (f2*yb*yb - xb*xb)
  let g12 := -f3 * (la*xa*ya + lb*xb*yb)
  return { f11 := f2*m20 - m02, f12 := -f3*m11, f22 := f2*m02 - m20,
           f111 := f9*m12 - f6*m30, f112 := f12*m21 - f3*m03, f122 := f3*m30 - f12*m12,
           f222 := f6*m03 - f9*m21,
           f2222 := f3*(f8*m04 - f24*m22 + f3*m40), g22, g12, ya, yb, xa, xb, h := F.h,
           w := m20 + m02 }

-- the three slot versions of the turning polynomial
def Jets.tc (j : Jets) : Float := (j.f122 - j.f11*j.g22)^2 - j.f222*(j.f112 - f2*j.f11*j.g12)
def Jets.ta (j : Jets) : Float := j.tc - j.f222*j.f11*j.ya
def Jets.tb (j : Jets) : Float := j.tc - j.f222*j.f11*j.yb
def Jets.tscale (j : Jets) : Float :=
  (j.f122 - j.f11*j.g22)^2 + Float.abs (j.f222*(j.f112 - f2*j.f11*j.g12)) +
      Float.abs (j.f222*j.f11*j.ya)
    + Float.abs (j.f222*j.f11*j.yb)
-- cusp polynomial: positive iff sharp
def Jets.gc (j : Jets) : Float := f3*j.f122^2 - j.f11*j.f2222

-- ---------------------------------------------------------------- derivative of Xi (frame v = 1)
-- returns (Xi, dXi(1), dXi(i)) as complex pairs; analytic formula
structure DXi where
  xr : Float
  xi : Float
  d1r : Float
  d1i : Float
  d2r : Float
  d2i : Float
  n : Float
  h : Float
  ok : Bool
  deriving Inhabited

def dxi (c : Cfg) (x y : Float) : DXi := Id.run do
  let F := frame c x y f1 f0
  let mut sr := f0
  let mut si := f0
  let mut n := f0
  let mut c3r := f0
  let mut c3i := f0
  let mut c21r := f0
  let mut c21i := f0
  for k in [0:F.n] do
    let X := F.X[k]!
    let Y := F.Y[k]!
    let m := F.m[k]!
    let r2 := X*X + Y*Y
    sr := sr + m * (X*X - Y*Y)
    si := si + m * (f2*X*Y)
    n := n + m * r2
    c3r := c3r + m * (X*X*X - f3*X*Y*Y)
    c3i := c3i + m * (f3*X*X*Y - Y*Y*Y)
    c21r := c21r + m * r2 * X
    c21i := c21i + m * r2 * Y
  let xa := F.X[0]!
  let ya := F.Y[0]!
  let xb := F.X[1]!
  let yb := F.Y[1]!
  let D := xa*yb - xb*ya
  -- variation for direction d = (dr, di)
  let var := fun (dr di : Float) =>
    -- lam = 1.5 d S + 0.5 conj(d) N
    let lr := f15*(dr*sr - di*si) + fHalf*dr*n
    let li := f15*(dr*si + di*sr) - fHalf*di*n
    -- lam = s ca + t cb
    let s := (lr*yb - li*xb) / D
    let t := (xa*li - ya*lr) / D
    -- dS = -2.5 d C3 - 0.5 conj(d) C21 + s ca^2 + t cb^2
    let dSr := -f25*(dr*c3r - di*c3i) - fHalf*(dr*c21r + di*c21i) + s*(xa*xa - ya*ya) + t*(xb*xb -
        yb*yb)
    let dSi := -f25*(dr*c3i + di*c3r) - fHalf*(dr*c21i - di*c21r) + s*(f2*xa*ya) + t*(f2*xb*yb)
    let dN := -f3*(dr*c21r - di*c21i) + s*(xa*xa + ya*ya) + t*(xb*xb + yb*yb)
    -- Xi = conj(S)/N ; dXi = conj(dS)/N - conj(S) dN / N^2
    (dSr/n - sr*dN/(n*n), -dSi/n + si*dN/(n*n))
  let (a1, a2) := var f1 f0
  let (b1, b2) := var f0 f1
  return { xr := sr/n, xi := -si/n, d1r := a1, d1i := a2, d2r := b1, d2i := b2, n, h := F.h,
           ok := fin a1 && fin a2 && fin b1 && fin b2 }

-- Jacobian determinant of Xi with respect to the displacement
def DXi.det (d : DXi) : Float := d.d1r*d.d2i - d.d1i*d.d2r
-- normalised to [-1,1]: (|A|^2 - |B|^2)/(|A|^2 + |B|^2) for dXi(d) = A d + B conj d
def DXi.jn (d : DXi) : Float :=
  let s := d.d1r*d.d1r + d.d1i*d.d1i + d.d2r*d.d2r + d.d2i*d.d2i
  f2 * d.det / s

-- Newton for Xi(x) = (wr, wi); returns the point
def solveXi (c : Cfg) (x0 y0 wr wi : Float) (iters : Nat := 40) : Option (Float × Float) :=
    Id.run do
  let mut x := x0
  let mut y := y0
  let mut okc := 0
  for _ in [0:iters] do
    let d := dxi c x y
    if !d.ok then return none
    let er := d.xr - wr
    let ei := d.xi - wi
    if er*er + ei*ei < 1e-26 then
      okc := okc + 1
      if okc ≥ 2 then break
    let det := d.det
    -- solve [d1 d2] (sx, sy)^T = (er, ei)
    let mut sx := (er*d.d2i - ei*d.d2r) / det
    let mut sy := (d.d1r*ei - d.d1i*er) / det
    if !(fin sx && fin sy) then return none
    let sl := Float.sqrt (sx*sx + sy*sy)
    let lim := 0.3 * y
    if sl > lim then
      sx := sx * lim / sl
      sy := sy * lim / sl
    x := x - sx
    y := y - sy
    if !(y > 0.0) || !fin x then return none
  let u := quad c x y
  let er := u.xr - wr
  let ei := u.xi - wi
  if er*er + ei*ei < 1e-20 then return some (x, y) else return none
-- exact zero of Xi for one positive charge at (px, py): barycentric weights with lambda_2 = c/(c -
--   a - b)
def zeroOne (px py : Float) : Float × Float :=
  let al := Float.sqrt ((px - 1.0)^2 + py^2)
  let bl := Float.sqrt ((px + 1.0)^2 + py^2)
  let l2 := 2.0 / (2.0 - al - bl)
  let l0 := -l2 * al / 2.0
  let l1 := -l2 * bl / 2.0
  (-l0 + l1 + l2 * px, l2 * py)

-- zero of Xi by continuation: start from the exact zero for the largest charge, switch the others
--   on.
def zeroHomotopy (c : Cfg) : Option (Float × Float) := Id.run do
  let m := c.m
  let mut k0 := 0
  for k in [0:m] do
    if c.q[k]! > c.q[k0]! then k0 := k
  let (x0, y0) := zeroOne c.px[k0]! c.py[k0]!
  let mut x := x0
  let mut y := y0
  if m == 1 then
    return solveXi c x y 0.0 0.0 80
  -- s from 0 to 1, adaptive
  let mk := fun (s : Float) => ({ c with q := (Array.range m).map fun k =>
                                           if k == k0 then c.q[k]! else s * c.q[k]! } : Cfg)
  let mut s := 0.0
  let mut ds := 1e-3
  let mut steps := 0
  while s < 1.0 && steps < 4000 do
    steps := steps + 1
    let s1 := min 1.0 (s + ds)
    match solveXi (mk s1) x y 0.0 0.0 30 with
    | some (x1, y1) =>
      -- accept if the step moved the point moderately
      let mv := (Float.abs (x1 - x) + Float.abs (y1 - y)) / y
      if mv < 0.2 || ds < 1e-12 then
        x := x1
        y := y1
        s := s1
        if mv < 0.05 then ds := ds * 2.0
      else
        ds := ds / 2.0
    | none =>
      ds := ds / 2.0
      if ds < 1e-14 then return none
  if s < 1.0 then return none
  return some (x, y)
def parseNat' (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n => if c.isDigit then some (10 * n + (c.toNat -
      '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat' (ip ++ fp) | return none
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat' d).map fun n => -(n : Int)
      | '+' :: d => (parseNat' d).map fun n => (n : Int)
      | d => (parseNat' d).map fun n => (n : Int)
  let some ex := ex | return none
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)
-- generators of one-sided configurations beyond randCfg (modes 0..3)
--   4: mix of charges near the segment ab (depth 1e-3..1e-1) and generic ones
--   5: perturbations of the explicit example (0,-sqrt 3; 2 sqrt 3), (+-0.9322, -0.01; 2.1146)
--   7: one charge just inside each end of the segment (distance 1e-3..0.2 from the end, depth
--   1e-4..1e-2), the others deep
--   6: symmetric about the y-axis (pairs, and one charge on the axis if M is odd)
def genCfg2 (g : Rng) (m mode : Nat) : Cfg × Rng := Id.run do
  if mode < 4 then return randCfg g m mode
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  let ln10 := Float.log 10.0
  if mode == 4 then
    for _ in [0:m] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (cc, g3) := g2.next
      let (d, g4) := g3.next
      g := g4
      if a < 0.6 then
        px := px.push (0.98 * (2.0 * b - 1.0))
        py := py.push (-(Float.exp (ln10 * (-3.0 + 2.0 * cc))))
      else
        px := px.push (2.5 * (2.0 * b - 1.0))
        py := py.push (-(Float.exp (Float.log 0.2 + cc * (Float.log 3.0 - Float.log 0.2))))
      q := q.push (Float.exp (ln10 * 2.0 * d))
    return ({ px, py, q }, g)
  if mode == 7 then
    for k in [0:m] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (cc, g3) := g2.next
      g := g3
      if k < 2 then
        let eps := Float.exp (ln10 * (-3.0 + 2.3 * a))
        px := px.push (if k == 0 then 1.0 - eps else -1.0 + eps)
        py := py.push (-(Float.exp (ln10 * (-4.0 + 2.0 * b))))
        q := q.push (Float.exp (ln10 * (-0.5 + 2.0 * cc)))
      else
        px := px.push (4.0 * (2.0 * a - 1.0))
        py := py.push (-(Float.exp (ln10 * (-0.5 + 2.0 * b))))
        q := q.push (Float.exp (ln10 * (-0.5 + 2.5 * cc)))
    return ({ px, py, q }, g)
  if mode == 6 then
    let pairs := m / 2
    for _ in [0:pairs] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (cc, g3) := g2.next
      g := g3
      let xx := 2.5 * a
      let yy := -(Float.exp (ln10 * (-3.0 + 3.5 * b)))
      let qq := Float.exp (ln10 * 2.0 * cc)
      px := (px.push xx).push (-xx)
      py := (py.push yy).push yy
      q := (q.push qq).push qq
    if m % 2 == 1 then
      let (b, g2) := g.next
      let (cc, g3) := g2.next
      g := g3
      px := px.push 0.0
      py := py.push (-(Float.exp (ln10 * (-2.0 + 2.5 * b))))
      q := q.push (Float.exp (ln10 * 2.0 * cc))
    return ({ px, py, q }, g)
  -- mode 5
  let mut r : Array Float := #[]
  for _ in [0:9 + 3*m] do
    let (a, g1) := g.next
    g := g1
    r := r.push (2.0 * a - 1.0)
  px := #[0.3 * r[0]!, 0.9322 + 0.06 * r[1]!, -0.9322 + 0.06 * r[2]!]
  py := #[-1.7320508 * Float.exp (0.3 * r[3]!), -(Float.exp (ln10 * (-2.0 + r[4]!))),
      -(Float.exp (ln10 * (-2.0 + r[5]!)))]
  q := #[3.4641 * Float.exp (0.5 * r[6]!), 2.1146 * Float.exp (0.4 * r[7]!),
      2.1146 * Float.exp (0.4 * r[8]!)]
  for k in [3:m] do
    px := px.push (2.5 * r[9 + 3*(k-3)]!)
    py := py.push (-(Float.exp (Float.log 0.2 + 0.5 * (r[10 + 3*(k-3)]! + 1.0) * (Float.log 3.0 -
        Float.log 0.2))))
    q := q.push (0.3 * Float.exp (r[11 + 3*(k-3)]!))
  return ({ px, py, q }, g)
-- Dent: the frontier loop of the lobe and its image (the caustic), with tests that do not use
--   `turns`.
--   foldone-like:  dent one NPSI VERB x1 y1 q1 x2 y2 q2 ...
--   batch:         dent batch M NCFG SEED MODE NPSI
structure LP where
  x : Float
  y : Float
  al : Float
  be : Float
  h : Float
  ka : Float
  kb : Float
  tc : Float
  ta : Float
  tb : Float
  tlog : Float
  tinv : Float
  f222 : Float
  gcn : Float
  cvx : Float
  deriving Inhabited

def loopPoint (c : Cfg) (x y psi : Float) : LP := Id.run do
  let vr := Float.cos (psi * fHalf)
  let vi := Float.sin (psi * fHalf)
  let F := frame c x y vr vi
  let j := F.jets
  let ma := F.m[0]!
  let mb := F.m[1]!
  let D := j.xa*j.yb - j.xb*j.ya
  let X := -(j.f11*j.f11) * j.f222 * j.ya * j.yb * (ma*j.ya + mb*j.yb) / (ma*mb*D*D)
  let s := j.tscale
  let s2 := s + 2.0 * Float.abs X
  return { x, y, al := F.al, be := F.be, h := F.h, ka := j.ya / F.ra, kb := j.yb / F.rb,
           tc := j.tc / s, ta := j.ta / s, tb := j.tb / s, tlog := (j.tc + X) / s2,
           tinv := (j.tc + 2.0*X) / s2,
           f222 := j.f222, gcn := j.gc / (3.0*j.f122^2 + Float.abs (j.f11*j.f2222)),
           cvx := (j.gc - (j.f122 - j.f11*j.g22)^2) / (Float.abs j.gc + (j.f122 - j.f11*j.g22)^2) }

def wrapHalf (d : Float) : Float := Id.run do
  let mut e := d
  while e > fPi * fHalf do e := e - fPi
  while e <= -(fPi * fHalf) do e := e + fPi
  return e

-- turning of the secant direction of a closed polygon, modulo pi; steps with excl are skipped.
-- returns (total, number of steps against the total, sum of those steps)
def secantTurn (g : Array (Float × Float)) (excl : Array Bool) : Float × Nat × Float := Id.run do
  let n := g.size
  let mut a : Array Float := #[]
  for i in [0:n] do
    let p := g[i]!
    let q := g[(i+1) % n]!
    a := a.push (Float.atan2 (q.2 - p.2) (q.1 - p.1))
  let mut tot := 0.0
  let mut d : Array Float := #[]
  for i in [0:n] do
    let e := wrapHalf (a[(i+1) % n]! - a[i]!)
    d := d.push e
    tot := tot + e
  let sg := if tot >= 0.0 then 1.0 else -1.0
  let mut cnt := 0
  let mut sum := 0.0
  for i in [0:n] do
    if !excl[i]! then
      if sg * d[i]! < -1e-8 then
        cnt := cnt + 1
        sum := sum + sg * d[i]!
  return (tot, cnt, sum)

def orient (a b c : Float × Float) : Float := (b.1 - a.1)*(c.2 - a.2) - (b.2 - a.2)*(c.1 - a.1)

def selfCross (g : Array (Float × Float)) : Nat := Id.run do
  let n := g.size
  let mut cnt := 0
  for i in [0:n] do
    let a := g[i]!
    let b := g[(i+1) % n]!
    for j in [i+2:n] do
      if i == 0 && j == n - 1 then continue
      let c := g[j]!
      let d := g[(j+1) % n]!
      let o1 := orient a b c
      let o2 := orient a b d
      let o3 := orient c d a
      let o4 := orient c d b
      if ((o1 > 0.0) != (o2 > 0.0)) && ((o3 > 0.0) != (o4 > 0.0)) then cnt := cnt + 1
  return cnt

structure LoopRes where
  ok : Bool
  minTc : Float
  minTa : Float
  minTb : Float
  minTlog : Float
  minTinv : Float
  minAl : Float
  minBe : Float
  minH : Float
  cusps : Nat
  back1 : Nat      -- formula-free backward steps, identity gauge
  backSum1 : Float
  back0 : Nat      -- log gauge
  backm1 : Nat     -- inverse gauge
  pencil : Array Nat   -- sign changes of the support function relative to each cusp
  cross : Nat
  minGc : Float
  minCvx : Float
  thBack : Float   -- total backward turning of the kernel direction (formula)
  deriving Inhabited

def traceLoop (c : Cfg) (zx zy : Float) (npsi : Nat) (verb : Nat) : IO LoopRes := do
  let bad : LoopRes := { ok := false, minTc := 0, minTa := 0, minTb := 0, minTlog := 0,
                         minTinv := 0, minAl := 0, minBe := 0,
                         minH := 0, cusps := 0, back1 := 0, backSum1 := 0, back0 := 0, backm1 := 0,
                         pencil := #[], cross := 0,
                         minGc := 0, minCvx := 0, thBack := 0 }
  let mut x := zx
  let mut y := zy
  for s in [1:41] do
    let t := s.toFloat / 40.0
    match solveXi c x y (t / 3.0) 0.0 with
    | some (x1, y1) =>
      x := x1
      y := y1
    | none => return bad
  let mut pts : Array LP := #[]
  for n in [0:npsi+1] do
    let psi := fTwoPi * n.toFloat / npsi.toFloat
    match solveXi c x y (Float.cos psi / 3.0) (Float.sin psi / 3.0) with
    | some (x1, y1) =>
      x := x1
      y := y1
      pts := pts.push (loopPoint c x y psi)
    | none => return bad
  -- cusps: sign changes of f222 on n -> n+1, n < npsi
  let mut cuspIdx : Array Nat := #[]
  for n in [0:npsi] do
    if (pts[n]!.f222 > 0.0) != (pts[n+1]!.f222 > 0.0) then cuspIdx := cuspIdx.push n
  -- refine each cusp by bisection in psi
  let mut cuspPt : Array (Float × Float × Float) := #[]   -- (al, be, gcn)
  let mut minGc := 1e300
  let mut minCvx := 1e300
  for n in cuspIdx do
    let mut lo := fTwoPi * n.toFloat / npsi.toFloat
    let mut hi := fTwoPi * (n+1).toFloat / npsi.toFloat
    let mut xl := pts[n]!.x
    let mut yl := pts[n]!.y
    let mut fl := pts[n]!.f222
    let mut last := pts[n]!
    for _ in [0:40] do
      let mid := 0.5 * (lo + hi)
      match solveXi c xl yl (Float.cos mid / 3.0) (Float.sin mid / 3.0) with
      | some (x1, y1) =>
        let p := loopPoint c x1 y1 mid
        last := p
        if (p.f222 > 0.0) == (fl > 0.0) then
          lo := mid
          xl := x1
          yl := y1
          fl := p.f222
        else hi := mid
      | none => pure ()
    cuspPt := cuspPt.push (last.al, last.be, last.gcn)
    minGc := min minGc last.gcn
    minCvx := min minCvx last.cvx
  -- pencil counts
  let mut pencil : Array Nat := #[]
  for (ca, cb, _) in cuspPt do
    let mut cnt := 0
    for n in [0:npsi] do
      let p := pts[n]!
      let q := pts[n+1]!
      let v1 := p.ka * (p.al - ca) + p.kb * (p.be - cb)
      let v2 := q.ka * (q.al - ca) + q.kb * (q.be - cb)
      if (v1 > 0.0) != (v2 > 0.0) then cnt := cnt + 1
    pencil := pencil.push cnt
  -- exclusion mask near cusps
  let mut excl : Array Bool := Array.replicate npsi false
  for n in cuspIdx do
    for d in [0:7] do
      let i := (n + npsi + d - 3) % npsi
      excl := excl.set! i true
  let mut g1 : Array (Float × Float) := #[]
  let mut g0 : Array (Float × Float) := #[]
  let mut gm : Array (Float × Float) := #[]
  let mut minTc := 1e300
  let mut minTa := 1e300
  let mut minTb := 1e300
  let mut minTlog := 1e300
  let mut minTinv := 1e300
  let mut minAl := 1e300
  let mut minBe := 1e300
  let mut minH := 1e300
  let mut thBack := 0.0
  let mut thTot := 0.0
  for n in [0:npsi] do
    let p := pts[n]!
    g1 := g1.push (p.al, p.be)
    g0 := g0.push (Float.log (Float.abs p.al), Float.log (Float.abs p.be))
    gm := gm.push (1.0 / p.al, 1.0 / p.be)
    minTc := min minTc p.tc
    minTa := min minTa p.ta
    minTb := min minTb p.tb
    minTlog := min minTlog p.tlog
    minTinv := min minTinv p.tinv
    minAl := min minAl p.al
    minBe := min minBe p.be
    minH := min minH p.h
    let q := pts[n+1]!
    let mut d := Float.atan2 q.kb q.ka - Float.atan2 p.kb p.ka
    while d > fPi do d := d - fTwoPi
    while d <= -fPi do d := d + fTwoPi
    thTot := thTot + d
    if d < 0.0 then thBack := thBack + d
  -- turning the other way: count the positive steps
  if thTot < 0.0 then thBack := -(thTot - thBack)
  let (tot1, back1, backSum1) := secantTurn g1 excl
  let (_, back0, _) := secantTurn g0 excl
  let (_, backm1, _) := secantTurn gm excl
  let cross := selfCross g1
  if verb ≥ 1 then
    IO.println (s!"  loop: cusps {cuspIdx.size} at psi " ++
        (s!"{cuspIdx.map fun n => fmt (fTwoPi * n.toFloat / npsi.toFloat)}; cusp images " ++
        (s!"{cuspPt.map fun (a, b, _) => s!"({fmt a},{fmt b})"}; gc/scale at cusps " ++
        s!"{cuspPt.map fun (_, _, g) => fmt g}")))
    IO.println (s!"  min Tc/scale {fmt minTc}, Ta {fmt minTa}, Tb {fmt minTb}; log gauge " ++
        s!"{fmt minTlog}; inverse gauge {fmt minTinv}")
    IO.println s!"  min alpha {fmt minAl}, min beta {fmt minBe}, min level {fmt minH}"
    IO.println s!"  kernel direction (formula): total {fmt thTot}, backward {fmt thBack}"
    IO.println (s!"  secant direction of the image (no formula, away from cusps): total " ++
        (s!"{fmt tot1}; backward steps {back1} (sum {fmt backSum1}); log gauge backward steps " ++
        s!"{back0}; inverse gauge {backm1}"))
    IO.println s!"  support function relative to each cusp: sign changes {pencil}"
    IO.println (s!"  self-crossings of the image polygon: {cross};  min (gc - Tc)/(gc + Tc) at " ++
        s!"cusps {fmt minCvx}")
  if verb ≥ 2 then
    let step := max 1 (npsi / 48)
    for n in [0:npsi] do
      if n % step == 0 then
        let p := pts[n]!
        IO.println (s!"    psi {fmt (fTwoPi * n.toFloat / npsi.toFloat)} x " ++
            (s!"({fmt p.x},{fmt p.y}) F ({fmt p.al},{fmt p.be}) h {fmt p.h} Tc {fmt p.tc} Tlog " ++
            s!"{fmt p.tlog} f222 {fmt p.f222} k ({fmt p.ka},{fmt p.kb})"))
  return { ok := true, minTc, minTa, minTb, minTlog, minTinv, minAl, minBe, minH,
           cusps := cuspIdx.size, back1, backSum1,
           back0, backm1, pencil, cross, minGc, minCvx, thBack }

def genCfg (g : Rng) (m mode : Nat) : Cfg × Rng := Id.run do
  if mode < 4 then return randCfg g m mode
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  if mode == 4 then
    for _ in [0:m] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (cc, g3) := g2.next
      let (d, g4) := g3.next
      g := g4
      if a < 0.6 then
        px := px.push (0.98 * (2.0 * b - 1.0))
        py := py.push (-(Float.exp (Float.log 10.0 * (-3.0 + 2.0 * cc))))
      else
        px := px.push (2.5 * (2.0 * b - 1.0))
        py := py.push (-(Float.exp (Float.log 0.2 + cc * (Float.log 3.0 - Float.log 0.2))))
      q := q.push (Float.exp (Float.log 10.0 * 2.0 * d))
    return ({ px, py, q }, g)
  -- mode 5: perturbations of the explicit example; extra charges (m > 3) generic and weak
  let mut r : Array Float := #[]
  for _ in [0:9 + 3*m] do
    let (a, g1) := g.next
    g := g1
    r := r.push (2.0 * a - 1.0)
  px := #[0.3 * r[0]!, 0.9322 + 0.06 * r[1]!, -0.9322 + 0.06 * r[2]!]
  py := #[-1.7320508 * Float.exp (0.3 * r[3]!), -(Float.exp (Float.log 10.0 * (-2.0 + r[4]!))),
      -(Float.exp (Float.log 10.0 * (-2.0 + r[5]!)))]
  q := #[3.4641 * Float.exp (0.5 * r[6]!), 2.1146 * Float.exp (0.4 * r[7]!),
      2.1146 * Float.exp (0.4 * r[8]!)]
  for k in [3:m] do
    px := px.push (2.5 * r[9 + 3*(k-3)]!)
    py := py.push (-(Float.exp (Float.log 0.2 + 0.5 * (r[10 + 3*(k-3)]! + 1.0) * (Float.log 3.0 -
        Float.log 0.2))))
    q := q.push (0.3 * Float.exp (r[11 + 3*(k-3)]!))
  return ({ px := px.extract 0 (max m 3), py := py.extract 0 (max m 3),
            q := q.extract 0 (max m 3) }, g)

def run (args : List String) : IO Unit := do
  let argN : Nat → Nat → Nat := fun i d => ((args.drop i).head?.bind String.toNat?).getD d
  match args.head? with
  | some "one" =>
    let npsi : Nat := argN 1 1440
    let verb : Nat := argN 2 1
    let nums := ((args.drop 3).filterMap parseFloat).toArray
    let m := nums.size / 3
    let c : Cfg := { px := (Array.range m).map fun k => nums[3*k]!,
                     py := (Array.range m).map fun k => nums[3*k+1]!,
                     q := (Array.range m).map fun k => nums[3*k+2]! }
    IO.println (cfgLine c)
    match zeroHomotopy c with
    | none => IO.println "homotopy failed"
    | some (zx, zy) =>
      IO.println s!"zero of Xi at ({fmt zx},{fmt zy})"
      let r ← traceLoop c zx zy npsi verb
      if !r.ok then IO.println "loop failed"
  | _ =>
    let M : Nat := argN 1 3
    let ncfg : Nat := argN 2 100
    let seed : Nat := argN 3 1
    let mode : Nat := argN 4 4
    let npsi : Nat := argN 5 720
    let mut g := Rng.mk' seed
    let mut nloop := 0
    let mut nfail := 0
    let mut nDentF := 0       -- min Tc < 0
    let mut nDent1 := 0       -- formula-free backward steps, identity gauge
    let mut nBoth := 0
    let mut nDent0 := 0
    let mut nDentm := 0
    let mut nLogF := 0
    let mut nInvF := 0
    let mut minTc := 1e300
    let mut minTa := 1e300
    let mut minTb := 1e300
    let mut minTlog := 1e300
    let mut minTinv := 1e300
    let mut minAl := 1e300
    let mut minBe := 1e300
    let mut minH := 1e300
    let mut cuspHist : Array Nat := Array.replicate 8 0
    let mut penAll := 0
    let mut penSome := 0
    let mut penNone := 0
    let mut nCross := 0
    let mut minGc := 1e300
    let mut minCvx := 1e300
    let mut maxBack := 0.0
    let mut worst : Option Cfg := none
    for _ in [0:ncfg] do
      let (c, g1) := genCfg2 g M mode
      g := g1
      match zeroHomotopy c with
      | none => nfail := nfail + 1
      | some (zx, zy) =>
        let r ← traceLoop c zx zy npsi 0
        if !r.ok then nfail := nfail + 1
        else
          nloop := nloop + 1
          if r.minTc < 0.0 then nDentF := nDentF + 1
          if r.back1 > 0 then nDent1 := nDent1 + 1
          if r.minTc < 0.0 && r.back1 > 0 then nBoth := nBoth + 1
          if r.back0 > 0 then nDent0 := nDent0 + 1
          if r.backm1 > 0 then nDentm := nDentm + 1
          if r.minTlog < 0.0 then nLogF := nLogF + 1
          if r.minTinv < 0.0 then nInvF := nInvF + 1
          if r.minTc < minTc then
            minTc := r.minTc
            worst := some c
          minTa := min minTa r.minTa
          minTb := min minTb r.minTb
          minTlog := min minTlog r.minTlog
          minTinv := min minTinv r.minTinv
          minAl := min minAl r.minAl
          minBe := min minBe r.minBe
          minH := min minH r.minH
          cuspHist := cuspHist.set! (min r.cusps 7) (cuspHist[min r.cusps 7]! + 1)
          let good := (r.pencil.filter (· == 1)).size
          if good == r.pencil.size && good > 0 then penAll := penAll + 1
          else if good > 0 then penSome := penSome + 1
          else penNone := penNone + 1
          if r.cross > 0 then nCross := nCross + 1
          minGc := min minGc r.minGc
          minCvx := min minCvx r.minCvx
          if r.thBack < maxBack then maxBack := r.thBack
    IO.println (s!"M {M} mode {mode} seed {seed} npsi {npsi}: configs {ncfg}, loops {nloop}, " ++
        s!"failed {nfail}")
    IO.println (s!"  loops with min Tc < 0 (formula): {nDentF}; with backward secant steps (no " ++
        (s!"formula): {nDent1}; both: {nBoth}; min Tc/scale {fmt minTc}; min Ta {fmt minTa}; " ++
        s!"min Tb {fmt minTb}; largest backward turning of the kernel {fmt maxBack}"))
    IO.println (s!"  log gauge: loops with min < 0 (formula) {nLogF}, with backward steps (no " ++
        (s!"formula) {nDent0}, min {fmt minTlog};  inverse gauge: formula {nInvF}, no formula " ++
        s!"{nDentm}, min {fmt minTinv}"))
    IO.println (s!"  cusp histogram (0..7+) {cuspHist}; min gc/scale at cusps {fmt minGc}; min " ++
        s!"(gc - Tc)/(gc + Tc) at cusps {fmt minCvx}")
    IO.println (s!"  support function relative to a cusp changes sign once: for all cusps " ++
        s!"{penAll} loops, for some {penSome}, for none {penNone}")
    IO.println (s!"  loops whose image polygon crosses itself: {nCross};  min alpha " ++
        s!"{fmt minAl}, min beta {fmt minBe}, min level {fmt minH}")
    match worst with
    | some c => IO.println s!"  worst Tc: {cfgLine c}"
    | none => pure ()

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Dent

open Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Dent in
/-- Entry point: `Dent.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
