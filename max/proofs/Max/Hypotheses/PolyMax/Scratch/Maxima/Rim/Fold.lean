/-! # The fold loop of random one-sided configurations (Lean `Float`, evidence only)

`fold M NCFG SEED MODE NPSI NGRID VERB` (defaults 2 10 1 0 720 160 0): NCFG random one-sided
configurations of M positive charges (generator MODE 0 to 3 of `randCfg`, seed SEED), negative sites
a = (-1, 0), b = (1, 0). For each: the zeros of Xi in the upper half-plane (Newton from the minima
of |Xi| on an NGRID by NGRID grid, and the homotopy from the largest charge), the frontier loop of
the lobe traced in the Xi-chart with NPSI points, and along it the turning polynomials T_c, T_a,
T_b, the cusps (sign changes of f222) with gc = 3 f122² - f11 f2222, det DXi on the loop and on
radial paths, the turning of the kernel in the chart u, and the three-atom polynomials of
`Moment.Anti` evaluated on the N-atom law. VERB 1 prints one line per configuration and loop, VERB 2
also the cusps; the summary lines close the run.

Claims backed (see `README.md`): F-survive (C1 one lobe, C2 det DXi < 0, C3 three cusps, C4 sharp,
C5 alpha, beta, level > 0), G_N (the bound f2222 |f11| / (3 f122²) ≥ -0.5679), Delta_N, F-anti (the
three-atom polynomials are not the N-atom quantities), R-turns (no loop with T_c < 0 in the random
families of `fold_runs.txt`). Written by the prover of `max.NIYItRdl` (fifteenth session, round
two), built by its `build.sh` from the parts `Base.lean`, `Homo.lean`, `FoldMain.lean` (the program
`Fold.lean` of the source), inlined in that order.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree: `lake env lean -c
$TMPDIR/fold.c Max/Hypotheses/PolyMax/Scratch/Maxima/Rim/Fold.lean` and `leanc -O2 $TMPDIR/fold.c -o
$TMPDIR/fold` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Fold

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
-- Fold: the fold loop of a one-sided configuration traced in the Xi-chart, and the N-atom
--   inequalities.
-- For each random one-sided configuration:
--   1. zeros of Xi in H+ (umbilics), found by Newton from the grid minima of |Xi|;
--   2. from each zero, continuation along Xi = t/3 (t: 0 -> 1) and then around Xi = e^{i psi}/3;
--   3. at each loop point, in the frame v = e^{i psi/2} (kernel = d2 direction):
--        Tc, Ta, Tb  (turning polynomial for the slots level, a, b)  -- all > 0 expected (ENV)
--        sign changes of f222 (cusps), at the cusps gc = 3 f122^2 - f11 f2222 > 0 expected (SHARP)
--        det DXi < 0 expected; turning of the kernel in the u-chart (total pi expected)
--      and for comparison the three-atom polynomials of Moment.Anti evaluated on the N-atom law.
-- usage: fold M NCFG SEED MODE NPSI NGRID VERB

structure LoopPt where
  x : Float
  y : Float
  j : Jets
  jn : Float
  th : Float
  deriving Inhabited

def loopPt (c : Cfg) (x y psi : Float) : LoopPt := Id.run do
  let vr := Float.cos (psi * fHalf)
  let vi := Float.sin (psi * fHalf)
  let F := frame c x y vr vi
  let j := F.jets
  let d := dxi c x y
  let th := Float.atan2 (j.yb / F.rb) (j.ya / F.ra)
  return { x, y, j, jn := d.jn, th }

-- the three-atom polynomials on the normalised law (weights m/h, frame scaled by sqrt(-h/W))
structure Poly3 where
  delta : Float
  turn : Float
  cusp : Float
  deriving Inhabited

def poly3 (c : Cfg) (x y psi : Float) : Poly3 := Id.run do
  let vr := Float.cos (psi * fHalf)
  let vi := Float.sin (psi * fHalf)
  let F := frame c x y vr vi
  let w := F.mom 2 0 + F.mom 0 2
  let h := F.h
  let sc := Float.sqrt (-(h / w))
  let mm := fun (i j : Nat) => Float.pow sc (i + j).toFloat * F.mom i j / h
  let m30 := mm 3 0
  let m21 := mm 2 1
  let m12 := mm 1 2
  let m03 := mm 0 3
  let m40 := mm 4 0
  let m22 := mm 2 2
  let delta := (5.0*m21 - 2.0*m03)*(6.0*m21 - 4.0*m03) - (6.0*m12 - m30)*(2.0*m30 - 8.0*m12)
  let turn := (m30 - 6.0*m12)^2 + 4.0*(3.0*m21 - 2.0*m03)*(m21 - m03)
  let cusp := 2.0*(6.0*m21 - 4.0*m03)^2 + 2.0*(2.0*m30 - 8.0*m12)^2 - (2.0/3.0)*(-4.0*m40 +
      36.0*m22)
              - 16.0*(m21 + m03)*m21 + (m30 - 6.0*m12)*(2.0*m30 - 8.0*m12)
  return { delta, turn, cusp }

-- the N-atom quantities in the same normalisation: Tn = (4/9) sc^6 Tc / h^2, Dn = Pi det DXi, Gn =
--   (4/9)(sc^4 f2222/h + 3 sc^6 f122^2/h^2)
def normN (c : Cfg) (x y psi : Float) : Poly3 := Id.run do
  let p := loopPt c x y psi
  let j := p.j
  let h := j.h
  let w := j.w
  let sc := Float.sqrt (-(h / w))
  let d := dxi c x y
  let tn := (4.0/9.0) * Float.pow sc 6.0 * j.tc / (h*h)
  let dn := (h / w) * d.det
  let gn := (4.0/9.0) * (Float.pow sc 4.0 * j.f2222 / h + 3.0 * Float.pow sc 6.0 * j.f122^2 / (h*h))
  return { delta := dn, turn := tn, cusp := gn }

def wrapPi (d : Float) : Float := Id.run do
  let mut e := d
  while e > fPi do e := e - fTwoPi
  while e <= -fPi do e := e + fTwoPi
  return e

structure Stat where
  nCfg : Nat := 0
  nZero : Array Nat := #[0,0,0,0,0]
  nLoops : Nat := 0
  nFail : Nat := 0
  minTc : Float := 1e300
  minTa : Float := 1e300
  minTb : Float := 1e300
  maxJn : Float := -1e300
  maxJnIn : Float := -1e300
  cuspHist : Array Nat := #[0,0,0,0,0,0,0,0,0,0]
  minGc : Float := 1e300
  minF2222 : Float := 1e300
  nCusp : Nat := 0
  nCuspNegQuart : Nat := 0
  turnBad : Nat := 0
  minT3 : Float := 1e300
  minD3 : Float := 1e300
  minG3 : Float := 1e300
  maxRel : Float := 0.0
  maxDiffT : Float := 0.0
  maxDiffD : Float := 0.0
  maxDiffG : Float := 0.0
  maxClose : Float := 0.0
  deriving Inhabited

def run (args : List String) : IO Unit := do
  let argN : Nat → Nat → Nat := fun i d => ((args.drop i).head?.bind String.toNat?).getD d
  let M : Nat := argN 0 2
  let ncfg : Nat := argN 1 10
  let seed : Nat := argN 2 1
  let mode : Nat := argN 3 0
  let npsi : Nat := argN 4 720
  let ng : Nat := argN 5 160
  let verb : Nat := argN 6 0
  let mut g := Rng.mk' seed
  let mut st : Stat := {}
  for ic in [0:ncfg] do
    let (c, g1) := randCfg g M mode
    g := g1
    st := { st with nCfg := st.nCfg + 1 }
    -- grid: x in [-xr, xr], y log-spaced in [1e-4, 40]
    let xr := 14.0
    let ylo := Float.log 1e-4
    let yhi := Float.log 40.0
    let gx := fun (i : Nat) => -xr + 2.0 * xr * (i.toFloat + 0.5) / ng.toFloat
    let gy := fun (j : Nat) => Float.exp (ylo + (yhi - ylo) * (j.toFloat + 0.5) / ng.toFloat)
    let mut val : Array Float := Array.replicate (ng*ng) 1e300
    for i in [0:ng] do
      for j in [0:ng] do
        let u := quad c (gx i) (gy j)
        if u.ok && u.n < 0.0 then
          val := val.set! (i*ng + j) ((u.sr*u.sr + u.si*u.si) / (u.n*u.n))
    -- grid local minima with |Xi| < 0.6
    let mut zeros : Array (Float × Float) := #[]
    for i in [0:ng] do
      for j in [0:ng] do
        let v := val[i*ng + j]!
        if v < 0.36 then
          let mut isMin := true
          if i > 0 then
            if val[(i-1)*ng + j]! < v then isMin := false
          if i + 1 < ng then
            if val[(i+1)*ng + j]! < v then isMin := false
          if j > 0 then
            if val[i*ng + j - 1]! < v then isMin := false
          if j + 1 < ng then
            if val[i*ng + j + 1]! < v then isMin := false
          if isMin then
            match solveXi c (gx i) (gy j) 0.0 0.0 80 with
            | some (x, y) =>
              let mut dup := false
              for (zx, zy) in zeros do
                if Float.abs (zx - x) + Float.abs (zy - y) < 1e-6 * (1.0 + Float.abs x +
                    y) then dup := true
              if !dup then zeros := zeros.push (x, y)
            | none => pure ()
    match zeroHomotopy c with
    | some (x, y) =>
      let mut dup := false
      for (zx, zy) in zeros do
        if Float.abs (zx - x) + Float.abs (zy - y) < 1e-6 * (1.0 + Float.abs x + y) then dup := true
      if !dup then zeros := zeros.push (x, y)
    | none => IO.println s!"homotopy failed: {cfgLine c}"
    let nz := min zeros.size 4
    st := { st with nZero := st.nZero.set! nz (st.nZero[nz]! + 1) }
    if verb ≥ 1 then IO.println s!"cfg {ic}: {cfgLine c}  zeros {zeros.size}"
    for (zx, zy) in zeros do
      -- inside: Jacobian sign on the radial paths Xi = t e^{i phi}/3 for 6 directions
      let mut maxIn := (dxi c zx zy).jn
      -- radial continuation along psi = 0
      let mut x := zx
      let mut y := zy
      let mut okPath := true
      for s in [1:21] do
        let t := s.toFloat / 20.0
        match solveXi c x y (t / 3.0) 0.0 with
        | some (x1, y1) =>
          x := x1
          y := y1
          maxIn := max maxIn (dxi c x y).jn
        | none => okPath := false
      if !okPath then
        st := { st with nFail := st.nFail + 1 }
        if verb ≥ 1 then IO.println s!"  radial path failed"
        continue
      -- loop
      let mut pts : Array LoopPt := #[]
      let mut okLoop := true
      for n in [0:npsi+1] do
        let psi := fTwoPi * n.toFloat / npsi.toFloat
        match solveXi c x y (Float.cos psi / 3.0) (Float.sin psi / 3.0) with
        | some (x1, y1) =>
          x := x1
          y := y1
          pts := pts.push (loopPt c x y psi)
        | none => okLoop := false
      if !okLoop || pts.size != npsi + 1 then
        st := { st with nFail := st.nFail + 1 }
        if verb ≥ 1 then IO.println s!"  loop failed"
        continue
      st := { st with nLoops := st.nLoops + 1, maxJnIn := max st.maxJnIn maxIn }
      let p0 := pts[0]!
      let pN := pts[npsi]!
      let close := (Float.abs (p0.x - pN.x) + Float.abs (p0.y - pN.y)) / (1.0 + Float.abs p0.x +
          p0.y)
      st := { st with maxClose := max st.maxClose close }
      let mut mTc := 1e300
      let mut mTa := 1e300
      let mut mTb := 1e300
      let mut mJn := -1e300
      let mut mRel := 0.0
      let mut turn := 0.0
      let mut nNeg := 0
      let mut nPos := 0
      let mut cusps := 0
      let mut mT3 := 1e300
      let mut mD3 := 1e300
      let mut dT := 0.0
      let mut dD := 0.0
      for n in [0:npsi] do
        let p := pts[n]!
        let j := p.j
        let s := j.tscale
        mTc := min mTc (j.tc / s)
        mTa := min mTa (j.ta / s)
        mTb := min mTb (j.tb / s)
        mJn := max mJn p.jn
        mRel := max mRel ((Float.abs j.f12 + Float.abs j.f22) / Float.abs j.f11)
        let dth0 := wrapPi (pts[n+1]!.th - p.th)
        if Float.abs dth0 > 0.3 then
          -- subdivide the step
          let mut sx := p.x
          let mut sy := p.y
          let mut tprev := p.th
          for s in [1:257] do
            let ps := fTwoPi * (n.toFloat + s.toFloat / 256.0) / npsi.toFloat
            match solveXi c sx sy (Float.cos ps / 3.0) (Float.sin ps / 3.0) with
            | some (x1, y1) =>
              sx := x1
              sy := y1
              let q := loopPt c x1 y1 ps
              let dd := wrapPi (q.th - tprev)
              tprev := q.th
              turn := turn + dd
              if dd < 0.0 then nNeg := nNeg + 1
              if dd > 0.0 then nPos := nPos + 1
            | none => pure ()
        else
          turn := turn + dth0
          if dth0 < 0.0 then nNeg := nNeg + 1
          if dth0 > 0.0 then nPos := nPos + 1
        -- cusps: sign changes of f222; at the wrap the frame changes sign, so compare with -f222(0)
        let nxt := if n + 1 < npsi then pts[n+1]!.j.f222 else -(pts[0]!.j.f222)
        if (j.f222 > 0.0) != (nxt > 0.0) then
          cusps := cusps + 1
          -- bisection in psi
          let mut pa := fTwoPi * n.toFloat / npsi.toFloat
          let mut pb := fTwoPi * (n.toFloat + 1.0) / npsi.toFloat
          let mut fa := j.f222
          let mut cx := p.x
          let mut cy := p.y
          let mut lastJ := j
          let mut lastPsi := pa
          for _ in [0:40] do
            let pm := 0.5 * (pa + pb)
            match solveXi c cx cy (Float.cos pm / 3.0) (Float.sin pm / 3.0) with
            | some (x1, y1) =>
              let q := loopPt c x1 y1 pm
              lastJ := q.j
              lastPsi := pm
              if (q.j.f222 > 0.0) == (fa > 0.0) then
                pa := pm
                fa := q.j.f222
                cx := x1
                cy := y1
              else
                pb := pm
            | none => pure ()
          let jc := lastJ
          let gcn := jc.gc / (3.0 * jc.f122^2 + Float.abs (jc.f11 * jc.f2222))
          let p3 := poly3 c cx cy lastPsi
          let nn := normN c cx cy lastPsi
          st := { st with minGc := min st.minGc gcn, nCusp := st.nCusp + 1,
                          minF2222 := min st.minF2222 (jc.f2222 * Float.abs jc.f11 / (3.0 *
                              jc.f122^2)),
                          nCuspNegQuart := st.nCuspNegQuart + (if jc.f2222 < 0.0 then 1 else 0),
                          minG3 := min st.minG3 p3.cusp,
                          maxDiffG := max st.maxDiffG (Float.abs (p3.cusp - nn.cusp) /
                              (Float.abs p3.cusp + Float.abs nn.cusp)) }
          if verb ≥ 2 then
            IO.println (s!"  cusp psi {fmt lastPsi} at ({fmt cx},{fmt cy}) gc/scale {fmt gcn} " ++
                s!"f2222 {fmt jc.f2222} G3 {fmt p3.cusp} Gn {fmt nn.cusp}")
        if n % 8 == 0 then
          let psi := fTwoPi * n.toFloat / npsi.toFloat
          let p3 := poly3 c p.x p.y psi
          let nn := normN c p.x p.y psi
          mT3 := min mT3 p3.turn
          mD3 := min mD3 p3.delta
          dT := max dT (Float.abs (p3.turn - nn.turn) / (Float.abs p3.turn + Float.abs nn.turn))
          dD := max dD (Float.abs (p3.delta - nn.delta) / (Float.abs p3.delta + Float.abs nn.delta))
      let turnOK := (nNeg == 0 || nPos == 0) && Float.abs (Float.abs turn - fPi) < 0.05
      let ch := min cusps 9
      st := { st with minTc := min st.minTc mTc, minTa := min st.minTa mTa,
                      minTb := min st.minTb mTb,
                      maxJn := max st.maxJn mJn, maxRel := max st.maxRel mRel,
                      cuspHist := st.cuspHist.set! ch (st.cuspHist[ch]! + 1),
                      turnBad := st.turnBad + (if turnOK then 0 else 1),
                      minT3 := min st.minT3 mT3, minD3 := min st.minD3 mD3,
                      maxDiffT := max st.maxDiffT dT, maxDiffD := max st.maxDiffD dD }
      if verb ≥ 1 then
        IO.println (s!"  zero ({fmt zx},{fmt zy}) close {fmt close} Tc {fmt mTc} Ta {fmt mTa} " ++
            (s!"Tb {fmt mTb} maxJ {fmt mJn} maxJin {fmt maxIn} turn {fmt turn} (neg {nNeg} pos " ++
            (s!"{nPos}) cusps {cusps} relerr {fmt mRel} T3min {fmt mT3} D3min {fmt mD3} dT " ++
            s!"{fmt dT} dD {fmt dD}")))
  IO.println (s!"M {M} mode {mode} seed {seed}: configs {st.nCfg}, zeros-of-Xi histogram " ++
      s!"(0,1,2,3,4+) {st.nZero}, loops traced {st.nLoops}, failed {st.nFail}")
  IO.println (s!"  loop closure max {fmt st.maxClose}; fold residual max (|f12|+|f22|)/|f11| " ++
      s!"{fmt st.maxRel}")
  IO.println (s!"  min over loops of Tc/scale {fmt st.minTc}, Ta/scale {fmt st.minTa}, Tb/scale " ++
      s!"{fmt st.minTb}")
  IO.println (s!"  max over loops of J(DXi) {fmt st.maxJn}; max on radial paths " ++
      s!"{fmt st.maxJnIn}   (J = 2 det/|D|^2, negative = orientation reversing)")
  IO.println s!"  kernel turning in the u-chart not (monotone, total pi): {st.turnBad} loops"
  IO.println (s!"  cusp histogram (0..9+) {st.cuspHist}; cusps refined {st.nCusp}; min gc/scale " ++
      (s!"{fmt st.minGc}; cusps with f2222 < 0: {st.nCuspNegQuart}; min f2222|f11|/(3 f122^2) " ++
      s!"{fmt st.minF2222}"))
  IO.println (s!"  three-atom polynomials on the N-atom law: min T3 {fmt st.minT3}, min Delta3 " ++
      s!"{fmt st.minD3}, min G3 (cusps) {fmt st.minG3}")
  IO.println (s!"  relative difference three-atom vs N-atom: T {fmt st.maxDiffT}, Delta " ++
      s!"{fmt st.maxDiffD}, G (cusps) {fmt st.maxDiffG}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Fold

open Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.Fold in
/-- Entry point: `Fold.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
