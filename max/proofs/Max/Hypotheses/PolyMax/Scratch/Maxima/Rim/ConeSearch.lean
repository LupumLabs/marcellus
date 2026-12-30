/-! # Hill-climbing in the disc model (Lean `Float`, evidence only)

`conesearch MODE NATOMS NRESTART NITER SEED RM GAUGE` (defaults 0 3 20 2000 1 1000 100): NRESTART
random starts, each climbed NITER steps (seed SEED), over NATOMS positive atoms in the disc model
with the atoms at radius at most RMAX = 1 - RM / 10⁶. Objective by MODE: 0 the least turning
polynomial over the three slots, 3 the level slot T_c only, 4 the slot of z1 only (fold cone); 1 the
cusp polynomial G / scale (cusp cone); 2 (|A| - |B|) / (|A| + |B|) (det DXi, closed lobe); 5 T_c
plus GAUGE / 100 times the gauge term; 7 (gc - T_c) / (|gc| + T_c) at cusps. Prints the histogram of
the final values, the minimum and its configuration, also as physical charges.

Claims backed (see `README.md`): R-turns (B3 found by `conesearch 5 3 30 4000 23` in the source's
`conesearch2`, the searches with two and three atoms), F-m2 (no failure with two atoms), C-cusp
(mode 7), Delta_N and G_N (modes 2 and 1). Written by the prover of `max.NIYItRdl` (fifteenth
session, round two), built by its `build.sh` from the parts `Base.lean`, `ConeLib.lean`,
`ConeSearch3.lean` (the program `ConeSearch3B.lean` of the source, binary `conesearch3`), inlined in
that order. It is the final version of `conesearch` and `conesearch2`: mode 5 and the arguments RM,
GAUGE came with `conesearch2`, mode 7 with `conesearch3`, and the first version read RMAX * 1000 as
its sixth argument (only its default, RMAX = 0.999, the default here too, is used by the commands of
the report). Since `conesearch2` each run also prints the boundary masses and the gauge term.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree: `lake env lean -c
$TMPDIR/conesearch.c Max/Hypotheses/PolyMax/Scratch/Maxima/Rim/ConeSearch.lean` and `leanc -O2
$TMPDIR/conesearch.c -o $TMPDIR/conesearch` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.ConeSearch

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
-- ConeLib: the conformal disc model of a point x of H+ for a one-sided configuration.
-- Unit disc; three negative atoms z0 (level), z1 (site b), z2 (site a) on the unit circle,
--   counterclockwise;
-- positive atoms zeta_k in the open disc with masses m_k = q_k / r_k.  e1, e2, e3 = elementary
--   symmetric
-- functions of (z0, z1, z2).  For a unit positive atom at zeta, balanced by the three negative
--   atoms
-- (zero mass, zero first moment), the moments about the centre of the disc are
--   S2 = zeta^2 - e1 zeta + e2 - e3 conj zeta,            N2 = -(1 - |zeta|^2) = -w
--   S3 = (zeta + e1) S2 - e3 w,                           S21 = -w zeta
--   S4 = (zeta^2 + e1 zeta + e1^2 - e2) S2 - e3 w (zeta + e1),   S31 = S2 - w zeta^2,   S22 = -w (1
--   + |zeta|^2).

structure Cx where
  re : Float
  im : Float
  deriving Inhabited

namespace Cx
@[inline] def add (a b : Cx) : Cx := ⟨a.re + b.re, a.im + b.im⟩
@[inline] def sub (a b : Cx) : Cx := ⟨a.re - b.re, a.im - b.im⟩
@[inline] def mul (a b : Cx) : Cx := ⟨a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re⟩
@[inline] def conj (a : Cx) : Cx := ⟨a.re, -a.im⟩
@[inline] def smul (r : Float) (a : Cx) : Cx := ⟨r*a.re, r*a.im⟩
@[inline] def abs2 (a : Cx) : Float := a.re*a.re + a.im*a.im
@[inline] def abs (a : Cx) : Float := Float.sqrt (a.re*a.re + a.im*a.im)
@[inline] def expi (t : Float) : Cx := ⟨Float.cos t, Float.sin t⟩
@[inline] def inv (a : Cx) : Cx := let n := a.abs2; ⟨a.re / n, -a.im / n⟩
def zero : Cx := ⟨0.0, 0.0⟩
end Cx

instance : Add Cx := ⟨Cx.add⟩
instance : Sub Cx := ⟨Cx.sub⟩
instance : Mul Cx := ⟨Cx.mul⟩

structure Geo where
  z0 : Cx
  z1 : Cx
  z2 : Cx
  e1 : Cx
  e2 : Cx
  e3 : Cx
  deriving Inhabited

def mkGeo (t0 t1 t2 : Float) : Geo :=
  let z0 := Cx.expi t0
  let z1 := Cx.expi t1
  let z2 := Cx.expi t2
  let e1 := z0 + z1 + z2
  let e3 := z0 * z1 * z2
  { z0, z1, z2, e1, e2 := e3 * e1.conj, e3 }

-- moments of a positive measure (atoms zs with masses ms) balanced by the three boundary atoms
structure Mom where
  q : Cx        -- nu(zeta^2)
  om : Float    -- rho(w) = -N
  c3 : Cx       -- nu(zeta^3)
  c21 : Cx      -- nu(|zeta|^2 zeta)
  c4 : Cx       -- nu(zeta^4)
  c31 : Cx      -- nu(|zeta|^2 zeta^2)
  c22 : Float   -- nu(|zeta|^4)
  deriving Inhabited

@[inline] def symS2 (g : Geo) (z : Cx) : Cx := z*z - g.e1*z + g.e2 - g.e3 * z.conj

def moments (g : Geo) (zs : Array Cx) (ms : Array Float) : Mom := Id.run do
  let mut q := Cx.zero
  let mut om := 0.0
  let mut c3 := Cx.zero
  let mut c21 := Cx.zero
  let mut c4 := Cx.zero
  let mut c31 := Cx.zero
  let mut c22 := 0.0
  for k in [0:zs.size] do
    let z := zs[k]!
    let m := ms[k]!
    let w := 1.0 - z.abs2
    let s2 := symS2 g z
    let s3 := (z + g.e1) * s2 - Cx.smul w g.e3
    let s4 := (z*z + g.e1*z + g.e1*g.e1 - g.e2) * s2 - Cx.smul w (g.e3 * (z + g.e1))
    q := q + Cx.smul m s2
    om := om + m * w
    c3 := c3 + Cx.smul m s3
    c21 := c21 - Cx.smul (m * w) z
    c4 := c4 + Cx.smul m s4
    c31 := c31 + Cx.smul m (s2 - Cx.smul w (z*z))
    c22 := c22 - m * w * (1.0 + z.abs2)
  return { q, om, c3, c21, c4, c31, c22 }

-- quantities in the frame rotated so that nu(zeta^2) is real negative (kernel = imaginary direction
--   of d)
structure Fold where
  tau : Float     -- |Q| / om  (= 1/3 on the fold)
  n : Float       -- N = -om
  l1 : Float
  l2 : Float
  l3c : Float     -- l3 for the virtual slot o = 0 (centre); l3^o = l3c + N Im(o^)
  i0 : Float      -- Im of the rotated z0, z1, z2
  i1 : Float
  i2 : Float
  f122 : Float    -- about the centre
  f2222 : Float
  aA : Float      -- |A|, |B| for the derivative of Q/N (level slot z0)
  aB : Float
  rot : Cx        -- e^{i phi}
  deriving Inhabited

def foldData (g : Geo) (mo : Mom) : Fold := Id.run do
  let aq := mo.q.abs
  let n := -mo.om
  -- e^{2 i phi} = -conj(Q)/|Q| ; take phi = half the argument
  let ang := Float.atan2 (mo.q.im) (-mo.q.re)   -- arg(-conj Q) = atan2(Im Q, -Re Q)
  let rot := Cx.expi (0.5 * ang)
  let r2 := rot * rot
  let r3 := r2 * rot
  let r4 := r2 * r2
  let c3 := r3 * mo.c3
  let c21 := rot * mo.c21
  let c4 := r4 * mo.c4
  let c31 := r2 * mo.c31
  let e1 := rot * g.e1
  let e3 := r3 * g.e3
  let z0 := rot * g.z0
  let z1 := rot * g.z1
  let z2 := rot * g.z2
  let l1 := 3.75 * c3.re - 0.75 * c21.re - 1.5 * n * (e1.re + e3.re)
  let l2 := 2.25 * c21.im - 3.75 * c3.im
  let l3c := 3.75 * c3.im + 0.75 * c21.im - 3.0 * n * (e1.im + e3.im)
  let f122 := 3.75 * c3.re - 0.75 * c21.re
  let f2222 := 3.0 * (4.375 * c4.re - 2.5 * c31.re + 1.125 * mo.c22)
  let tau := aq / mo.om
  -- A = -(5/2) C3 + (3/2) tau C21 + N [2 tau z0 + (3/2) tau e1 + (1/2) e3]
  let A := Cx.smul (-2.5) c3 + Cx.smul (1.5 * tau) c21
            + Cx.smul n (Cx.smul (2.0 * tau) z0 + Cx.smul (1.5 * tau) e1 + Cx.smul 0.5 e3)
  -- B = -(1/2) C21 + (3/2) tau conj(C21) + N [-2 tau conj z0 + (1/2) e1 + (3/2) tau e3]
  let B := Cx.smul (-0.5) c21 + Cx.smul (1.5 * tau) c21.conj
            + Cx.smul n (Cx.smul (-2.0 * tau) z0.conj + Cx.smul 0.5 e1 + Cx.smul (1.5 * tau) e3)
  return { tau, n, l1, l2, l3c, i0 := z0.im, i1 := z1.im, i2 := z2.im, f122, f2222, aA := A.abs,
           aB := B.abs, rot }

-- turning polynomial for the slot with rotated imaginary part io
def Fold.t (f : Fold) (io : Float) : Float := f.l1^2 - f.l2 * (f.l3c + f.n * io)
def Fold.tscale (f : Fold) : Float := f.l1^2 + Float.abs (f.l2 * f.l3c) + Float.abs (f.l2 * f.n)
-- cusp polynomial (positive iff sharp), meaningful where l2 = 0
def Fold.g (f : Fold) : Float := 3.0 * f.f122^2 - f.n * f.f2222
def Fold.gscale (f : Fold) : Float := 3.0 * f.f122^2 + Float.abs (f.n * f.f2222)

-- masses (t0, t1, t2) of the boundary atoms: t0 + t1 + t2 = rho(1), t0 z0 + t1 z1 + t2 z2 =
--   rho(zeta)
def bary (g : Geo) (zs : Array Cx) (ms : Array Float) : Float × Float × Float := Id.run do
  let mut M := 0.0
  let mut C := Cx.zero
  for k in [0:zs.size] do
    M := M + ms[k]!
    C := C + Cx.smul ms[k]! zs[k]!
  let E := C - Cx.smul M g.z0
  let u := g.z1 - g.z0
  let v := g.z2 - g.z0
  let cr := u.re*v.im - u.im*v.re
  let t1 := (E.re*v.im - E.im*v.re) / cr
  let t2 := (u.re*E.im - u.im*E.re) / cr
  return (M - t1 - t2, t1, t2)

-- the gauge term X of the turning polynomial of (alpha^p, beta^p):  T_p = T_level + (1 - p) X
-- (site a is the boundary atom z2, site b is z1)
def gaugeX (g : Geo) (f : Fold) (t1 t2 : Float) : Float :=
  let ya := f.i2 - f.i0
  let yb := f.i1 - f.i0
  let u := g.z2 - g.z0
  let v := g.z1 - g.z0
  let D := u.re*v.im - u.im*v.re
  f.n * f.n * f.l2 * ya * yb * (t2*ya + t1*yb) / (t1 * t2 * D * D)
-- ConeSearch: random search with hill-climbing in the disc model.
-- mode 0 (T): n atoms on the fold cone (last mass solved from |Q| = om/3); objective min over the
--   three slots
--             of T_o / scale  (negative value = the hypothesis `turns` fails in that slot)
-- mode 1 (G): n atoms on the cusp cone (fold and l2 = 0); objective G / scale (negative = cusp not
--   sharp)
-- mode 2 (D): n atoms, tau = |Q|/om <= 1/3 (closed lobe); objective (|A| - |B|)/(|A| + |B|)
--             (nonpositive = Xi is not an orientation-reversing local diffeomorphism there)
-- mode 3 (T, level slot only), mode 4 (T, slot of z1 only)
-- usage: conesearch MODE NATOMS NRESTART NITER SEED [RMAX*1000]
def solveFold2 (q0 : Cx) (om0 : Float) (s : Cx) (w : Float) : Array Float := Id.run do
  let a := 9.0 * s.abs2 - w*w
  let b := 18.0 * (q0.re*s.re + q0.im*s.im) - 2.0 * om0 * w
  let c := 9.0 * q0.abs2 - om0*om0
  let disc := b*b - 4.0*a*c
  let mut out : Array Float := #[]
  if disc < 0.0 then return out
  let r1 := (-b + Float.sqrt disc) / (2.0*a)
  let r2 := (-b - Float.sqrt disc) / (2.0*a)
  if r1 > 0.0 && !(r1.isNaN || r1.isInf) then out := out.push r1
  if r2 > 0.0 && !(r2.isNaN || r2.isInf) then out := out.push r2
  return out

structure Pt where
  geo : Geo
  zs : Array Cx
  ms : Array Float
  fd : Fold
  val : Float
  deriving Inhabited

-- params: [t0, d1, d2, (r_k, phi_k) for k < n, logm_k for 1 <= k < n-1 (modes 0,3,4) ...]
def decodeGeo (p : Array Float) : Option Geo :=
  let d1 := p[1]!
  let d2 := p[2]!
  if d1 < 0.02 || d2 < d1 + 0.02 || d2 > 6.2631853 then none else some (mkGeo p[0]! (p[0]! +
      d1) (p[0]! + d2))

def decodeAtoms (p : Array Float) (n : Nat) (rmax : Float) : Option (Array Cx) := Id.run do
  let mut zs : Array Cx := #[]
  for k in [0:n] do
    let r := p[3 + 2*k]!
    if r < 0.0 || r > rmax then return none
    zs := zs.push ⟨r * Float.cos p[4 + 2*k]!, r * Float.sin p[4 + 2*k]!⟩
  return some zs

def evalT (p : Array Float) (n mode : Nat) (rmax : Float) (sg : Float) : Option Pt := Id.run do
  let some geo := decodeGeo p | return none
  let some zs := decodeAtoms p n rmax | return none
  let mut ms : Array Float := #[1.0]
  for k in [1:n-1] do
    let lm := p[3 + 2*n + k - 1]!
    if lm < -12.0 || lm > 12.0 then return none
    ms := ms.push (Float.exp lm)
  let mo0 := moments geo (zs.extract 0 (n-1)) ms
  let zl := zs[n-1]!
  let roots := solveFold2 mo0.q mo0.om (symS2 geo zl) (1.0 - zl.abs2)
  let mut best : Option Pt := none
  for ml in roots do
    let ms' := ms.push ml
    let fd := foldData geo (moments geo zs ms')
    let s := fd.tscale
    let v0 := fd.t fd.i0 / s
    let v1 := fd.t fd.i1 / s
    let v2 := fd.t fd.i2 / s
    let (_, t1, t2) := bary geo zs ms'
    if mode == 5 && !(t1 > 0.0 && t2 > 0.0) then continue
    let X := sg * gaugeX geo fd t1 t2
    let v := if mode == 5 then (fd.t fd.i0 + X) / (s + 2.0 * Float.abs X)
             else if mode == 3 then v0 else if mode == 4 then v1 else min v0 (min v1 v2)
    if v.isNaN then continue
    match best with
    | none => best := some { geo, zs, ms := ms', fd, val := v }
    | some b => if v < b.val then best := some { geo, zs, ms := ms', fd, val := v }
  return best

-- cusp cone: masses 1, exp(p..) for k = 1..n-3, mu (scanned) for k = n-2, solved for k = n-1
def evalG (p : Array Float) (n : Nat) (rmax : Float) (cv : Bool) : Option Pt := Id.run do
  let some geo := decodeGeo p | return none
  let some zs := decodeAtoms p n rmax | return none
  let mut ms : Array Float := #[1.0]
  for k in [1:n-2] do
    let lm := p[3 + 2*n + k - 1]!
    if lm < -12.0 || lm > 12.0 then return none
    ms := ms.push (Float.exp lm)
  let zl := zs[n-1]!
  let sl := symS2 geo zl
  let wl := 1.0 - zl.abs2
  -- l2 as a function of mu (and the choice of root)
  let f := fun (lmu : Float) (which : Nat) => Id.run do
    let ms1 := ms.push (Float.exp lmu)
    let mo0 := moments geo (zs.extract 0 (n-1)) ms1
    let roots := solveFold2 mo0.q mo0.om sl wl
    if which < roots.size then
      let ms2 := ms1.push roots[which]!
      let fd := foldData geo (moments geo zs ms2)
      -- orient the frame so that l1 >= 0 (the two frames differ by the sign of l1 and l2)
      let sgn := if fd.l1 >= 0.0 then 1.0 else -1.0
      return some (sgn * fd.l2 / Float.sqrt fd.tscale, ms2, fd)
    else return (none : Option (Float × Array Float × Fold))
  let mut best : Option Pt := none
  for which in [0:2] do
    let nscan := 48
    let mut prev : Option (Float × Float) := none
    for i in [0:nscan+1] do
      let lmu := -9.0 + 18.0 * i.toFloat / nscan.toFloat
      match f lmu which with
      | none => prev := none
      | some (v, _, _) =>
        match prev with
        | some (lp, vp) =>
          if (vp > 0.0) != (v > 0.0) then
            -- bisection
            let mut a := lp
            let mut b := lmu
            let mut fa := vp
            let mut okb := true
            for _ in [0:50] do
              let mid := 0.5 * (a + b)
              match f mid which with
              | none => okb := false
              | some (vm, _, _) =>
                if (vm > 0.0) == (fa > 0.0) then
                  a := mid
                  fa := vm
                else b := mid
            if okb then
              match f (0.5 * (a + b)) which with
              | some (vz, ms2, fd) =>
                -- accept only genuine zeros (not sign jumps)
                if Float.abs vz < 1e-6 then
                  let val := if cv then (fd.g - fd.l1^2) / (Float.abs fd.g + fd.l1^2) else fd.g /
                      fd.gscale
                  if !val.isNaN then
                    match best with
                    | none => best := some { geo, zs, ms := ms2, fd, val }
                    | some bb => if val < bb.val then best := some { geo, zs, ms := ms2, fd, val }
              | none => pure ()
        | none => pure ()
        prev := some (lmu, v)
  return best

def evalD (p : Array Float) (n : Nat) (rmax : Float) : Option Pt := Id.run do
  let some geo := decodeGeo p | return none
  let some zs := decodeAtoms p n rmax | return none
  let mut ms : Array Float := #[1.0]
  for k in [1:n] do
    let lm := p[3 + 2*n + k - 1]!
    if lm < -12.0 || lm > 12.0 then return none
    ms := ms.push (Float.exp lm)
  let fd := foldData geo (moments geo zs ms)
  if fd.tau > 1.0/3.0 then return none
  let val := (fd.aA - fd.aB) / (fd.aA + fd.aB)
  if val.isNaN then return none
  return some { geo, zs, ms, fd, val }

def evalAny (sg : Float) (mode : Nat) (p : Array Float) (n : Nat) (rmax : Float) : Option Pt :=
  if mode == 1 then evalG p n rmax false else if mode == 7 then evalG p n rmax true
    else if mode == 2 then evalD p n rmax else evalT p n mode rmax sg

def randParams (g : Rng) (n : Nat) (rmax : Float) : Array Float × Rng := Id.run do
  let mut g := g
  let mut p : Array Float := #[]
  let nx := fun (g : Rng) => g.next
  let (a, g1) := nx g
  let (b, g2) := nx g1
  let (c, g3) := nx g2
  g := g3
  let d1 := 0.05 + 5.0 * b
  let d2 := d1 + 0.05 + (6.2 - d1 - 0.05) * c
  p := #[fTwoPi * a, d1, d2]
  for _ in [0:n] do
    let (r, g4) := nx g
    let (ph, g5) := nx g4
    g := g5
    p := p.push (rmax * Float.sqrt r)
    p := p.push (fTwoPi * ph)
  for _ in [0:n] do
    let (lm, g6) := nx g
    g := g6
    p := p.push (6.0 * lm - 3.0)
  return (p, g)

def showPt (b : Pt) : IO Unit := do
  let geo := b.geo
  let ang := fun (z : Cx) => Float.atan2 z.im z.re
  IO.println (s!"  boundary atoms (angles): level {fmt (ang geo.z0)}, b {fmt (ang geo.z1)}, a " ++
      s!"{fmt (ang geo.z2)}")
  for k in [0:b.zs.size] do
    IO.println (s!"  atom {k}: zeta = ({fmt b.zs[k]!.re},{fmt b.zs[k]!.im}) |zeta| = " ++
        s!"{fmt b.zs[k]!.abs} mass {fmt b.ms[k]!}")
  let fd := b.fd
  let s := fd.tscale
  IO.println (s!"  tau {fmt fd.tau}  T/scale: level {fmt (fd.t fd.i0 / s)}, b " ++
      (s!"{fmt (fd.t fd.i1 / s)}, a {fmt (fd.t fd.i2 / s)};  l1 {fmt fd.l1} l2 {fmt fd.l2} l3c " ++
      s!"{fmt fd.l3c} N {fmt fd.n}"))
  let (t0, t1, t2) := bary geo b.zs b.ms
  let Xg := gaugeX geo fd t1 t2
  IO.println (s!"  boundary masses level {fmt t0}, b {fmt t1}, a {fmt t2};  gauge term X/scale " ++
      s!"{fmt (Xg / s)};  (T_level + X)/scale {fmt ((fd.t fd.i0 + Xg) / s)}")
  IO.println (s!"  G/scale {fmt (fd.g / fd.gscale)} (f122 {fmt fd.f122}, f2222 {fmt fd.f2222}); " ++
      s!" |A| {fmt fd.aA} |B| {fmt fd.aB}")
  -- physical configuration (a = -1, b = 1)
  let d1 := Float.atan2 (geo.z1 * geo.z0.conj).im (geo.z1 * geo.z0.conj).re
  let d1 := if d1 < 0.0 then d1 + fTwoPi else d1
  let d2 := Float.atan2 (geo.z2 * geo.z0.conj).im (geo.z2 * geo.z0.conj).re
  let d2 := if d2 < 0.0 then d2 + fTwoPi else d2
  let wb := 0.5 * d1
  let wa := 0.5 * d2
  let y := 2.0 / (Float.cos wb / Float.sin wb - Float.cos wa / Float.sin wa)
  let xi := 1.0 - y * Float.cos wb / Float.sin wb
  let x : Cx := ⟨xi, y⟩
  let v : Cx := (⟨0.0, -1.0⟩ : Cx) * geo.z0
  let iv : Cx := (⟨0.0, 1.0⟩ : Cx) * v
  let mut line := s!"  physical: x = ({fmt xi},{fmt y}); positives (x y q):"
  for k in [0:b.zs.size] do
    let p := (b.zs[k]! * x - iv * x.conj) * (b.zs[k]! - iv).inv
    line := line ++ s!" {fmt p.re} {fmt p.im} {fmt (b.ms[k]! * (x - p).abs)}"
  IO.println line

def run (args : List String) : IO Unit := do
  let argN : Nat → Nat → Nat := fun i d => ((args.drop i).head?.bind String.toNat?).getD d
  let mode : Nat := argN 0 0
  let n : Nat := argN 1 3
  let nrest : Nat := argN 2 20
  let niter : Nat := argN 3 2000
  let seed : Nat := argN 4 1
  let rmax : Float := 1.0 - (argN 5 1000).toFloat / 1000000.0
  let sg : Float := (argN 6 100).toFloat / 100.0
  let mut g := Rng.mk' seed
  let mut best : Option Pt := none
  let mut nfeas := 0
  -- final values per restart: < -0.5, < -0.1, < -0.01, < 0, < 0.01, < 0.1, < 0.5, rest
  let mut hist : Array Nat := Array.replicate 8 0
  for _ in [0:nrest] do
    -- random feasible start
    let mut cur : Option (Array Float × Pt) := none
    for _ in [0:400] do
      let (p, g1) := randParams g n rmax
      g := g1
      match evalAny sg mode p n rmax with
      | some pt =>
        match cur with
        | none => cur := some (p, pt)
        | some (_, c) => if pt.val < c.val then cur := some (p, pt)
      | none => pure ()
    match cur with
    | none => pure ()
    | some (p0, pt0) =>
      nfeas := nfeas + 1
      let mut p := p0
      let mut pt := pt0
      for it in [0:niter] do
        let (a, g1) := g.next
        let (b, g2) := g1.next
        g := g2
        let sig := Float.exp (-(1.0 + 7.0 * a))
        let idx := (b * p.size.toFloat).toUInt64.toNat % p.size
        -- perturb one coordinate, or all of them every fourth step
        let mut q := p
        if it % 4 == 0 then
          for i in [0:p.size] do
            let (c, g3) := g.next
            g := g3
            q := q.set! i (p[i]! + sig * (2.0 * c - 1.0))
        else
          let (c, g3) := g.next
          g := g3
          q := q.set! idx (p[idx]! + sig * (2.0 * c - 1.0))
        match evalAny sg mode q n rmax with
        | some pt' =>
          if pt'.val < pt.val then
            p := q
            pt := pt'
        | none => pure ()
      let v := pt.val
      let bin :=
          if v < -0.5 then 0 else if v < -0.1 then 1 else if v < -0.01 then 2 else if v < 0.0 then 3
                 else if v < 0.01 then 4 else if v < 0.1 then 5 else if v < 0.5 then 6 else 7
      hist := hist.set! bin (hist[bin]! + 1)
      match best with
      | none => best := some pt
      | some bb => if pt.val < bb.val then best := some pt
  IO.println (s!"mode {mode} atoms {n} restarts {nrest} (feasible {nfeas}) iterations {niter} " ++
      s!"seed {seed} rmax {fmt rmax}")
  IO.println (s!"  final values per restart (< -0.5, < -0.1, < -0.01, < 0, < 0.01, < 0.1, < " ++
      s!"0.5, rest): {hist}")
  match best with
  | none => IO.println "  no feasible point"
  | some b =>
    IO.println s!"  minimum found: {fmt b.val}"
    showPt b

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.ConeSearch

open Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.ConeSearch in
/-- Entry point: `ConeSearch.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
