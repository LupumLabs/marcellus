/-! # The two-dimensional dual of (S1) for a prescribed pair of points (Lean `Float`)

Evidence only. Sites `a = (-1, 0)`, `b = (1, 0)`. Fix two points `x1`, `x2` off the line ab. A
function `phi` has the jet
  J(phi) = (grad phi(x1), grad phi(x2), Hess phi(x1), Hess phi(x2))  in R^10
(Hessians as `(hxx, hxy, hyy)`). A linear form `L` on R^10 that proves that no configuration has
nondegenerate maxima at both `x1` and `x2` (claim D1 of `reports/Apart.txt`) must vanish on the
jets of the eight corner functions `1/r_a, 1/r_b, x, y` and the four dipoles at `a` and `b`
(claim D2), so it lies in their annihilator, which has dimension 2 for a general pair: the forms
`L(w) = cos(w) L1 + sin(w) L2`, `L1, L2` an orthonormal basis computed here. `L(w)` is a
certificate when

* `Psi_w(p) = L(w)(J(1/|x - p|)) > 0` for every positive point charge `p`. The program takes the
  directions of the classes `(L1(J), L2(J))` of the charges on log-polar rings about `x1`, `x2`,
  `a`, `b` (radii from 1e-3 times the least distance between these four points up to 30), on
  layers next to the line ab and next to the four lines through a point `x_i` and a site, and
  on far rings; the two ends of the arc they fill are refined by a pattern search on the
  position of the charge (six candidates per end);
* five tests at the limits of the charges hold, each of them an arc of `w` computed without
  sampling (golden section and bisection): the matrices `M1(w)`, `M2(w)` of `L(w)` on the two
  Hessians lie in the cone `C* = {0 <= lmax <= 2 lmin}` (charges next to `x1`, `x2`); the
  Hessians of `Psi_w` at `a` and at `b` are positive semidefinite (charges next to a site, where
  `Psi_w` has a double zero); the matrix `K(w) = sum_i sym(mu_i x_i^T) + M_i` lies in `C*`
  (charges far away).

`sep` is the length of the arc of the `w` that pass all the tests: positive when the program
finds a certificate, negative when it finds none. `overlap` is the length of the arc of the five
limit tests alone, an upper bound of `sep` that involves no sampling.

Commands (NRING = rings per factor 3e4 of radius, default 40):

* `dual pair x1 y1 x2 y2 [NRING] [NZ]`: one pair: `sep`, the three arcs, the binding charges.
  With NZ > 0 positive charges off the plane are added (a control outside the problem).
* `dual ends x1 y1 x2 y2 [NRING]`: the two extreme certificates (`mu`, `M1`, `M2`) and what
  binds them.
* `dual check x1 y1 x2 y2 [NRING] [NSAMP] [SEED]`: an independent test of the middle
  certificate: residuals on the corner jets, the matrices `M1`, `M2`, the least value of
  `Psi(p)/|class of p|` over NSAMP random charges, the double zeros at `a`, `b` and the decay.
* `dual scan NPAIR SEED [YMIN] [NRING] [NZ] [SAME]`: random pairs (abscissae in [-3, 3], heights
  in [YMIN, 3]), one point on each side, or both in H+ if SAME = 1: the number with `sep < 0`,
  quantiles of `sep`, the pairs with the least `sep`.
* `dual near NPAIR SEED RHO [NRING] [SITE]`: random pairs at distance RHO times [0.3, 3] from the
  site `b` (SITE = 1, default) or `a` (SITE = 0), one point on each side.
* `dual corner NPAIR SEED RHO [NRING] [SITE]`: `x1` random in the box, `x2` at distance RHO times
  [0.3, 3] from the site, on the other side.
* `dual blow x1 y1 x2 y2 [NRING] [SITE]`: the pairs `c + rho (x_i - c)`, `c` the site, for
  `rho = 1, 0.3, 0.1, ..., 1e-4`: `sep` along a blow-up at the site.
* `dual tend x1 y1 x2 y2 [NRING] [SITE]`: the same with `x1` fixed: only `x2` tends to the site.
* `dual fan x1 y1 RHO N [NRING] [SITE]`: `x2` on the circle of radius RHO about the site, in N
  directions on both sides of the line ab.
* `dual cscan NPAIR SEED [YMIN]`, `dual cnear NPAIR SEED RHO [SITE]`: the overlap alone, for
  random pairs and for `x2` near a site.
* `dual grid N YMIN YMAX [NRING]`: pairs on a grid, N values per coordinate.
* `dual descend NSTEP SEED x1 y1 x2 y2 [NRING]`: random descent of `sep` over the pair.
* `dual line x1 y1 x2 y2 px py dx dy N`: the direction of the charges `(px, py) + k (dx, dy)`.

Claims backed: F2 to F6 of `reports/Apart.txt`; commands and records in `README.md`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Dual

@[noinline] def c0 : Float := 0.0
@[noinline] def c1 : Float := 1.0
@[noinline] def c2 : Float := 2.0
@[noinline] def c3 : Float := 3.0
@[noinline] def c15 : Float := 15.0
@[noinline] def cH : Float := 0.5
@[noinline] def cTiny : Float := 1e-300
@[noinline] def cBad : Float := -1e9
@[noinline] def cPi : Float := 3.141592653589793
@[noinline] def cTwoPi : Float := 6.283185307179586

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

/-- gradient and Hessian `#[gx, gy, hxx, hxy, hyy]` of `1/R` at `X = (u, v)` -/
def jetInv (u v : Float) : Array Float :=
  let r2 := u*u + v*v
  let r := Float.sqrt r2
  let r3 := r2*r
  let r5 := r3*r2
  #[-u/r3, -v/r3, (c3*u*u - r2)/r5, c3*u*v/r5, (c3*v*v - r2)/r5]

/-- the same for a charge at height `z` off the plane: `1/sqrt(u^2 + v^2 + z^2)` -/
def jetInvZ (u v z : Float) : Array Float :=
  let r2 := u*u + v*v + z*z
  let r := Float.sqrt r2
  let r3 := r2*r
  let r5 := r3*r2
  #[-u/r3, -v/r3, (c3*u*u - r2)/r5, c3*u*v/r5, (c3*v*v - r2)/r5]

/-- gradient and Hessian of the dipole `(d.X)/R^3` at `X = (u, v)`, `d = (p, q)` -/
def jetDip (p q u v : Float) : Array Float :=
  let r2 := u*u + v*v
  let r := Float.sqrt r2
  let r3 := r2*r
  let r5 := r3*r2
  let r7 := r5*r2
  let dx := p*u + q*v
  #[p/r3 - c3*dx*u/r5, q/r3 - c3*dx*v/r5,
    -(c3*c2*p*u)/r5 - c3*dx/r5 + c15*dx*u*u/r7,
    -(c3*(p*v + q*u))/r5 + c15*dx*u*v/r7,
    -(c3*c2*q*v)/r5 - c3*dx/r5 + c15*dx*v*v/r7]

/-- the five-jets at `X = (u, v)` of the three second derivatives `d_xx, d_xy, d_yy` of `1/R`:
third and fourth derivatives of `1/R` -/
def jetQuad (u v : Float) : Array (Array Float) :=
  let r2 := u*u + v*v
  let r := Float.sqrt r2
  let r5 := r2*r2*r
  let r7 := r5*r2
  let r9 := r7*r2
  let txxx := -(c15*u*u*u)/r7 + 9.0*u/r5
  let txxy := -(c15*u*u*v)/r7 + c3*v/r5
  let txyy := -(c15*u*v*v)/r7 + c3*u/r5
  let tyyy := -(c15*v*v*v)/r7 + 9.0*v/r5
  let fxxxx := 105.0*u*u*u*u/r9 - 90.0*u*u/r7 + 9.0/r5
  let fxxxy := 105.0*u*u*u*v/r9 - 45.0*u*v/r7
  let fxxyy := 105.0*u*u*v*v/r9 - 12.0/r5
  let fxyyy := 105.0*u*v*v*v/r9 - 45.0*u*v/r7
  let fyyyy := 105.0*v*v*v*v/r9 - 90.0*v*v/r7 + 9.0/r5
  #[#[txxx, txxy, fxxxx, fxxxy, fxxyy], #[txxy, txyy, fxxxy, fxxyy, fxyyy],
    #[txyy, tyyy, fxxyy, fxyyy, fyyyy]]

/-- the jet in R^10 from the two five-jets -/
def jet10 (j1 j2 : Array Float) : Array Float :=
  #[j1[0]!, j1[1]!, j2[0]!, j2[1]!, j1[2]!, j1[3]!, j1[4]!, j2[2]!, j2[3]!, j2[4]!]

def cornerJets (x y : Float) : Array (Array Float) :=
  #[jetInv (x + c1) y, jetInv (x - c1) y,
    #[c1, c0, c0, c0, c0], #[c0, c1, c0, c0, c0],
    jetDip c1 c0 (x + c1) y, jetDip c0 c1 (x + c1) y,
    jetDip c1 c0 (x - c1) y, jetDip c0 c1 (x - c1) y]

def dot (a b : Array Float) : Float := Id.run do
  let mut s := c0
  for i in [0:a.size] do
    s := s + a[i]! * b[i]!
  return s

def axpy (t : Float) (a b : Array Float) : Array Float := Id.run do
  let mut r := b
  for i in [0:a.size] do
    r := r.set! i (b[i]! + t * a[i]!)
  return r

def normalize (a : Array Float) : Array Float :=
  let n := Float.sqrt (dot a a)
  if n > cTiny then a.map (· / n) else a

/-- orthonormal basis of the orthogonal complement of the rows -/
def nullBasis (rows : Array (Array Float)) (n : Nat) : Array (Array Float) := Id.run do
  let mut q : Array (Array Float) := #[]
  for r in rows do
    let mut v := normalize r
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-10 then
      q := q.push (normalize v)
  let mut out : Array (Array Float) := #[]
  for k in [0:n] do
    let mut v : Array Float := (Array.replicate n c0).set! k c1
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
      for w in out do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-6 then
      out := out.push (normalize v)
  return out

structure Gen where
  ang : Float      -- direction angle of the class
  kind : Nat       -- 0 charge in the plane, 5 charge off the plane
  px : Float
  py : Float
deriving Inhabited

structure Frame where
  x1 : Float
  y1 : Float
  x2 : Float
  y2 : Float
  l1 : Array Float
  l2 : Array Float
  dimAnn : Nat
deriving Inhabited

def cornerRows (x1 y1 x2 y2 : Float) : Array (Array Float) := Id.run do
  let j1 := cornerJets x1 y1
  let j2 := cornerJets x2 y2
  let mut rows : Array (Array Float) := #[]
  for k in [0:8] do
    rows := rows.push (jet10 j1[k]! j2[k]!)
  return rows

def mkFrame (x1 y1 x2 y2 : Float) : Frame :=
  let nb := nullBasis (cornerRows x1 y1 x2 y2) 10
  let z : Array Float := Array.replicate 10 c0
  { x1 := x1, y1 := y1, x2 := x2, y2 := y2,
    l1 := nb.getD 0 z, l2 := nb.getD 1 z, dimAnn := nb.size }

def chargeJet (f : Frame) (px py : Float) : Array Float :=
  jet10 (jetInv (f.x1 - px) (f.y1 - py)) (jetInv (f.x2 - px) (f.y2 - py))

def chargeJetZ (f : Frame) (px py pz : Float) : Array Float :=
  jet10 (jetInvZ (f.x1 - px) (f.y1 - py) pz) (jetInvZ (f.x2 - px) (f.y2 - py) pz)

/-- direction angle of the class of a jet, none if the class is too small to be resolved: below
1e-7 of the jet the rounding errors of the angle would exceed 1e-9 (charges next to a site, whose
limit is tested exactly by `limitArcs`) -/
def dirOf (f : Frame) (j : Array Float) : Option Float :=
  let a := dot f.l1 j
  let b := dot f.l2 j
  let n := Float.sqrt (a*a + b*b)
  let m := Float.sqrt (dot j j)
  if n > 1e-7 * m && n > cTiny then some (Float.atan2 b a) else none

def distTo (px py cx cy : Float) : Float :=
  Float.sqrt ((px - cx)*(px - cx) + (py - cy)*(py - cy))

def fmin (a b : Float) : Float := if a < b then a else b

/-- least distance from `p` to `x1`, `x2`, `a`, `b` -/
def dmin (f : Frame) (px py : Float) : Float :=
  fmin (fmin (distTo px py f.x1 f.y1) (distTo px py f.x2 f.y2))
    (fmin (distTo px py (-c1) c0) (distTo px py c1 c0))

/-- least distance between two of the points `x1`, `x2`, `a`, `b` -/
def scaleOf (f : Frame) : Float :=
  fmin (fmin (distTo f.x1 f.y1 f.x2 f.y2) c2)
    (fmin (fmin (distTo f.x1 f.y1 (-c1) c0) (distTo f.x1 f.y1 c1 c0))
      (fmin (distTo f.x2 f.y2 (-c1) c0) (distTo f.x2 f.y2 c1 c0)))

def pushCharge (f : Frame) (out : Array Gen) (px py : Float) : Array Gen :=
  match dirOf f (chargeJet f px py) with
  | some a => out.push { ang := a, kind := 0, px := px, py := py }
  | none => out

/-- the positive charges whose classes are tested -/
def gens (f : Frame) (nRing : Nat) (nZ : Nat := 0) : Array Gen := Id.run do
  let mut out : Array Gen := #[]
  let nAng := 48
  let rmin := 1e-3 * scaleOf f
  let lr := Float.log 3e4 / nRing.toFloat
  let nR := (Float.log (30.0 / rmin) / lr).ceil.toUInt64.toNat + 1
  let taus : Array Float := #[0.0, 1e-4, 1e-3, 1e-2, 0.04]
  let lz0 := Float.log 1e-2
  let lz1 := Float.log 1e4
  let pts : Array (Float × Float) := #[(f.x1, f.y1), (f.x2, f.y2), (-c1, c0), (c1, c0)]
  -- log-polar rings about x1, x2, a, b
  for cidx in [0:4] do
    let (cx, cy) := pts[cidx]!
    for k in [0:nR] do
      let r := rmin * Float.exp (lr * k.toFloat)
      for i in [0:nAng] do
        let t := cTwoPi * (i.toFloat + cH * (k % 2).toFloat) / nAng.toFloat
        let px := cx + r * Float.cos t
        let py := cy + r * Float.sin t
        out := pushCharge f out px py
        for j in [0:nZ] do
          let pz := r * Float.exp (lz0 + lz1 * j.toFloat / nZ.toFloat)
          match dirOf f (chargeJetZ f px py pz) with
          | some a => out := out.push { ang := a, kind := 5, px := px, py := py }
          | none => pure ()
  -- layers next to the line ab and to the four lines through a point x_i and a site
  let lines : Array (Nat × Nat) := #[(2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
  for (i, j) in lines do
    let (cx, cy) := pts[i]!
    let (dx, dy) := pts[j]!
    let len := distTo cx cy dx dy
    let ux := (dx - cx) / len
    let uy := (dy - cy) / len
    for (ox, oy) in #[(cx, cy), (dx, dy)] do
      for k in [0:nR] do
        let r := rmin * Float.exp (lr * k.toFloat)
        for tau in taus do
          for s in [0:4] do
            let sx := if s % 2 == 0 then c1 else -c1
            let sy := if s < 2 then c1 else -c1
            if !(tau == c0 && s >= 2) then
              out := pushCharge f out (ox + sx*r*ux - sy*tau*r*uy) (oy + sx*r*uy + sy*tau*r*ux)
  -- far rings
  for k in [0:8] do
    let r := 30.0 * Float.exp (k.toFloat)
    for i in [0:nAng] do
      let t := cTwoPi * i.toFloat / nAng.toFloat
      out := pushCharge f out (r * Float.cos t) (r * Float.sin t)
    for tau in taus do
      for s in [0:4] do
        let sx := if s % 2 == 0 then c1 else -c1
        let sy := if s < 2 then c1 else -c1
        if !(tau == c0 && s >= 2) then
          out := pushCharge f out (sx*r) (sy*tau*r)
  return out

def wrap (a : Float) : Float :=
  let b := a - cTwoPi * Float.floor (a / cTwoPi)
  if b < c0 then b + cTwoPi else b

/-- signed angle from the direction `ref`, in (-pi, pi] -/
def rel (a ref : Float) : Float := wrap (a - ref + cPi) - cPi

/-- angular hull of the directions: (extent, index of the first generator, index of the last),
extent = 2 pi minus the largest gap -/
def hull (gs : Array Gen) : Float × Nat × Nat := Id.run do
  if gs.size == 0 then return (c0, 0, 0)
  let idx := (Array.range gs.size).qsort (fun i j => wrap (gs[i]!).ang < wrap (gs[j]!).ang)
  let mut bestGap := -c1
  let mut lo := 0
  let mut hi := 0
  for k in [0:idx.size] do
    let i := idx[k]!
    let j := idx[(k + 1) % idx.size]!
    let mut gap := wrap (gs[j]!).ang - wrap (gs[i]!).ang
    if k + 1 == idx.size then gap := gap + cTwoPi
    if gap > bestGap then
      bestGap := gap
      lo := j
      hi := i
  return (cTwoPi - bestGap, lo, hi)

/-- pattern search on the position of a charge: raise `sgn` times the signed angle of its
direction from `ref`; returns the position and that signed angle -/
def refine (f : Frame) (px py ref sgn : Float) : Float × Float × Float := Id.run do
  let val (x y : Float) : Float :=
    match dirOf f (chargeJet f x y) with
    | some a => sgn * rel a ref
    | none => cBad
  let mut x := px
  let mut y := py
  let mut best := val x y
  let mut step := 0.1 * dmin f px py
  let stop := 1e-10 * step
  for _ in [0:400] do
    let mut moved := false
    for k in [0:8] do
      let t := cTwoPi * k.toFloat / 8.0
      let nx := x + step * Float.cos t
      let ny := y + step * Float.sin t
      let v := val nx ny
      if v > best then
        best := v
        x := nx
        y := ny
        moved := true
    if !moved then step := step * cH
    if step < stop then break
  return (x, y, sgn * best)

/-- the best of six separated candidates at one end (`sgn = 1`: the upper end) -/
def refineEnd (f : Frame) (gs : Array Gen) (mid sgn : Float) : Float × Gen := Id.run do
  let key (g : Gen) : Float := sgn * rel g.ang mid
  let idx := (Array.range gs.size).qsort (fun i j => key gs[i]! > key gs[j]!)
  let mut chosen : Array Gen := #[]
  for k in [0:idx.size] do
    if k >= 600 || chosen.size >= 6 then break
    let g := gs[idx[k]!]!
    let close (h : Gen) : Bool := distTo g.px g.py h.px h.py <= 0.3 * dmin f g.px g.py
    if !(chosen.any close) then chosen := chosen.push g
  let mut best := cBad
  let mut bg : Gen := default
  for g in chosen do
    let (x, y, d) := refine f g.px g.py mid sgn
    if sgn * d > best then
      best := sgn * d
      bg := { ang := mid + d, kind := 0, px := x, py := y }
  return (sgn * best, bg)

def eig2 (a b c : Float) : Float × Float :=
  let m := cH*(a + c)
  let d := Float.sqrt (cH*(a - c)*(cH*(a - c)) + b*b)
  (m - d, m + d)

/-- the linear form `cos(w) L1 + sin(w) L2` -/
def formAt (f : Frame) (w : Float) : Array Float :=
  axpy (Float.sin w) f.l2 (f.l1.map (· * Float.cos w))

/-- `2 lmin - lmax` of a symmetric matrix `(a, b; b, c)`: nonnegative exactly on the cone `C*` -/
def cstarOf (a b c : Float) : Float :=
  let (l1, l2) := eig2 a b c
  c2*l1 - l2

/-- the five tests of a form `lam` at the limits of the positive charges, each nonnegative on a
convex cone of forms:
0. `M1` in `C*` (charges next to `x1`), 1. `M2` in `C*` (charges next to `x2`),
2. the Hessian of `Psi` at `a` positive semidefinite (charges next to `a`), 3. the same at `b`,
4. the matrix `K = sum_i sym(mu_i x_i^T) + M_i` in `C*` (charges far away, where
   `Psi(D e) D^3 -> 3 e^T K e - tr K`) -/
def limitVal (f : Frame) (qa qb : Array (Array Float)) (lam : Array Float) (i : Nat) : Float :=
  match i with
  | 0 => cstarOf lam[4]! (cH*lam[5]!) lam[6]!
  | 1 => cstarOf lam[7]! (cH*lam[8]!) lam[9]!
  | 2 => (eig2 (dot lam qa[0]!) (dot lam qa[1]!) (dot lam qa[2]!)).1
  | 3 => (eig2 (dot lam qb[0]!) (dot lam qb[1]!) (dot lam qb[2]!)).1
  | _ =>
    let kxx := lam[0]!*f.x1 + lam[2]!*f.x2 + lam[4]! + lam[7]!
    let kyy := lam[1]!*f.y1 + lam[3]!*f.y2 + lam[6]! + lam[9]!
    let kxy := cH*(lam[0]!*f.y1 + lam[1]!*f.x1 + lam[2]!*f.y2 + lam[3]!*f.x2 + lam[5]! + lam[8]!)
    cstarOf kxx kxy kyy

/-- the jets in R^10 of the three second derivatives of `1/R` at the site of abscissa `sx` -/
def quadJets (f : Frame) (sx : Float) : Array (Array Float) := Id.run do
  let j1 := jetQuad (f.x1 - sx) f.y1
  let j2 := jetQuad (f.x2 - sx) f.y2
  let mut out : Array (Array Float) := #[]
  for k in [0:3] do
    out := out.push (jet10 j1[k]! j2[k]!)
  return out

/-- an arc of directions `w`: start and length; an empty arc has a negative length -/
structure Arc where
  s : Float
  len : Float
deriving Inhabited

/-- the arc `{w : val w >= 0}` for `val` nonnegative exactly on a convex cone of forms. If it is
empty the length is the (negative) largest value of `val`. -/
def coneArc (val : Float → Float) : Arc := Id.run do
  let n := 3600
  let dw := cTwoPi / n.toFloat
  let g1 := 0.381966
  let g2 := 0.618034
  let mut vals : Array Float := Array.replicate n c0
  for k in [0:n] do
    vals := vals.set! k (val (dw * k.toFloat))
  -- golden-section polish at every local maximum of the grid values
  let mut wm := c0
  let mut vm := cBad
  for k in [0:n] do
    let v := vals[k]!
    if v >= vals[(k + n - 1) % n]! && v >= vals[(k + 1) % n]! then
      let mut lo := dw * k.toFloat - dw
      let mut hi := dw * k.toFloat + dw
      for _ in [0:70] do
        let m1 := lo + g1 * (hi - lo)
        let m2 := lo + g2 * (hi - lo)
        if val m1 < val m2 then lo := m1 else hi := m2
      let w := cH * (lo + hi)
      let vw := val w
      if vw > vm then
        vm := vw
        wm := w
  if vm < c0 then return { s := wm, len := vm }
  -- bisection for the two ends
  let mut a := wm
  let mut b := wm + cPi
  for _ in [0:80] do
    let m := cH * (a + b)
    if val m >= c0 then a := m else b := m
  let up := a
  a := wm
  b := wm - cPi
  for _ in [0:80] do
    let m := cH * (a + b)
    if val m >= c0 then a := m else b := m
  return { s := a, len := up - a }

/-- the five arcs of the tests `limitVal` -/
def limitArcs (f : Frame) : Array Arc := Id.run do
  let qa := quadJets f (-c1)
  let qb := quadJets f c1
  let mut out : Array Arc := #[]
  for i in [0:5] do
    out := out.push (coneArc (fun w => limitVal f qa qb (formAt f w) i))
  return out

/-- intersection of arcs shorter than pi, and the indices of the arcs that bound it below and
above; a negative length means that it is empty -/
def meet (arcs : Array Arc) : Arc × Nat × Nat := Id.run do
  let a0 := arcs[0]!
  if a0.len < c0 then return (a0, 0, 0)
  let ref := a0.s
  let mut lo := c0
  let mut hi := a0.len
  let mut iLo := 0
  let mut iHi := 0
  for i in [1:arcs.size] do
    let a := arcs[i]!
    if a.len < c0 then return (a, i, i)
    let r := rel a.s ref
    if r > lo then
      lo := r
      iLo := i
    if r + a.len < hi then
      hi := r + a.len
      iHi := i
  return ({ s := ref + lo, len := hi - lo }, iLo, iHi)

structure Sep where
  sep : Float      -- length of the arc of certificates, negative if there is none
  arc : Arc        -- the arc of certificates
  charge : Arc     -- the arc allowed by the charges
  lim : Array Arc  -- the five arcs of the limit tests
  over : Float     -- length of the intersection of the five limit arcs
  grid : Float     -- length of the arc allowed by the charges before refinement
  bLo : Nat        -- what bounds the arc below and above: 0 a charge, 1 + i the limit test i
  bHi : Nat
  lo : Gen         -- the charges at the two ends of the directions of the charges, refined
  hi : Gen
  f : Frame
  gs : Array Gen
deriving Inhabited

/-- `sep` of a pair -/
def sepOf (x1 y1 x2 y2 : Float) (nRing : Nat) (nZ : Nat := 0) : Sep :=
  let f := mkFrame x1 y1 x2 y2
  let gs := gens f nRing nZ
  let (ext, lo, hi) := hull gs
  let mid := wrap (gs[lo]!).ang + cH * ext
  let lim := limitArcs f
  let over := (meet lim).1.len
  let quarter := cH * cPi
  if ext >= cPi || nZ > 0 then
    let a0 : Arc := { s := mid + cH*ext - quarter, len := cPi - ext }
    { sep := cPi - ext, arc := a0, charge := a0, lim := lim, over := over, grid := cPi - ext,
      bLo := 0, bHi := 0, lo := gs[lo]!, hi := gs[hi]!, f := f, gs := gs }
  else
    let (dLo, gLo) := refineEnd f gs mid (-c1)
    let (dHi, gHi) := refineEnd f gs mid c1
    let a0 : Arc := { s := mid + dHi - quarter, len := cPi - (dHi - dLo) }
    if a0.len < c0 then
      { sep := a0.len, arc := a0, charge := a0, lim := lim, over := over, grid := cPi - ext,
        bLo := 0, bHi := 0, lo := gLo, hi := gHi, f := f, gs := gs }
    else
      let (m, iLo, iHi) := meet (#[a0] ++ lim)
      { sep := m.len, arc := m, charge := a0, lim := lim, over := over, grid := cPi - ext,
        bLo := iLo, bHi := iHi, lo := gLo, hi := gHi, f := f, gs := gs }

def fmt (x : Float) : String := toString x

/-- scientific notation with 7 digits, for small numbers -/
def fmtS (x : Float) : String := Id.run do
  if x == c0 then return "0"
  let ax := Float.abs x
  let mut e := Float.floor (Float.log10 ax)
  let mut m := ax / Float.pow 10.0 e
  if m < c1 then
    m := m * 10.0
    e := e - c1
  if m >= 10.0 then
    m := m / 10.0
    e := e + c1
  let ei : Int :=
    if e < c0 then -(Int.ofNat (-e).toUInt64.toNat) else Int.ofNat e.toUInt64.toNat
  return (if x < c0 then "-" else "") ++ toString m ++ "e" ++ toString ei

def getF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | none => d
  | some s =>
    let cs := s.toList
    let (neg, cs) := match cs with
      | '-' :: t => (true, t)
      | '+' :: t => (false, t)
      | t => (false, t)
    let rec go (cs : List Char) (mant : Nat) (frac : Nat) (dot : Bool) : Nat × Nat × List Char :=
      match cs with
      | [] => (mant, frac, [])
      | ch :: t =>
        if ch.isDigit then
          go t (mant * 10 + (ch.toNat - '0'.toNat)) (if dot then frac + 1 else frac) dot
        else if ch == '.' then go t mant frac true
        else (mant, frac, ch :: t)
    let (mant, frac, rest) := go cs 0 0 false
    let ex : Int := match rest with
      | 'e' :: t | 'E' :: t =>
        let (eneg, t) := match t with
          | '-' :: t' => (true, t')
          | '+' :: t' => (false, t')
          | t' => (false, t')
        let v := t.foldl
          (fun acc ch => if ch.isDigit then acc * 10 + (ch.toNat - '0'.toNat) else acc) 0
        if eneg then -(Int.ofNat v) else Int.ofNat v
      | _ => 0
    let e10 : Int := ex - Int.ofNat frac
    let v := if e10 >= 0 then Float.ofScientific (mant * 10 ^ e10.toNat) false 0
             else Float.ofScientific mant true (-e10).toNat
    if neg then -v else v

def getN (args : List String) (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

def pairStr (x1 y1 x2 y2 : Float) : String :=
  s!"x1 ({fmtS x1}, {fmtS y1})  x2 ({fmtS x2}, {fmtS y2})"

def bindName (s : Sep) (below : Bool) : String :=
  let b := if below then s.bLo else s.bHi
  let g := if below then s.hi else s.lo
  match b with
  | 0 => s!"the charge at ({fmtS g.px}, {fmtS g.py})"
  | 1 => "M1 on the boundary of C*"
  | 2 => "M2 on the boundary of C*"
  | 3 => "the Hessian of Psi at a"
  | 4 => "the Hessian of Psi at b"
  | _ => "the matrix at infinity on the boundary of C*"

def limitName (i : Nat) : String :=
  match i with
  | 0 => "M1 in C*"
  | 1 => "M2 in C*"
  | 2 => "Hessian of Psi at a >= 0"
  | 3 => "Hessian of Psi at b >= 0"
  | _ => "matrix at infinity in C*"

def runPair (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let nZ := getN args 6 0
  let s := sepOf x1 y1 x2 y2 nRing nZ
  IO.println s!"pair {pairStr x1 y1 x2 y2}"
  IO.println s!"  annihilator dimension {s.f.dimAnn}  charges tested {s.gs.size}"
  IO.println s!"  L1 = {s.f.l1.toList.map fmt}"
  IO.println s!"  L2 = {s.f.l2.toList.map fmt}"
  IO.println s!"  sep = {fmtS s.sep}  (positive: a certificate exists)"
  IO.println (s!"  arc allowed by the charges: from w = {fmt (wrap s.charge.s)} over " ++
    s!"{fmtS s.charge.len}  (on the grid {fmtS s.grid})")
  IO.println (s!"     extreme charges ({fmtS s.lo.px}, {fmtS s.lo.py}), " ++
    s!"({fmtS s.hi.px}, {fmtS s.hi.py})")
  for i in [0:5] do
    let a := s.lim[i]!
    IO.println s!"  arc with {limitName i}: from w = {fmt (wrap a.s)} over {fmtS a.len}"
  IO.println s!"  overlap of the five limit arcs: {fmtS s.over}"
  if s.sep > c0 then
    IO.println s!"  bound below by {bindName s true}, above by {bindName s false}"
    let w := s.arc.s + cH * s.arc.len
    IO.println s!"  middle certificate w = {fmt (wrap w)}:  L = {(formAt s.f w).toList.map fmt}"
  for k in [0, 5] do
    let sub := s.gs.filter (fun g => g.kind == k)
    if sub.size > 0 then
      let (e, _, _) := hull sub
      IO.println s!"  kind {k}: {sub.size} charges, directions over {fmt e}"

/-- `dual ends`: the two extreme certificates -/
def runEnds (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let s := sepOf x1 y1 x2 y2 nRing
  IO.println s!"pair {pairStr x1 y1 x2 y2}  sep = {fmtS s.sep}"
  if s.sep <= c0 then
    IO.println "  no certificate"
    return
  for (below, w) in [(true, s.arc.s), (false, s.arc.s + s.arc.len)] do
    let lam := formAt s.f w
    IO.println s!"  certificate w = {fmt (wrap w)}, bound by {bindName s below}:"
    IO.println (s!"     mu = ({fmt lam[0]!}, {fmt lam[1]!})  " ++
      s!"M1 = ({fmt lam[4]!}, {fmt lam[5]!}, {fmt lam[6]!})  " ++
      s!"M2 = ({fmt lam[7]!}, {fmt lam[8]!}, {fmt lam[9]!})")

/-- quantiles and least values of a list of `(value, pair)` -/
def report (res : Array (Float × Array Float)) (nShow : Nat) : IO Unit := do
  let srt := res.qsort (fun a b => a.1 < b.1)
  let n := srt.size
  if n == 0 then return
  let nNeg := (srt.filter (fun a => a.1 < c0)).size
  let q (p : Nat) : Float := (srt[(p * (n - 1)) / 100]!).1
  IO.println s!"pairs {n}  negative: {nNeg}"
  IO.println (s!"least {fmtS (q 0)}  5% {fmtS (q 5)}  median {fmtS (q 50)}  " ++
    s!"95% {fmtS (q 95)}  largest {fmtS (q 100)}")
  for k in [0:nShow] do
    if k < n then
      let (sp, v) := srt[k]!
      IO.println s!"  {fmtS sp}  {pairStr v[0]! v[1]! v[2]! v[3]!}"

/-- `dual check`: an independent test of the middle certificate of a pair -/
def runCheck (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let nSamp := getN args 6 200000
  let seed := getN args 7 1
  let s := sepOf x1 y1 x2 y2 nRing
  let f := s.f
  IO.println s!"pair {pairStr x1 y1 x2 y2}  sep = {fmtS s.sep}"
  if s.sep <= c0 then
    IO.println "  no certificate"
    return
  let lam := formAt f (s.arc.s + cH * s.arc.len)
  -- 1. the corner jets and the matrices
  let mut worst := c0
  for r in cornerRows x1 y1 x2 y2 do
    let v := Float.abs (dot lam (normalize r))
    if v > worst then worst := v
  IO.println s!"  largest |L(corner jet)| / |corner jet| = {fmtS worst}"
  IO.println (s!"  mu at x1 = ({fmtS lam[0]!}, {fmtS lam[1]!})  mu at x2 = ({fmtS lam[2]!}, " ++
    s!"{fmtS lam[3]!})")
  let (a1, b1) := eig2 lam[4]! (cH*lam[5]!) lam[6]!
  let (a2, b2) := eig2 lam[7]! (cH*lam[8]!) lam[9]!
  IO.println (s!"  eigenvalues of M1: {fmtS a1}, {fmtS b1}  of M2: {fmtS a2}, {fmtS b2}  " ++
    s!"(needed: 0 < lmax <= 2 lmin)")
  -- 2. random charges: about the four points and the origin, and next to the five lines
  let psi (px py : Float) : Float × Float × Float :=
    let j := chargeJet f px py
    let a := dot f.l1 j
    let b := dot f.l2 j
    (dot lam j, Float.sqrt (a*a + b*b), Float.sqrt (dot j j))
  let centres : Array (Float × Float) :=
    #[(x1, y1), (x2, y2), (-c1, c0), (c1, c0), (c0, c0)]
  let lines : Array (Nat × Nat) := #[(2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 777⟩
  let mut least := 1e9
  let mut lx := c0
  let mut ly := c0
  let lrA := Float.log 1e-7
  let lrB := Float.log 1e12
  let lrC := Float.log 1e-4
  let lrD := Float.log 1e9
  let lt := Float.log 1e-7
  let mut nUsed := 0
  for it in [0:nSamp] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let mut px := c0
    let mut py := c0
    if it % 2 == 0 then
      let ci := (r1 * 5.0).floor.toUInt64.toNat % 5
      let (cx, cy) := centres[ci]!
      let r := if ci == 2 || ci == 3 then Float.exp (lrC + lrD * r2)
               else Float.exp (lrA + lrB * r2)
      let t := cTwoPi * r3
      px := cx + r * Float.cos t
      py := cy + r * Float.sin t
    else
      let li := (r1 * 10.0).floor.toUInt64.toNat % 10
      let (i, j) := lines[li / 2]!
      let (cx, cy) := centres[i]!
      let (dx, dy) := centres[j]!
      let len := distTo cx cy dx dy
      let ux := (dx - cx) / len
      let uy := (dy - cy) / len
      let (ox, oy) := if li % 2 == 0 then (cx, cy) else (dx, dy)
      let r := Float.exp (lrC + lrD * r2) * (if r3 < cH then c1 else -c1)
      let sgn := if (r3 * 4.0).floor.toUInt64 % 2 == 0 then c1 else -c1
      let off := Float.abs r * Float.exp (lt * r4) * sgn
      px := ox + r * ux - off * uy
      py := oy + r * uy + off * ux
    let (v, n, m) := psi px py
    if n > 1e-9 * m && n > cTiny then
      nUsed := nUsed + 1
      let q := v / n
      if q < least then
        least := q
        lx := px
        ly := py
  IO.println (s!"  least Psi(p)/|class of p| over {nUsed} random charges: {fmtS least} at " ++
    s!"({fmtS lx}, {fmtS ly})")
  IO.println s!"  (the arc of certificates gives sin(sep/2) = {fmtS (Float.sin (cH * s.sep))})"
  -- 3. the double zeros at a, b and the decay
  for (nm, cx) in [("a", -c1), ("b", c1)] do
    let mut lowRing := 1e300
    let mut topRing := -1e300
    for i in [0:720] do
      let t := cTwoPi * i.toFloat / 720.0
      let (v, _, _) := psi (cx + 1e-3 * Float.cos t) (1e-3 * Float.sin t)
      if v * 1e6 < lowRing then lowRing := v * 1e6
      if v * 1e6 > topRing then topRing := v * 1e6
    IO.println (s!"  Psi({nm} + eps e)/eps^2 over 720 directions, eps = 1e-3: from " ++
      s!"{fmtS lowRing} to {fmtS topRing}")
    let mut line := s!"  Psi({nm} + eps e)/eps^2, angle 1.3, eps = 1e-2, 1e-3, 1e-4:"
    for eps in [1e-2, 1e-3, 1e-4] do
      let (v, _, _) := psi (cx + eps * Float.cos 1.3) (eps * Float.sin 1.3)
      line := line ++ s!"  {fmtS (v / (eps*eps))}"
    IO.println line
  let mut leastFar := 1e300
  for i in [0:720] do
    let t := cTwoPi * i.toFloat / 720.0
    let (v, _, _) := psi (1e3 * Float.cos t) (1e3 * Float.sin t)
    if v * 1e9 < leastFar then leastFar := v * 1e9
  IO.println s!"  least Psi(D e) D^3 over 720 directions, D = 1e3: {fmtS leastFar}"
  let mut line := "  Psi(D e) D^3, angle 0.8, D = 1e2, 1e3, 1e4:"
  for d in [1e2, 1e3, 1e4] do
    let (v, _, _) := psi (d * Float.cos 0.8) (d * Float.sin 0.8)
    line := line ++ s!"  {fmtS (v * d*d*d)}"
  IO.println line

def runScan (args : List String) : IO Unit := do
  let nPair := getN args 1 200
  let seed := getN args 2 1
  let ymin := getF args 3 0.05
  let nRing := getN args 4 40
  let nZ := getN args 5 0
  let same := getN args 6 0
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 4242⟩
  let mut res : Array (Float × Array Float) := #[]
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let x1 := -c3 + 6.0*r1
    let y1 := ymin + (c3 - ymin)*r2
    let x2 := -c3 + 6.0*r3
    let h2 := ymin + (c3 - ymin)*r4
    let y2 := if same == 1 then h2 else -h2
    let s := sepOf x1 y1 x2 y2 nRing nZ
    res := res.push (s.sep, #[x1, y1, x2, y2])
  IO.println s!"scan: seed {seed}  YMIN {fmt ymin}  NRING {nRing}  NZ {nZ}  SAME {same}  (sep)"
  report res 10

/-- `dual near`: pairs at distance RHO times [0.3, 3] from a site, one on each side -/
def runNear (args : List String) : IO Unit := do
  let nPair := getN args 1 100
  let seed := getN args 2 1
  let rho := getF args 3 0.01
  let nRing := getN args 4 40
  let site := getN args 5 1
  let cx := if site == 0 then -c1 else c1
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 99991⟩
  let mut res : Array (Float × Array Float) := #[]
  let l10 := Float.log 10.0
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let ra := rho * 0.3 * Float.exp (l10 * r1)
    let rb := rho * 0.3 * Float.exp (l10 * r3)
    let ta := 0.03 + (cPi - 0.06) * r2
    let tb := 0.03 + (cPi - 0.06) * r4
    let x1 := cx + ra * Float.cos ta
    let y1 := ra * Float.sin ta
    let x2 := cx + rb * Float.cos tb
    let y2 := -(rb * Float.sin tb)
    let s := sepOf x1 y1 x2 y2 nRing
    res := res.push (s.sep, #[x1, y1, x2, y2])
  IO.println s!"near: site {if site == 0 then "a" else "b"}  RHO {fmtS rho}  seed {seed}  (sep)"
  report res 6

/-- `dual corner`: `x1` random in the box, `x2` at distance RHO times [0.3, 3] from the site,
on the other side; prints `sep` and `sep` over the squared distance of `x2` to the site -/
def runCorner (args : List String) : IO Unit := do
  let nPair := getN args 1 100
  let seed := getN args 2 1
  let rho := getF args 3 0.01
  let nRing := getN args 4 40
  let site := getN args 5 1
  let cx := if site == 0 then -c1 else c1
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 61616⟩
  let mut res : Array (Float × Array Float) := #[]
  let mut rat : Array (Float × Array Float) := #[]
  let l10 := Float.log 10.0
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let x1 := -c3 + 6.0*r1
    let y1 := 0.05 + 2.95*r2
    let rb := rho * 0.3 * Float.exp (l10 * r3)
    let tb := 0.02 + (cPi - 0.04) * r4
    let x2 := cx + rb * Float.cos tb
    let y2 := -(rb * Float.sin tb)
    let s := sepOf x1 y1 x2 y2 nRing
    res := res.push (s.sep, #[x1, y1, x2, y2])
    rat := rat.push (s.sep / (rb*rb), #[x1, y1, x2, y2])
  IO.println s!"corner: site {if site == 0 then "a" else "b"}  RHO {fmtS rho}  seed {seed}  (sep)"
  report res 6
  IO.println "the same pairs, sep / |x2 - site|^2:"
  report rat 6

/-- `dual blow`: `sep` along the blow-up of a pair at a site -/
def runBlow (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let site := getN args 6 1
  let cx := if site == 0 then -c1 else c1
  for rho in [1.0, 0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 0.0003, 0.0001] do
    let u1 := cx + rho * (x1 - cx)
    let v1 := rho * y1
    let u2 := cx + rho * (x2 - cx)
    let v2 := rho * y2
    let s := sepOf u1 v1 u2 v2 nRing
    IO.println (s!"rho {fmtS rho}  sep {fmtS s.sep}  charges {fmtS s.charge.len}  " ++
      s!"overlap {fmtS s.over}  bounds {s.bLo} {s.bHi}")

/-- `dual tend`: `x1` fixed, `x2 = c + rho (x2 - c)` tends to the site `c` -/
def runTend (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let site := getN args 6 1
  let cx := if site == 0 then -c1 else c1
  for rho in [1.0, 0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 0.0003, 0.0001] do
    let u2 := cx + rho * (x2 - cx)
    let v2 := rho * y2
    let s := sepOf x1 y1 u2 v2 nRing
    IO.println (s!"rho {fmtS rho}  sep {fmtS s.sep}  sep/rho^2 {fmtS (s.sep/(rho*rho))}  " ++
      s!"overlap/rho^2 {fmtS (s.over/(rho*rho))}  bounds {s.bLo} {s.bHi}  charges " ++
      s!"({fmtS s.lo.px}, {fmtS s.lo.py}) ({fmtS s.hi.px}, {fmtS s.hi.py})")

/-- `dual fan x1 y1 RHO N [NRING] [SITE]`: `x2` on the circle of radius RHO about the site, N
directions (both sides of the line ab): `sep` and the overlap of the limit arcs -/
def runFan (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let rho := getF args 3 0.01
  let n := getN args 4 24
  let nRing := getN args 5 40
  let site := getN args 6 1
  let cx := if site == 0 then -c1 else c1
  IO.println (s!"fan: x1 ({fmtS x1}, {fmtS y1})  " ++
    s!"site {if site == 0 then "a" else "b"}  rho {fmtS rho}")
  for k in [0:n] do
    let t := cTwoPi * (k.toFloat + cH) / n.toFloat
    let x2 := cx + rho * Float.cos t
    let y2 := rho * Float.sin t
    let s := sepOf x1 y1 x2 y2 nRing
    IO.println (s!"  angle {fmt (t * 180.0 / cPi)}  sep {fmtS s.sep}  " ++
      s!"sep/rho {fmtS (s.sep/rho)}  " ++
      s!"sep/rho^2 {fmtS (s.sep/(rho*rho))}  overlap {fmtS s.over}  bounds {s.bLo} {s.bHi}")

/-- overlap of the five limit arcs of a pair -/
def cOverlap (x1 y1 x2 y2 : Float) : Float :=
  (meet (limitArcs (mkFrame x1 y1 x2 y2))).1.len

/-- `dual cscan NPAIR SEED [YMIN]`: the overlap for random pairs of the box, one on each side -/
def runCscan (args : List String) : IO Unit := do
  let nPair := getN args 1 1000
  let seed := getN args 2 1
  let ymin := getF args 3 0.02
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 5151⟩
  let mut res : Array (Float × Array Float) := #[]
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let x1 := -c3 + 6.0*r1
    let y1 := ymin + (c3 - ymin)*r2
    let x2 := -c3 + 6.0*r3
    let y2 := -(ymin + (c3 - ymin)*r4)
    res := res.push (cOverlap x1 y1 x2 y2, #[x1, y1, x2, y2])
  IO.println s!"cscan: seed {seed}  YMIN {fmt ymin}  (overlap of the five limit arcs)"
  report res 10

/-- `dual cnear NPAIR SEED RHO [SITE]`: the overlap for `x1` random in the box and `x2` at
distance RHO times [0.3, 3] from the site, on the other side -/
def runCnear (args : List String) : IO Unit := do
  let nPair := getN args 1 1000
  let seed := getN args 2 1
  let rho := getF args 3 0.01
  let site := getN args 4 1
  let cx := if site == 0 then -c1 else c1
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 61616⟩
  let mut res : Array (Float × Array Float) := #[]
  let l10 := Float.log 10.0
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let x1 := -c3 + 6.0*r1
    let y1 := 0.05 + 2.95*r2
    let rb := rho * 0.3 * Float.exp (l10 * r3)
    let tb := 0.02 + (cPi - 0.04) * r4
    let x2 := cx + rb * Float.cos tb
    let y2 := -(rb * Float.sin tb)
    res := res.push (cOverlap x1 y1 x2 y2, #[x1, y1, x2, y2])
  IO.println (s!"cnear: site {if site == 0 then "a" else "b"}  RHO {fmtS rho}  seed {seed}  " ++
    "(overlap)")
  report res 10

def runGrid (args : List String) : IO Unit := do
  let n := getN args 1 5
  let ymin := getF args 2 0.1
  let ymax := getF args 3 3.0
  let nRing := getN args 4 40
  let mut res : Array (Float × Array Float) := #[]
  let lq := Float.log (ymax/ymin)
  for i1 in [0:n] do
    for j1 in [0:n] do
      for i2 in [0:n] do
        for j2 in [0:n] do
          let x1 := -c3 + 6.0 * (i1.toFloat + cH) / n.toFloat
          let x2 := -c3 + 6.0 * (i2.toFloat + cH) / n.toFloat
          let y1 := ymin * Float.exp (lq * j1.toFloat / (n.toFloat - c1))
          let y2 := -(ymin * Float.exp (lq * j2.toFloat / (n.toFloat - c1)))
          let s := sepOf x1 y1 x2 y2 nRing
          res := res.push (s.sep, #[x1, y1, x2, y2])
  IO.println s!"grid: N {n}  heights {fmt ymin} .. {fmt ymax}  NRING {nRing}  (sep)"
  report res 10

/-- `dual line`: the direction angle of the charges `(px, py) + k (dx, dy)`, `k = 0..N` -/
def runLine (args : List String) : IO Unit := do
  let f := mkFrame (getF args 1 0.0) (getF args 2 1.0) (getF args 3 0.0) (getF args 4 (-1.0))
  let px := getF args 5 0.0
  let py := getF args 6 0.0
  let dx := getF args 7 0.1
  let dy := getF args 8 0.0
  let n := getN args 9 10
  for k in [0:n+1] do
    let x := px + k.toFloat * dx
    let y := py + k.toFloat * dy
    let j := chargeJet f x y
    let a := dot f.l1 j
    let b := dot f.l2 j
    IO.println s!"({fmt x}, {fmt y})  class ({a}, {b})  angle {wrap (Float.atan2 b a)}"

/-- random-perturbation descent of `sep` over the pair -/
def runDescend (args : List String) : IO Unit := do
  let nStep := getN args 1 500
  let seed := getN args 2 1
  let nRing := getN args 7 40
  let mut v : Array Float :=
    #[getF args 3 0.0, getF args 4 1.0, getF args 5 0.0, getF args 6 (-1.0)]
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 31337⟩
  let ev (v : Array Float) : Float :=
    if v[1]! <= 1e-3 || v[3]! >= -1e-3 then 1e9 else
    (sepOf v[0]! v[1]! v[2]! v[3]! nRing).sep
  let mut best := ev v
  let mut step := 0.3
  for it in [0:nStep] do
    let mut d : Array Float := #[]
    for _ in [0:4] do
      let (r, g') := g.next
      g := g'
      d := d.push (c2*r - c1)
    let w := axpy step d v
    let o := ev w
    if o < best then
      best := o
      v := w
    if it % 50 == 49 then
      step := step * 0.8
      IO.println s!"step {it + 1}  sep {fmtS best}  {pairStr v[0]! v[1]! v[2]! v[3]!}"

def usage : String :=
  "usage: dual pair|ends|check|blow|tend|line x1 y1 x2 y2 ... | scan NPAIR SEED [YMIN] [NRING]" ++
  " [NZ] [SAME] | near|corner NPAIR SEED RHO [NRING] [SITE] | cscan NPAIR SEED [YMIN]" ++
  " | cnear NPAIR SEED RHO [SITE] | grid N YMIN YMAX [NRING]" ++
  " | descend NSTEP SEED x1 y1 x2 y2 [NRING]"

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "pair" => runPair args
  | some "ends" => runEnds args
  | some "check" => runCheck args
  | some "scan" => runScan args
  | some "near" => runNear args
  | some "corner" => runCorner args
  | some "blow" => runBlow args
  | some "tend" => runTend args
  | some "fan" => runFan args
  | some "cscan" => runCscan args
  | some "cnear" => runCnear args
  | some "grid" => runGrid args
  | some "descend" => runDescend args
  | some "line" => runLine args
  | _ => IO.println usage

end Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Dual

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Dual.run args
