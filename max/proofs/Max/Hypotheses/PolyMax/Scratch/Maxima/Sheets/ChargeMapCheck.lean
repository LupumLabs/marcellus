/-! # Independent checks of the sheets report (Lean `Float`, evidence only)

The verifier's program for the report of the angle "sheets of the charge map". Frame a = (0,0),
b = (d,0) = (2,0); positive sites (x, y, q); notation of the prover's report (`reports/Sheets.txt`).
It does not share code with `ChargeMap.lean`. Usage `chargemapcheck MODE ARGS`:

- `ident M PTS CFGS SEED`: CFGS random two-sided configurations with M sites, PTS random points
  each: the identities and inequalities P1 (η W = Y, tr H = W), P2 (Hess_t P - 3 g gᵀ/P ≥ 0 where
  η Y ≤ 0), P3 (the formula for nᵀ H n, signs of α, β on K), P5 (the formula for H_ηη), P6
  (the lower bound), P9 (Kelvin moments), E1 (edge-weight form and criterion), P10 (the
  sech/csch formula). Backs the float checks of P1, P2, P3, P5, P6, P9, P10 and E1.
- `poisson N NQ SEED`: the Poisson representation B1 by quadrature at NQ and 2 NQ. Backs B1.
- `loc N GRID SEED`: the local model L1, sign of B' against the quartic N, counts. Backs L1.
- `c3 M CFGS NX SEED KIND`: rasters of K on both sides, binned images F(K±), Newton confirmation
  of maxima on both sides. Backs C3 (search 3).
- `psym N1 N2 NX`: the point-symmetric family p2 = (2 - x1, -h). Backs C3 (search 2).
- `ya CFGS SEED`: m = 2 with Y(a) = 0, circles of radius 1e-2, 1e-4, 1e-6 about a. Backs V1.
- `yam M CFGS SEED`: Y(a) = 0 with M sites, circles of radius 1e-3, 1e-5, 1e-7. Backs V1.
- `c3f M CFGS N1 N2 SEED KIND`: two-level rasters, smallest distance between F(K+) and F(K-) in
  (log α, log β), Newton from the closest pair. Backs C3 (refined).
- `r4 N1 N2 PAIRS`: the counterexample of R4 (built in), midpoint test in u. Backs R4.
- `c1 M CFGS N1 N2 PAIRS SEED`: u-convexity of K in one-sided configurations, wide ranges. Backs
  C1 (independent test).
- `c3opt START STEPS N1 N2 SEED`: hill-climb on the image distance of `c3f` from three built-in
  starts. Backs C3 (optimiser).

The binaries v, vb, vc, vd, ve of the source directory were successive builds of this file; this
is the last one and has every mode. Written in the fifteenth session; see `README.md` in this
directory. Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/cmc.c Max/Hypotheses/PolyMax/Scratch/Maxima/Sheets/ChargeMapCheck.lean`
and `leanc -O2 $TMPDIR/cmc.c -o $TMPDIR/chargemapcheck` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMapCheck

-- Verifier's independent checks of max.QMxaxmiE/REPORT.txt.  Lean 4 Float only.
-- Frame: a = (0,0), b = (d,0); positive sites (x,y,q); the plane point is (x,y).

structure Site where
  x : Float
  y : Float
  q : Float
  deriving Inhabited

structure Cfg where
  d : Float
  ps : Array Site
  deriving Inhabited

structure Ev where
  p : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  yy : Float
  wp : Float
  deriving Inhabited

@[inline] def evalP (c : Cfg) (x y : Float) : Ev := Id.run do
  let mut p := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut yy := 0.0
  let mut wp := 0.0
  for s in c.ps do
    let dx := x - s.x
    let dy := y - s.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let w := s.q / (r2 * r)
    p := p + s.q / r
    gx := gx - w*dx
    gy := gy - w*dy
    hxx := hxx + w*(3.0*dx*dx/r2 - 1.0)
    hxy := hxy + w*3.0*dx*dy/r2
    hyy := hyy + w*(3.0*dy*dy/r2 - 1.0)
    yy := yy + w * s.y
    wp := wp + w
  return { p := p, gx := gx, gy := gy, hxx := hxx, hxy := hxy, hyy := hyy, yy := yy, wp := wp }

structure Loc where
  al : Float
  be : Float
  A : Float
  B : Float
  h11 : Float
  h12 : Float
  h22 : Float
  deriving Inhabited

-- charges F(x) that make (x,y) an equilibrium, and the Hessian of f at those charges
@[inline] def locAt (c : Cfg) (x y : Float) (e : Ev) : Loc :=
  let d := c.d
  let e1 := -e.gx
  let e2 := -e.gy
  let ab := e2 / y
  let B := (ab * x - e1) / d
  let A := ab - B
  let ra2 := x*x + y*y
  let xb := x - d
  let rb2 := xb*xb + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  { al := A * ra2 * ra, be := B * rb2 * rb, A := A, B := B,
    h11 := e.hxx - A*(3.0*x*x/ra2 - 1.0) - B*(3.0*xb*xb/rb2 - 1.0),
    h12 := e.hxy - A*3.0*x*y/ra2 - B*3.0*xb*y/rb2,
    h22 := e.hyy - A*(3.0*y*y/ra2 - 1.0) - B*(3.0*y*y/rb2 - 1.0) }

@[inline] def Loc.inK (l : Loc) : Bool := l.h11 + l.h22 < 0.0 && l.h11*l.h22 - l.h12*l.h12 > 0.0

-- gradient and Hessian of f for FIXED charges (al, be)
structure Fx where
  f : Float
  gx : Float
  gy : Float
  h11 : Float
  h12 : Float
  h22 : Float
  deriving Inhabited

def fAt (c : Cfg) (al be x y : Float) : Fx :=
  let e := evalP c x y
  let d := c.d
  let ra2 := x*x + y*y
  let xb := x - d
  let rb2 := xb*xb + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let A := al / (ra2*ra)
  let B := be / (rb2*rb)
  { f := e.p - al/ra - be/rb,
    gx := e.gx + A*x + B*xb,
    gy := e.gy + A*y + B*y,
    h11 := e.hxx - A*(3.0*x*x/ra2 - 1.0) - B*(3.0*xb*xb/rb2 - 1.0),
    h12 := e.hxy - A*3.0*x*y/ra2 - B*3.0*xb*y/rb2,
    h22 := e.hyy - A*(3.0*y*y/ra2 - 1.0) - B*(3.0*y*y/rb2 - 1.0) }

-- Newton for grad f = 0 at fixed charges; returns (x, y, |grad|, ok)
def newton (c : Cfg) (al be x0 y0 : Float) (iters : Nat) :
    Float × Float × Float × Bool := Id.run do
  let mut x := x0
  let mut y := y0
  let mut ok := true
  for _ in [0:iters] do
    let s := fAt c al be x y
    let det := s.h11*s.h22 - s.h12*s.h12
    if det == 0.0 || det.isNaN then
      ok := false
      break
    let dx := -( s.h22*s.gx - s.h12*s.gy) / det
    let dy := -(-s.h12*s.gx + s.h11*s.gy) / det
    -- damp large steps
    let st := Float.sqrt (dx*dx + dy*dy)
    let sc := if st > 0.05 then 0.05/st else 1.0
    x := x + sc*dx
    y := y + sc*dy
  let s := fAt c al be x y
  let g := Float.sqrt (s.gx*s.gx + s.gy*s.gy)
  return (x, y, g, ok && !g.isNaN)

-- ---------------------------------------------------------------- rng (xorshift64*)
@[inline] def rstep (g : UInt64) : UInt64 :=
  let g := g ^^^ (g >>> 12)
  let g := g ^^^ (g <<< 25)
  g ^^^ (g >>> 27)

@[inline] def rfl01 (g : UInt64) : Float :=
  ((g * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

def minEig (a b cc : Float) : Float :=
  let m := 0.5*(a + cc)
  let dd := Float.sqrt (0.25*(a - cc)*(a - cc) + b*b)
  m - dd
def maxAbsEig (a b cc : Float) : Float :=
  let m := 0.5*(a + cc)
  let dd := Float.sqrt (0.25*(a - cc)*(a - cc) + b*b)
  max (Float.abs (m - dd)) (Float.abs (m + dd))

def fmax (a b : Float) : Float := if a > b then a else b
def fmin (a b : Float) : Float := if a < b then a else b

-- random configuration: kind 0 = two-sided, 1 = one-sided (all sites in H+)
def randCfg (g0 : UInt64) (m : Nat) (kind : Nat) : Cfg × UInt64 := Id.run do
  let mut g := g0
  let mut ps : Array Site := #[]
  for k in [0:m] do
    g := rstep g
    let x := -3.0 + 8.0 * rfl01 g
    g := rstep g
    let h := Float.exp (-3.5 + 5.0 * rfl01 g)      -- height 0.03 .. 4.5
    g := rstep g
    let sgn := if kind == 1 then 1.0
      else if kind == 2 then
        (if k == 0 then 1.0 else if k == 1 then -1.0 else (if rfl01 g < 0.5 then 1.0 else -1.0))
      else (if rfl01 g < 0.5 then 1.0 else -1.0)
    g := rstep g
    let q := Float.exp (-3.0 + 6.0 * rfl01 g)
    ps := ps.push { x := x, y := sgn*h, q := q }
  return ({ d := 2.0, ps := ps }, g)

def sci (x : Float) : String :=
  if x == 0.0 then "0" else if x.isNaN then "NaN" else
  let ax := Float.abs x
  let e := Float.floor (Float.log10 ax)
  let m := x / Float.pow 10.0 e
  s!"{m}e{e.toInt64}"

-- ================================================================ mode ident
def runIdent (m n cfgs : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let mut eP1 := 0.0
  let mut eTr := 0.0
  let mut nP2 := 0
  let mut minP2 := 1.0e300
  let mut minP2raw := 1.0e300
  let mut nP2out := 0
  let mut minP2out := 1.0e300
  let mut eP3 := 0.0
  let mut nK := 0
  let mut badSign := 0
  let mut eP5 := 0.0
  let mut nP6 := 0
  let mut badP6 := 0
  let mut minP6slack := 1.0e300
  let mut eP9 := 0.0
  let mut eP9m := 0.0
  let mut eF := 0.0
  let mut eE1 := 0.0
  let mut mism := 0
  let mut eP10 := 0.0
  let mut allPos := 0
  let mut allPosNotK := 0
  for _ in [0:cfgs] do
    let (c, g1) := randCfg g m 0
    g := g1
    let d := c.d
    for _ in [0:n] do
      g := rstep g
      let x := -4.0 + 10.0 * rfl01 g
      g := rstep g
      let y := -4.0 + 8.0 * rfl01 g
      if Float.abs y < 1e-3 then continue
      let e := evalP c x y
      let l := locAt c x y e
      let ra2 := x*x + y*y
      let xb := x - d
      let rb2 := xb*xb + y*y
      let ra := Float.sqrt ra2
      let rb := Float.sqrt rb2
      let W := e.wp - l.A - l.B
      -- P1
      eP1 := fmax eP1
        (Float.abs (y*W - e.yy) / (Float.abs y * (e.wp + Float.abs l.A + Float.abs l.B)))
      eTr := fmax eTr (Float.abs (l.h11 + l.h22 - W) / (e.wp + Float.abs l.A + Float.abs l.B))
      -- gradient check of the charges
      let s := fAt c l.al l.be x y
      eF := fmax eF
        (Float.sqrt (s.gx*s.gx + s.gy*s.gy) / (Float.sqrt (e.gx*e.gx + e.gy*e.gy) + 1e-300))
      -- P2: Hessian of P in t = (ra^2, rb^2) by the chain rule
      let gsum := e.gy / (2.0*y)
      let gb := (x*e.gy/y - e.gx) / (2.0*d)
      let ga := gsum - gb
      let m11 := e.hxx - 2.0*gsum
      let m12 := e.hxy
      let m22 := e.hyy - 2.0*gsum
      let k := 1.0/(2.0*y*d)
      let r11 := k*y
      let r12 := -k*y
      let r21 := k*(d - x)
      let r22 := k*x
      -- T = R^T M R
      let c11 := m11*r11 + m12*r21
      let c12 := m11*r12 + m12*r22
      let c21 := m12*r11 + m22*r21
      let c22 := m12*r12 + m22*r22
      let paa := r11*c11 + r21*c21
      let pab := r11*c12 + r21*c22
      let pbb := r12*c12 + r22*c22
      let sc := maxAbsEig paa pab pbb
      let q11 := paa - 3.0*ga*ga/e.p
      let q12 := pab - 3.0*ga*gb/e.p
      let q22 := pbb - 3.0*gb*gb/e.p
      let me := minEig q11 q12 q22 / sc
      if y * e.yy <= 0.0 then
        nP2 := nP2 + 1
        minP2 := fmin minP2 me
        minP2raw := fmin minP2raw (minEig paa pab pbb / sc)
      else
        nP2out := nP2out + 1
        minP2out := fmin minP2out me
      -- P3 formula
      let nx := -y/ra
      let ny := x/ra
      let mut sw := 0.0
      let mut cplus := 0.0
      for st in c.ps do
        let dx := x - st.x
        let dy := y - st.y
        let r2 := dx*dx + dy*dy
        let r := Float.sqrt r2
        let w := st.q/(r2*r)
        let en := (dx*nx + dy*ny)/r
        sw := sw + w*en*en
        cplus := cplus + 3.0*st.q*dy*dy/(r2*r2*r)
      let ebn := (xb*nx + y*ny)/rb
      let lhs := nx*nx*l.h11 + 2.0*nx*ny*l.h12 + ny*ny*l.h22
      let rhs := 3.0*sw - W - 3.0*l.B*ebn*ebn
      let scH := maxAbsEig l.h11 l.h12 l.h22 + e.wp
      eP3 := fmax eP3 (Float.abs (lhs - rhs)/scH)
      if l.inK then
        nK := nK + 1
        if !(l.al > 0.0 && l.be > 0.0) then badSign := badSign + 1
      -- P5
      let g1 := (1.0/ra2 - 1.0/rb2)/d
      let g2 := ((d - x)/ra2 + x/rb2)/d
      let e1 := -e.gx
      let e2 := -e.gy
      let rhs5 := cplus - W*(1.0 - 3.0*y*y*g2) - 3.0*y*y*(e1*g1 + e.wp*g2)
      eP5 := fmax eP5 (Float.abs (l.h22 - rhs5)/scH)
      -- P6
      if W < 0.0 then
        nP6 := nP6 + 1
        let sphi := Float.abs y / ra
        let rhs6 := (Float.abs e.yy / ra - 3.0*d*(Float.abs e1 + Float.abs e2)/rb2)/sphi
        let slack := (lhs - rhs6)/scH
        minP6slack := fmin minP6slack slack
        if slack < -1e-9 then badP6 := badP6 + 1
      -- P9: Kelvin moments
      let asx := (0.0 - x)/ra2
      let asy := (0.0 - y)/ra2
      let bsx := (d - x)/rb2
      let bsy := (0.0 - y)/rb2
      let detT := asx*bsy - asy*bsx
      let mut d11 := 0.0
      let mut d12 := 0.0
      let mut d22 := 0.0
      let mut ma := 0.0
      for st in c.ps do
        let dx := st.x - x
        let dy := st.y - y
        let r2 := dx*dx + dy*dy
        let mk := st.q / Float.sqrt r2
        let yx := dx/r2
        let yyv := dy/r2
        let ba := (yx*bsy - yyv*bsx)/detT
        let bb := (asx*yyv - asy*yx)/detT
        ma := ma + mk*ba
        d11 := d11 + mk*(ba*asx*asx + bb*bsx*bsx - yx*yx)
        d12 := d12 + mk*(ba*asx*asy + bb*bsx*bsy - yx*yyv)
        d22 := d22 + mk*(ba*asy*asy + bb*bsy*bsy - yyv*yyv)
      let trD := d11 + d22
      let e9 := fmax (Float.abs (-l.h11/3.0 - (d11 - trD/3.0)))
        (fmax (Float.abs (-l.h12/3.0 - d12)) (Float.abs (-l.h22/3.0 - (d22 - trD/3.0))))
      eP9 := fmax eP9 (e9/scH)
      eP9m := fmax eP9m (Float.abs (ma - l.al/ra) / (Float.abs ma + e.p))
      -- P15 / E1: Hessian of P in u and the edge weights
      let j11 := -x/(ra2*ra)
      let j12 := -y/(ra2*ra)
      let j21 := -xb/(rb2*rb)
      let j22 := -y/(rb2*rb)
      let dj := j11*j22 - j12*j21
      let s11 := j22/dj
      let s12 := -j12/dj
      let s21 := -j21/dj
      let s22 := j11/dj
      let b11 := l.h11*s11 + l.h12*s21
      let b12 := l.h11*s12 + l.h12*s22
      let b21 := l.h12*s11 + l.h22*s21
      let b22 := l.h12*s12 + l.h22*s22
      let u11 := s11*b11 + s21*b21
      let u12 := s11*b12 + s21*b22
      let u22 := s12*b12 + s22*b22
      let ec := ra2*rb2*pab
      let eb := ra2*(-1.5*ga - ra2*paa - rb2*pab)
      let ea := rb2*(-1.5*gb - ra2*pab - rb2*pbb)
      g := rstep g
      let ep1 := -1.0 + 2.0*rfl01 g
      g := rstep g
      let ep2 := -1.0 + 2.0*rfl01 g
      let da := ep1*ra
      let db := ep2*rb
      let lhsE := u11*ep1*ep1 + 2.0*u12*ep1*ep2 + u22*ep2*ep2
      let t1 := ec*(da - db)*(da - db)
      let t2 := eb*da*da
      let t3 := ea*db*db
      let rhsE := -4.0*(t1 + t2 + t3)
      let scE := 4.0*(Float.abs t1 + Float.abs t2 + Float.abs t3) + Float.abs lhsE + 1e-300
      eE1 := fmax eE1 (Float.abs (lhsE - rhsE)/scE)
      let crit := (ea*eb + eb*ec + ec*ea > 0.0) && (eb + ec > 0.0)
      if crit != l.inK then mism := mism + 1
      -- mixed derivatives G_ab, G_ac, G_bc all positive => K
      if ec > 0.0 && eb > 0.0 && ea > 0.0 then
        allPos := allPos + 1
        if !l.inK then allPosNotK := allPosNotK + 1
      -- P10: hyperbolic form
      for st in c.ps do
        let dx := x - st.x
        let dy := y - st.y
        let r := Float.sqrt (dx*dx + dy*dy)
        if y * st.y < 0.0 then
          -- opposite sides: mirror image pbar = (st.x, -st.y) is on the side of x
          let dm := y + st.y
          let ch := 1.0 + (dx*dx + dm*dm)/(2.0*Float.abs y*Float.abs st.y)
          let dist := Float.acosh ch
          let v := 1.0/(Float.cosh (dist/2.0) * 2.0*Float.sqrt (Float.abs y*Float.abs st.y))
          eP10 := fmax eP10 (Float.abs (v - 1.0/r)*r)
        else
          let ch := 1.0 + (dx*dx + dy*dy)/(2.0*Float.abs y*Float.abs st.y)
          let dist := Float.acosh ch
          let v := 1.0/(Float.sinh (dist/2.0) * 2.0*Float.sqrt (Float.abs y*Float.abs st.y))
          eP10 := fmax eP10 (Float.abs (v - 1.0/r)*r)
  IO.println s!"ident m={m} cfgs={cfgs} pts/cfg={n} seed={seed}"
  IO.println (s!" P1  max rel err (eta W = Y) = {sci eP1};" ++
    s!"  max rel err (tr H = W) = {sci eTr};  max rel |grad f| at F(x) = {sci eF}")
  IO.println (s!" P2  points with eta*Y<=0: {nP2};" ++
    s!" min eig(Hess_t P - 3 g g^T/P)/scale = {sci minP2};" ++
    s!" min eig(Hess_t P)/scale = {sci minP2raw}; outside: {nP2out} pts, min = {sci minP2out}")
  IO.println (s!" P3  max rel err of n^T H n formula = {sci eP3}; K points = {nK};" ++
    s!" K points with alpha<=0 or beta<=0: {badSign}")
  IO.println s!" P5  max rel err of H_etaeta formula = {sci eP5}"
  IO.println (s!" P6  points with W<0: {nP6}; violations of the lower bound: {badP6};" ++
    s!" min slack/scale = {sci minP6slack}")
  IO.println (s!" P9  max rel err of -H/3 = D - (trD/3) I: {sci eP9};" ++
    s!" of m_a = sum m_k beta_a(y_k): {sci eP9m}")
  IO.println (s!" E1  max rel err of eps^T Hess_u P eps = -4 sum E (delta_i - delta_j)^2:" ++
    s!" {sci eE1}; criterion mismatches vs K: {mism};" ++
    s!" all E>0: {allPos}, of which not in K: {allPosNotK}")
  IO.println s!" P10 max rel err of sech/csch formula = {sci eP10}"

-- ================================================================ mode poisson (B1)
def runPoisson (n nq : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 7) * 0x9E3779B97F4A7C15
  let pi := 3.14159265358979323846
  let mut worst := 0.0
  for i in [0:n] do
    g := rstep g
    let xp := -3.0 + 6.0*rfl01 g
    g := rstep g
    let hp := Float.exp (-2.0 + 3.0*rfl01 g)
    g := rstep g
    let x := -3.0 + 6.0*rfl01 g
    g := rstep g
    let y := -(Float.exp (-3.0 + 4.0*rfl01 g))
    let mut res : Array Float := #[]
    for nn in [nq, 2*nq] do
      let hphi := (pi/2.0)/nn.toFloat
      let hth := (2.0*pi)/nn.toFloat
      let mut sum := 0.0
      for a in [0:nn] do
        let phi := (a.toFloat + 0.5)*hphi
        let rho := hp*Float.tan phi
        let sp := Float.sin phi
        for b in [0:nn] do
          let th := (b.toFloat + 0.5)*hth
          let ox := xp + rho*Float.cos th
          let oz := rho*Float.sin th
          let dx := x - ox
          let dist := Float.sqrt (dx*dx + y*y + oz*oz)
          sum := sum + sp/dist
      res := res.push (sum*hphi*hth/(2.0*pi))
    let exact := 1.0/Float.sqrt ((x - xp)*(x - xp) + (y - hp)*(y - hp))
    let e1 := Float.abs (res[0]! - exact)/exact
    let e2 := Float.abs (res[1]! - exact)/exact
    worst := fmax worst e2
    IO.println (s!" poisson #{i}: p=({xp},{hp}) x=({x},{y}) exact 1/|x-p|={exact}" ++
      s!"  quad(N={nq})={res[0]!} relerr={sci e1}  quad(N={2*nq})={res[1]!} relerr={sci e2}")
  IO.println s!"poisson: worst relative error at N={2*nq}: {sci worst}"

-- ================================================================ mode loc (L1)
def bFun (mu1 mu2 l1 l2 t : Float) : Float :=
  Float.pow t (2.0/3.0) * (l1*l1/((t - mu1)*(t - mu1)) + l2*l2/((t - mu2)*(t - mu2)))
def bPrime (mu1 mu2 l1 l2 t : Float) : Float :=
  let a1 := t - mu1
  let a2 := t - mu2
  (2.0/3.0)*Float.pow t (-1.0/3.0)*(l1*l1/(a1*a1) + l2*l2/(a2*a2))
    - 2.0*Float.pow t (2.0/3.0)*(l1*l1/(a1*a1*a1) + l2*l2/(a2*a2*a2))
def nPoly (mu1 mu2 l1 l2 tau : Float) : Float :=
  let dl := mu2 - mu1
  let a := l1*l1
  let b := l2*l2
  (2.0*a + 2.0*b)*tau*tau*tau*tau + (a*(3.0*mu2 - dl) + b*(6.0*dl + 3.0*mu2))*tau*tau*tau
    + b*(6.0*dl*dl + 9.0*mu2*dl)*tau*tau + b*(2.0*dl*dl*dl + 9.0*mu2*dl*dl)*tau + 3.0*b*mu2*dl*dl*dl

def runLoc (n grid : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 11) * 0x9E3779B97F4A7C15
  let mut signBad := 0
  let mut signN := 0
  let mut eDet := 0.0
  let mut eTr := 0.0
  let mut histA : Array Nat := #[0,0,0,0,0]   -- mu1+2mu2 >= 0
  let mut histB : Array Nat := #[0,0,0,0,0]   -- mu2 >= 0 > mu1+2mu2
  let mut histC : Array Nat := #[0,0,0,0,0]   -- mu2 < 0
  let mut maxRootsN := 0
  for _ in [0:n] do
    g := rstep g
    let m1 := -3.0 + 4.5*rfl01 g
    g := rstep g
    let m2 := -3.0 + 4.5*rfl01 g
    let mu1 := fmin m1 m2
    let mu2 := fmax m1 m2
    g := rstep g
    let l1 := -2.0 + 4.0*rfl01 g
    g := rstep g
    let l2 := (-2.0 + 4.0*rfl01 g) * (if rfl01 (rstep g) < 0.3 then 0.05 else 1.0)
    g := rstep g
    -- (1) sign of B' against sign of -N, and the determinant formula, at a random t > max(mu2,0)
    g := rstep g
    let t := fmax mu2 0.0 + Float.exp (-4.0 + 6.0*rfl01 g)
    let tau := t - mu2
    let bp := bPrime mu1 mu2 l1 l2 t
    let nn := nPoly mu1 mu2 l1 l2 tau
    signN := signN + 1
    if (bp > 0.0) != (nn < 0.0) then
      -- ignore razor-thin cases
      let scl := (l1*l1 + l2*l2)*(tau*tau*tau*tau + 1.0)
      if Float.abs nn > 1e-9*scl then signBad := signBad + 1
    let w1 := l1/(t - mu1)
    let w2 := l2/(t - mu2)
    let wn2 := w1*w1 + w2*w2
    let wn := Float.sqrt wn2
    let eps := t*wn2*wn
    let h11 := mu1 + eps*(3.0*w1*w1/(wn2*wn2*wn) - 1.0/(wn2*wn))
    let h12 := eps*3.0*w1*w2/(wn2*wn2*wn)
    let h22 := mu2 + eps*(3.0*w2*w2/(wn2*wn2*wn) - 1.0/(wn2*wn))
    let detD := h11*h22 - h12*h12
    let detF := (t - mu1)*(t - mu2)*(3.0*Float.pow t (1.0/3.0)/(2.0*wn2))*bp
    eDet := fmax eDet (Float.abs (detD - detF)/(Float.abs detD + Float.abs detF + 1e-300))
    eTr := fmax eTr (Float.abs (h11 + h22 - (mu1 + mu2 + t))/(Float.abs mu1 + Float.abs mu2 + t))
    -- also the gradient: M w + L - eps w/|w|^3 = 0
    -- (2) count maxima for a random eps: upward crossings of B through eps^(2/3)
    -- on (max(mu2,0), -mu1-mu2)
    let lo := fmax mu2 0.0
    let hi := -mu1 - mu2
    g := rstep g
    let epsr := Float.exp (-9.0 + 11.0*rfl01 g)
    let lev := Float.pow epsr (2.0/3.0)
    let mut cnt := 0
    if hi > lo then
      -- geometric grid in s = t - lo from 1e-7*(hi-lo) to (hi-lo)
      let span := hi - lo
      let mut prev := bFun mu1 mu2 l1 l2 (lo + span*1e-9) - lev
      for i in [1:grid+1] do
        let fr := i.toFloat/grid.toFloat
        -- mix: half geometric near lo, then linear
        let s := if fr < 0.5 then
            span*Float.exp (Float.log 1e-9 + (Float.log 1e-2 - Float.log 1e-9)*(fr/0.5))
          else span*(1e-2 + (1.0 - 1e-2)*((fr - 0.5)/0.5))
        let cur := bFun mu1 mu2 l1 l2 (lo + s) - lev
        if prev < 0.0 && cur >= 0.0 then cnt := cnt + 1
        prev := cur
    let ci := if cnt > 4 then 4 else cnt
    if mu1 + 2.0*mu2 >= 0.0 then histA := histA.modify ci (· + 1)
    else if mu2 >= 0.0 then histB := histB.modify ci (· + 1)
    else histC := histC.modify ci (· + 1)
    -- (3) number of sign changes of N on tau > 0 (for the Descartes count)
    let mut rc := 0
    let mut pv := nPoly mu1 mu2 l1 l2 1e-9
    for i in [1:2001] do
      let tauv := Float.exp (Float.log 1e-9 + (Float.log 1e3 - Float.log 1e-9)*(i.toFloat/2000.0))
      let cv := nPoly mu1 mu2 l1 l2 tauv
      if (pv < 0.0) != (cv < 0.0) then rc := rc + 1
      pv := cv
    if rc > maxRootsN then maxRootsN := rc
  IO.println s!"loc n={n} grid={grid} seed={seed}"
  IO.println (s!" sign(B') vs sign(-N): {signN} tests, {signBad} disagreements;" ++
    s!" max rel err of det formula {sci eDet}; of trace {sci eTr}")
  IO.println (s!" maxima counts 0,1,2,3,4+: (i) mu1+2mu2>=0: {histA};" ++
    s!" (ii) mu2>=0>mu1+2mu2: {histB}; (iii) mu2<0: {histC};" ++
    s!" max sign changes of N on tau>0: {maxRootsN}")

-- ================================================================ mode c3: maxima on both sides?
-- For a configuration, raster K in both half-planes, bin F(x) in (log alpha, log beta); a bin hit
-- from both sides is a candidate; confirm by Newton at the charges of the H+ point.
def nb : Nat := 400
def binOf (v : Float) : Nat :=
  -- log range [-14, 6], width 0.05
  let t := (Float.log v + 14.0)/0.05
  if t < 0.0 then 0 else if t >= 399.0 then 399 else t.toUInt64.toNat

structure Hit where
  ok : Bool
  al : Float
  be : Float
  x1 : Float
  y1 : Float
  x2 : Float
  y2 : Float
  deriving Inhabited

def isMax (c : Cfg) (al be x y : Float) : Bool :=
  let s := fAt c al be x y
  s.h11 + s.h22 < 0.0 && s.h11*s.h22 - s.h12*s.h12 > 0.0

def c3Cfg (c : Cfg) (nx ny : Nat) (x0 x1 ymax : Float) : (Nat × Nat × Nat × Hit) := Id.run do
  -- returns (#K+ cells, #K- cells, #candidate bins, first confirmed hit)
  let mut binP : FloatArray := FloatArray.mk (Array.replicate 2 0.0)
  let mut binI : Array Nat := Array.replicate (nb*nb) 0
  let mut hasP : ByteArray := ByteArray.mk (Array.replicate (nb*nb) 0)
  let mut kp := 0
  let mut km := 0
  let hx := (x1 - x0)/nx.toFloat
  let hy := ymax/ny.toFloat
  -- pass 1: upper half-plane
  for j in [0:ny] do
    let y := (j.toFloat + 0.5)*hy
    for i in [0:nx] do
      let x := x0 + (i.toFloat + 0.37)*hx
      let e := evalP c x y
      if e.yy < 0.0 then
        let l := locAt c x y e
        if l.inK && l.al > 0.0 && l.be > 0.0 then
          kp := kp + 1
          let b := binOf l.al * nb + binOf l.be
          if hasP[b]! == 0 then
            hasP := hasP.set! b 1
            binI := binI.set! b (binP.size/2)
            binP := binP.push x
            binP := binP.push y
  let mut cand := 0
  let mut hit : Hit :=
    { ok := false, al := 0.0, be := 0.0, x1 := 0.0, y1 := 0.0, x2 := 0.0, y2 := 0.0 }
  if kp == 0 then return (0, 0, 0, hit)
  -- pass 2: lower half-plane
  for j in [0:ny] do
    let y := -(j.toFloat + 0.5)*hy
    for i in [0:nx] do
      let x := x0 + (i.toFloat + 0.37)*hx
      let e := evalP c x y
      if e.yy > 0.0 then
        let l := locAt c x y e
        if l.inK && l.al > 0.0 && l.be > 0.0 then
          km := km + 1
          let ia := binOf l.al
          let ib := binOf l.be
          -- look in the 3x3 neighbourhood of bins
          for da in [0:3] do
            for db in [0:3] do
              let a2 := ia + da
              let b2 := ib + db
              if a2 >= 1 && b2 >= 1 && a2 - 1 < nb && b2 - 1 < nb then
                let b := (a2 - 1)*nb + (b2 - 1)
                if hasP[b]! == 1 && !hit.ok then
                  cand := cand + 1
                  if cand < 4000 then
                    let xp := binP[2*binI[b]!]!
                    let yp := binP[2*binI[b]!+1]!
                    -- charges of the lower point; look for a maximum in H+ near (xp, yp)
                    let (xn, yn, gn, okn) := newton c l.al l.be xp yp 60
                    if okn && gn < 1e-11 && yn > 1e-6 && isMax c l.al l.be xn yn then
                      -- lower point is an exact equilibrium at its own charges; polish anyway
                      let (xm, ym, gm, okm) := newton c l.al l.be x y 5
                      if okm && gm < 1e-11 && ym < -1e-6 && isMax c l.al l.be xm ym then
                        hit := { ok := true, al := l.al, be := l.be,
                                 x1 := xn, y1 := yn, x2 := xm, y2 := ym }
  return (kp, km, cand, hit)

def cfgStr (c : Cfg) (al be : Float) : String := Id.run do
  let mut s := s!"CFG 0 0 0 {-al} {c.d} 0 0 {-be}"
  for st in c.ps do
    s := s ++ s!" {st.x} {st.y} 0 {st.q}"
  return s

def runC3 (m cfgs nx : Nat) (seed kind : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 13) * 0x9E3779B97F4A7C15
  let mut nBoth := 0
  let mut nCand := 0
  let mut nHit := 0
  for ci in [0:cfgs] do
    let (c, g1) := randCfg g m kind
    g := g1
    let (kp, km, cand, hit) := c3Cfg c nx (nx*5/12) (-5.0) 7.0 5.0
    if kp > 0 && km > 0 then nBoth := nBoth + 1
    if cand > 0 then nCand := nCand + 1
    if hit.ok then
      nHit := nHit + 1
      let s1 := fAt c hit.al hit.be hit.x1 hit.y1
      let s2 := fAt c hit.al hit.be hit.x2 hit.y2
      IO.println s!"HIT cfg#{ci} K+={kp} K-={km}: alpha={sci hit.al} beta={sci hit.be}"
      IO.println (s!"   max in H+ at ({hit.x1},{hit.y1}):" ++
        s!" |grad|={sci (Float.sqrt (s1.gx*s1.gx+s1.gy*s1.gy))} tr={sci (s1.h11+s1.h22)}" ++
        s!" det={sci (s1.h11*s1.h22-s1.h12*s1.h12)} f={s1.f}")
      IO.println (s!"   max in H- at ({hit.x2},{hit.y2}):" ++
        s!" |grad|={sci (Float.sqrt (s2.gx*s2.gx+s2.gy*s2.gy))} tr={sci (s2.h11+s2.h22)}" ++
        s!" det={sci (s2.h11*s2.h22-s2.h12*s2.h12)} f={s2.f}")
      IO.println s!"   {cfgStr c hit.al hit.be}"
  IO.println (s!"c3: m={m} kind={kind} cfgs={cfgs} grid={nx}x{nx*5/12} per half-plane," ++
    s!" seed={seed}: configurations with K on both sides: {nBoth};" ++
    s!" with a candidate bin: {nCand}; CONFIRMED maxima on both sides: {nHit}")

-- ================================================================ mode psym
-- Point-symmetric family: p1 = (x1, h), p2 = (d - x1, -h), equal charges q = 1, d = 2.
-- Rotation by pi about (1,0) swaps a and b and the half-planes; so K+ = rot(K-) and
-- F(K+) = swap(F(K-)).  A point of K- with alpha(x) = beta(x) gives maxima on both sides.
def runPsym (n1 n2 nx : Nat) : IO Unit := do
  let mut nNonEmpty := 0
  let mut nBothSigns := 0
  let mut nOverlap := 0
  for i in [0:n1] do
    for j in [0:n2] do
      let x1 := -5.0 + 6.0*(i.toFloat + 0.5)/n1.toFloat          -- x1 in (-5, 1)
      let h := Float.exp (-3.0 + 5.0*(j.toFloat + 0.5)/n2.toFloat)   -- 0.05 .. 7.4
      let c : Cfg :=
        { d := 2.0, ps := #[{ x := x1, y := h, q := 1.0 }, { x := 2.0 - x1, y := -h, q := 1.0 }] }
      let ny := nx*5/12
      let hx := 14.0/nx.toFloat
      let hy := 6.0/ny.toFloat
      let mut cnt := 0
      let mut lo := 1.0e300
      let mut hi := -1.0e300
      let mut las : Array Float := #[]
      let mut lbs : Array Float := #[]
      for jj in [0:ny] do
        let y := -(jj.toFloat + 0.5)*hy
        for ii in [0:nx] do
          let x := -6.0 + (ii.toFloat + 0.37)*hx
          let e := evalP c x y
          if e.yy > 0.0 then
            let l := locAt c x y e
            if l.inK then
              cnt := cnt + 1
              let r := Float.log (l.al/l.be)
              if r < lo then lo := r
              if r > hi then hi := r
              if las.size < 3000 || (cnt % 7 == 0 && las.size < 6000) then
                las := las.push (Float.log l.al)
                lbs := lbs.push (Float.log l.be)
      if cnt > 0 then
        nNonEmpty := nNonEmpty + 1
        -- distance in log space between F(K-) and swap(F(K-))
        let mut dmin := 1.0e300
        for p in [0:las.size] do
          for q in [0:las.size] do
            let da := las[p]! - lbs[q]!
            let db := lbs[p]! - las[q]!
            let dd := da*da + db*db
            if dd < dmin then dmin := dd
        let both := lo < 0.0 && hi > 0.0
        if both then nBothSigns := nBothSigns + 1
        if Float.sqrt dmin < 0.05 then nOverlap := nOverlap + 1
        if both || Float.sqrt dmin < 0.3 then
          IO.println (s!" x1={x1} h={h}: K- cells={cnt} log(alpha/beta) in [{lo},{hi}]" ++
            s!" dist(F(K-),swap F(K-))={Float.sqrt dmin}{if both then "  BOTH SIGNS" else ""}")
  IO.println (s!"psym: grid {n1}x{n2}, raster {nx}:" ++
    s!" configurations with K- nonempty: {nNonEmpty};" ++
    s!" with both signs of alpha-beta on K-: {nBothSigns}; with image distance < 0.05: {nOverlap}")

-- ================================================================ mode ya
-- Y(a) = 0: does K reach the negative site a?  m = 2, one site each side, q2 chosen with Y(a) = 0.
def runYa (cfgs : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 17) * 0x9E3779B97F4A7C15
  let pi := 3.14159265358979323846
  let mut reach := 0
  let mut reachGen := 0
  for ci in [0:cfgs] do
    g := rstep g
    let x1 := -3.0 + 8.0*rfl01 g
    g := rstep g
    let h1 := Float.exp (-2.0 + 3.5*rfl01 g)
    g := rstep g
    let x2 := -3.0 + 8.0*rfl01 g
    g := rstep g
    let h2 := Float.exp (-2.0 + 3.5*rfl01 g)
    let r1 := Float.sqrt (x1*x1 + h1*h1)
    let r2 := Float.sqrt (x2*x2 + h2*h2)
    let q2 := h1*r2*r2*r2/(h2*r1*r1*r1)
    let c0 : Cfg :=
      { d := 2.0, ps := #[{ x := x1, y := h1, q := 1.0 }, { x := x2, y := -h2, q := q2 }] }
    -- generic comparison: the same with q2 doubled (Y(a) != 0)
    let c1 : Cfg :=
      { d := 2.0, ps := #[{ x := x1, y := h1, q := 1.0 }, { x := x2, y := -h2, q := 2.0*q2 }] }
    let mut cnts : Array Nat := #[]
    let mut cntsG : Array Nat := #[]
    for rho in [1e-2, 1e-4, 1e-6] do
      let mut k0 := 0
      let mut k1 := 0
      for i in [0:7200] do
        let phi := 2.0*pi*(i.toFloat + 0.5)/7200.0
        let x := rho*Float.cos phi
        let y := rho*Float.sin phi
        let l0 := locAt c0 x y (evalP c0 x y)
        if l0.inK then k0 := k0 + 1
        let l1 := locAt c1 x y (evalP c1 x y)
        if l1.inK then k1 := k1 + 1
      cnts := cnts.push k0
      cntsG := cntsG.push k1
    let all0 := cnts.all (· > 0)
    let allG := cntsG.all (· > 0)
    if all0 then reach := reach + 1
    if allG then reachGen := reachGen + 1
    if ci < 8 then
      IO.println (s!" cfg#{ci} p1=({x1},{h1}) q=1 p2=({x2},{-h2}) q2={q2}:" ++
        s!" K angles (of 7200) at rho=1e-2,1e-4,1e-6: Y(a)=0: {cnts};  q2 doubled: {cntsG}")
  IO.println (s!"ya: {cfgs} configurations; K meets the circles of radius 1e-2, 1e-4, 1e-6" ++
    s!" about a in {reach} when Y(a)=0, in {reachGen} when q2 is doubled (Y(a) != 0)")

-- ================================================================ mode yam: Y(a) = 0 with m sites
def runYam (m cfgs : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 19) * 0x9E3779B97F4A7C15
  let pi := 3.14159265358979323846
  let mut reach := 0
  let mut anyR := 0
  let mut shown := 0
  for _ in [0:cfgs] do
    let mut ps : Array Site := #[]
    let mut ya := 0.0
    for _ in [0:m-1] do
      g := rstep g
      let x := -3.0 + 8.0*rfl01 g
      g := rstep g
      let h := Float.exp (-2.5 + 4.0*rfl01 g)
      g := rstep g
      let sg := if rfl01 g < 0.5 then 1.0 else -1.0
      g := rstep g
      let q := Float.exp (-3.0 + 6.0*rfl01 g)
      let r := Float.sqrt (x*x + h*h)
      ya := ya + q*sg*h/(r*r*r)
      ps := ps.push { x := x, y := sg*h, q := q }
    g := rstep g
    let x := -3.0 + 8.0*rfl01 g
    g := rstep g
    let h := Float.exp (-2.5 + 4.0*rfl01 g)
    let r := Float.sqrt (x*x + h*h)
    let sg := if ya > 0.0 then -1.0 else 1.0
    let q := Float.abs ya * r*r*r/h
    ps := ps.push { x := x, y := sg*h, q := q }
    let c : Cfg := { d := 2.0, ps := ps }
    let mut cnts : Array Nat := #[]
    for rho in [1e-3, 1e-5, 1e-7] do
      let mut k0 := 0
      for i in [0:3600] do
        let phi := 2.0*pi*(i.toFloat + 0.5)/3600.0
        let xx := rho*Float.cos phi
        let yy := rho*Float.sin phi
        let l0 := locAt c xx yy (evalP c xx yy)
        if l0.inK then k0 := k0 + 1
      cnts := cnts.push k0
    if cnts.all (· > 0) then
      reach := reach + 1
      if shown < 5 then
        shown := shown + 1
        IO.println s!" REACH: K angles (of 3600) at rho=1e-3,1e-5,1e-7: {cnts}  {cfgStr c 1.0 1.0}"
    if cnts.any (· > 0) then anyR := anyR + 1
  IO.println (s!"yam: m={m}, {cfgs} configurations with Y(a)=0:" ++
    s!" K meets all three circles (rho=1e-3,1e-5,1e-7) about a in {reach};" ++
    s!" at least one circle in {anyR}")

-- ================================================================ refinement for c3 candidates
-- raster K in one half-plane (sgn = +1 or -1) inside a box;
-- returns flat array (x, y, log al, log be)*
def rasterK (c : Cfg) (sgn x0 x1 y0 y1 : Float) (n : Nat) : FloatArray := Id.run do
  let mut out : FloatArray := FloatArray.mk #[]
  for j in [0:n] do
    let ya := y0 + (y1 - y0)*(j.toFloat + 0.5)/n.toFloat      -- |y|
    let y := sgn*ya
    for i in [0:n] do
      let x := x0 + (x1 - x0)*(i.toFloat + 0.37)/n.toFloat
      let e := evalP c x y
      if sgn*e.yy < 0.0 then
        let l := locAt c x y e
        if l.inK && l.al > 0.0 && l.be > 0.0 then
          out := out.push x
          out := out.push y
          out := out.push (Float.log l.al)
          out := out.push (Float.log l.be)
  return out

def bbox (pts : FloatArray) : Float × Float × Float × Float := Id.run do
  let mut x0 := 1.0e300
  let mut x1 := -1.0e300
  let mut y0 := 1.0e300
  let mut y1 := -1.0e300
  for i in [0:pts.size/4] do
    let x := pts[4*i]!
    let y := Float.abs pts[4*i+1]!
    if x < x0 then x0 := x
    if x > x1 then x1 := x
    if y < y0 then y0 := y
    if y > y1 then y1 := y
  return (x0, x1, y0, y1)

-- minimal log-distance between the images of two K rasters, and Newton confirmation
-- from the best pairs
def imgDist (c : Cfg) (kp km : FloatArray) : Float × Hit := Id.run do
  let np := kp.size/4
  let nm := km.size/4
  let sp := if np > 5000 then np/5000 + 1 else 1
  let sm := if nm > 5000 then nm/5000 + 1 else 1
  let mut best := 1.0e300
  let mut bi := 0
  let mut bj := 0
  let mut i := 0
  while i < np do
    let a1 := kp[4*i+2]!
    let b1 := kp[4*i+3]!
    let mut j := 0
    while j < nm do
      let da := a1 - km[4*j+2]!
      let db := b1 - km[4*j+3]!
      let dd := da*da + db*db
      if dd < best then
        best := dd
        bi := i
        bj := j
      j := j + sm
    i := i + sp
  let mut hit : Hit :=
    { ok := false, al := 0.0, be := 0.0, x1 := 0.0, y1 := 0.0, x2 := 0.0, y2 := 0.0 }
  if np > 0 && nm > 0 then
    -- charges of the H- point; Newton in H+ from the H+ point, and the other way round
    let al := Float.exp km[4*bj+2]!
    let be := Float.exp km[4*bj+3]!
    let (xn, yn, gn, okn) := newton c al be kp[4*bi]! kp[4*bi+1]! 200
    if okn && gn < 1e-11 && yn > 1e-7 && isMax c al be xn yn then
      let (xm, ym, gm, okm) := newton c al be km[4*bj]! km[4*bj+1]! 20
      if okm && gm < 1e-11 && ym < -1e-7 && isMax c al be xm ym then
        hit := { ok := true, al := al, be := be, x1 := xn, y1 := yn, x2 := xm, y2 := ym }
    if !hit.ok then
      let al := Float.exp kp[4*bi+2]!
      let be := Float.exp kp[4*bi+3]!
      let (xn, yn, gn, okn) := newton c al be km[4*bj]! km[4*bj+1]! 200
      if okn && gn < 1e-11 && yn < -1e-7 && isMax c al be xn yn then
        let (xm, ym, gm, okm) := newton c al be kp[4*bi]! kp[4*bi+1]! 20
        if okm && gm < 1e-11 && ym > 1e-7 && isMax c al be xm ym then
          hit := { ok := true, al := al, be := be, x1 := xm, y1 := ym, x2 := xn, y2 := yn }
  return (Float.sqrt best, hit)

-- two-level raster of both half-planes; returns (#K+ pts, #K- pts, image distance at level 1,
-- at level 2, hit)
def c3Fine (c : Cfg) (n1 n2 : Nat) : Nat × Nat × Float × Float × Hit := Id.run do
  let nohit : Hit :=
    { ok := false, al := 0.0, be := 0.0, x1 := 0.0, y1 := 0.0, x2 := 0.0, y2 := 0.0 }
  let kp := rasterK c 1.0 (-6.0) 8.0 0.0 6.0 n1
  if kp.size == 0 then return (0, 0, 1.0e300, 1.0e300, nohit)
  let km := rasterK c (-1.0) (-6.0) 8.0 0.0 6.0 n1
  if km.size == 0 then return (kp.size/4, 0, 1.0e300, 1.0e300, nohit)
  let (d1, h1) := imgDist c kp km
  if h1.ok then return (kp.size/4, km.size/4, d1, d1, h1)
  if d1 > 1.5 then return (kp.size/4, km.size/4, d1, d1, nohit)
  let (a0, a1, b0, b1) := bbox kp
  let (c0, c1, e0, e1) := bbox km
  let px := 14.0/n1.toFloat
  let py := 6.0/n1.toFloat
  let kp2 := rasterK c 1.0 (a0 - px) (a1 + px) (fmax (b0 - py) 0.0) (b1 + py) n2
  let km2 := rasterK c (-1.0) (c0 - px) (c1 + px) (fmax (e0 - py) 0.0) (e1 + py) n2
  let (d2, h2) := imgDist c kp2 km2
  return (kp2.size/4, km2.size/4, d1, d2, h2)

def runC3f (m cfgs n1 n2 : Nat) (seed kind : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 13) * 0x9E3779B97F4A7C15
  let mut nBoth := 0
  let mut nHit := 0
  let mut dbest := 1.0e300
  for ci in [0:cfgs] do
    let (c, g1) := randCfg g m kind
    g := g1
    let (kp, km, d1, d2, hit) := c3Fine c n1 n2
    if kp > 0 && km > 0 then
      nBoth := nBoth + 1
      if d2 < dbest then dbest := d2
      if d2 < 0.5 || hit.ok then
        IO.println (s!" cfg#{ci}: K+ pts={kp} K- pts={km} image distance coarse={d1} fine={d2}" ++
          s!"  {cfgStr c 1.0 1.0}")
    if hit.ok then
      nHit := nHit + 1
      let s1 := fAt c hit.al hit.be hit.x1 hit.y1
      let s2 := fAt c hit.al hit.be hit.x2 hit.y2
      IO.println s!"HIT cfg#{ci}: alpha={hit.al} beta={hit.be}"
      IO.println (s!"   max in H+ at ({hit.x1},{hit.y1}):" ++
        s!" |grad|={sci (Float.sqrt (s1.gx*s1.gx+s1.gy*s1.gy))} tr={sci (s1.h11+s1.h22)}" ++
        s!" det={sci (s1.h11*s1.h22-s1.h12*s1.h12)} f={s1.f}")
      IO.println (s!"   max in H- at ({hit.x2},{hit.y2}):" ++
        s!" |grad|={sci (Float.sqrt (s2.gx*s2.gx+s2.gy*s2.gy))} tr={sci (s2.h11+s2.h22)}" ++
        s!" det={sci (s2.h11*s2.h22-s2.h12*s2.h12)} f={s2.f}")
      IO.println s!"   {cfgStr c hit.al hit.be}"
  IO.println (s!"c3f: m={m} kind={kind} cfgs={cfgs} rasters {n1}, {n2}, seed={seed}:" ++
    s!" K on both sides in {nBoth}; smallest image distance (log units) {dbest};" ++
    s!" CONFIRMED maxima on both sides: {nHit}")

-- ================================================================
-- u-convexity of K in one half-plane
-- midpoint in u = (1/ra, 1/rb) of two points of the half-plane sgn; returns (inU, inK)
def midK (c : Cfg) (sgn xa ya xb yb : Float) : Bool × Bool :=
  let d := c.d
  let ua := 0.5*(1.0/Float.sqrt (xa*xa + ya*ya) + 1.0/Float.sqrt (xb*xb + yb*yb))
  let ub := 0.5*(1.0/Float.sqrt ((xa-d)*(xa-d) + ya*ya) + 1.0/Float.sqrt ((xb-d)*(xb-d) + yb*yb))
  let ra := 1.0/ua
  let rb := 1.0/ub
  let x := (ra*ra - rb*rb + d*d)/(2.0*d)
  let e2 := ra*ra - x*x
  if e2 <= 0.0 then (false, false) else
  let y := sgn*Float.sqrt e2
  let l := locAt c x y (evalP c x y)
  (true, l.inK)

-- two-level raster of K in the half-plane sgn, then `pairs` random pairs;
-- returns (#pts, #pairs, #mid outside U, #mid outside K)
def ucxSide (c : Cfg) (sgn : Float) (n1 n2 pairs : Nat) (g0 : UInt64) (xlo xhi ymax : Float) :
    Nat × Nat × Nat × Nat × UInt64 := Id.run do
  let k1 := rasterK c sgn xlo xhi 0.0 ymax n1
  if k1.size == 0 then return (0, 0, 0, 0, g0)
  let (a0, a1, b0, b1) := bbox k1
  let px := (xhi - xlo)/n1.toFloat
  let py := ymax/n1.toFloat
  let k2 := rasterK c sgn (a0 - px) (a1 + px) (fmax (b0 - py) 0.0) (b1 + py) n2
  let np := k2.size/4
  if np < 2 then return (np, 0, 0, 0, g0)
  let mut g := g0
  let mut outU := 0
  let mut outK := 0
  for _ in [0:pairs] do
    g := rstep g
    let i := (rfl01 g * np.toFloat).toUInt64.toNat % np
    g := rstep g
    let j := (rfl01 g * np.toFloat).toUInt64.toNat % np
    let (inU, inK) := midK c sgn k2[4*i]! k2[4*i+1]! k2[4*j]! k2[4*j+1]!
    if !inU then outU := outU + 1
    else if !inK then outK := outK + 1
  return (np, pairs, outU, outK, g)

def runR4 (n1 n2 pairs : Nat) : IO Unit := do
  let c : Cfg := { d := 2.0, ps := #[{ x := -1.4507, y := 0.9478, q := 0.0950 },
    { x := 2.5619, y := 0.9799, q := 0.2160 }, { x := 0.3212, y := -1.1403, q := 10.816 }] }
  for sgn in [1.0, -1.0] do
    let (np, pr, oU, oK, _) := ucxSide c sgn n1 n2 pairs 0x1234567 (-8.0) 10.0 8.0
    IO.println (s!"r4: half-plane sgn={sgn}: K points {np}; pairs {pr};" ++
      s!" midpoints (in u) outside U: {oU}; inside U but outside K: {oK}")

-- one-sided configurations with wide ranges
def runC1 (m cfgs n1 n2 pairs : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 29) * 0x9E3779B97F4A7C15
  let mut nK := 0
  let mut totPairs := 0
  let mut totU := 0
  let mut totK := 0
  let mut badCfg := 0
  for ci in [0:cfgs] do
    let mut ps : Array Site := #[]
    for _ in [0:m] do
      g := rstep g
      let x := -8.0 + 18.0*rfl01 g
      g := rstep g
      let h := Float.exp (-4.5 + 7.0*rfl01 g)      -- 0.011 .. 12
      g := rstep g
      let q := Float.exp (-5.0 + 10.0*rfl01 g)
      ps := ps.push { x := x, y := h, q := q }
    let c : Cfg := { d := 2.0, ps := ps }
    let (np, pr, oU, oK, g1) := ucxSide c (-1.0) n1 n2 pairs g (-14.0) 16.0 24.0
    g := g1
    if np >= 50 then
      nK := nK + 1
      totPairs := totPairs + pr
      totU := totU + oU
      totK := totK + oK
      if oU + oK > 0 then
        badCfg := badCfg + 1
        IO.println (s!" NONCONVEX cfg#{ci}: K pts {np}, pairs {pr}," ++
          s!" outside U {oU}, outside K {oK}  {cfgStr c 1.0 1.0}")
  IO.println (s!"c1: one-sided m={m}, {cfgs} configurations" ++
    s!" (x in (-8,10), heights 0.011..12, charges e^-5..e^5), rasters {n1},{n2}:" ++
    s!" {nK} with >= 50 K points; pairs {totPairs}; midpoints outside U {totU};" ++
    s!" inside U but outside K {totK}; configurations with a failure {badCfg}")

-- ================================================================
-- mode c3opt: hill-climb on the image distance
def c3Obj (c : Cfg) (n1 n2 : Nat) : Float × Nat × Nat × Hit := Id.run do
  let nohit : Hit :=
    { ok := false, al := 0.0, be := 0.0, x1 := 0.0, y1 := 0.0, x2 := 0.0, y2 := 0.0 }
  let kp := rasterK c 1.0 (-6.0) 8.0 0.0 6.0 n1
  if kp.size == 0 then return (1.0e300, 0, 0, nohit)
  let km := rasterK c (-1.0) (-6.0) 8.0 0.0 6.0 n1
  if km.size == 0 then return (1.0e300, kp.size/4, 0, nohit)
  let (a0, a1, b0, b1) := bbox kp
  let (c0, c1, e0, e1) := bbox km
  let px := 14.0/n1.toFloat
  let py := 6.0/n1.toFloat
  let kp2 := rasterK c 1.0 (a0 - px) (a1 + px) (fmax (b0 - py) 0.0) (b1 + py) n2
  let km2 := rasterK c (-1.0) (c0 - px) (c1 + px) (fmax (e0 - py) 0.0) (e1 + py) n2
  let (d2, h2) := imgDist c kp2 km2
  return (d2, kp2.size/4, km2.size/4, h2)

def runC3opt (start steps n1 n2 : Nat) (seed : Nat) : IO Unit := do
  let mut g : UInt64 := (seed.toUInt64 + 31) * 0x9E3779B97F4A7C15
  let mut c : Cfg :=
    if start == 0 then { d := 2.0, ps := #[{ x := -0.296348, y := 0.483288, q := 0.053329 },
      { x := -2.009004, y := -0.605610, q := 0.435203 },
      { x := 1.341104, y := 0.112105, q := 0.564659 }] }
    else if start == 1 then { d := 2.0, ps := #[{ x := 0.282821, y := 0.061545, q := 4.879623 },
      { x := 3.629971, y := -1.403249, q := 2.068733 },
      { x := 2.965035, y := 0.462706, q := 2.061657 }] }
    else { d := 2.0, ps := #[{ x := 0.046778, y := 0.037849, q := 9.818481 },
      { x := 3.652213, y := -0.604687, q := 5.880348 },
      { x := -0.262928, y := 0.221660, q := 0.055296 }] }
  let (d0, p0, m0, h0) := c3Obj c n1 n2
  let mut best := d0
  IO.println s!"c3opt start={start}: distance {d0}, K+ pts {p0}, K- pts {m0}, hit={h0.ok}"
  let mut found := h0.ok
  let mut hit := h0
  for it in [0:steps] do
    if found then break
    -- perturb one site
    g := rstep g
    let k := (rfl01 g * c.ps.size.toFloat).toUInt64.toNat % c.ps.size
    g := rstep g
    let sc := Float.exp (-5.0 + 3.5*rfl01 g)          -- step scale 0.007 .. 0.22
    g := rstep g
    let dx := sc*(2.0*rfl01 g - 1.0)
    g := rstep g
    let dh := sc*(2.0*rfl01 g - 1.0)
    g := rstep g
    let dq := sc*(2.0*rfl01 g - 1.0)
    let s := c.ps[k]!
    let s' : Site := { x := s.x + dx, y := s.y*Float.exp dh, q := s.q*Float.exp dq }
    let c' : Cfg := { d := c.d, ps := c.ps.set! k s' }
    let (d1, p1, m1, h1) := c3Obj c' n1 n2
    if h1.ok then
      found := true
      hit := h1
      c := c'
      IO.println s!" step {it}: HIT"
    else if d1 < best && p1 >= 200 && m1 >= 200 then
      best := d1
      c := c'
      IO.println s!" step {it}: distance {d1}, K+ pts {p1}, K- pts {m1}  {cfgStr c 1.0 1.0}"
  if found then
    let s1 := fAt c hit.al hit.be hit.x1 hit.y1
    let s2 := fAt c hit.al hit.be hit.x2 hit.y2
    IO.println s!"HIT: alpha={hit.al} beta={hit.be}"
    IO.println (s!"   max in H+ at ({hit.x1},{hit.y1}):" ++
      s!" |grad|={sci (Float.sqrt (s1.gx*s1.gx+s1.gy*s1.gy))} tr={sci (s1.h11+s1.h22)}" ++
      s!" det={sci (s1.h11*s1.h22-s1.h12*s1.h12)} f={s1.f}")
    IO.println (s!"   max in H- at ({hit.x2},{hit.y2}):" ++
      s!" |grad|={sci (Float.sqrt (s2.gx*s2.gx+s2.gy*s2.gy))} tr={sci (s2.h11+s2.h22)}" ++
      s!" det={sci (s2.h11*s2.h22-s2.h12*s2.h12)} f={s2.f}")
    IO.println s!"   {cfgStr c hit.al hit.be}"
  IO.println (s!"c3opt: start={start} steps={steps} rasters {n1},{n2} seed={seed}:" ++
    s!" final image distance {best}; hit={found}")

def getN (args : List String) (i : Nat) (dflt : Nat) : Nat :=
  (args[i]? >>= String.toNat?).getD dflt

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMapCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMapCheck in
def main (args : List String) : IO Unit := do
  match args[0]? with
  | some "ident" => runIdent (getN args 1 3) (getN args 2 2000) (getN args 3 50) (getN args 4 1)
  | some "poisson" => runPoisson (getN args 1 6) (getN args 2 800) (getN args 3 1)
  | some "loc" => runLoc (getN args 1 20000) (getN args 2 4000) (getN args 3 1)
  | some "c3" =>
    runC3 (getN args 1 2) (getN args 2 200) (getN args 3 600) (getN args 4 1) (getN args 5 2)
  | some "psym" => runPsym (getN args 1 30) (getN args 2 20) (getN args 3 400)
  | some "ya" => runYa (getN args 1 200) (getN args 2 1)
  | some "yam" => runYam (getN args 1 3) (getN args 2 200) (getN args 3 1)
  | some "c3f" =>
    runC3f (getN args 1 2) (getN args 2 200) (getN args 3 200) (getN args 4 300) (getN args 5 1)
      (getN args 6 2)
  | some "r4" => runR4 (getN args 1 300) (getN args 2 300) (getN args 3 5000)
  | some "c1" =>
    runC1 (getN args 1 1) (getN args 2 100) (getN args 3 240) (getN args 4 200)
      (getN args 5 4000) (getN args 6 1)
  | some "c3opt" =>
    runC3opt (getN args 1 0) (getN args 2 300) (getN args 3 140) (getN args 4 140)
      (getN args 5 1)
  | _ =>
    IO.println ("modes: ident m pts cfgs seed | poisson n nq seed | loc n grid seed" ++
      " | c3 m cfgs nx seed kind")
