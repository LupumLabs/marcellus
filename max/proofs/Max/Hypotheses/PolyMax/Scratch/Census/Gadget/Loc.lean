/-! # Local models: one charge near a critical point of a background (Lean `Float`, evidence only)

The background is a harmonic quadratic plus cubic plus linear polynomial, extended evenly in z
(P(x, y) - z² ΔP / 2), with one charge eps (default 1) at (ex, ey, 0); `bcensus` finds its
equilibria in a ball of radius R from S starts (half on log shells around the charge, half in
the box; z ≥ 0 representatives; a fifth started in the plane) and `bcount` counts crests (index 2,
off the plane or strict), in-plane crests and light points of index 1. Scale-free units.

`loc S MODE [RHO]`, S starts per grid point:
- `quad` (default): saddle (rho x² - y² + (1 - rho) z²) / 2, rho in 0.1, 0.25, 0.4, 0.6, 0.8, charge
  on an 11 × 11 grid of offsets in [0, 3]²; prints crests, in-plane crests and light index-1
  points per grid point and the histogram of crests (`loc_quad.txt`).
- `fold`: cubic fold x³ / 3 - mu x - y² / 2, mu in 0.3, 0.1, 0, -0.1, eps in 10⁻³ to 0.1,
  17 × 9 offsets (`loc_fold.txt`, a coarse run stopped unfinished).
- `max`: maximum -(rho x² + y²) / 2, rho in 1, 0.5, 0.25, 0.1, 0.03, 11 × 11 offsets in [0, 4]²
  (`loc_max.txt`).
- `ridge`: linear ridge -g x - y² / 2, 13 values of g from 0.01 to 3, charge at (0, d), 16 values
  of d in [0, 3]; prints crests, in-plane crests, light and heavy points (`loc_ridge.txt`).
- `fine RHO`: saddle with the given rho, charge at (ex, ey), ex in 0, 0.1, .., 1, ey in 1.2, 1.23,
  .., 3; the gadget window (`loc_fine_RHO.txt`).

Backs claims C3 (b) (two crests exactly on a window 1.89 ≤ e ≤ ~1.95 to 1.98 of the charge
distance, for rho = 0.03, 0.1, 0.2, 0.3) and C5 (one charge never adds more than two crests in
the saddle, maximum, ridge and fold models) of `reports/Mechanism.txt`. The five modes are the
five drivers `LocMain.lean` to `LocMain5.lean` of the agent, bodies unchanged; `fine` took RHO as
its first argument there.

The census library below is inlined for the Newton step, the eigenvalues and the records of the
equilibria (see the other programs of this directory).

Written in the fifteenth session.
Source: agent `max.Img9lYq6`, built there as `XL.lean` to `XL5.lean`.
See `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/loc.c Max/Hypotheses/PolyMax/Scratch/Census/Gadget/Loc.lean` and
`leanc -O2 $TMPDIR/loc.c -o $TMPDIR/loc` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Loc

structure Cfg where
  px : Array Float
  py : Array Float
  pz : Array Float
  q  : Array Float
deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.q.size
def Cfg.m (c : Cfg) : Nat := c.q.size - 2
def Cfg.Q (c : Cfg) : Float := c.q.foldl (· + ·) 0.0
def Cfg.planar (c : Cfg) : Bool := c.pz.all (· == 0.0)
def Cfg.add (c : Cfg) (x y z q : Float) : Cfg :=
  ⟨c.px.push x, c.py.push y, c.pz.push z, c.q.push q⟩
def Cfg.scaleZ (c : Cfg) (t : Float) : Cfg := { c with pz := c.pz.map (· * t) }
def Cfg.diam (c : Cfg) : Float := Id.run do
  let mut d := 0.0
  for i in [0:c.n] do
    for j in [0:c.n] do
      let dx := c.px[i]! - c.px[j]!; let dy := c.py[i]! - c.py[j]!; let dz := c.pz[i]! - c.pz[j]!
      d := max d (Float.sqrt (dx*dx+dy*dy+dz*dz))
  return d

structure Jet where
  v : Float := 0
  gx : Float := 0
  gy : Float := 0
  gz : Float := 0
  hxx : Float := 0
  hyy : Float := 0
  hzz : Float := 0
  hxy : Float := 0
  hxz : Float := 0
  hyz : Float := 0
  w : Float := 0
  wa : Float := 0
  gs : Float := 0
  dmin : Float := 1e300
deriving Inhabited

def jet (c : Cfg) (x y z : Float) : Jet := Id.run do
  let mut v := 0.0; let mut gx := 0.0; let mut gy := 0.0; let mut gz := 0.0
  let mut hxx := 0.0; let mut hyy := 0.0; let mut hzz := 0.0
  let mut hxy := 0.0; let mut hxz := 0.0; let mut hyz := 0.0
  let mut w := 0.0; let mut wa := 0.0; let mut gs := 0.0; let mut dmin := 1e300
  for k in [0:c.q.size] do
    let dx := x - c.px[k]!; let dy := y - c.py[k]!; let dz := z - c.pz[k]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    let ir := 1.0 / r
    let ir3 := ir*ir*ir
    let ir5 := ir3*ir*ir
    let qk := c.q[k]!
    v := v + qk*ir
    gx := gx - qk*dx*ir3; gy := gy - qk*dy*ir3; gz := gz - qk*dz*ir3
    hxx := hxx + qk*(3.0*dx*dx*ir5 - ir3)
    hyy := hyy + qk*(3.0*dy*dy*ir5 - ir3)
    hzz := hzz + qk*(3.0*dz*dz*ir5 - ir3)
    hxy := hxy + qk*3.0*dx*dy*ir5
    hxz := hxz + qk*3.0*dx*dz*ir5
    hyz := hyz + qk*3.0*dy*dz*ir5
    w := w + qk*ir3; wa := wa + Float.abs qk * ir3; gs := gs + Float.abs qk * ir*ir
    dmin := min dmin r
  return { v, gx, gy, gz, hxx, hyy, hzz, hxy, hxz, hyz, w, wa, gs, dmin }

def Jet.gnorm (j : Jet) : Float := Float.sqrt (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)
def Jet.det (j : Jet) : Float :=
  j.hxx*(j.hyy*j.hzz - j.hyz*j.hyz) - j.hxy*(j.hxy*j.hzz - j.hyz*j.hxz)
    + j.hxz*(j.hxy*j.hyz - j.hyy*j.hxz)

/-- eigenvalues of the symmetric Hessian, ascending (trigonometric method). -/
def Jet.eig (j : Jet) : Float × Float × Float :=
  let p1 := j.hxy*j.hxy + j.hxz*j.hxz + j.hyz*j.hyz
  let tr := (j.hxx + j.hyy + j.hzz) / 3.0
  if p1 == 0.0 then
    let a := j.hxx; let b := j.hyy; let c := j.hzz
    let lo := min a (min b c); let hi := max a (max b c)
    (lo, a + b + c - lo - hi, hi)
  else
    let p2 := (j.hxx-tr)*(j.hxx-tr) + (j.hyy-tr)*(j.hyy-tr) + (j.hzz-tr)*(j.hzz-tr) + 2.0*p1
    let p := Float.sqrt (p2 / 6.0)
    let b11 := (j.hxx - tr)/p; let b22 := (j.hyy - tr)/p; let b33 := (j.hzz - tr)/p
    let b12 := j.hxy/p; let b13 := j.hxz/p; let b23 := j.hyz/p
    let detb := b11*(b22*b33 - b23*b23) - b12*(b12*b33 - b23*b13) + b13*(b12*b23 - b22*b13)
    let r := max (-1.0) (min 1.0 (detb / 2.0))
    let phi := Float.acos r / 3.0
    let pi := 3.141592653589793
    let e1 := tr + 2.0*p*Float.cos phi
    let e3 := tr + 2.0*p*Float.cos (phi + 2.0*pi/3.0)
    let e2 := 3.0*tr - e1 - e3
    (e3, e2, e1)

/-- Newton step: solve H s = g by Cramer. -/
def Jet.step (j : Jet) : Float × Float × Float :=
  let d := j.det
  let a11 := j.hxx; let a12 := j.hxy; let a13 := j.hxz
  let a22 := j.hyy; let a23 := j.hyz; let a33 := j.hzz
  let b1 := j.gx; let b2 := j.gy; let b3 := j.gz
  let s1 := (b1*(a22*a33 - a23*a23) - a12*(b2*a33 - a23*b3) + a13*(b2*a23 - a22*b3)) / d
  let s2 := (a11*(b2*a33 - a23*b3) - b1*(a12*a33 - a23*a13) + a13*(a12*b3 - b2*a13)) / d
  let s3 := (a11*(a22*b3 - b2*a23) - a12*(a12*b3 - b2*a13) + b1*(a12*a23 - a22*a13)) / d
  (s1, s2, s3)

def isFinite (x : Float) : Bool := !(x.isNaN || x.isInf)

/-- damped Newton in R^3 (or in the plane z = 0 when planarOnly). Returns point if converged. -/
def newton (c : Cfg) (x0 y0 z0 : Float) (planarOnly : Bool) (far : Float) :
    Option (Float × Float × Float) := Id.run do
  let mut x := x0; let mut y := y0; let mut z := z0
  let mut conv := 0
  for _ in [0:300] do
    let j := jet c x y z
    let rel := j.gnorm / j.gs
    if !(isFinite rel) then return none
    if rel < 1e-14 then
      conv := conv + 1
      if conv >= 3 then return some (x, y, z)
    let (s1, s2, s3) :=
      if planarOnly then
        let d := j.hxx*j.hyy - j.hxy*j.hxy
        ((j.gx*j.hyy - j.hxy*j.gy)/d, (j.hxx*j.gy - j.hxy*j.gx)/d, 0.0)
      else j.step
    if !(isFinite s1 && isFinite s2 && isFinite s3) then return none
    let sn := Float.sqrt (s1*s1+s2*s2+s3*s3)
    let cap := 0.5 * j.dmin
    let f := if sn > cap then cap / sn else 1.0
    x := x - f*s1; y := y - f*s2; z := z - f*s3
    if Float.sqrt (x*x+y*y+z*z) > far then return none
  let j := jet c x y z
  if j.gnorm / j.gs < 1e-11 then return some (x, y, z) else return none

structure Eq3 where
  x : Float
  y : Float
  z : Float
  v : Float
  w : Float
  wa : Float
  e1 : Float
  e2 : Float
  e3 : Float
  idx : Nat
  ratio : Float
  ua : Float
  ub : Float
  res : Float
  dmin : Float
  hits : Nat
deriving Inhabited

def mkEq (c : Cfg) (x y z : Float) : Eq3 :=
  let j := jet c x y z
  let (e1, e2, e3) := j.eig
  let idx := (if e1 < 0.0 then 1 else 0) + (if e2 < 0.0 then 1 else 0) + (if e3 < 0.0 then 1 else 0)
  let mx := max (Float.abs e1) (max (Float.abs e2) (Float.abs e3))
  let mn := min (Float.abs e1) (min (Float.abs e2) (Float.abs e3))
  let da := Float.sqrt ((x-c.px[0]!)*(x-c.px[0]!) + (y-c.py[0]!)*(y-c.py[0]!)
    + (z-c.pz[0]!)*(z-c.pz[0]!))
  let db := Float.sqrt ((x-c.px[1]!)*(x-c.px[1]!) + (y-c.py[1]!)*(y-c.py[1]!)
    + (z-c.pz[1]!)*(z-c.pz[1]!))
  { x, y, z, v := j.v, w := j.w, wa := j.wa, e1, e2, e3, idx, ratio := mn / mx,
    ua := 1.0/da, ub := 1.0/db, res := j.gnorm / j.gs, dmin := j.dmin, hits := 1 }

/-- light: W <= 1e-9 * Wabs (W = 0 exactly off the plane for coplanar sites). -/
def Eq3.light (e : Eq3) : Bool := e.w <= 1e-9 * e.wa
def Eq3.strict (e : Eq3) : Bool := e.w < -1e-9 * e.wa
def Eq3.crest (e : Eq3) : Bool := e.light && e.idx == 2

-- xorshift random
def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)
def u01 (s : UInt64) : Float := (Float.ofNat ((s >>> 11).toNat)) / 9007199254740992.0

def insertEq (c : Cfg) (eqs : Array Eq3) (x y z : Float) : Array Eq3 := Id.run do
  let j := jet c x y z
  let tol := 1e-6 * j.dmin
  for i in [0:eqs.size] do
    let e := eqs[i]!
    if Float.abs (e.x - x) < tol && Float.abs (e.y - y) < tol && Float.abs (e.z - z) < tol then
      return eqs.set! i { e with hits := e.hits + 1 }
  return eqs.push (mkEq c x y z)

/-- census: S random starts (near sites at log scales, in a box, near the plane), plus grid. -/
def census (c : Cfg) (S : Nat) (seed : UInt64) : Array Eq3 := Id.run do
  let n := c.n
  let D := c.diam
  let mut cx := 0.0; let mut cy := 0.0; let mut cz := 0.0
  for k in [0:n] do
    cx := cx + c.px[k]!/n.toFloat; cy := cy + c.py[k]!/n.toFloat; cz := cz + c.pz[k]!/n.toFloat
  let far := 1e4 * D + Float.sqrt (cx*cx+cy*cy+cz*cz)
  let planar := c.planar
  let mut s : UInt64 := seed * 2654435761 + 88172645463325252
  let mut eqs : Array Eq3 := #[]
  for t in [0:S] do
    s := xs s; let r1 := u01 s
    s := xs s; let r2 := u01 s
    s := xs s; let r3 := u01 s
    s := xs s; let r4 := u01 s
    s := xs s; let r5 := u01 s
    let kind := t % 6
    let (x0, y0, z0) :=
      if kind <= 2 then
        -- near a site, log radius
        let k := (s.toNat / 7) % n
        let rad := D * Float.exp (-9.0 + 10.0*r1)
        let th := 6.283185307179586 * r2
        let cz' := 2.0*r3 - 1.0
        let sz := Float.sqrt (max 0.0 (1.0 - cz'*cz'))
        (c.px[k]! + rad*sz*Float.cos th, c.py[k]! + rad*sz*Float.sin th, c.pz[k]! + rad*cz')
      else if kind == 3 then
        let L := 1.5 * D * Float.exp (3.0 * r4)
        (cx + L*(2.0*r1-1.0), cy + L*(2.0*r2-1.0), cz + L*(2.0*r3-1.0))
      else
        -- near the plane / thin slab, height log scale
        let L := 1.5 * D * Float.exp (1.5 * r4)
        let h := D * Float.exp (-10.0 + 10.0*r5) * (if r3 < 0.5 then -1.0 else 1.0)
        (cx + L*(2.0*r1-1.0), cy + L*(2.0*r2-1.0), cz + h)
    let planarOnly := planar && kind == 5
    let z0' := if planarOnly then 0.0 else z0
    match newton c x0 y0 z0' planarOnly far with
    | some (x, y, z) =>
      let z := if planar && Float.abs z < 1e-13 * D then 0.0 else z
      eqs := insertEq c eqs x y z
    | none => pure ()
  return eqs

/-- canonical u-point key: for planar configurations, mirror pairs (z, -z) give the same u. -/
def sameU (a b : Eq3) : Bool :=
  Float.abs (a.ua - b.ua) < 1e-7 * a.ua && Float.abs (a.ub - b.ub) < 1e-7 * a.ub

def dedupU (es : Array Eq3) : Array Eq3 := Id.run do
  let mut out : Array Eq3 := #[]
  for e in es do
    if !(out.any (sameU e)) then out := out.push e
  return out

structure Summary where
  n1 : Nat
  n2 : Nat
  nOther : Nat
  degOK : Bool
  crests : Nat         -- u-points
  strict : Nat         -- crests with W < 0 (u-points)
  inPlaneCrests : Nat
  offPairs : Nat
  lightIdx1 : Nat      -- u-points, light index 1
  lightIdx1Strict : Nat
  heavy1 : Nat
  heavy2 : Nat
  minRatioAll : Float
  minRatioCrest : Float
  morseCop : Bool       -- coplanar: c - h = -1 - [Q>0]
  morse3 : Int          -- c - h_strict (general position, needs + M4 - S4)
deriving Inhabited

def summarize (c : Cfg) (es : Array Eq3) : Summary := Id.run do
  let n1 := (es.filter (·.idx == 1)).size
  let n2 := (es.filter (·.idx == 2)).size
  let nO := es.size - n1 - n2
  let Q := c.Q
  let sgn : Int := if Q > 0.0 then 1 else if Q < 0.0 then -1 else 0
  let degOK := (n1 : Int) - (n2 : Int) == sgn - ((c.m : Int) - 2)
  let cr := dedupU (es.filter Eq3.crest)
  let st := cr.filter Eq3.strict
  let D := c.diam
  let inP := (cr.filter (fun e => Float.abs e.z < 1e-12 * D)).size
  let h := dedupU (es.filter (fun e => e.light && e.idx == 1))
  let hs := h.filter Eq3.strict
  let hv1 := (es.filter (fun e => !e.light && e.idx == 1)).size
  let hv2 := (es.filter (fun e => !e.light && e.idx == 2)).size
  let mra := es.foldl (fun a e => min a e.ratio) 1.0
  let mrc := cr.foldl (fun a e => min a e.ratio) 1.0
  let qpos : Int := if Q > 0.0 then 1 else 0
  let morseCop := (cr.size : Int) - (h.size : Int) == -1 - qpos
  { n1, n2, nOther := nO, degOK, crests := cr.size, strict := st.size, inPlaneCrests := inP,
    offPairs := cr.size - inP, lightIdx1 := h.size, lightIdx1Strict := hs.size, heavy1 := hv1,
    heavy2 := hv2, minRatioAll := mra, minRatioCrest := mrc, morseCop,
    morse3 := (st.size : Int) - (hs.size : Int) }


-- simple float parser (digits, '.', exponent)
def parseFloat (str : String) : Float := Id.run do
  let cs := str.toList.filter (fun ch => ch != ' ' && ch != '\n' && ch != '\t')
  let mut neg := false
  let mut mant : Nat := 0
  let mut fracDigits : Nat := 0
  let mut inFrac := false
  let mut inExp := false
  let mut expNeg := false
  let mut ex : Nat := 0
  let mut first := true
  for ch in cs do
    if inExp then
      if ch == '-' then expNeg := true
      else if ch == '+' then pure ()
      else ex := ex * 10 + (ch.toNat - '0'.toNat)
    else if ch == 'e' || ch == 'E' then inExp := true
    else if ch == '-' && first then neg := true
    else if ch == '.' then inFrac := true
    else if ch.isDigit then
      mant := mant * 10 + (ch.toNat - '0'.toNat)
      if inFrac then fracDigits := fracDigits + 1
    first := false
  let e : Int := (if expNeg then -(ex : Int) else (ex : Int)) - (fracDigits : Int)
  let v := if e >= 0 then Float.ofScientific mant false e.toNat
    else Float.ofScientific mant true (-e).toNat
  return if neg then -v else v

/-- scientific notation with 15 significant digits -/
def sci (x : Float) : String := Id.run do
  if x == 0.0 then return "0.00000000000000e0"
  if x.isNaN then return "NaN"
  let neg := x < 0.0
  let a := Float.abs x
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mant := a / Float.pow 10.0 (Float.ofInt e)
  if mant >= 10.0 then mant := mant / 10.0; e := e + 1
  if mant < 1.0 then mant := mant * 10.0; e := e - 1
  let mut digits := (Float.round (mant * 1e14)).toUInt64.toNat
  if digits >= 1000000000000000 then digits := digits / 10; e := e + 1
  let ds := toString digits
  let s := (ds.take 1).toString ++ "." ++ (ds.drop 1).toString ++ "e" ++ toString e
  return if neg then "-" ++ s else s

def showEq (e : Eq3) : String :=
  let cls := if e.light then (if e.idx == 2 then "CREST" else "light") else "heavy"
  s!"{cls} idx={e.idx} x=({sci e.x}, {sci e.y}, {sci e.z}) W={sci e.w} " ++
    s!"W/Wabs={sci (e.w/e.wa)} eig=({sci e.e1}, {sci e.e2}, {sci e.e3}) " ++
    s!"min|eig|/max={sci e.ratio} V={sci e.v} u=({sci e.ua}, {sci e.ub}) " ++
    s!"relres={sci e.res} hits={e.hits}"

def showCfg (c : Cfg) : String := Id.run do
  let mut s := ""
  for k in [0:c.n] do
    s := s ++ s!"    site {k}: ({sci c.px[k]!}, {sci c.py[k]!}, {sci c.pz[k]!})  " ++
      s!"q = {sci c.q[k]!}\n"
  return s ++ s!"    Q = {sci c.Q}  m = {c.m}"

def showSum (sm : Summary) : String :=
  s!"crests={sm.crests} (strict W<0: {sm.strict}; in-plane {sm.inPlaneCrests}, " ++
    s!"off-plane pairs/points {sm.offPairs}) lightIdx1={sm.lightIdx1} " ++
    s!"(strict {sm.lightIdx1Strict}) heavy idx1={sm.heavy1} idx2={sm.heavy2} | " ++
    s!"n1={sm.n1} n2={sm.n2} other={sm.nOther} degreeOK={sm.degOK} " ++
    s!"morseCop(c-h=-1-[Q>0])={sm.morseCop} c-h(strict)={sm.morse3} " ++
    s!"minRatioAll={sm.minRatioAll} minRatioCrest={sm.minRatioCrest}"


def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-! Local model: background harmonic quadratic + cubic (even in z) + unit charge at e (in plane). -/

structure Bg where
  a : Float   -- coefficient of x^2/2
  b : Float   -- coefficient of y^2/2
  c : Float   -- coefficient of xy
  -- planar cubic P = p30 x^3 + p21 x^2 y + p12 x y^2 + p03 y^3, extended: P - z^2 (Delta P)/2
  p30 : Float := 0
  p21 : Float := 0
  p12 : Float := 0
  p03 : Float := 0
  ex : Float
  ey : Float
  eps : Float := 1.0
  lx : Float := 0
  ly : Float := 0
deriving Inhabited

-- quadratic: (a x^2 + b y^2 - (a+b) z^2)/2 + c x y ; W_bg = -V_zz = a + b
-- cubic: P(x,y) - z^2 L(x,y)/2, L = Delta P = (6 p30 + 2 p12) x + (2 p21 + 6 p03) y
def bjet (g : Bg) (x y z : Float) : Jet := Id.run do
  let L1 := 6.0*g.p30 + 2.0*g.p12
  let L2 := 2.0*g.p21 + 6.0*g.p03
  let L := L1*x + L2*y
  let v := 0.5*(g.a*x*x + g.b*y*y - (g.a+g.b)*z*z) + g.c*x*y
    + g.p30*x*x*x + g.p21*x*x*y + g.p12*x*y*y + g.p03*y*y*y - 0.5*z*z*L + g.lx*x + g.ly*y
  let gx := g.lx + g.a*x + g.c*y + 3.0*g.p30*x*x + 2.0*g.p21*x*y + g.p12*y*y - 0.5*z*z*L1
  let gy := g.ly + g.b*y + g.c*x + g.p21*x*x + 2.0*g.p12*x*y + 3.0*g.p03*y*y - 0.5*z*z*L2
  let gz := -(g.a+g.b)*z - z*L
  let hxx := g.a + 6.0*g.p30*x + 2.0*g.p21*y
  let hyy := g.b + 2.0*g.p12*x + 6.0*g.p03*y
  let hzz := -(g.a+g.b) - L
  let hxy := g.c + 2.0*g.p21*x + 2.0*g.p12*y
  let hxz := -z*L1
  let hyz := -z*L2
  -- charge
  let dx := x - g.ex; let dy := y - g.ey; let dz := z
  let r := Float.sqrt (dx*dx+dy*dy+dz*dz)
  let ir := 1.0/r; let ir3 := ir*ir*ir; let ir5 := ir3*ir*ir
  let q := g.eps
  let wbg := -hzz  -- background W = -V_zz (harmonic: = hxx + hyy)
  let v2 := v + q*ir
  let gx2 := gx - q*dx*ir3
  let gy2 := gy - q*dy*ir3
  let gz2 := gz - q*dz*ir3
  let hxx2 := hxx + q*(3.0*dx*dx*ir5 - ir3)
  let hyy2 := hyy + q*(3.0*dy*dy*ir5 - ir3)
  let hzz2 := hzz + q*(3.0*dz*dz*ir5 - ir3)
  let hxy2 := hxy + q*3.0*dx*dy*ir5
  let hxz2 := hxz + q*3.0*dx*dz*ir5
  let hyz2 := hyz + q*3.0*dy*dz*ir5
  let w2 := wbg + q*ir3
  let wa2 := Float.abs wbg + q*ir3
  let gs2 := Float.abs gx + Float.abs gy + Float.abs gz + q*ir*ir + 1e-300
  return Jet.mk v2 gx2 gy2 gz2 hxx2 hyy2 hzz2 hxy2 hxz2 hyz2 w2 wa2 gs2 r

def bnewton (g : Bg) (x0 y0 z0 : Float) (far : Float) :
    Option (Float × Float × Float) := Id.run do
  let mut x := x0; let mut y := y0; let mut z := z0
  let mut conv := 0
  for _ in [0:200] do
    let j := bjet g x y z
    let rel := j.gnorm / j.gs
    if !(isFinite rel) then return none
    if rel < 1e-14 then
      conv := conv + 1
      if conv >= 3 then return some (x, y, z)
    let (s1, s2, s3) := j.step
    if !(isFinite s1 && isFinite s2 && isFinite s3) then return none
    let sn := Float.sqrt (s1*s1+s2*s2+s3*s3)
    let cap := 0.5 * j.dmin
    let f := if sn > cap then cap / sn else 1.0
    x := x - f*s1; y := y - f*s2; z := z - f*s3
    if Float.sqrt (x*x+y*y+z*z) > far then return none
  let j := bjet g x y z
  if j.gnorm / j.gs < 1e-11 then return some (x, y, z) else return none

def bmkEq (g : Bg) (x y z : Float) : Eq3 :=
  let j := bjet g x y z
  let (e1, e2, e3) := j.eig
  let idx := (if e1 < 0.0 then 1 else 0) + (if e2 < 0.0 then 1 else 0) + (if e3 < 0.0 then 1 else 0)
  let mx := max (Float.abs e1) (max (Float.abs e2) (Float.abs e3))
  let mn := min (Float.abs e1) (min (Float.abs e2) (Float.abs e3))
  { x, y, z, v := j.v, w := j.w, wa := j.wa, e1, e2, e3, idx, ratio := mn / mx,
    ua := x, ub := y, res := j.gnorm / j.gs, dmin := j.dmin, hits := 1 }

/-- census restricted to the ball of radius R about the origin; z >= 0 representatives. -/
def bcensus (g : Bg) (S : Nat) (R : Float) (seed : UInt64) : Array Eq3 := Id.run do
  let mut s : UInt64 := seed * 2654435761 + 88172645463325252
  let mut eqs : Array Eq3 := #[]
  for t in [0:S] do
    s := xs s; let r1 := u01 s
    s := xs s; let r2 := u01 s
    s := xs s; let r3 := u01 s
    s := xs s; let r4 := u01 s
    let (x0, y0, z0) :=
      if t % 2 == 0 then
        let rad := Float.exp (-4.0 + 5.0*r1)
        let th := 6.283185307179586 * r2
        let cz := 2.0*r3 - 1.0
        let sz := Float.sqrt (max 0.0 (1.0 - cz*cz))
        (g.ex + rad*sz*Float.cos th, g.ey + rad*sz*Float.sin th, rad*cz)
      else
        (R*(2.0*r1-1.0), R*(2.0*r2-1.0), R*(2.0*r3-1.0)*r4)
    let z0 := if t % 5 == 0 then 0.0 else z0
    match bnewton g x0 y0 z0 (100.0*R) with
    | some (x, y, z) =>
      let z := if Float.abs z < 1e-12 then 0.0 else Float.abs z
      if x*x + y*y + z*z < R*R then
        let tol := 1e-6 * (bjet g x y z).dmin
        let mut found := false
        for e in eqs do
          if Float.abs (e.x - x) < tol && Float.abs (e.y - y) < tol
              && Float.abs (e.z - z) < tol then found := true
        if !found then eqs := eqs.push (bmkEq g x y z)
    | none => pure ()
  return eqs

def bcount (es : Array Eq3) : Nat × Nat × Nat × Nat :=
  let cr := es.filter (fun e => e.idx == 2 && (e.z != 0.0 || e.strict))
  let inP := (cr.filter (·.z == 0.0)).size
  let h := (es.filter (fun e => e.light && e.idx == 1)).size
  (cr.size, inP, h, es.size)

/-- Driver `quad` (`LocMain.lean`): saddle background, 5 rho x 11 x 11 charge offsets. -/
def runQuad (args : List String) : IO Unit := do
  let S := (args.getD 0 "200").toNat!
  let mode := args.getD 1 "quad"
  let mut hist : Array Nat := Array.replicate 10 0
  if mode == "quad" then
    for rho in [0.1, 0.25, 0.4, 0.6, 0.8] do
      let mut line := s!"rho={rho}:"
      for iy in [0:11] do
        let mut row := ""
        for ix in [0:11] do
          let ex := 3.0 * ix.toFloat / 10.0
          let ey := 3.0 * iy.toFloat / 10.0
          let g : Bg := { a := rho, b := -1.0, c := 0.0, ex, ey }
          let es := bcensus g S 10.0 1
          let (c, inP, h, n) := bcount es
          hist := hist.set! c (hist[c]! + 1)
          row := row ++ s!"{c}{inP}{h} "
          if c >= 2 then
            IO.println (s!"FOUND rho={rho} e=({ex},{ey}) crests={c} inplane={inP} " ++
              s!"lightIdx1={h} n={n}")
        line := line ++ "\n  ey=" ++ toString (3.0 * iy.toFloat / 10.0) ++ ": " ++ row
      IO.println line
    IO.println s!"hist {hist}"

/-- Driver `fold` (`LocMain2.lean`): cubic fold background x^3/3 - mu x - y^2/2. -/
def runFold (args : List String) : IO Unit := do
  let S := (args.getD 0 "200").toNat!
  let mut hist : Array Nat := Array.replicate 10 0
  -- fold model: V0 = x^3/3 - mu x - y^2/2 (+ harmonic extension), charge eps at e
  for mu in [0.3, 0.1, 0.0, -0.1] do
    for eps in [0.001, 0.003, 0.01, 0.03, 0.1] do
      let mut line := s!"mu={mu} eps={eps}:"
      for iy in [0:9] do
        let mut row := ""
        for ix in [0:17] do
          let ex := -2.0 + 4.0 * ix.toFloat / 16.0
          let ey := 2.0 * iy.toFloat / 8.0
          let g : Bg := { a := 0.0, b := -1.0, c := 0.0, p30 := 1.0/3.0, lx := -mu, ex, ey, eps }
          let es := bcensus g S 3.0 1
          let (c, inP, h, _) := bcount es
          hist := hist.set! c (hist[c]! + 1)
          row := row ++ s!"{c}{inP}{h} "
          if c >= 3 then
            IO.println (s!"FOUND mu={mu} eps={eps} e=({ex},{ey}) crests={c} inplane={inP} " ++
              s!"lightIdx1={h}")
        line := line ++ "\n  ey=" ++ toString (2.0 * iy.toFloat / 8.0) ++ ": " ++ row
      IO.println line
  IO.println s!"hist {hist}"

/-- Driver `max` (`LocMain3.lean`): quadratic maximum background, 5 rho x 121 offsets. -/
def runMax (args : List String) : IO Unit := do
  let S := (args.getD 0 "200").toNat!
  let mut hist : Array Nat := Array.replicate 10 0
  -- quadratic maximum: V0 = -(rho x^2 + y^2)/2 + (1+rho) z^2/2, charge 1 at e  (scale-free)
  for rho in [1.0, 0.5, 0.25, 0.1, 0.03] do
    let mut line := s!"rho={rho}:"
    for iy in [0:11] do
      let mut row := ""
      for ix in [0:11] do
        let ex := 4.0 * ix.toFloat / 10.0
        let ey := 4.0 * iy.toFloat / 10.0
        let g : Bg := { a := -rho, b := -1.0, c := 0.0, ex, ey }
        let es := bcensus g S 12.0 1
        let (c, inP, h, _) := bcount es
        hist := hist.set! c (hist[c]! + 1)
        row := row ++ s!"{c}{inP}{h} "
        if c >= 2 then
          IO.println s!"FOUND rho={rho} e=({ex},{ey}) crests={c} inplane={inP} lightIdx1={h}"
      line := line ++ "\n  ey=" ++ toString (4.0 * iy.toFloat / 10.0) ++ ": " ++ row
    IO.println line
  IO.println s!"hist {hist}"

/-- Driver `ridge` (`LocMain4.lean`): linear ridge -g x - y^2/2, 13 g x 16 d. -/
def runRidge (args : List String) : IO Unit := do
  let S := (args.getD 0 "200").toNat!
  -- ridge model: V0 = -g x - y^2/2 + z^2/2 (W0 = -1), unit charge at (0, d)
  let mut hist : Array Nat := Array.replicate 10 0
  for ig in [0:13] do
    let g := 0.01 * Float.exp (Float.log 300.0 * ig.toFloat / 12.0)
    let mut row := ""
    for id in [0:16] do
      let d := 3.0 * id.toFloat / 15.0
      let bg : Bg := { a := 0.0, b := -1.0, c := 0.0, lx := -g, ex := 0.0, ey := d }
      let es := bcensus bg S 8.0 1
      let (c, inP, h, n) := bcount es
      let heavy := n - c - h
      hist := hist.set! c (hist[c]! + 1)
      row := row ++ s!"{c}{inP}{h}{heavy} "
      if c >= 2 then
        say s!"FOUND g={g} d={d} crests={c} inplane={inP} lightIdx1={h} heavy={heavy}"
    say s!"g={g}: {row}"
  say s!"hist {hist}"

/-- Driver `fine` (`LocMain5.lean`): saddle background, 11 x 61 grid at one rho. -/
def runFine (args : List String) : IO Unit := do
  let S := (args.getD 0 "200").toNat!
  let rho := parseFloat (args.getD 1 "0.1")
  let mut hist : Array Nat := Array.replicate 10 0
  for ix in [0:11] do
    let ex := 0.1 * ix.toFloat
    let mut row := ""
    for iy in [0:61] do
      let ey := 1.2 + 0.03 * iy.toFloat
      let g : Bg := { a := rho, b := -1.0, c := 0.0, ex, ey }
      let es := bcensus g S 10.0 1
      let (c, inP, _, _) := bcount es
      hist := hist.set! c (hist[c]! + 1)
      row := row ++ s!"{c}{inP} "
      if c >= 2 then say s!"FOUND rho={rho} e=({ex},{ey}) crests={c} inplane={inP}"
    say s!"ex={ex}: {row}"
  say s!"rho={rho} hist {hist}"


end Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Loc

open Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Loc in
def main (args : List String) : IO Unit := do
  let mode := args.getD 1 "quad"
  if mode == "fold" then runFold args
  else if mode == "max" then runMax args
  else if mode == "ridge" then runRidge args
  else if mode == "fine" then runFine (args.take 1 ++ args.drop 2)
  else runQuad args
