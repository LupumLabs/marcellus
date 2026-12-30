/-! # Plateau climbs on the planar excess proxy (Lean `Float`, evidence only)

For coplanar sites the planar critical points are found by Levenberg-Marquardt on |grad V|² / 2
in the plane (`planarCensus`, S starts: a third on log shells around the sites, the rest in a
box), which also returns fold ghosts (local minima of |grad V| that are not zeros). With M planar
maxima, N planar minima and S_h heavy planar saddles, the proxy is Ep = M + N - S_h, so that
c - m = Ep - 1 + n21 for Q > 0 (claim C2). The score is Ep + 0.9 exp(-best / tau), where best is
the smallest relative |grad| of a fold ghost in the light region or the smallest W / Σ|w| of a
heavy planar saddle.

`plan MODE m SEED R STEPS S TAU [START]` (MODE is read but not used; the report writes
`climb`): R restarts, each from the configuration in START (or a random one with m positive
charges), then STEPS random perturbations of one site or all sites (position and charge, site 0
fixed, step size e⁻⁸ᵘ), each kept if the score does not drop; then a planar census with 4S starts
(seed 2) prints Ep, M, N, S_h and the light saddles, and the sites and points of every restart
that reaches the best Ep so far.

Backs claim C8 (climbs from 2m - 1 configurations, from random starts and from the record never
raised Ep above m) and the discovery of `rec3a` (climb from `liftA_m3`, C1, C6) of
`reports/Mechanism.txt`.

The census library (inlined in each program of this directory that uses it): sites in R³ with
the negative charges at indices 0 and 1, jets of V = Σ q_k / |x - p_k| (gradient, Hessian,
W = Σ q_k / r_k³, Σ|w|), eigenvalues by the trigonometric formula, damped Newton (step at most
half the distance to the nearest site; converged when |grad V| / Σ |q_k| / r_k² < 10⁻¹⁴ three
times, or below 10⁻¹¹ after 300 steps), and `census c S seed`: S starts (half near the sites at
log radii e⁻⁹ to e diam, a sixth in a box, a third in a thin slab with heights e⁻¹⁰ to 1 diam,
half of these restricted to the plane for coplanar sites), points merged within 10⁻⁶ of the
nearest-site distance. `summarize` counts the crests (index 2, W ≤ 10⁻⁹ Σ|w|) as u-points, so
that a mirror pair of coplanar sites counts once, the strict crests (W < -10⁻⁹ Σ|w|), in-plane
and off-plane crests, light points of index 1 and heavy points, and checks the degree identity
n₁ - n₂ = sgn Q - (m - 2) and the coplanar Morse identity c - h = -1 - [Q > 0]. Records are rows
`x y z q`, comments after `#`.

Written in the fifteenth session.
Source: agent `max.Img9lYq6`, built there as `XP.lean`.
See `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/plan.c Max/Hypotheses/PolyMax/Scratch/Census/Gadget/Plan.lean` and
`leanc -O2 $TMPDIR/plan.c -o $TMPDIR/plan` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Plan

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

def readCfg (path : String) : IO Cfg := do
  let txt ← IO.FS.readFile path
  let mut c : Cfg := ⟨#[], #[], #[], #[]⟩
  for ln in txt.splitOn "\n" do
    let ws := (ln.splitOn " ").filter (· != "")
    if ws.length >= 4 && !(ln.startsWith "#") then
      c := c.add (parseFloat ws[0]!) (parseFloat ws[1]!) (parseFloat ws[2]!) (parseFloat ws[3]!)
  return c

/-- deterministic pseudo-random tilt of the sites (heights) of size delta * diam -/
def tilt (c : Cfg) (delta : Float) (seed : UInt64) : Cfg := Id.run do
  let mut s : UInt64 := seed * 1000003 + 77
  for _ in [0:10] do s := xs s
  let D := c.diam
  let mut pz := c.pz
  for k in [0:c.n] do
    s := xs s
    pz := pz.set! k (pz[k]! + delta * D * (2.0 * u01 s - 1.0))
  return { c with pz := pz }

def report (nm : String) (c : Cfg) (S : Nat) (seed : UInt64) (verbose : Bool) : IO Summary := do
  let es := census c S seed
  let sm := summarize c es
  say s!"[{nm}] {showSum sm}"
  if verbose then
    say (showCfg c)
    let es := es.qsort (fun a b => a.v < b.v)
    for e in es do say s!"   {showEq e}"
  return sm

/-! Planar tools: critical points of V restricted to the plane z = 0 (coplanar sites). -/

structure J2 where
  v : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  gxxx : Float
  gxxy : Float
  gxyy : Float
  gyyy : Float
  w : Float
  wa : Float
  gs : Float
  dmin : Float
deriving Inhabited

-- V = sum q / r in the plane; third derivatives for Gauss-Newton on |grad|^2 not needed
def j2 (c : Cfg) (x y : Float) : J2 := Id.run do
  let mut v := 0.0; let mut gx := 0.0; let mut gy := 0.0
  let mut hxx := 0.0; let mut hxy := 0.0; let mut hyy := 0.0
  let mut w := 0.0; let mut wa := 0.0; let mut gs := 0.0; let mut dmin := 1e300
  for k in [0:c.q.size] do
    let dx := x - c.px[k]!; let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let ir := 1.0/r; let ir3 := ir*ir*ir; let ir5 := ir3*ir*ir
    let qk := c.q[k]!
    v := v + qk*ir
    gx := gx - qk*dx*ir3; gy := gy - qk*dy*ir3
    hxx := hxx + qk*(3.0*dx*dx*ir5 - ir3)
    hyy := hyy + qk*(3.0*dy*dy*ir5 - ir3)
    hxy := hxy + qk*3.0*dx*dy*ir5
    w := w + qk*ir3; wa := wa + Float.abs qk * ir3; gs := gs + Float.abs qk*ir*ir
    dmin := min dmin r
  return ⟨v, gx, gy, hxx, hxy, hyy, 0, 0, 0, 0, w, wa, gs, dmin⟩

structure P2 where
  x : Float
  y : Float
  idx : Nat      -- number of negative planar eigenvalues
  w : Float
  wa : Float
  lo : Float
  hi : Float
  v : Float
  ghost : Bool   -- local minimum of |grad|^2 that is not a zero
  rel : Float    -- |grad| / gs
deriving Inhabited

def mkP2 (c : Cfg) (x y : Float) (ghost : Bool) : P2 :=
  let j := j2 c x y
  let tr := j.hxx + j.hyy
  let d := Float.sqrt ((j.hxx - j.hyy)*(j.hxx - j.hyy) + 4.0*j.hxy*j.hxy)
  let lo := (tr - d)/2.0; let hi := (tr + d)/2.0
  let idx := (if lo < 0.0 then 1 else 0) + (if hi < 0.0 then 1 else 0)
  { x, y, idx, w := j.w, wa := j.wa, lo, hi, v := j.v, ghost,
    rel := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.gs }

/-- Levenberg-Marquardt on F = |grad V|^2 / 2 (Gauss-Newton with H as Jacobian of grad). Returns
    a zero of grad V or a local minimum of |grad V|. -/
def lm2 (c : Cfg) (x0 y0 : Float) (far : Float) : Option (Float × Float × Bool) := Id.run do
  let mut x := x0; let mut y := y0
  let mut lam := 1e-3
  let mut j := j2 c x y
  let mut F := (j.gx*j.gx + j.gy*j.gy)
  for _ in [0:400] do
    let rel := Float.sqrt F / j.gs
    if !(isFinite rel) then return none
    if rel < 1e-14 then return some (x, y, false)
    -- normal equations: (H^T H + lam diag) s = H^T g, H symmetric
    let a11 := j.hxx*j.hxx + j.hxy*j.hxy
    let a12 := j.hxx*j.hxy + j.hxy*j.hyy
    let a22 := j.hxy*j.hxy + j.hyy*j.hyy
    let b1 := j.hxx*j.gx + j.hxy*j.gy
    let b2 := j.hxy*j.gx + j.hyy*j.gy
    let scale := a11 + a22
    let m11 := a11 + lam*scale; let m22 := a22 + lam*scale
    let det := m11*m22 - a12*a12
    let s1 := (m22*b1 - a12*b2)/det; let s2 := (m11*b2 - a12*b1)/det
    let sn := Float.sqrt (s1*s1 + s2*s2)
    let cap := 0.5 * j.dmin
    let f := if sn > cap then cap/sn else 1.0
    let xn := x - f*s1; let yn := y - f*s2
    let jn := j2 c xn yn
    let Fn := jn.gx*jn.gx + jn.gy*jn.gy
    if Fn < F then
      x := xn; y := yn; j := jn
      -- stationarity of F: H g small relative
      let st := Float.sqrt ((j.hxx*j.gx + j.hxy*j.gy)^2 + (j.hxy*j.gx + j.hyy*j.gy)^2)
      let stRel := st /
        (Float.sqrt (j.hxx*j.hxx + 2.0*j.hxy*j.hxy + j.hyy*j.hyy) * Float.sqrt Fn + 1e-300)
      F := Fn
      lam := max 1e-12 (lam * 0.3)
      if stRel < 1e-10 && Float.sqrt F / j.gs > 1e-9 then return some (x, y, true)
      if Float.sqrt (x*x+y*y) > far then return none
    else
      lam := lam * 10.0
      if lam > 1e12 then
        let rel := Float.sqrt F / j.gs
        return some (x, y, rel > 1e-9)
  let rel := Float.sqrt F / j.gs
  return some (x, y, rel > 1e-9)

def planarCensus (c : Cfg) (S : Nat) (seed : UInt64) : Array P2 := Id.run do
  let n := c.n
  let D := c.diam
  let mut cx := 0.0; let mut cy := 0.0
  for k in [0:n] do
    cx := cx + c.px[k]!/n.toFloat; cy := cy + c.py[k]!/n.toFloat
  let far := 1e3 * D + Float.sqrt (cx*cx+cy*cy)
  let mut s : UInt64 := seed * 2654435761 + 88172645463325252
  let mut out : Array P2 := #[]
  for t in [0:S] do
    s := xs s; let r1 := u01 s
    s := xs s; let r2 := u01 s
    s := xs s; let r4 := u01 s
    let (x0, y0) :=
      if t % 3 == 0 then
        let k := (s.toNat / 7) % n
        let rad := D * Float.exp (-8.0 + 9.0*r1)
        let th := 6.283185307179586 * r2
        (c.px[k]! + rad*Float.cos th, c.py[k]! + rad*Float.sin th)
      else
        let L := 1.5 * D * Float.exp (2.0 * r4)
        (cx + L*(2.0*r1-1.0), cy + L*(2.0*r2-1.0))
    match lm2 c x0 y0 far with
    | some (x, y, gh) =>
      let j := j2 c x y
      let tol := 1e-6 * j.dmin
      let mut found := false
      for p in out do
        if Float.abs (p.x - x) < tol && Float.abs (p.y - y) < tol then found := true
      if !found then out := out.push (mkP2 c x y gh)
    | none => pure ()
  return out

/-- number of planar maxima (in-plane crests), light saddles, and best fold-ghost closeness -/
def planarScore (ps : Array P2) (tau : Float) : Float × Nat × Nat × Float := Id.run do
  let mut M := 0; let mut Sd := 0; let mut best := 1e300
  for p in ps do
    if !p.ghost then
      if p.idx == 2 then M := M + 1
      if p.idx == 1 && p.w < 0.0 then Sd := Sd + 1
    else
      -- fold of a max/saddle pair: one clearly negative eigenvalue, the other near 0 (rel)
      if p.lo < 0.0 && p.w < 0.0 && Float.abs p.hi < 0.5 * Float.abs p.lo then
        best := min best p.rel
  return (M.toFloat + 0.9 * Float.exp (-best / tau), M, Sd, best)

/-- planar excess proxy Ep = M + N - S_h (so crests - m = Ep - 1 + [Q<0] + n21 for coplanar sites),
    with bonuses for a fold ghost in the light region (max/saddle birth) and for a heavy planar
    saddle with small W (pitchfork that removes a heavy saddle). -/
def excessScore (ps : Array P2) (tau : Float) :
    Float × Int × Nat × Nat × Nat × Nat := Id.run do
  let mut M : Nat := 0; let mut N : Nat := 0; let mut Sh : Nat := 0; let mut Sl : Nat := 0
  let mut best := 1e300
  for p in ps do
    if !p.ghost then
      if p.idx == 2 then M := M + 1
      else if p.idx == 0 then N := N + 1
      else if p.w > 0.0 then
        Sh := Sh + 1
        best := min best (p.w / p.wa)
      else Sl := Sl + 1
    else
      if p.lo < 0.0 && p.w < 0.0 && Float.abs p.hi < 0.5 * Float.abs p.lo then
        best := min best p.rel
  let ep : Int := (M : Int) + (N : Int) - (Sh : Int)
  return (Float.ofInt ep + 0.9 * Float.exp (-best / tau), ep, M, N, Sh, Sl)
def perturbCfg (c : Cfg) (s0 : UInt64) (sc : Float) (fixFirst : Bool) : Cfg × UInt64 := Id.run do
  let mut s := s0
  let _D := c.diam
  let mut px := c.px; let mut py := c.py; let mut q := c.q
  s := xs s
  let which := (s.toNat / 13) % (c.n + 1)   -- perturb one site (or all if = n)
  for k in [0:c.n] do
    if which == c.n || which == k then
      if !(fixFirst && k == 0) then
        s := xs s; let r1 := u01 s
        s := xs s; let r2 := u01 s
        s := xs s; let r3 := u01 s
        -- position step relative to distance to nearest other site
        let mut dn := 1e300
        for l in [0:c.n] do
          if l != k then
            dn := min dn (Float.sqrt ((px[k]!-px[l]!)^2 + (py[k]!-py[l]!)^2))
        px := px.set! k (px[k]! + sc * dn * (2.0*r1-1.0))
        py := py.set! k (py[k]! + sc * dn * (2.0*r2-1.0))
        q := q.set! k (q[k]! * Float.exp (sc * 2.0 * (2.0*r3 - 1.0)))
  return (⟨px, py, c.pz, q⟩, s)

def randCfg (m : Nat) (s0 : UInt64) : Cfg × UInt64 := Id.run do
  let mut s := s0
  let mut c : Cfg := ⟨#[-1.0, 1.0], #[0.0, 0.0], #[0.0, 0.0], #[], ⟩
  s := xs s; let ra := u01 s
  c := { c with q := #[-1.0, -(Float.exp (4.0*ra - 2.0))] }
  for _ in [0:m] do
    s := xs s; let r1 := u01 s
    s := xs s; let r2 := u01 s
    s := xs s; let r3 := u01 s
    s := xs s; let r4 := u01 s
    let rad := Float.exp (4.0*r1 - 1.5)
    let th := 6.283185307179586 * r2
    c := c.add (rad*Float.cos th) (rad*Float.sin th) 0.0
      (Float.exp (14.0*r3 - 9.0) * (1.0 + 0.0*r4))
  return (c, s)


end Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Plan

open Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Plan in
def main (args : List String) : IO Unit := do
  let _mode := args.getD 0 "climb"
  let m := (args.getD 1 "2").toNat!
  let seed := (args.getD 2 "1").toNat!.toUInt64
  let R := (args.getD 3 "10").toNat!
  let steps := (args.getD 4 "500").toNat!
  let S := (args.getD 5 "600").toNat!
  let tau := parseFloat (args.getD 6 "0.02")
  let start := args.getD 7 ""
  let mut s : UInt64 := seed * 7919 + 12345
  for _ in [0:20] do s := xs s
  let mut bestM : Int := -100
  for r in [0:R] do
    let mut c : Cfg := default
    if start != "" then
      c ← readCfg start
    else
      let (c0, s1) := randCfg m s; s := s1; c := c0
    let ps := planarCensus c S 1
    let (sc0, M0i, _, _, _, _) := excessScore ps tau
    let M0 := M0i
    let mut sc := sc0; let mut M := M0
    for _ in [0:steps] do
      s := xs s
      let stepSz := Float.exp (-8.0 * u01 s)
      let (b, s2) := perturbCfg c s stepSz true; s := s2
      let pb := planarCensus b S 1
      let (scb, Mb, _, _, _, _) := excessScore pb tau
      if scb >= sc then
        c := b; sc := scb; M := Mb
    let ps := planarCensus c (4*S) 2
    let (sc2, E2, M2, N2, Sh2, Sl2) := excessScore ps tau
    say s!"restart {r}: Ep=M+N-Sh={E2} (climb {M}) M={M2} N={N2} Sh={Sh2} Slight={Sl2} score {sc2}"
    if E2 >= bestM then
      bestM := E2
      say (showCfg c)
      for p in ps do
        say (s!"    ({sci p.x}, {sci p.y}) idx={p.idx} ghost={p.ghost} W={sci p.w} " ++
          s!"eig=({sci p.lo},{sci p.hi}) rel={sci p.rel} V={sci p.v}")
