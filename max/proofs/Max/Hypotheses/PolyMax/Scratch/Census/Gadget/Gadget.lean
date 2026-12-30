/-! # The bump gadget, applied round after round (Lean `Float`, evidence only)

`gadget FILE S ROUNDS FRAC PREFIX MAXTRY [nested|spread]` starts from the configuration in FILE
(census with S starts) and in each of at most ROUNDS rounds adds one small positive charge on the
descending axis of a light in-plane saddle: for the saddle with planar eigenvalues l₁ > 0 > -l₂
and nearest-site distance r, at distance d = FRAC · r along the descending eigenvector (both
orientations), with charge eps = l₂ (d / e)³ for e in 1.91, 1.93, 1.895, 1.95, 1.97, 1.90,
1.92, 1.94. A candidate is accepted if its census has at least two crests more, a true degree
check and a true coplanar Morse check; the configuration is then written to
`PREFIX_m<m>.txt` (PREFIX may be a path). Saddles are tried in increasing order of
rho = l₁ / l₂ (`nested`, default) or, with `spread`, those with rho < 0.35 farthest from the
sites first; at most MAXTRY saddles per round. A round without a gadget stops the run.

Backs claims C1 (the record families gadA, gadB (nested) and gadC, gadD (spread) with 2m - 1
crests) and C3 (c) (one gadget adds two crests) of `reports/Mechanism.txt`.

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
Source: agent `max.Img9lYq6`, built there as `XG.lean`, binaries `gadget` and `gadget2`.
See `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/gadget.c Max/Hypotheses/PolyMax/Scratch/Census/Gadget/Gadget.lean` and
`leanc -O2 $TMPDIR/gadget.c -o $TMPDIR/gadget` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Gadget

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

def writeCfg (path : String) (c : Cfg) : IO Unit := do
  let mut s := "# x y z q (sites 0,1 negative)\n"
  for k in [0:c.n] do
    s := s ++ s!"{sci c.px[k]!} {sci c.py[k]!} {sci c.pz[k]!} {sci c.q[k]!}\n"
  IO.FS.writeFile path s

/-- planar eigenvalues (lo, hi) of the in-plane Hessian at an in-plane point -/
def planarEig (c : Cfg) (x y : Float) : Float × Float :=
  let j := jet c x y 0.0
  let tr := j.hxx + j.hyy
  let d := Float.sqrt ((j.hxx - j.hyy)*(j.hxx - j.hyy) + 4.0*j.hxy*j.hxy)
  ((tr - d)/2.0, (tr + d)/2.0)

def goodSaddles (c : Cfg) (es : Array Eq3) : Array (Eq3 × Float) := Id.run do
  let mut out := #[]
  for e in es do
    if e.z == 0.0 && e.idx == 1 && e.strict then
      let (lo, hi) := planarEig c e.x e.y
      if lo < 0.0 && hi > 0.0 then
        let ratio := hi / Float.abs e.w
        out := out.push (e, ratio)
  return out

/-- light in-plane saddles with planar eigen-data: (point, l1, l2, u2 direction (descending)) -/
def saddleData (c : Cfg) (es : Array Eq3) :
    Array (Eq3 × Float × Float × Float × Float) := Id.run do
  let mut out := #[]
  for e in es do
    if e.z == 0.0 && e.idx == 1 && e.strict then
      let j := jet c e.x e.y 0.0
      let tr := j.hxx + j.hyy
      let d := Float.sqrt ((j.hxx - j.hyy)*(j.hxx - j.hyy) + 4.0*j.hxy*j.hxy)
      let lo := (tr - d)/2.0; let hi := (tr + d)/2.0
      if lo < 0.0 && hi > 0.0 then
        -- eigenvector for lo: (hxy, lo - hxx) or (lo - hyy, hxy)
        let (vx, vy) := if Float.abs j.hxy > 1e-300 then (j.hxy, lo - j.hxx)
          else (if j.hxx < j.hyy then (1.0, 0.0) else (0.0, 1.0))
        let nv := Float.sqrt (vx*vx + vy*vy)
        out := out.push (e, hi, -lo, vx/nv, vy/nv)
  return out.qsort (fun a b => a.2.1 / a.2.2.1 < b.2.1 / b.2.2.1)

/-- order: saddles far from every existing site first (spread), rho < rhoMax -/
def spreadOrder (sd : Array (Eq3 × Float × Float × Float × Float)) (rhoMax : Float) :
    Array (Eq3 × Float × Float × Float × Float) :=
  (sd.filter (fun p => p.2.1 / p.2.2.1 < rhoMax)).qsort (fun a b => a.1.dmin > b.1.dmin)


end Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Gadget

open Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Gadget in
def main (args : List String) : IO Unit := do
  let path := args.getD 0 "base.txt"
  let S := (args.getD 1 "4000").toNat!
  let rounds := (args.getD 2 "4").toNat!
  let frac := parseFloat (args.getD 3 "0.05")
  let pre := args.getD 4 "gad"
  let maxTry := (args.getD 5 "6").toNat!
  let spread := args.getD 6 "nested" == "spread"
  let mut c ← readCfg path
  let mut es := census c S 1
  let mut sm := summarize c es
  say s!"[start m={c.m}] {showSum sm}"
  for r in [0:rounds] do
    let sd0 := saddleData c es
    let sd := if spread then spreadOrder sd0 0.35 else sd0
    let mut done := false
    let mut tries := 0
    for (e, l1, l2, ux, uy) in sd do
      if done || tries >= maxTry then break
      tries := tries + 1
      let rho := l1 / l2
      say (s!"  try saddle ({sci e.x}, {sci e.y}) l1={sci l1} l2={sci l2} rho={rho} " ++
        s!"|W|={sci (Float.abs e.w)}")
      for em in [1.91, 1.93, 1.895, 1.95, 1.97, 1.90, 1.92, 1.94] do
        if done then break
        for sgn in [1.0, -1.0] do
          if done then break
          let d := frac * e.dmin
          let eps := l2 * (d / em) * (d / em) * (d / em)
          let cn := c.add (e.x + sgn*d*ux) (e.y + sgn*d*uy) 0.0 eps
          let esn := census cn S (r.toUInt64 + 7)
          let smn := summarize cn esn
          if smn.crests >= sm.crests + 2 && smn.degOK && smn.morseCop then
            c := cn; es := esn; sm := smn; done := true
            say (s!"[gadget {r+1}: e_model={em} sign={sgn} charge {sci eps} at " ++
              s!"({sci (e.x + sgn*d*ux)}, {sci (e.y + sgn*d*uy)})] m={c.m} {showSum sm}")
            writeCfg s!"{pre}_m{c.m}.txt" c
    if !done then
      say s!"round {r+1}: no gadget found"
      break
