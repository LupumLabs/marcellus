/-! # Equilibria in R⁴ off R³ and the Morse relation (Lean `Float`, evidence only)

`r4 S FILE...` runs, for each configuration FILE (sites in R³ × {0}), the R³ census with S / 2
starts and a Newton census in R⁴ with S starts (seed 3; half near the sites at log radii, half in
a box; Gaussian elimination with partial pivoting; equilibria with |w| > 10⁻⁸ diam kept, w ≥ 0
representatives), and prints c (strict crests), h (strict light points of index 1), M4 (R⁴
points with det H > 0), S4 (det H < 0), the relation c - h + M4 - S4 = -1 - [Q > 0] for
non-coplanar sites, the degree check, and every R⁴ point.

Backs claims C1 (M4 = S4 = 0 and the relation for the tilted gadD records, `r4_gadD.txt`) and C4
(the same for `rec2` and the tilted liftA records, `r4_check.txt`) of `reports/Mechanism.txt`.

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
Source: agent `max.Img9lYq6`, built there as `XR4.lean`.
See `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/r4.c Max/Hypotheses/PolyMax/Scratch/Census/Gadget/R4.lean` and
`leanc -O2 $TMPDIR/r4.c -o $TMPDIR/r4` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Gadget.R4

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

def sq (x : Float) : Float := x*x
/-! R^4 equilibria off R^3 (w != 0) for sites in R^3 x {0}: Newton in 4D. -/
def grad4hess (c : Cfg) (X : Array Float) :
    Array Float × Array Float × Float × Float := Id.run do
  let mut g := #[0.0, 0.0, 0.0, 0.0]
  let mut H := Array.replicate 16 0.0
  let mut gs := 0.0; let mut dmin := 1e300
  for k in [0:c.n] do
    let d := #[X[0]! - c.px[k]!, X[1]! - c.py[k]!, X[2]! - c.pz[k]!, X[3]!]
    let r := Float.sqrt (d[0]!*d[0]! + d[1]!*d[1]! + d[2]!*d[2]! + d[3]!*d[3]!)
    let ir3 := 1.0/(r*r*r); let ir5 := ir3/(r*r)
    let q := c.q[k]!
    for i in [0:4] do
      g := g.set! i (g[i]! - q*d[i]!*ir3)
      for j in [0:4] do
        let dij := if i == j then 1.0 else 0.0
        H := H.set! (4*i+j) (H[4*i+j]! + q*(3.0*d[i]!*d[j]!*ir5 - dij*ir3))
    gs := gs + Float.abs q/(r*r); dmin := min dmin r
  return (g, H, gs, dmin)

def solve4 (H : Array Float) (b : Array Float) : Option (Array Float × Float) := Id.run do
  let mut A := H; let mut v := b; let mut det := 1.0
  for col in [0:4] do
    let mut piv := col
    for r in [col+1:4] do
      if Float.abs A[4*r+col]! > Float.abs A[4*piv+col]! then piv := r
    if A[4*piv+col]! == 0.0 then return none
    if piv != col then
      det := -det
      for j in [0:4] do
        let t := A[4*col+j]!; A := A.set! (4*col+j) A[4*piv+j]!; A := A.set! (4*piv+j) t
      let t := v[col]!; v := v.set! col v[piv]!; v := v.set! piv t
    det := det * A[4*col+col]!
    for r in [col+1:4] do
      let f := A[4*r+col]! / A[4*col+col]!
      for j in [col:4] do A := A.set! (4*r+j) (A[4*r+j]! - f*A[4*col+j]!)
      v := v.set! r (v[r]! - f*v[col]!)
  let mut x := #[0.0, 0.0, 0.0, 0.0]
  for ii in [0:4] do
    let i := 3 - ii
    let mut s := v[i]!
    for j in [i+1:4] do s := s - A[4*i+j]!*x[j]!
    x := x.set! i (s / A[4*i+i]!)
  return some (x, det)

def census4 (c : Cfg) (S : Nat) (seed : UInt64) : Array (Array Float × Float) := Id.run do
  let D := c.diam
  let mut s : UInt64 := seed * 2654435761 + 1234567
  let mut out : Array (Array Float × Float) := #[]
  for t in [0:S] do
    s := xs s; let r1 := u01 s
    s := xs s; let r2 := u01 s
    s := xs s; let r3 := u01 s
    s := xs s; let r4 := u01 s
    s := xs s; let r5 := u01 s
    let k := (s.toNat / 7) % c.n
    let rad := D * Float.exp (-6.0 + 8.0*r5)
    let mut X := if t % 2 == 0 then
        #[c.px[k]! + rad*(2.0*r1-1.0), c.py[k]! + rad*(2.0*r2-1.0), c.pz[k]! + rad*(2.0*r3-1.0),
          rad*r4 + 1e-12]
      else #[3.0*D*(2.0*r1-1.0), 3.0*D*(2.0*r2-1.0), 3.0*D*(2.0*r3-1.0), 3.0*D*r4 + 1e-12]
    let mut ok := false
    for _ in [0:200] do
      let (g, H, gs, dmin) := grad4hess c X
      let gn := Float.sqrt (g[0]!*g[0]! + g[1]!*g[1]! + g[2]!*g[2]! + g[3]!*g[3]!)
      if gn / gs < 1e-13 then ok := true; break
      match solve4 H g with
      | none => break
      | some (st, _) =>
        let sn := Float.sqrt (st[0]!*st[0]! + st[1]!*st[1]! + st[2]!*st[2]! + st[3]!*st[3]!)
        let f := if sn > 0.5*dmin then 0.5*dmin/sn else 1.0
        X := #[X[0]! - f*st[0]!, X[1]! - f*st[1]!, X[2]! - f*st[2]!, X[3]! - f*st[3]!]
        if !(isFinite X[0]!) || Float.abs X[0]! > 1e4*D then break
    if ok && Float.abs X[3]! > 1e-8 * D then
      let X2 := X.set! 3 (Float.abs X[3]!)
      let (_, H, _, dmin) := grad4hess c X2
      let det := match solve4 H #[0.0,0.0,0.0,0.0] with | some (_, d) => d | none => 0.0
      let mut found := false
      for (Y, _) in out do
        let dd := Float.sqrt (sq (Y[0]!-X2[0]!) + sq (Y[1]!-X2[1]!) + sq (Y[2]!-X2[2]!)
          + sq (Y[3]!-X2[3]!))
        if dd < 1e-6 * dmin then found := true
      if !found then out := out.push (X2, det)
  return out

end Max.Hypotheses.PolyMax.Scratch.Census.Gadget.R4

open Max.Hypotheses.PolyMax.Scratch.Census.Gadget.R4 in
def main (args : List String) : IO Unit := do
  let S := (args.getD 0 "20000").toNat!
  for path in args.drop 1 do
    let c ← readCfg path
    let es := census c (S/2) 1
    let sm := summarize c es
    let r4 := census4 c S 3
    let M4 := (r4.filter (fun p => p.2 > 0.0)).size
    let S4 := (r4.filter (fun p => p.2 < 0.0)).size
    let qp : Int := if c.Q > 0.0 then 1 else 0
    let lhs : Int := sm.morse3 + (M4 : Int) - (S4 : Int)
    say (s!"[{path}] c(strict)={sm.strict} h(strict)={sm.lightIdx1Strict} M4={M4} S4={S4}: " ++
      s!"c-h+M4-S4={lhs} vs -1-[Q>0]={-1 - qp} -> {lhs == -1 - qp}; degreeOK={sm.degOK}")
    for (X, d) in r4 do
      say s!"    R4 eq ({sci X[0]!}, {sci X[1]!}, {sci X[2]!}, w={sci X[3]!}) detH4={sci d}"
