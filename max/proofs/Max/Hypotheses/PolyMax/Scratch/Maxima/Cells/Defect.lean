/-! # Where the pointwise certificate fails on two-sided configurations (Lean `Float`)

Frame: a = (-1, 0) carries -α, b = (1, 0) carries -β, positive charges q_k at p_k in the plane,
u = (1/r_a, 1/r_b), P = Σ q_k / |x - p_k|, D(x₁ → x₂) = P(x₁) + ⟨∇_u P(x₁), u₂ - u₁⟩ - P(x₂).
The certificate of the one-sided theorem is `cert = Σ A¹(ρ_i, ρ_j) W_ij(x₁) + Σ A²(ρ_i, ρ_j)
W_ij(x₂)` over the edges ab, ac, bc, with ρ = (u_a(x₂)/u_a(x₁), u_b(x₂)/u_b(x₁), 1) and W the edge
weights of the u-Hessian.  The defect of the source k is `Ψ_k = D_k - cert_k` (the same expression
for the single potential 1/|x - p_k|), so `D - cert = Σ q_k Ψ_k`.  For a source in the closed
half-plane opposite to x₁, x₂ one has Ψ_k ≥ 0 (Theorem A of `../Support`).

`defect bed FILE [NS] [SEED] [GRID]` reads a configuration (rows `x y z q`, the two negative sites
first, or one line `CFG x y z q ...`), maps the negative sites to (∓1, 0), takes a census of the
maxima of f on each side (damped Newton from a GRID × GRID box, rings at the sites and random
starts), and prints for every ordered pair of maxima on one side: D = f(x₁) - f(x₂), the
certificate, `D - cert` and the weighted defect q_k Ψ_k of every source, marked `near` (same side
as the pair) or `far`.  Then it samples NS points on each side and counts, over consecutive
ordered pairs, the failures of `D ≥ cert` and the sources whose defect is negative.

`defect rand M MPLUS NCFG SEED NS` does the sampling part on NCFG random configurations with MPLUS
of the M positive charges in the upper half-plane (α, β play no role in D and cert), and prints
the failure counts by source side and by the position of the near source.

Backs claims F1, F2 of `reports/Cells.txt`.  Evidence only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Defect

@[noinline] def k0 : Float := 0.0
@[noinline] def k1 : Float := 1.0
@[noinline] def k2 : Float := 2.0
@[noinline] def k3 : Float := 3.0
@[noinline] def kHalf : Float := 0.5
@[noinline] def k03 : Float := 0.3
@[noinline] def kBig : Float := 1e300
@[noinline] def kTiny : Float := 1e-300
@[noinline] def kTol : Float := 1e-13
@[noinline] def kLn10 : Float := 2.302585092994046
@[noinline] def kTwoPi : Float := 6.283185307179586

-- ---------------------------------------------------------------- parsing and printing
def parseNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n =>
    if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat (ip ++ fp) | return none
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat d).map fun n => -(n : Int)
      | '+' :: d => (parseNat d).map fun n => (n : Int)
      | d => (parseNat d).map fun n => (n : Int)
  let some ex := ex | return none
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)

def splitWs : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: t, cur =>
    if c.isWhitespace then
      (if cur.isEmpty then splitWs t [] else String.ofList cur.reverse :: splitWs t [])
    else splitWs t (c :: cur)

def tokens (l : String) : List String :=
  splitWs (l.toList.takeWhile (· != '#')) []

def argF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | none => d
  | some s => (parseFloat s).getD d

def argN (args : List String) (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

/-- scientific notation with `dig` digits after the point -/
def sciN (dig : Nat) (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x.isInf then return (if x > 0.0 then "inf" else "-inf")
  if x == 0.0 then return "0"
  let a := Float.abs x
  let mut ee : Int := (Float.floor (Float.log a / Float.log 10.0)).toInt64.toInt
  let mut m := a / Float.pow 10.0 (Float.ofInt ee)
  if m >= 10.0 then m := m / 10.0; ee := ee + 1
  if m < 1.0 then m := m * 10.0; ee := ee - 1
  let sc := Float.pow 10.0 dig.toFloat
  let mut mi := (Float.round (m * sc)).toUInt64.toNat
  if mi >= 10 * sc.toUInt64.toNat then mi := mi / 10; ee := ee + 1
  let s := toString mi
  let body := String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)
  return (if x < 0.0 then "-" else "") ++ body ++ "e" ++ toString ee

def sci (x : Float) : String := sciN 3 x
def sci15 (x : Float) : String := sciN 15 x

-- ---------------------------------------------------------------- configurations
structure Cfg where
  al : Float
  be : Float
  px : Array Float
  py : Array Float
  q : Array Float
  deriving Inhabited

def Cfg.m (c : Cfg) : Nat := c.q.size

/-- the mirror image in the line ab -/
def Cfg.flip (c : Cfg) : Cfg := { c with py := c.py.map (fun y => -y) }

/-- rows `x y z q` or a line `CFG ...`; the first two sites are the negative ones; a similarity
maps them to (-1, 0) and (1, 0); charges are kept. -/
def readCfg (path : String) : IO Cfg := do
  let ls ← IO.FS.lines path
  let cfgLines := ls.filter (fun l => (tokens l).head? == some "CFG")
  let toks : List String :=
    if cfgLines.size > 0 then (tokens cfgLines[0]!).drop 1
    else ls.toList.flatMap tokens
  let nums := (toks.filterMap parseFloat).toArray
  if nums.size != toks.length || nums.size % 4 != 0 || nums.size < 12 then
    throw (IO.userError s!"bad configuration file {path}")
  let n := nums.size / 4
  let ax := nums[0]!
  let ay := nums[1]!
  let bx := nums[4]!
  let byy := nums[5]!
  -- w = 2 (z - mid) / (b - a) in complex numbers
  let mx := kHalf * (ax + bx)
  let my := kHalf * (ay + byy)
  let dx := bx - ax
  let dy := byy - ay
  let d2 := dx*dx + dy*dy
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [2:n] do
    let zx := nums[4*k]! - mx
    let zy := nums[4*k+1]! - my
    px := px.push (k2 * (zx*dx + zy*dy) / d2)
    py := py.push (k2 * (zy*dx - zx*dy) / d2)
    q := q.push nums[4*k+3]!
  return { al := -nums[3]!, be := -nums[7]!, px, py, q }

def cfgLine (c : Cfg) : String := Id.run do
  let mut s := s!"CFG -1 0 0 {sci15 (-c.al)} 1 0 0 {sci15 (-c.be)}"
  for k in [0:c.m] do
    s := s ++ s!" {sci15 c.px[k]!} {sci15 c.py[k]!} 0 {sci15 c.q[k]!}"
  return s

-- ---------------------------------------------------------------- jets
/-- value, gradient and Hessian in x of q / |x - s| -/
structure XJ where
  p : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  deriving Inhabited

@[inline] def xj1 (sx sy q x y : Float) : XJ :=
  let dx := x - sx
  let dy := y - sy
  let r2 := dx*dx + dy*dy
  let r := Float.sqrt r2
  let ir3 := k1 / (r2 * r)
  let ir5 := ir3 / r2
  { p := q / r, gx := -q*dx*ir3, gy := -q*dy*ir3, hxx := q*(k3*dx*dx*ir5 - ir3),
    hxy := q*k3*dx*dy*ir5, hyy := q*(k3*dy*dy*ir5 - ir3) }

@[inline] def XJ.add (a b : XJ) : XJ :=
  { p := a.p + b.p, gx := a.gx + b.gx, gy := a.gy + b.gy, hxx := a.hxx + b.hxx,
    hxy := a.hxy + b.hxy, hyy := a.hyy + b.hyy }

def xj0 : XJ := { p := k0, gx := k0, gy := k0, hxx := k0, hxy := k0, hyy := k0 }

/-- the x-jet of P = Σ q_k / r_k -/
def xjP (c : Cfg) (x y : Float) : XJ := Id.run do
  let mut j := xj0
  for k in [0:c.m] do
    j := j.add (xj1 c.px[k]! c.py[k]! c.q[k]! x y)
  return j

/-- the x-jet of f = P - α/r_a - β/r_b -/
def xjF (c : Cfg) (x y : Float) : XJ :=
  ((xjP c x y).add (xj1 (-k1) k0 (-c.al) x y)).add (xj1 k1 k0 (-c.be) x y)

/-- the chart u at a point: values, inverse Jacobian, Hessians of u_a, u_b -/
structure Frame where
  ua : Float
  ub : Float
  j11 : Float
  j12 : Float
  j21 : Float
  j22 : Float
  det : Float
  a : XJ
  b : XJ
  deriving Inhabited

@[inline] def frame (x y : Float) : Frame :=
  let a := xj1 (-k1) k0 k1 x y
  let b := xj1 k1 k0 k1 x y
  { ua := a.p, ub := b.p, j11 := a.gx, j12 := a.gy, j21 := b.gx, j22 := b.gy,
    det := a.gx*b.gy - a.gy*b.gx, a, b }

/-- value, u-gradient and u-Hessian -/
structure UJ where
  p : Float
  ga : Float
  gb : Float
  haa : Float
  hab : Float
  hbb : Float
  deriving Inhabited

@[inline] def toU (fr : Frame) (j : XJ) : UJ :=
  let ga := (j.gx*fr.j22 - fr.j21*j.gy) / fr.det
  let gb := (fr.j11*j.gy - fr.j12*j.gx) / fr.det
  let mxx := j.hxx - ga*fr.a.hxx - gb*fr.b.hxx
  let mxy := j.hxy - ga*fr.a.hxy - gb*fr.b.hxy
  let myy := j.hyy - ga*fr.a.hyy - gb*fr.b.hyy
  let i11 := fr.j22 / fr.det
  let i12 := -fr.j12 / fr.det
  let i21 := -fr.j21 / fr.det
  let i22 := fr.j11 / fr.det
  let n11 := mxx*i11 + mxy*i21
  let n12 := mxx*i12 + mxy*i22
  let n21 := mxy*i11 + myy*i21
  let n22 := mxy*i12 + myy*i22
  { p := j.p, ga, gb, haa := i11*n11 + i21*n21, hab := i11*n12 + i21*n22,
    hbb := i12*n12 + i22*n22 }

-- ---------------------------------------------------------------- the certificate
@[inline] def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
@[inline] def a1k (x y : Float) : Float :=
  (x-y)*(x-y)*(x+y)*(k2*x*x + x*y + k2*y*y) / (k2 * s5 x y)
@[inline] def a2k (x y : Float) : Float :=
  (x-y)*(x-y)*(x*x + k3*x*y + y*y) / (k2 * s5 x y)

/-- D(x₁ → x₂), the two halves of the certificate and a scale of absolute terms, for one
function given by its u-jets at the two points -/
@[inline] def defect (f1 f2 : Frame) (j1 j2 : UJ) : Float × Float × Float × Float :=
  let d := j1.p + j1.ga*(f2.ua - f1.ua) + j1.gb*(f2.ub - f1.ub) - j2.p
  let ra := f2.ua / f1.ua
  let rb := f2.ub / f1.ub
  let w1ab := f1.ua*f1.ub*j1.hab / k3
  let w1ac := -f1.ua*(f1.ua*j1.haa + f1.ub*j1.hab) / k3
  let w1bc := -f1.ub*(f1.ua*j1.hab + f1.ub*j1.hbb) / k3
  let w2ab := f2.ua*f2.ub*j2.hab / k3
  let w2ac := -f2.ua*(f2.ua*j2.haa + f2.ub*j2.hab) / k3
  let w2bc := -f2.ub*(f2.ua*j2.hab + f2.ub*j2.hbb) / k3
  let aab1 := a1k ra rb
  let aac1 := a1k ra k1
  let abc1 := a1k rb k1
  let aab2 := a2k ra rb
  let aac2 := a2k ra k1
  let abc2 := a2k rb k1
  let c1 := aab1*w1ab + aac1*w1ac + abc1*w1bc
  let c2 := aab2*w2ab + aac2*w2ac + abc2*w2bc
  let sc := Float.abs j1.p + Float.abs (j1.ga*(f2.ua - f1.ua)) + Float.abs (j1.gb*(f2.ub - f1.ub))
    + Float.abs j2.p + aab1*Float.abs w1ab + aac1*Float.abs w1ac + abc1*Float.abs w1bc
    + aab2*Float.abs w2ab + aac2*Float.abs w2ac + abc2*Float.abs w2bc
  (d, c1, c2, sc)

-- ---------------------------------------------------------------- census of the maxima
structure Crit where
  x : Float
  y : Float
  l1 : Float
  l2 : Float
  f : Float
  deriving Inhabited

def fin (x : Float) : Bool := !(x.isNaN || x.isInf)

def dmin (c : Cfg) (x y : Float) : Float := Id.run do
  let mut d := Float.sqrt (min ((x+k1)*(x+k1) + y*y) ((x-k1)*(x-k1) + y*y))
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    d := min d (Float.sqrt (dx*dx + dy*dy))
  return d

def gscale (c : Cfg) (x y : Float) : Float := Id.run do
  let mut s := c.al / ((x+k1)*(x+k1) + y*y) + c.be / ((x-k1)*(x-k1) + y*y)
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    s := s + c.q[k]! / (dx*dx + dy*dy)
  return s

def newton (c : Cfg) (x0 y0 far : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut good := 0
  for _ in [0:300] do
    let j := xjF c x y
    let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    if !(fin g) then return none
    if g < kTol * gscale c x y then
      good := good + 1
      if good >= 6 then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    let mut sx := (j.hyy*j.gx - j.hxy*j.gy) / det
    let mut sy := (-j.hxy*j.gx + j.hxx*j.gy) / det
    if !(fin sx && fin sy) then return none
    let sl := Float.sqrt (sx*sx + sy*sy)
    let lim := k03 * dmin c x y
    if sl > lim then
      sx := sx*lim/sl
      sy := sy*lim/sl
    x := x - sx
    y := y - sy
    if Float.abs x > far || Float.abs y > far then return none
  return none

def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def u01 (s : UInt64) : Float := (s >>> 11).toFloat / 9007199254740992.0

/-- the local maxima of f (planar Hessian negative definite), both sides -/
def census (c : Cfg) (grid nRand : Nat) (seed : UInt64) : Array Crit := Id.run do
  let mut ext := k2
  for k in [0:c.m] do
    ext := max ext (max (Float.abs c.px[k]!) (Float.abs c.py[k]!))
  let box := 1.6 * ext
  let far := 1e4 * ext
  let mut starts : Array (Float × Float) := #[]
  for i in [0:grid] do
    for k in [0:grid] do
      starts := starts.push (-box + k2*box*(i.toFloat + 0.5)/grid.toFloat,
        -box + k2*box*(k.toFloat + 0.37)/grid.toFloat)
  let mut sites : Array (Float × Float) := #[(-k1, k0), (k1, k0)]
  for k in [0:c.m] do
    sites := sites.push (c.px[k]!, c.py[k]!)
  let mut s : UInt64 := seed * 2654435761 + 88172645463325252
  for st in sites do
    let mut dm := kBig
    for o in sites do
      let d := Float.sqrt ((o.1-st.1)*(o.1-st.1) + (o.2-st.2)*(o.2-st.2))
      if d > k0 && d < dm then dm := d
    for ir in [0:26] do
      let rr := dm * Float.pow k2 (1.5 - ir.toFloat)
      for a in [0:12] do
        s := xorshift s
        let th := kTwoPi * (a.toFloat + u01 s) / 12.0
        starts := starts.push (st.1 + rr*Float.cos th, st.2 + rr*Float.sin th)
  for _ in [0:nRand] do
    s := xorshift s
    let r1 := u01 s
    s := xorshift s
    let r2 := u01 s
    starts := starts.push (box*(k2*r1 - k1), box*(k2*r2 - k1))
  let mut out : Array Crit := #[]
  for st in starts do
    match newton c st.1 st.2 far with
    | none => pure ()
    | some (x, y) =>
      let j := xjF c x y
      let tr := j.hxx + j.hyy
      let dsc := Float.sqrt ((j.hxx - j.hyy)*(j.hxx - j.hyy)/4.0 + j.hxy*j.hxy)
      let l1 := tr/k2 - dsc
      let l2 := tr/k2 + dsc
      if l2 < k0 then
        let dn := dmin c x y
        let mut dup := false
        for o in out do
          if Float.sqrt ((o.x-x)*(o.x-x) + (o.y-y)*(o.y-y)) < 1e-6 * dn then dup := true
        if !dup then out := out.push { x, y, l1, l2, f := j.p }
  return out

-- ---------------------------------------------------------------- reports
/-- pairs of maxima on the upper side of `c` (the caller flips the configuration for the lower
side); `tag` names the side -/
def pairReport (c : Cfg) (mx : Array Crit) (tag : String) : IO Unit := do
  let up := mx.filter (fun o => o.y > k0)
  IO.println s!"side {tag}: {up.size} maxima"
  for o in up do
    IO.println s!"  max ({sci15 o.x}, {sci15 o.y}) eig {sci o.l1} {sci o.l2} f {sci15 o.f}"
  for i in [0:up.size] do
    for k in [0:up.size] do
      if i != k then
        let o1 := up[i]!
        let o2 := up[k]!
        let f1 := frame o1.x o1.y
        let f2 := frame o2.x o2.y
        let u1 := toU f1 (xjP c o1.x o1.y)
        let u2 := toU f2 (xjP c o2.x o2.y)
        let (d, c1, c2, sc) := defect f1 f2 u1 u2
        IO.println s!"  pair {i}->{k}: D {sci d} (f1-f2 {sci (o1.f - o2.f)}) cert1 {sci c1} \
          cert2 {sci c2} D-cert {sci (d - c1 - c2)} scale {sci sc}"
        for s in [0:c.m] do
          let v1 := toU f1 (xj1 c.px[s]! c.py[s]! c.q[s]! o1.x o1.y)
          let v2 := toU f2 (xj1 c.px[s]! c.py[s]! c.q[s]! o2.x o2.y)
          let (ds, e1, e2, _) := defect f1 f2 v1 v2
          let side := if c.py[s]! > k0 then "near" else "far "
          IO.println s!"      source {s} {side} ({sci c.px[s]!}, {sci c.py[s]!}) q {sci c.q[s]!}: \
            qD {sci ds} q cert1 {sci e1} q cert2 {sci e2} qPsi {sci (ds - e1 - e2)}"

structure Stat where
  pairs : Nat := 0
  fail : Nat := 0
  farNeg : Nat := 0
  nearNeg : Array Nat := #[]
  nearTot : Array Nat := #[]
  worst : Float := 1e300
  kk : Nat := 0
  kkFail : Nat := 0
  kkGK : Nat := 0

/-- NS points of the upper side; consecutive ordered pairs; counts of `D < cert` and of negative
single defects.  Returns the points that lie in K0 as well. -/
def sample (c : Cfg) (nS : Nat) (seed : UInt64) (st0 : Stat) : Stat := Id.run do
  let mut s : UInt64 := seed * 6364136223846793005 + 1442695040888963407
  let mut xs : Array Float := #[]
  let mut ys : Array Float := #[]
  for _ in [0:nS] do
    s := xorshift s
    let r1 := u01 s
    s := xorshift s
    let r2 := u01 s
    xs := xs.push (8.0*r1 - 4.0)
    ys := ys.push (Float.exp (kLn10 * (-2.0 + 2.6*r2)))
  let mut st := st0
  if st.nearNeg.size < c.m then
    st := { st with nearNeg := Array.replicate c.m 0, nearTot := Array.replicate c.m 0 }
  let mut kIdx : Array Nat := #[]
  for i in [0:nS] do
    let f1 := frame xs[i]! ys[i]!
    let u1 := toU f1 (xjP c xs[i]! ys[i]!)
    if u1.haa + u1.hbb < k0 && u1.haa*u1.hbb - u1.hab*u1.hab > k0 && kIdx.size < 150 then
      kIdx := kIdx.push i
    for dir in [0:2] do
      let i1 := if dir == 0 then i else (i + 1) % nS
      let i2 := if dir == 0 then (i + 1) % nS else i
      let g1 := frame xs[i1]! ys[i1]!
      let g2 := frame xs[i2]! ys[i2]!
      let w1 := toU g1 (xjP c xs[i1]! ys[i1]!)
      let w2 := toU g2 (xjP c xs[i2]! ys[i2]!)
      let (d, c1, c2, sc) := defect g1 g2 w1 w2
      let v := (d - c1 - c2) / (sc + kTiny)
      st := { st with pairs := st.pairs + 1, worst := min st.worst v }
      if v < -1e-9 then st := { st with fail := st.fail + 1 }
      for k in [0:c.m] do
        let v1 := toU g1 (xj1 c.px[k]! c.py[k]! c.q[k]! xs[i1]! ys[i1]!)
        let v2 := toU g2 (xj1 c.px[k]! c.py[k]! c.q[k]! xs[i2]! ys[i2]!)
        let (ds, e1, e2, ss) := defect g1 g2 v1 v2
        let vk := (ds - e1 - e2) / (ss + kTiny)
        if c.py[k]! > k0 then
          st := { st with nearTot := st.nearTot.modify k (· + 1) }
          if vk < -1e-9 then st := { st with nearNeg := st.nearNeg.modify k (· + 1) }
        else if vk < -1e-9 then st := { st with farNeg := st.farNeg + 1 }
  for a in kIdx do
    for b in kIdx do
      if a != b then
        let g1 := frame xs[a]! ys[a]!
        let g2 := frame xs[b]! ys[b]!
        let w1 := toU g1 (xjP c xs[a]! ys[a]!)
        let w2 := toU g2 (xjP c xs[b]! ys[b]!)
        let (d, c1, c2, sc) := defect g1 g2 w1 w2
        st := { st with kk := st.kk + 1 }
        if (d - c1 - c2) / (sc + kTiny) < -1e-9 then st := { st with kkFail := st.kkFail + 1 }
        if d < k0 then st := { st with kkGK := st.kkGK + 1 }
  return st

def printStat (c : Cfg) (st : Stat) (tag : String) : IO Unit := do
  IO.println s!"sample {tag}: pairs {st.pairs} fail(D<cert) {st.fail} min margin {sci st.worst} \
    far defects negative {st.farNeg}; K0xK0 pairs {st.kk} cert fails {st.kkFail} GK fails \
    {st.kkGK}"
  for k in [0:c.m] do
    if c.py[k]! > k0 then
      IO.println s!"    near source {k} ({sci c.px[k]!}, {sci c.py[k]!}) q {sci c.q[k]!}: defect \
        negative on {st.nearNeg[k]!} of {st.nearTot[k]!} pairs"

def runBed (args : List String) : IO Unit := do
  let path := args[1]!
  let nS := argN args 2 2000
  let seed := argN args 3 1
  let grid := argN args 4 60
  let c ← readCfg path
  IO.println (cfgLine c)
  let mx := census c grid 2000 seed.toUInt64
  pairReport c mx "H+"
  let cf := c.flip
  let mxf := mx.map (fun o => { o with y := -o.y })
  pairReport cf mxf "H- (mirrored)"
  printStat c (sample c nS seed.toUInt64 {}) "H+"
  printStat cf (sample cf nS seed.toUInt64 {}) "H- (mirrored)"

def runRand (args : List String) : IO Unit := do
  let m := argN args 1 2
  let mp := argN args 2 1
  let nCfg := argN args 3 20
  let seed := argN args 4 1
  let nS := argN args 5 1000
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut tot : Stat := {}
  let mut nearNeg := 0
  let mut nearTot := 0
  -- histogram of the near source's defect sign by its height (decades 1e-3 .. 1e0.7)
  let mut hNeg : Array Nat := Array.replicate 8 0
  let mut hTot : Array Nat := Array.replicate 8 0
  for t in [0:nCfg] do
    let mut px : Array Float := #[]
    let mut py : Array Float := #[]
    let mut q : Array Float := #[]
    for k in [0:m] do
      s := xorshift s
      let r1 := u01 s
      s := xorshift s
      let r2 := u01 s
      s := xorshift s
      let r3 := u01 s
      px := px.push (8.0*r1 - 4.0)
      let h := Float.exp (kLn10 * (-3.0 + 3.7*r2))
      py := py.push (if k < mp then h else -h)
      q := q.push (Float.exp (kLn10 * (-2.0 + 3.0*r3)))
    let c : Cfg := { al := k1, be := k1, px, py, q }
    let st := sample c nS (seed + 1000*t).toUInt64 {}
    tot := { tot with
      pairs := tot.pairs + st.pairs, fail := tot.fail + st.fail,
      farNeg := tot.farNeg + st.farNeg, worst := min tot.worst st.worst, kk := tot.kk + st.kk,
      kkFail := tot.kkFail + st.kkFail, kkGK := tot.kkGK + st.kkGK }
    for k in [0:mp] do
      nearNeg := nearNeg + st.nearNeg[k]!
      nearTot := nearTot + st.nearTot[k]!
      let b := (Float.floor ((Float.log py[k]! / kLn10 + 3.0) * 2.0)).toUInt64.toNat
      let b := if b > 7 then 7 else b
      hNeg := hNeg.modify b (· + st.nearNeg[k]!)
      hTot := hTot.modify b (· + st.nearTot[k]!)
  IO.println s!"rand m={m} m+={mp} cfgs={nCfg} NS={nS}: pairs {tot.pairs} fail(D<cert) {tot.fail} \
    min margin {sci tot.worst}; far defects negative {tot.farNeg}; near defects negative \
    {nearNeg} of {nearTot}; K0xK0 pairs {tot.kk} cert fails {tot.kkFail} GK fails {tot.kkGK}"
  IO.println s!"  near defect negative / total by height of the source, half decades from 1e-3: \
    {hNeg} / {hTot}"

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "bed" => runBed args
  | some "rand" => runRand args
  | _ => IO.println "usage: defect bed FILE [NS] [SEED] [GRID] | defect rand M MPLUS NCFG SEED NS"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Defect

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Defect.run args
