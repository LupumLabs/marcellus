/-! # Osculating wall functions: a certificate for sources on both sides (Lean `Float`)

Frame: a = (-1, 0), b = (1, 0), positive charges q_k at p_k = (ξ_k, η_k), u = (1/r_a, 1/r_b),
P = Σ q_k / |x - p_k|, H+ the upper half-plane with the hyperbolic distance
cosh d(x, x') = 1 + |x - x'|² / (2 y y').  For a base point x₀ ∈ H+ of height s₀,

  Φ_{x₀}(x) = Σ q_k (|x - p_k|² - (η_k / s₀) |x - x₀|²)^(-1/2)

is a positive combination of functions (λ_a r_a² + λ_b r_b² + λ_c)^(-1/2) for sources on both
sides (claim C1 of `reports/Cells.txt`), defined on the cell V(x₀) of the points closer to x₀ than
to every source of H+; it has the value and the gradient of P at x₀ and its Hessian there is
that of P plus (Y(x₀)/s₀) I, Y = Σ q_k η_k / r_k³ (claim C2).  More generally, for a circle
function Q = A |x|² + B x₁ + C - x₂, Φ_Q = Σ q_k (|x - p_k|² - 2 η_k Q)^(-1/2).

`oscul chk M MPLUS NCFG SEED NS` tests on NCFG random configurations (MPLUS of the M charges in
H+): the certificate `D ≥ cert` of Φ_{x₀} on pairs of V(x₀) and of Φ_Q for random Q on pairs of
its domain; the contact of order one and the Hessian formula at x₀ (by the formulas against
central differences of P).

`oscul bed FILE [GRID] [SEED]` takes the census of the maxima of f and prints, for every ordered
pair (x_i, x_j) of maxima on one side: the hyperbolic distances, whether x_j lies in V(x_i),
whether Hess_u Φ_{x_i}(x_j) ≤ 0, the terms of the domination inequality
`f(x_i) - f(x_j) ≥ C¹ + C² + (Φ_{x_i} - P)(x_j)` (claim C4) and of the pair inequality (claim C5).

`oscul mono FILE NS SEED` (FILE a configuration, or `rand:M:MPLUS:SEED`) samples NS points of
K0 ∩ {Y ≤ 0} on the upper side and counts, over the pairs lying in each other's cells, those
for which the pair inequality certifies ⟨F(x₁) - F(x₂), u₁ - u₂⟩ < 0, those that are monotone
and those that are not.

`oscul four M MPLUS NCFG SEED NS` tests on random configurations and pairs of H+: the four-atom
identity `D_P = D̃ - 2 y₁^(3/2) Y(x₁) D_E(x₁ → x₂)` (D̃ the defect in the atoms u_a, u_b, 1 and
E = y^(-1/2), D_E the defect of E in the chart u), Theorem A in four atoms for every source,
and the moments of the functional T = D - cert: T[x] = T[|x|²] = 0, T[y] < 0 (claims P1, P2).

Backs claims C1, C2, C4, C5, P1, P2, F3, F4, F6 of `reports/Cells.txt`.  Evidence only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Oscul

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


-- ---------------------------------------------------------------- osculating functions
/-- cosh of the hyperbolic distance of two points of the upper half-plane -/
@[inline] def coshd (x y x' y' : Float) : Float :=
  k1 + ((x-x')*(x-x') + (y-y')*(y-y')) / (k2*y*y')

def acosh (c : Float) : Float := Float.log (c + Float.sqrt (c*c - k1))

/-- Y = Σ q_k η_k / r_k³ -/
def bigY (c : Cfg) (x y : Float) : Float := Id.run do
  let mut s := k0
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    s := s + c.q[k]! * c.py[k]! / (r2 * Float.sqrt r2)
  return s

/-- a circle function Q = A |x|² + B x₁ + C - x₂ -/
structure Circ where
  a : Float
  b : Float
  c : Float
  deriving Inhabited

/-- the point circle at (x0, s0): Q = |x - x0|² / (2 s0) -/
@[inline] def osc (x0 s0 : Float) : Circ :=
  { a := kHalf / s0, b := -x0 / s0, c := kHalf * (x0*x0 + s0*s0) / s0 }

@[inline] def Circ.val (Q : Circ) (x y : Float) : Float := Q.a*(x*x + y*y) + Q.b*x + Q.c - y

/-- x-jet of Φ_Q = Σ q_k (|x - p_k|² - 2 η_k Q)^(-1/2); `none` if a radicand is not positive -/
def xjQ (c : Cfg) (Q : Circ) (x y : Float) : Option XJ := Id.run do
  let qv := Q.val x y
  let qx := k2*Q.a*x + Q.b
  let qy := k2*Q.a*y - k1
  let mut j := xj0
  for k in [0:c.m] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let e := c.py[k]!
    let l := dx*dx + dy*dy - k2*e*qv
    if !(l > k0) then return none
    let lx := k2*dx - k2*e*qx
    let ly := k2*dy - k2*e*qy
    let lxx := k2 - 4.0*e*Q.a
    let s := Float.sqrt l
    let i3 := c.q[k]! / (l*s)
    let i5 := i3 / l
    j := j.add { p := c.q[k]! / s, gx := -kHalf*i3*lx, gy := -kHalf*i3*ly,
                 hxx := 0.75*i5*lx*lx - kHalf*i3*lxx, hxy := 0.75*i5*lx*ly,
                 hyy := 0.75*i5*ly*ly - kHalf*i3*lxx }
  return some j

@[inline] def inK0 (j : UJ) : Bool := j.haa + j.hbb <= k0 && j.haa*j.hbb - j.hab*j.hab >= k0

/-- the least hyperbolic distance from (x, y) to a source of the upper side, and its index -/
def nearest (c : Cfg) (x y : Float) : Float × Nat := Id.run do
  let mut best := kBig
  let mut idx := 0
  for k in [0:c.m] do
    if c.py[k]! > k0 then
      let d := acosh (coshd x y c.px[k]! c.py[k]!)
      if d < best then
        best := d
        idx := k
  return (best, idx)

-- ---------------------------------------------------------------- chk
def randCfg (m mp : Nat) (s0 : UInt64) : Cfg × UInt64 := Id.run do
  let mut s := s0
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
    px := px.push (6.0*r1 - 3.0)
    let h := Float.exp (kLn10 * (-1.5 + 2.0*r2))
    py := py.push (if k < mp then h else -h)
    q := q.push (Float.exp (kLn10 * (-2.0 + 3.0*r3)))
  return ({ al := k1, be := k1, px, py, q }, s)

def runChk (args : List String) : IO Unit := do
  let m := argN args 1 3
  let mp := argN args 2 1
  let nCfg := argN args 3 20
  let seed := argN args 4 1
  let nS := argN args 5 2000
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut nOsc := 0
  let mut badOsc := 0
  let mut worstOsc := kBig
  let mut nCirc := 0
  let mut badCirc := 0
  let mut worstCirc := kBig
  let mut errV := k0
  let mut errG := k0
  let mut errH := k0
  for _ in [0:nCfg] do
    let (c, s1) := randCfg m mp s
    s := s1
    for _ in [0:nS] do
      let mut r : Array Float := #[]
      for _ in [0:9] do
        s := xorshift s
        r := r.push (u01 s)
      let x0 := 6.0*r[0]! - 3.0
      let y0 := Float.exp (kLn10 * (-1.3 + 1.8*r[1]!))
      let x1 := 6.0*r[2]! - 3.0
      let y1 := Float.exp (kLn10 * (-1.3 + 1.8*r[3]!))
      let x2 := 6.0*r[4]! - 3.0
      let y2 := Float.exp (kLn10 * (-1.3 + 1.8*r[5]!))
      let f1 := frame x1 y1
      let f2 := frame x2 y2
      -- osculating function at (x0, y0) on the pair
      let Q := osc x0 y0
      match xjQ c Q x1 y1, xjQ c Q x2 y2 with
      | some a1, some a2 =>
        let (d, c1, c2, sc) := defect f1 f2 (toU f1 a1) (toU f2 a2)
        let v := (d - c1 - c2) / (sc + kTiny)
        nOsc := nOsc + 1
        worstOsc := min worstOsc v
        if v < -1e-9 then badOsc := badOsc + 1
      | _, _ => pure ()
      -- a random circle function
      let Q2 : Circ := { a := k2*r[6]! - k1, b := k2*r[7]! - k1, c := 3.0*r[8]! - k1 }
      match xjQ c Q2 x1 y1, xjQ c Q2 x2 y2 with
      | some a1, some a2 =>
        let (d, c1, c2, sc) := defect f1 f2 (toU f1 a1) (toU f2 a2)
        let v := (d - c1 - c2) / (sc + kTiny)
        nCirc := nCirc + 1
        worstCirc := min worstCirc v
        if v < -1e-9 then badCirc := badCirc + 1
      | _, _ => pure ()
      -- contact at the base point
      match xjQ c Q x0 y0 with
      | some a0 =>
        let p0 := xjP c x0 y0
        let yy := bigY c x0 y0 / y0
        let sc := Float.abs p0.hxx + Float.abs p0.hyy + Float.abs p0.hxy + Float.abs yy
        errV := max errV (Float.abs (a0.p - p0.p) / Float.abs p0.p)
        errG := max errG ((Float.abs (a0.gx - p0.gx) + Float.abs (a0.gy - p0.gy))
          / (Float.abs p0.gx + Float.abs p0.gy + kTiny))
        errH := max errH ((Float.abs (a0.hxx - p0.hxx - yy) + Float.abs (a0.hyy - p0.hyy - yy)
          + Float.abs (a0.hxy - p0.hxy)) / sc)
      | none => pure ()
  IO.println s!"chk m={m} m+={mp} cfgs={nCfg} NS={nS}: osculating pairs {nOsc} violations \
    {badOsc} min margin {sci worstOsc}; circle-function pairs {nCirc} violations {badCirc} min \
    margin {sci worstCirc}; contact at the base point: value {sci errV} gradient {sci errG} \
    Hessian - (Y/s) I {sci errH}"

-- ---------------------------------------------------------------- bed
structure PairTerms where
  ok : Bool
  d12 : Float
  c1 : Float
  c2 : Float
  gap : Float      -- (Φ_1 - P)(x_2)
  in2 : Bool       -- Hess_u Φ_1 (x_2) ≤ 0
  deriving Inhabited

/-- the terms of the certificate of Φ_{x₁} between x₁ and x₂ -/
def pairTerms (c : Cfg) (x1 y1 x2 y2 : Float) : PairTerms :=
  let Q := osc x1 y1
  let f1 := frame x1 y1
  let f2 := frame x2 y2
  match xjQ c Q x1 y1, xjQ c Q x2 y2 with
  | some a1, some a2 =>
    let j1 := toU f1 a1
    let j2 := toU f2 a2
    let (d, c1, c2, _) := defect f1 f2 j1 j2
    { ok := true, d12 := d, c1, c2, gap := a2.p - (xjP c x2 y2).p, in2 := inK0 j2 }
  | _, _ => { ok := false, d12 := k0, c1 := k0, c2 := k0, gap := k0, in2 := false }

def bedSide (c : Cfg) (mx : Array Crit) (tag : String) : IO Unit := do
  let up := mx.filter (fun o => o.y > k0)
  IO.println s!"side {tag}: {up.size} maxima"
  for o in up do
    let (dn, kn) := nearest c o.x o.y
    let yy := bigY c o.x o.y
    IO.println s!"  max ({sci15 o.x}, {sci15 o.y}) f {sci15 o.f} eig {sci o.l1} {sci o.l2} Y \
      {sci yy} nearest near source {kn} at hyperbolic distance {sci dn}"
  for i in [0:up.size] do
    for k in [0:up.size] do
      if i != k then
        let o1 := up[i]!
        let o2 := up[k]!
        let dh := acosh (coshd o1.x o1.y o2.x o2.y)
        let t := pairTerms c o1.x o1.y o2.x o2.y
        if t.ok then
          IO.println s!"  pair {i}->{k}: d_H {sci dh} in cell: yes; x2 in K0(Phi_1): {t.in2}; \
            f1-f2 {sci (o1.f - o2.f)} >= C1 {sci t.c1} + C2 {sci t.c2} + (Phi_1-P)(x2) \
            {sci t.gap} = {sci (t.c1 + t.c2 + t.gap)}"
        else
          IO.println s!"  pair {i}->{k}: d_H {sci dh} in cell: no"
  for i in [0:up.size] do
    for k in [i+1:up.size] do
      let o1 := up[i]!
      let o2 := up[k]!
      let t12 := pairTerms c o1.x o1.y o2.x o2.y
      let t21 := pairTerms c o2.x o2.y o1.x o1.y
      if t12.ok && t21.ok then
        let rhs := t12.c1 + t12.c2 + t21.c1 + t21.c2
        let lhs := -t12.gap - t21.gap
        IO.println s!"  pair inequality {i},{k}: (P-Phi_2)(x1) + (P-Phi_1)(x2) = {sci lhs} >= \
          C1+C2+C1'+C2' = {sci rhs}"

def runBed (args : List String) : IO Unit := do
  let c ← readCfg args[1]!
  let grid := argN args 2 60
  let seed := argN args 3 1
  IO.println (cfgLine c)
  let mx := census c grid 2000 seed.toUInt64
  bedSide c mx "H+"
  bedSide c.flip (mx.map (fun o => { o with y := -o.y })) "H- (mirrored)"

-- ---------------------------------------------------------------- mono
def runMono (args : List String) : IO Unit := do
  let spec := args[1]!
  let nS := argN args 2 20000
  let seed := argN args 3 1
  let parts := spec.splitOn ":"
  let c ← (if parts.head? == some "rand" then
      pure (randCfg ((parts[1]? >>= String.toNat?).getD 3) ((parts[2]? >>= String.toNat?).getD 1)
        (((parts[3]? >>= String.toNat?).getD 1).toUInt64 * 7919 + 31)).1
    else readCfg spec)
  IO.println (cfgLine c)
  for side in [0:2] do
    let cc := if side == 0 then c else c.flip
    let mut s : UInt64 := seed.toUInt64 * 6364136223846793005 + 1442695040888963407
    let mut xs : Array Float := #[]
    let mut ys : Array Float := #[]
    for _ in [0:nS] do
      s := xorshift s
      let r1 := u01 s
      s := xorshift s
      let r2 := u01 s
      let x := 8.0*r1 - 4.0
      let y := Float.exp (kLn10 * (-2.0 + 2.6*r2))
      let fr := frame x y
      let j := toU fr (xjP cc x y)
      if j.haa + j.hbb < k0 && j.haa*j.hbb - j.hab*j.hab > k0 && xs.size < 400 then
        xs := xs.push x
        ys := ys.push y
    let n := xs.size
    let mut nPairs := 0
    let mut nMutual := 0
    let mut nCert := 0
    let mut nMono := 0
    let mut nNon := 0
    let mut nNonMutual := 0
    let mut nBad := 0
    for i in [0:n] do
      for k in [i+1:n] do
        nPairs := nPairs + 1
        let f1 := frame xs[i]! ys[i]!
        let f2 := frame xs[k]! ys[k]!
        let p1 := toU f1 (xjP cc xs[i]! ys[i]!)
        let p2 := toU f2 (xjP cc xs[k]! ys[k]!)
        let mono := (p1.ga - p2.ga)*(f1.ua - f2.ua) + (p1.gb - p2.gb)*(f1.ub - f2.ub)
        if mono < k0 then nMono := nMono + 1 else nNon := nNon + 1
        let t12 := pairTerms cc xs[i]! ys[i]! xs[k]! ys[k]!
        let t21 := pairTerms cc xs[k]! ys[k]! xs[i]! ys[i]!
        if t12.ok && t21.ok then
          nMutual := nMutual + 1
          if !(mono < k0) then nNonMutual := nNonMutual + 1
          let delta := t12.c1 + t12.c2 + t21.c1 + t21.c2 + t12.gap + t21.gap
          if delta > k0 then
            nCert := nCert + 1
            if !(mono < k0) then nBad := nBad + 1
    let tag := if side == 0 then "H+" else "H- (mirrored)"
    IO.println s!"mono {tag}: K points {n}, pairs {nPairs}: monotone {nMono}, not monotone \
      {nNon}; in each other's cells {nMutual} (not monotone {nNonMutual}); certified by the pair \
      inequality {nCert} (contradictions {nBad})"

-- ---------------------------------------------------------------- four
/-- one source in the four atoms u_a, u_b, 1, y^(-1/2): its defect
`D̃ = l₁^(-3/2) Σ c_i ρ_i - l₂^(-1/2)` and the two pairings of Theorem A over the six edges.
The weights are c = (λ_a r_a², λ_b r_b², λ_c, -2 η y) at x₁, with λ_a = (1 - ξ)/2,
λ_b = (1 + ξ)/2, λ_c = ξ² + η² - 1, and ρ_d = (y₁/y₂)^(1/2). -/
def four1 (sx sy x1 y1 x2 y2 : Float) : Float × Float := Id.run do
  let ra1 := (x1+k1)*(x1+k1) + y1*y1
  let rb1 := (x1-k1)*(x1-k1) + y1*y1
  let ra2 := (x2+k1)*(x2+k1) + y2*y2
  let rb2 := (x2-k1)*(x2-k1) + y2*y2
  let c : Array Float :=
    #[kHalf*(k1 - sx)*ra1, kHalf*(k1 + sx)*rb1, sx*sx + sy*sy - k1, -k2*sy*y1]
  let rho : Array Float :=
    #[Float.sqrt (ra1/ra2), Float.sqrt (rb1/rb2), k1, Float.sqrt (y1/y2)]
  let mut l1 := k0
  let mut l2 := k0
  let mut lin := k0
  for i in [0:4] do
    l1 := l1 + c[i]!
    l2 := l2 + c[i]! / (rho[i]!*rho[i]!)
    lin := lin + c[i]! * rho[i]!
  let s1 := Float.sqrt l1
  let s2 := Float.sqrt l2
  let mut p1 := k0
  let mut p2 := k0
  for i in [0:4] do
    for j in [0:4] do
      let w := c[i]! * c[j]!
      p1 := p1 + w * a1k rho[i]! rho[j]!
      p2 := p2 + w * a2k rho[i]! rho[j]! / (rho[i]!*rho[i]!*rho[j]!*rho[j]!)
  let cert := kHalf*p1/(l1*l1*s1) + kHalf*p2/(l2*l2*s2)
  return (lin/(l1*s1) - k1/s2, cert)

/-- the functional T = D - cert of the pair on a function given by its x-jets -/
def tOf (f1 f2 : Frame) (j1 j2 : XJ) : Float × Float :=
  let (d, c1, c2, sc) := defect f1 f2 (toU f1 j1) (toU f2 j2)
  (d - c1 - c2, sc)

def runFour (args : List String) : IO Unit := do
  let m := argN args 1 3
  let mp := argN args 2 1
  let nCfg := argN args 3 10
  let seed := argN args 4 1
  let nS := argN args 5 2000
  let c075 : Float := 0.75
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut errId := k0
  let mut nSrc := 0
  let mut badSrc := 0
  let mut worst := kBig
  let mut nPair := 0
  let mut dipPos := 0
  let mut dipMax := -kBig
  let mut errLin := k0
  let mut edNeg := 0
  for _ in [0:nCfg] do
    let (c, s1) := randCfg m mp s
    s := s1
    for _ in [0:nS] do
      let mut r : Array Float := #[]
      for _ in [0:4] do
        s := xorshift s
        r := r.push (u01 s)
      let x1 := 6.0*r[0]! - 3.0
      let y1 := Float.exp (kLn10 * (-1.3 + 1.8*r[1]!))
      let x2 := 6.0*r[2]! - 3.0
      let y2 := Float.exp (kLn10 * (-1.3 + 1.8*r[3]!))
      let f1 := frame x1 y1
      let f2 := frame x2 y2
      let (dP, _, _, scP) := defect f1 f2 (toU f1 (xjP c x1 y1)) (toU f2 (xjP c x2 y2))
      -- the fourth atom E_d = y^(-1/2) and its defect in the chart u
      let q1 := Float.sqrt y1
      let q2 := Float.sqrt y2
      let e1 : XJ := { p := k1/q1, gx := k0, gy := -kHalf/(y1*q1), hxx := k0, hxy := k0,
                       hyy := c075/(y1*y1*q1) }
      let e2 : XJ := { p := k1/q2, gx := k0, gy := -kHalf/(y2*q2), hxx := k0, hxy := k0,
                       hyy := c075/(y2*y2*q2) }
      let (dE, _, _, _) := defect f1 f2 (toU f1 e1) (toU f2 e2)
      let mut dT := k0
      let mut scT := k0
      for k in [0:c.m] do
        let (dk, ck) := four1 c.px[k]! c.py[k]! x1 y1 x2 y2
        dT := dT + c.q[k]! * dk
        scT := scT + c.q[k]! * Float.abs dk
        nSrc := nSrc + 1
        let v := (dk - ck) / (Float.abs dk + Float.abs ck + kTiny)
        worst := min worst v
        if v < -1e-9 then badSrc := badSrc + 1
      let yTerm := k2 * y1 * q1 * bigY c x1 y1 * dE
      errId := max errId (Float.abs (dP - (dT - yTerm)) / (scP + scT + Float.abs yTerm + kTiny))
      -- T on y (the dipole moment), on x and on |x|²
      let (ty, scy) := tOf f1 f2 { p := y1, gx := k0, gy := k1, hxx := k0, hxy := k0, hyy := k0 }
        { p := y2, gx := k0, gy := k1, hxx := k0, hxy := k0, hyy := k0 }
      let (tx, scx) := tOf f1 f2 { p := x1, gx := k1, gy := k0, hxx := k0, hxy := k0, hyy := k0 }
        { p := x2, gx := k1, gy := k0, hxx := k0, hxy := k0, hyy := k0 }
      let (tn, scn) := tOf f1 f2
        { p := x1*x1 + y1*y1, gx := k2*x1, gy := k2*y1, hxx := k2, hxy := k0, hyy := k2 }
        { p := x2*x2 + y2*y2, gx := k2*x2, gy := k2*y2, hxx := k2, hxy := k0, hyy := k2 }
      nPair := nPair + 1
      if ty >= k0 then dipPos := dipPos + 1
      dipMax := max dipMax (ty / (scy + kTiny))
      errLin := max errLin (max (Float.abs tx / (scx + kTiny)) (Float.abs tn / (scn + kTiny)))
      if dE < k0 then edNeg := edNeg + 1
  IO.println s!"four m={m} m+={mp} cfgs={nCfg} NS={nS}: pairs {nPair}; four-atom identity, \
    largest error {sci errId}; sources {nSrc}, four-atom Theorem A violated {badSrc}, least \
    margin {sci worst}; T[y] >= 0 on {dipPos} pairs, largest T[y]/scale {sci dipMax}; \
    |T[x]|, |T[|x|^2]| / scale at most {sci errLin}; defect of y^(-1/2) negative on {edNeg} pairs"

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "chk" => runChk args
  | some "bed" => runBed args
  | some "mono" => runMono args
  | some "four" => runFour args
  | _ => IO.println "usage: oscul chk M MPLUS NCFG SEED NS | oscul bed FILE [GRID] [SEED] | \
      oscul mono FILE|rand:M:MPLUS:SEED NS SEED | oscul four M MPLUS NCFG SEED NS"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Oscul

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Oscul.run args
