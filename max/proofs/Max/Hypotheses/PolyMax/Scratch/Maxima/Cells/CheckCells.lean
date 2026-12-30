/-! # Cells, checked: an independent recomputation of the Float claims (Lean `Float`)

Written by the checker of `reports/Cells.txt`; no code of `Defect.lean`, `Oscul.lean`,
`Pencil.lean` is used. Frame: a = (-1, 0), b = (1, 0), positive charges q_k at p_k = (ξ_k, η_k),
u = (1/r_a, 1/r_b), P = Σ q_k / |x - p_k|, f = P - α u_a - β u_b, F = ∇_u P.

Method. Every function is carried as a jet of order two in two variables (`J`: value, gradient,
Hessian), by automatic differentiation. In the chart u the coordinates are the jets
`r_a² = u_a⁻²`, `r_b² = u_b⁻²`, `x = (r_a² - r_b²)/4`, `w = |x|² = (r_a² + r_b²)/2 - 1`,
`y = (w - x²)^(1/2)`, and a source is `(w - 2 ξ x - 2 η y + |p|²)^(-1/2)`. The same arithmetic
with the variables (x, y) gives the planar Hessians. (The checked programs differentiate in
(x, y) by hand and change the chart by the Jacobian.) The census of the maxima is an ascent
(Newton where the Hessian is negative definite, gradient steps elsewhere, with backtracking) from
a grid and from rings around the sites.

The sampling protocols (generator xorshift 13, 7, 17, seeds, distributions, margins relative to
the sum of the absolute values of the terms, violation below -1e-9) are those the report
describes, so the counts can be compared one to one.

Arguments (`FILE`: rows `x y z q`, negative sites first, or one line `CFG x y z q ...`; `SPEC`:
a file or `rand:M:MPLUS:SEED`):

* `self NS SEED`: the jets against closed forms (three-atom sources, T on 1, r_a², r_b²).
* `beds FILE [GRID] [NTH]`: census; for every ordered pair of maxima on one side the defect D,
  the certificate, the weighted defects of the sources (F1), the osculating terms of C4 and C5,
  the cells (F4, R1) and the pencil (F5, C6).
* `samp FILE NS SEED`: the sampling half of F1.
* `rand M MPLUS NCFG SEED NS`: F2.
* `chk M MPLUS NCFG SEED NS`: F3 (certificate of the osculating and of circle functions, contact).
* `mono SPEC NS SEED`: F4, R2 (pairs of K in mutual cells, the pair inequality).
* `pmono SPEC NS SEED [NTH] [CAP]`: F5 (the pencil on pairs of K).
* `four M MPLUS NCFG SEED NS`: F6, P1 (a), (c), P2, R3.
* `green NPAIR SEED [NPAN] [NTH]`: P1 (b), (c), (d): the integral of U_T over the wall plane
  against -2π T[y], the normal derivatives at a and b, the sign of U_T on the far half-space.
* `quant EPS NS SEED`: the order of the quantifiers in P1 (e): a fixed near source at
  a + (0, EPS) against pairs of all scales.
* `hcens FILE [GRID]`: C7, the nondegenerate maxima of h = Φ_{x₀} - ⟨g, u⟩ in the cell of every
  maximum x₀ of f.

Backs the section `Check` of `README.md` and `reports/CellsCheck.txt`. Evidence only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.CheckCells

@[noinline] def z0 : Float := 0.0
@[noinline] def o1 : Float := 1.0
@[noinline] def o2 : Float := 2.0
@[noinline] def o3 : Float := 3.0
@[noinline] def o4 : Float := 4.0
@[noinline] def o6 : Float := 6.0
@[noinline] def o8 : Float := 8.0
@[noinline] def o10 : Float := 10.0
@[noinline] def oH : Float := 0.5
@[noinline] def oQ : Float := 0.25
@[noinline] def o34 : Float := 0.75
@[noinline] def huge : Float := 1e300
@[noinline] def tiny : Float := 1e-300
@[noinline] def ln10 : Float := 2.302585092994046
@[noinline] def twoPi : Float := 6.283185307179586
@[noinline] def two53 : Float := 9007199254740992.0
@[noinline] def tolV : Float := -1e-9
@[noinline] def eGrad : Float := 1e-13
@[noinline] def eSmall : Float := 1e-7
@[noinline] def eSite : Float := 1e-10
@[noinline] def stepFrac : Float := 0.2

-- ------------------------------------------------------------------ text
def toks (l : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for ch in l.toList do
    if ch == '#' then break
    if ch.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else cur := ch :: cur
  if !cur.isEmpty then out := out.push (String.ofList cur.reverse)
  return out.toList

def parseF (s : String) : Option Float := Id.run do
  let a := s.toList.toArray
  let n := a.size
  if n == 0 then return none
  let mut i := 0
  let mut neg := false
  if a[0]! == '-' then
    neg := true
    i := 1
  else if a[0]! == '+' then
    i := 1
  let mut mant : Nat := 0
  let mut nd : Nat := 0
  let mut frac : Nat := 0
  let mut pt := false
  while i < n && (a[i]!.isDigit || (a[i]! == '.' && !pt)) do
    if a[i]! == '.' then pt := true
    else
      mant := 10 * mant + (a[i]!.toNat - 48)
      nd := nd + 1
      if pt then frac := frac + 1
    i := i + 1
  if nd == 0 then return none
  let mut ex : Int := 0
  if i < n then
    if a[i]! == 'e' || a[i]! == 'E' then
      i := i + 1
      let mut eneg := false
      if i < n && a[i]! == '-' then
        eneg := true
        i := i + 1
      else if i < n && a[i]! == '+' then
        i := i + 1
      let mut ev : Nat := 0
      let mut ed : Nat := 0
      while i < n && a[i]!.isDigit do
        ev := 10 * ev + (a[i]!.toNat - 48)
        ed := ed + 1
        i := i + 1
      if ed == 0 || i < n then return none
      ex := if eneg then -(ev : Int) else (ev : Int)
    else return none
  let k : Int := ex - (frac : Int)
  let v := if k < 0 then Float.ofScientific mant true k.natAbs
    else Float.ofScientific mant false k.natAbs
  return some (if neg then -v else v)

def argN (args : List String) (i d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

def argF (args : List String) (i : Nat) (d : Float) : Float := (args[i]? >>= parseF).getD d

/-- scientific notation with `d` digits after the point -/
def sci (d : Nat) (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x.isInf then return (if x > z0 then "inf" else "-inf")
  if x == z0 then return "0"
  let ax := Float.abs x
  let p := Float.pow o10 d.toFloat
  let mut e : Int := (Float.floor (Float.log10 ax)).toInt64.toInt
  let mut m := Float.round (ax / Float.pow o10 (Float.ofInt e) * p)
  if m >= o10 * p then
    e := e + 1
    m := Float.round (ax / Float.pow o10 (Float.ofInt e) * p)
  if m < p then
    e := e - 1
    m := Float.round (ax / Float.pow o10 (Float.ofInt e) * p)
  let s := toString m.toUInt64.toNat
  let body := String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)
  return (if x < z0 then "-" else "") ++ body ++ "e" ++ toString e

def s3 (x : Float) : String := sci 3 x
def s15 (x : Float) : String := sci 15 x

-- ------------------------------------------------------------------ jets of order two
/-- value, gradient and Hessian of a function of two variables -/
structure J where
  v : Float
  a : Float
  b : Float
  aa : Float
  ab : Float
  bb : Float
  deriving Inhabited

namespace J

@[inline] def var1 (x : Float) : J := ⟨x, o1, z0, z0, z0, z0⟩
@[inline] def var2 (x : Float) : J := ⟨x, z0, o1, z0, z0, z0⟩
@[inline] def zero : J := ⟨z0, z0, z0, z0, z0, z0⟩
@[inline] def add (f g : J) : J :=
  ⟨f.v + g.v, f.a + g.a, f.b + g.b, f.aa + g.aa, f.ab + g.ab, f.bb + g.bb⟩
@[inline] def sub (f g : J) : J :=
  ⟨f.v - g.v, f.a - g.a, f.b - g.b, f.aa - g.aa, f.ab - g.ab, f.bb - g.bb⟩
@[inline] def smul (c : Float) (f : J) : J := ⟨c*f.v, c*f.a, c*f.b, c*f.aa, c*f.ab, c*f.bb⟩
@[inline] def addc (f : J) (c : Float) : J := { f with v := f.v + c }
@[inline] def mul (f g : J) : J :=
  ⟨f.v*g.v, f.a*g.v + f.v*g.a, f.b*g.v + f.v*g.b,
   f.aa*g.v + o2*f.a*g.a + f.v*g.aa,
   f.ab*g.v + f.a*g.b + f.b*g.a + f.v*g.ab,
   f.bb*g.v + o2*f.b*g.b + f.v*g.bb⟩
/-- composition with a function of one variable whose value and first two derivatives at `f.v`
are `p`, `p1`, `p2` -/
@[inline] def comp (f : J) (p p1 p2 : Float) : J :=
  ⟨p, p1*f.a, p1*f.b, p2*f.a*f.a + p1*f.aa, p2*f.a*f.b + p1*f.ab, p2*f.b*f.b + p1*f.bb⟩
/-- `f^(-1/2)` -/
@[inline] def rsqrt (f : J) : J :=
  let p := o1 / Float.sqrt f.v
  comp f p (-(oH * p / f.v)) (o34 * p / (f.v * f.v))
/-- `f^(-2)` -/
@[inline] def invsq (f : J) : J :=
  let p := o1 / (f.v * f.v)
  comp f p (-(o2 * p / f.v)) (o6 * p / (f.v * f.v))
/-- `f³` -/
@[inline] def cube (f : J) : J := comp f (f.v*f.v*f.v) (o3*f.v*f.v) (o6*f.v)

end J

/-- a point of the upper half-plane with a chart: the coordinate functions x, y, |x|² as jets
in the two variables of the chart, and u_a, u_b as numbers and as jets -/
structure Pt where
  x : Float
  y : Float
  ua : Float
  ub : Float
  X : J
  Y : J
  W : J
  UA : J
  UB : J
  deriving Inhabited

/-- the chart u = (1/r_a, 1/r_b) -/
def mkPt (x y : Float) : Pt :=
  let ua := o1 / Float.sqrt ((x + o1)*(x + o1) + y*y)
  let ub := o1 / Float.sqrt ((x - o1)*(x - o1) + y*y)
  let UA := J.var1 ua
  let UB := J.var2 ub
  let A := J.invsq UA
  let B := J.invsq UB
  let X := { J.smul oQ (J.sub A B) with v := x }
  let W := { J.smul oH (J.add A B) with v := x*x + y*y }
  let Y := J.comp (J.sub W (J.mul X X)) y (oH / y) (-(oQ / (y*y*y)))
  { x, y, ua, ub, X, Y, W, UA, UB }

/-- the chart (x, y) -/
def mkPtX (x y : Float) : Pt :=
  let X := J.var1 x
  let Y := J.var2 y
  let W := J.add (J.mul X X) (J.mul Y Y)
  let ra := J.add (J.add W (J.smul o2 X)) ⟨o1, z0, z0, z0, z0, z0⟩
  let rb := J.add (J.sub W (J.smul o2 X)) ⟨o1, z0, z0, z0, z0, z0⟩
  let UA := J.rsqrt { ra with v := (x + o1)*(x + o1) + y*y }
  let UB := J.rsqrt { rb with v := (x - o1)*(x - o1) + y*y }
  { x, y, ua := UA.v, ub := UB.v, X, Y, W, UA, UB }

/-- the radicand `|x - ω|²` of a source at `ω = (w1, w2, w3)` of space (w3 = 0: the plane) -/
@[inline] def radJ (p : Pt) (w1 w2 w3 : Float) : J :=
  let r := J.sub (J.sub p.W (J.smul (o2*w1) p.X)) (J.smul (o2*w2) p.Y)
  { r with v := (p.x - w1)*(p.x - w1) + (p.y - w2)*(p.y - w2) + w3*w3 }

/-- a circle function Q = a |x|² + b x + c - y, with its centre form for the values:
`a (|x - (cx, cy)|² - r2)` if `a ≠ 0` -/
structure Circ where
  a : Float
  b : Float
  c : Float
  cx : Float
  cy : Float
  r2 : Float
  deriving Inhabited

/-- the point circle at (x0, s0): Q = |x - x₀|² / (2 s0) -/
@[inline] def oscC (x0 s0 : Float) : Circ :=
  { a := oH / s0, b := -(x0 / s0), c := oH * (x0*x0 + s0*s0) / s0, cx := x0, cy := s0, r2 := z0 }

/-- the circle of centre (cx, cy) through (x1, y1) -/
@[inline] def thruC (cx cy x1 y1 : Float) : Circ :=
  let r2 := (x1 - cx)*(x1 - cx) + (y1 - cy)*(y1 - cy)
  { a := oH / cy, b := -(cx / cy), c := oH * (cx*cx + cy*cy - r2) / cy, cx, cy, r2 }

/-- a general circle function from its coefficients -/
@[inline] def coefC (a b c : Float) : Circ :=
  { a, b, c, cx := -(b / (o2*a)), cy := o1 / (o2*a), r2 := (b*b + o1) / (o4*a*a) - c / a }

/-- the line y = b x + c -/
@[inline] def lineC (b c : Float) : Circ := { a := z0, b, c, cx := z0, cy := z0, r2 := z0 }

@[inline] def Circ.val (Q : Circ) (x y : Float) : Float :=
  if Q.a == z0 then Q.b*x + Q.c - y
  else Q.a * ((x - Q.cx)*(x - Q.cx) + (y - Q.cy)*(y - Q.cy) - Q.r2)

@[inline] def circJ (p : Pt) (Q : Circ) : J :=
  let r := J.sub (J.add (J.smul Q.a p.W) (J.smul Q.b p.X)) p.Y
  { r with v := Q.val p.x p.y }

-- ------------------------------------------------------------------ configurations
structure Cfg where
  al : Float
  be : Float
  px : Array Float
  py : Array Float
  q : Array Float
  deriving Inhabited

def Cfg.m (c : Cfg) : Nat := c.q.size

def Cfg.flip (c : Cfg) : Cfg := { c with py := c.py.map (fun t => -t) }

/-- the direct similarity that takes the first site to (-1, 0) and the second to (1, 0) -/
def readCfg (path : String) : IO Cfg := do
  let ls ← IO.FS.lines path
  let mut nums : Array Float := #[]
  let mut found := false
  for l in ls do
    let t := toks l
    if t.head? == some "CFG" && !found then
      found := true
      nums := (t.drop 1).filterMap parseF |>.toArray
  if !found then
    for l in ls do
      nums := nums ++ ((toks l).filterMap parseF).toArray
  if nums.size % 4 != 0 || nums.size < 12 then
    throw (IO.userError s!"bad configuration {path}")
  let ax := nums[0]!
  let ay := nums[1]!
  let bx := nums[4]!
  let by' := nums[5]!
  let ex := oH * (bx - ax)
  let ey := oH * (by' - ay)
  let n2 := ex*ex + ey*ey
  let cx := oH * (ax + bx)
  let cy := oH * (ay + by')
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [2:nums.size / 4] do
    let dx := nums[4*k]! - cx
    let dy := nums[4*k+1]! - cy
    px := px.push ((dx*ex + dy*ey) / n2)
    py := py.push ((dy*ex - dx*ey) / n2)
    q := q.push nums[4*k+3]!
  return { al := -nums[3]!, be := -nums[7]!, px, py, q }

def cfgLine (c : Cfg) : String := Id.run do
  let mut s := s!"CFG -1 0 0 {s15 (-c.al)} 1 0 0 {s15 (-c.be)}"
  for k in [0:c.m] do
    s := s ++ s!" {s15 c.px[k]!} {s15 c.py[k]!} 0 {s15 c.q[k]!}"
  return s

-- ------------------------------------------------------------------ potentials as jets
/-- the jet of one source `q / |x - p|` -/
@[inline] def srcJ (p : Pt) (xi eta q : Float) : J := J.smul q (J.rsqrt (radJ p xi eta z0))

/-- the jet of P -/
def potJ (c : Cfg) (p : Pt) : J := Id.run do
  let mut s := J.zero
  for k in [0:c.m] do
    s := J.add s (srcJ p c.px[k]! c.py[k]! c.q[k]!)
  return s

/-- the jet of one source of Φ_Q: `q (|x - p|² - 2 η Q)^(-1/2)`; `none` off its domain -/
@[inline] def srcQJ (p : Pt) (Qj : J) (xi eta q : Float) : Option J :=
  let r := J.sub (radJ p xi eta z0) (J.smul (o2*eta) Qj)
  if r.v > z0 then some (J.smul q (J.rsqrt r)) else none

/-- the jet of Φ_Q; `none` if a radicand is not positive -/
def phiJ (c : Cfg) (p : Pt) (Q : Circ) : Option J := Id.run do
  let Qj := circJ p Q
  let mut s := J.zero
  for k in [0:c.m] do
    match srcQJ p Qj c.px[k]! c.py[k]! c.q[k]! with
    | some j => s := J.add s j
    | none => return none
  return some s

/-- (Φ_Q - P)(x), source by source without cancellation; meaningful on the domain of Φ_Q -/
def gapQ (c : Cfg) (Q : Circ) (x y : Float) : Float := Id.run do
  let t := Q.val x y
  let mut s := z0
  for k in [0:c.m] do
    let r2 := (x - c.px[k]!)*(x - c.px[k]!) + (y - c.py[k]!)*(y - c.py[k]!)
    let d := o2 * c.py[k]! * t
    let s1 := Float.sqrt r2
    let s2 := Float.sqrt (r2 - d)
    s := s + c.q[k]! * d / (s1 * s2 * (s1 + s2))
  return s

/-- Y = Σ q η / r³ -/
def bigY (c : Cfg) (x y : Float) : Float := Id.run do
  let mut s := z0
  for k in [0:c.m] do
    let r2 := (x - c.px[k]!)*(x - c.px[k]!) + (y - c.py[k]!)*(y - c.py[k]!)
    s := s + c.q[k]! * c.py[k]! / (r2 * Float.sqrt r2)
  return s

@[inline] def isK (h : J) : Bool := h.aa + h.bb < z0 && h.aa*h.bb - h.ab*h.ab > z0

@[inline] def isK0 (h : J) : Bool := h.aa + h.bb <= z0 && h.aa*h.bb - h.ab*h.ab >= z0

-- ------------------------------------------------------------------ the functional T
@[inline] def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
@[inline] def kA1 (x y : Float) : Float :=
  (x - y)*(x - y)*(x + y)*(o2*x*x + x*y + o2*y*y) / (o2 * s5 x y)
@[inline] def kA2 (x y : Float) : Float := (x - y)*(x - y)*(x*x + o3*x*y + y*y) / (o2 * s5 x y)

/-- the defect D(x₁ → x₂), the two halves C¹, C² of the certificate and the sum of the absolute
values of all terms, for a function given by its jets in the chart u at the two points -/
structure TV where
  d : Float
  c1 : Float
  c2 : Float
  sc : Float
  deriving Inhabited

@[inline] def TV.t (t : TV) : Float := t.d - t.c1 - t.c2

@[inline] def TV.margin (t : TV) : Float := (t.d - t.c1 - t.c2) / (t.sc + tiny)

@[inline] def tOf (p1 p2 : Pt) (h1 h2 : J) : TV :=
  let da := p2.ua - p1.ua
  let db := p2.ub - p1.ub
  let ra := p2.ua / p1.ua
  let rb := p2.ub / p1.ub
  let w1ab := p1.ua*p1.ub*h1.ab / o3
  let w1ac := -(p1.ua*(p1.ua*h1.aa + p1.ub*h1.ab)) / o3
  let w1bc := -(p1.ub*(p1.ua*h1.ab + p1.ub*h1.bb)) / o3
  let w2ab := p2.ua*p2.ub*h2.ab / o3
  let w2ac := -(p2.ua*(p2.ua*h2.aa + p2.ub*h2.ab)) / o3
  let w2bc := -(p2.ub*(p2.ua*h2.ab + p2.ub*h2.bb)) / o3
  let e1ab := kA1 ra rb
  let e1ac := kA1 ra o1
  let e1bc := kA1 rb o1
  let e2ab := kA2 ra rb
  let e2ac := kA2 ra o1
  let e2bc := kA2 rb o1
  { d := h1.v + h1.a*da + h1.b*db - h2.v,
    c1 := e1ab*w1ab + e1ac*w1ac + e1bc*w1bc,
    c2 := e2ab*w2ab + e2ac*w2ac + e2bc*w2bc,
    sc := Float.abs h1.v + Float.abs (h1.a*da) + Float.abs (h1.b*db) + Float.abs h2.v
      + e1ab*Float.abs w1ab + e1ac*Float.abs w1ac + e1bc*Float.abs w1bc
      + e2ab*Float.abs w2ab + e2ac*Float.abs w2ac + e2bc*Float.abs w2bc }

-- ------------------------------------------------------------------ the planar field, census
/-- value, gradient and Hessian in the plane -/
structure G2 where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  deriving Inhabited

@[inline] def addSite (g : G2) (sx sy q x y : Float) : G2 :=
  let dx := x - sx
  let dy := y - sy
  let r2 := dx*dx + dy*dy
  let i3 := q / (r2 * Float.sqrt r2)
  let i5 := o3 * i3 / r2
  { f := g.f + i3*r2, gx := g.gx - i3*dx, gy := g.gy - i3*dy,
    hxx := g.hxx + i5*dx*dx - i3, hxy := g.hxy + i5*dx*dy, hyy := g.hyy + i5*dy*dy - i3 }

def fJet (c : Cfg) (x y : Float) : G2 := Id.run do
  let mut g : G2 := ⟨z0, z0, z0, z0, z0, z0⟩
  g := addSite g (-o1) z0 (-c.al) x y
  g := addSite g o1 z0 (-c.be) x y
  for k in [0:c.m] do
    g := addSite g c.px[k]! c.py[k]! c.q[k]! x y
  return g

/-- the least distance to a site and the scale Σ |q| / r² of the gradient -/
def siteScale (c : Cfg) (x y : Float) : Float × Float := Id.run do
  let ra2 := (x + o1)*(x + o1) + y*y
  let rb2 := (x - o1)*(x - o1) + y*y
  let mut d2 := if ra2 < rb2 then ra2 else rb2
  let mut gs := c.al / ra2 + c.be / rb2
  for k in [0:c.m] do
    let r2 := (x - c.px[k]!)*(x - c.px[k]!) + (y - c.py[k]!)*(y - c.py[k]!)
    if r2 < d2 then d2 := r2
    gs := gs + c.q[k]! / r2
  return (Float.sqrt d2, gs)

/-- ascent to a maximum of f: a Newton step where the Hessian is negative definite, a gradient
step elsewhere, never longer than a fifth of the distance to the nearest site, halved until f
increases (while the gradient is not yet small) -/
def climb (c : Cfg) (x0 y0 box : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut g := fJet c x y
  let mut calm := 0
  for _ in [0:600] do
    let gn := Float.sqrt (g.gx*g.gx + g.gy*g.gy)
    if gn.isNaN || gn.isInf then return none
    let (dm, gs) := siteScale c x y
    if dm < eSite then return none
    if gn <= eGrad * gs then
      calm := calm + 1
      if calm >= 4 then return some (x, y)
    let det := g.hxx*g.hyy - g.hxy*g.hxy
    let mut sx := z0
    let mut sy := z0
    if det > z0 && g.hxx + g.hyy < z0 then
      sx := -((g.hyy*g.gx - g.hxy*g.gy) / det)
      sy := -((g.hxx*g.gy - g.hxy*g.gx) / det)
    else
      let cur := Float.abs g.hxx + Float.abs g.hyy + o2*Float.abs g.hxy + tiny
      sx := g.gx / cur
      sy := g.gy / cur
    let sl := Float.sqrt (sx*sx + sy*sy)
    let lim := stepFrac * dm
    if sl > lim then
      sx := sx*lim/sl
      sy := sy*lim/sl
    let mut t := o1
    let mut gNew := fJet c (x + sx) (y + sy)
    if gn > eSmall * gs then
      let mut tries := 0
      while tries < 50 && !(gNew.f > g.f) do
        t := t * oH
        gNew := fJet c (x + t*sx) (y + t*sy)
        tries := tries + 1
      if tries >= 50 then return none
    x := x + t*sx
    y := y + t*sy
    g := gNew
    if Float.abs x > box || Float.abs y > box then return none
  return none

structure Crit where
  x : Float
  y : Float
  l1 : Float
  l2 : Float
  f : Float
  deriving Inhabited

/-- the local maxima of f found from a grid × grid box and from rings around every site -/
def census (c : Cfg) (grid : Nat) : Array Crit := Id.run do
  let mut ext := o2
  for k in [0:c.m] do
    ext := max ext (max (Float.abs c.px[k]!) (Float.abs c.py[k]!))
  let box := 1.7 * ext
  let mut starts : Array (Float × Float) := #[]
  for i in [0:grid] do
    for k in [0:grid] do
      starts := starts.push (-box + o2*box*(i.toFloat + 0.31)/grid.toFloat,
        -box + o2*box*(k.toFloat + 0.57)/grid.toFloat)
  let mut sites : Array (Float × Float) := #[(-o1, z0), (o1, z0)]
  for k in [0:c.m] do
    sites := sites.push (c.px[k]!, c.py[k]!)
  for st in sites do
    let mut dm := huge
    for o in sites do
      let d := Float.sqrt ((o.1 - st.1)*(o.1 - st.1) + (o.2 - st.2)*(o.2 - st.2))
      if d > z0 && d < dm then dm := d
    for ir in [0:44] do
      let rr := dm * Float.pow o2 (1.25 - oH*ir.toFloat)
      for a in [0:16] do
        let th := twoPi * (a.toFloat + (if ir % 2 == 0 then 0.25 else 0.75)) / 16.0
        starts := starts.push (st.1 + rr*Float.cos th, st.2 + rr*Float.sin th)
  let mut out : Array Crit := #[]
  for st in starts do
    match climb c st.1 st.2 (1e3 * ext) with
    | none => pure ()
    | some (x, y) =>
      let g := fJet c x y
      let tr := g.hxx + g.hyy
      let ds := Float.sqrt ((g.hxx - g.hyy)*(g.hxx - g.hyy)/o4 + g.hxy*g.hxy)
      if tr/o2 + ds < z0 then
        let (dm, _) := siteScale c x y
        let mut dup := false
        for o in out do
          if Float.sqrt ((o.x - x)*(o.x - x) + (o.y - y)*(o.y - y)) < 1e-7 * dm then dup := true
        if !dup then out := out.push { x, y, l1 := tr/o2 - ds, l2 := tr/o2 + ds, f := g.f }
  return out

-- ------------------------------------------------------------------ hyperbolic distance, cells
@[inline] def coshd (x y x' y' : Float) : Float :=
  o1 + ((x - x')*(x - x') + (y - y')*(y - y')) / (o2*y*y')

def acosh (t : Float) : Float := Float.log (t + Float.sqrt (t*t - o1))

/-- hyperbolic distance to the nearest source of the upper side, and its index -/
def nearestNear (c : Cfg) (x y : Float) : Float × Nat := Id.run do
  let mut best := huge
  let mut idx := 0
  for k in [0:c.m] do
    if c.py[k]! > z0 then
      let d := acosh (coshd x y c.px[k]! c.py[k]!)
      if d < best then
        best := d
        idx := k
  return (best, idx)

/-- the terms of the certificate of the osculating function Φ_{x₁} between x₁ and x₂ -/
structure OscT where
  ok : Bool
  t : TV
  gap : Float
  in2 : Bool
  deriving Inhabited

def oscTerms (c : Cfg) (p1 p2 : Pt) : OscT :=
  let Q := oscC p1.x p1.y
  match phiJ c p1 Q, phiJ c p2 Q with
  | some j1, some j2 =>
    { ok := true, t := tOf p1 p2 j1 j2, gap := gapQ c Q p2.x p2.y, in2 := isK0 j2 }
  | _, _ => { ok := false, t := ⟨z0, z0, z0, z0⟩, gap := z0, in2 := false }

-- ------------------------------------------------------------------ the pencil
structure Lam where
  lam : Float
  c1 : Float
  c2 : Float
  bt : Float
  dq : Float
  cx : Float
  cy : Float
  deriving Inhabited

/-- Λ_Q(x₁ → x₂) = C¹_Q + C²_Q - Y(x₁) ⟨∇_u Q(x₁), u₂ - u₁⟩ -/
@[inline] def lamOf (c : Cfg) (Q : Circ) (p1 p2 : Pt) (yy : Float) : Lam :=
  match phiJ c p1 Q, phiJ c p2 Q with
  | some j1, some j2 =>
    let t := tOf p1 p2 j1 j2
    let Qj := circJ p1 Q
    let bt := -(yy * (Qj.a*(p2.ua - p1.ua) + Qj.b*(p2.ub - p1.ub)))
    { lam := t.c1 + t.c2 + bt, c1 := t.c1, c2 := t.c2, bt, dq := t.d, cx := Q.cx, cy := Q.cy }
  | _, _ => { lam := -huge, c1 := z0, c2 := z0, bt := z0, dq := z0, cx := z0, cy := z0 }

/-- the supremum of Λ_Q over the circles through the two points (centres on the bisector at
`mid + sc tan θ · n`, θ scanned on nTh midpoints and refined four times) and the line -/
def pencilSup (c : Cfg) (p1 p2 : Pt) (nTh : Nat) : Lam := Id.run do
  let yy := bigY c p1.x p1.y
  let mx := oH*(p1.x + p2.x)
  let my := oH*(p1.y + p2.y)
  let dx := p2.x - p1.x
  let dy := p2.y - p1.y
  let dl := Float.sqrt (dx*dx + dy*dy)
  let nx := -(dy/dl)
  let ny := dx/dl
  let sc := oH*(p1.y + p2.y)
  let mut best : Lam :=
    { lam := -huge, c1 := z0, c2 := z0, bt := z0, dq := z0, cx := z0, cy := z0 }
  if Float.abs dx > 1e-9 * dl then
    let sg := dy/dx
    let l := lamOf c (lineC sg (p1.y - sg*p1.x)) p1 p2 yy
    if l.lam > best.lam then best := { l with cx := huge, cy := huge }
  let mut lo := -1.5707
  let mut hi := 1.5707
  let mut bth := z0
  for _ in [0:5] do
    for i in [0:nTh] do
      let th := lo + (hi - lo)*(i.toFloat + oH)/nTh.toFloat
      let tau := sc * Float.tan th
      let cx := mx + tau*nx
      let cy := my + tau*ny
      if Float.abs cy > 1e-7 * sc then
        let l := lamOf c (thruC cx cy p1.x p1.y) p1 p2 yy
        if l.lam > best.lam then
          best := l
          bth := th
    let w := (hi - lo) / nTh.toFloat
    lo := max (-1.5707) (bth - 1.5*w)
    hi := min 1.5707 (bth + 1.5*w)
  return best

-- ------------------------------------------------------------------ random numbers
@[inline] def xs64 (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

@[inline] def unif (s : UInt64) : Float := (s >>> 11).toFloat / two53

/-- positions uniform in |x| ≤ 3, heights 10^(-1.5 + 2 r), charges 10^(-2 + 3 r); the first `mp`
charges above the wall (the protocol of `chk`, `four`, `mono`) -/
def randCfgA (m mp : Nat) (s0 : UInt64) : Cfg × UInt64 := Id.run do
  let mut s := s0
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [0:m] do
    s := xs64 s
    let r1 := unif s
    s := xs64 s
    let r2 := unif s
    s := xs64 s
    let r3 := unif s
    px := px.push (6.0*r1 - 3.0)
    let h := Float.exp (ln10 * (-1.5 + 2.0*r2))
    py := py.push (if k < mp then h else -h)
    q := q.push (Float.exp (ln10 * (-2.0 + 3.0*r3)))
  return ({ al := o1, be := o1, px, py, q }, s)

/-- positions uniform in |x| ≤ 4, heights 10^(-3 + 3.7 r), charges 10^(-2 + 3 r) (the protocol
of `rand`) -/
def randCfgB (m mp : Nat) (s0 : UInt64) : Cfg × UInt64 := Id.run do
  let mut s := s0
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [0:m] do
    s := xs64 s
    let r1 := unif s
    s := xs64 s
    let r2 := unif s
    s := xs64 s
    let r3 := unif s
    px := px.push (8.0*r1 - 4.0)
    let h := Float.exp (ln10 * (-3.0 + 3.7*r2))
    py := py.push (if k < mp then h else -h)
    q := q.push (Float.exp (ln10 * (-2.0 + 3.0*r3)))
  return ({ al := o1, be := o1, px, py, q }, s)

def specCfg (spec : String) : IO Cfg := do
  let parts := spec.splitOn ":"
  if parts.head? == some "rand" then
    let m := (parts[1]? >>= String.toNat?).getD 3
    let mp := (parts[2]? >>= String.toNat?).getD 1
    let sd := (parts[3]? >>= String.toNat?).getD 1
    return (randCfgA m mp (sd.toUInt64 * 7919 + 31)).1
  else readCfg spec

/-- NS points: x uniform in [-4, 4], y = 10^(-2 + 2.6 r) -/
def samplePts (nS : Nat) (seed : UInt64) : Array (Float × Float) := Id.run do
  let mut s : UInt64 := seed * 6364136223846793005 + 1442695040888963407
  let mut out : Array (Float × Float) := #[]
  for _ in [0:nS] do
    s := xs64 s
    let r1 := unif s
    s := xs64 s
    let r2 := unif s
    out := out.push (8.0*r1 - 4.0, Float.exp (ln10 * (-2.0 + 2.6*r2)))
  return out

-- ------------------------------------------------------------------ self
/-- the jets against closed forms: a three-atom source `l^(-1/2)` has edge weights
`c_i c_j l^(-5/2)` and defect `l₁^(-3/2) Σ c ρ - l₂^(-1/2)`; T vanishes on 1, r_a², r_b² -/
def runSelf (args : List String) : IO Unit := do
  let nS := argN args 1 20000
  let seed := argN args 2 1
  let mut s : UInt64 := seed.toUInt64 * 1000003 + 12345
  let mut eW := z0
  let mut eD := z0
  let mut eT := z0
  let mut eY := z0
  let mut worst := huge
  let mut n := 0
  for _ in [0:nS] do
    let mut r : Array Float := #[]
    for _ in [0:7] do
      s := xs64 s
      r := r.push (unif s)
    let x1 := 6.0*r[0]! - 3.0
    let y1 := Float.exp (ln10 * (-1.3 + 1.8*r[1]!))
    let x2 := 6.0*r[2]! - 3.0
    let y2 := Float.exp (ln10 * (-1.3 + 1.8*r[3]!))
    let la := 4.0*r[4]! - 2.0
    let lb := 4.0*r[5]! - 2.0
    let lc := 8.0*r[6]! - 4.0
    let p1 := mkPt x1 y1
    let p2 := mkPt x2 y2
    eY := max eY (Float.abs (Float.sqrt (p1.W.v - p1.X.v*p1.X.v) - y1) / y1)
    let ra1 := o1/(p1.ua*p1.ua)
    let rb1 := o1/(p1.ub*p1.ub)
    let ra2 := o1/(p2.ua*p2.ua)
    let rb2 := o1/(p2.ub*p2.ub)
    let l1 := la*ra1 + lb*rb1 + lc
    let l2 := la*ra2 + lb*rb2 + lc
    if l1 > 0.05 && l2 > 0.05 then
      n := n + 1
      let L1 := J.addc (J.add (J.smul la (J.invsq p1.UA)) (J.smul lb (J.invsq p1.UB))) lc
      let L2 := J.addc (J.add (J.smul la (J.invsq p2.UA)) (J.smul lb (J.invsq p2.UB))) lc
      let t := tOf p1 p2 (J.rsqrt L1) (J.rsqrt L2)
      let ca := la*ra1
      let cb := lb*rb1
      let rhoa := p2.ua/p1.ua
      let rhob := p2.ub/p1.ub
      let s1 := Float.sqrt l1
      let s2 := Float.sqrt l2
      let dC := (ca*rhoa + cb*rhob + lc)/(l1*s1) - o1/s2
      let c1C := (kA1 rhoa rhob*ca*cb + kA1 rhoa o1*ca*lc + kA1 rhob o1*cb*lc)/(l1*l1*s1)
      let c2C := (kA2 rhoa rhob*(la*ra2)*(lb*rb2) + kA2 rhoa o1*(la*ra2)*lc
        + kA2 rhob o1*(lb*rb2)*lc)/(l2*l2*s2)
      eD := max eD (Float.abs (t.d - dC) / (t.sc + tiny))
      eW := max eW ((Float.abs (t.c1 - c1C) + Float.abs (t.c2 - c2C)) / (t.sc + tiny))
      worst := min worst t.margin
    -- T on the span of 1, r_a², r_b² (here on r_a², r_b² and x, |x|²)
    let tA := tOf p1 p2 (J.invsq p1.UA) (J.invsq p2.UA)
    let tB := tOf p1 p2 (J.invsq p1.UB) (J.invsq p2.UB)
    let tX := tOf p1 p2 p1.X p2.X
    let tW := tOf p1 p2 p1.W p2.W
    eT := max eT (max (max (Float.abs tA.margin) (Float.abs tB.margin))
      (max (Float.abs tX.margin) (Float.abs tW.margin)))
  IO.println s!"self NS={nS}: y from the chart, relative error {s3 eY}; three-atom sources {n}: \
    defect against the closed form {s3 eD}, pairings against c_i c_j l^(-5/2) {s3 eW}, least \
    margin of Theorem A {s3 worst}; |T| / scale on r_a², r_b², x, |x|² at most {s3 eT}"

-- ------------------------------------------------------------------ beds
def bedSide (c : Cfg) (mx : Array Crit) (tag : String) (nTh : Nat) : IO Unit := do
  let up := mx.filter (fun o => o.y > z0)
  IO.println s!"side {tag}: {up.size} maxima"
  for o in up do
    let (dn, kn) := nearestNear c o.x o.y
    let yy := bigY c o.x o.y
    let h := potJ c (mkPt o.x o.y)
    IO.println s!"  max ({s15 o.x}, {s15 o.y}) f {s15 o.f} eig {s3 o.l1} {s3 o.l2} Y {s3 yy} \
      in K {isK h} F ({s15 h.a}, {s15 h.b}) nearest near source {kn} at d_H {sci 4 dn}"
  for i in [0:up.size] do
    for k in [0:up.size] do
      if i != k then
        let o1' := up[i]!
        let o2' := up[k]!
        let p1 := mkPt o1'.x o1'.y
        let p2 := mkPt o2'.x o2'.y
        let t := tOf p1 p2 (potJ c p1) (potJ c p2)
        let df := o1'.f - o2'.f
        IO.println s!"  pair {i}->{k}: D {s3 t.d} (f1-f2 {s3 df}) C1 {s3 t.c1} C2 {s3 t.c2} \
          cert {s3 (t.c1 + t.c2)} D-cert {s3 (df - t.c1 - t.c2)}"
        let mut far := z0
        let mut near := z0
        let mut line := "     q Psi:"
        for s in [0:c.m] do
          let ts := tOf p1 p2 (srcJ p1 c.px[s]! c.py[s]! c.q[s]!)
            (srcJ p2 c.px[s]! c.py[s]! c.q[s]!)
          if c.py[s]! > z0 then near := near + ts.t else far := far + ts.t
          line := line ++ s!" source {s} {if c.py[s]! > z0 then "near" else "far"} {s3 ts.t};"
        IO.println s!"{line} far sum {s3 far} near sum {s3 near}"
        -- the osculating function at x1
        let dh := acosh (coshd o1'.x o1'.y o2'.x o2'.y)
        let os := oscTerms c p1 p2
        if os.ok then
          let rhs := os.t.c1 + os.t.c2 + os.gap
          let low := bigY c o2'.x o2'.y * o2'.y * (coshd o2'.x o2'.y o1'.x o1'.y - o1)
          IO.println s!"     C4: d_H {sci 4 dh}, x2 in V(x1), Hess_u Phi_1(x2) <= 0: {os.in2}; \
            f1-f2 {s3 df} = D_Phi {s3 os.t.d} + gap {s3 os.gap} (error \
            {s3 (df - os.t.d - os.gap)}) >= C1 {s3 os.t.c1} + C2 {s3 os.t.c2} + gap = {s3 rhs}: \
            {decide (df >= rhs)}; gap >= Y y (cosh d - 1) = {s3 low}: {decide (os.gap >= low)}"
        else
          IO.println s!"     C4: d_H {sci 4 dh}, x2 not in V(x1)"
        -- the pencil
        let l := pencilSup c p1 p2 nTh
        let idErr := Float.abs (t.d - (l.dq + l.bt)) / (t.sc + tiny)
        IO.println s!"     C6: Lambda* {s3 l.lam} = C1 {s3 l.c1} + C2 {s3 l.c2} + boundary \
          {s3 l.bt} at centre ({s3 l.cx}, {s3 l.cy}); identity error / scale {s3 idErr}; \
          Lambda* <= D: {decide (l.lam <= df)}"
  for i in [0:up.size] do
    for k in [i+1:up.size] do
      let p1 := mkPt up[i]!.x up[i]!.y
      let p2 := mkPt up[k]!.x up[k]!.y
      let a := oscTerms c p1 p2
      let b := oscTerms c p2 p1
      if a.ok && b.ok then
        let pair := a.t.c1 + a.t.c2 + b.t.c1 + b.t.c2
        let gaps := -(a.gap + b.gap)
        IO.println s!"  C5 {i},{k}: mutual cells; gaps (P-Phi_1)(x2) + (P-Phi_2)(x1) = {s3 gaps}, \
          pairings {s3 pair}, Delta = {s3 (pair - gaps)}"

def runBeds (args : List String) : IO Unit := do
  let c ← readCfg args[1]!
  let grid := argN args 2 60
  let nTh := argN args 3 400
  IO.println (cfgLine c)
  let mx := census c grid
  bedSide c mx "H+" nTh
  bedSide c.flip (mx.map (fun o => { o with y := -o.y })) "H- (mirrored)" nTh

-- ------------------------------------------------------------------ samp, rand
structure Stat where
  pairs : Nat := 0
  fail : Nat := 0
  farNeg : Nat := 0
  farTot : Nat := 0
  farWorst : Float := 1e300
  nearNeg : Array Nat := #[]
  nearTot : Array Nat := #[]
  worst : Float := 1e300
  kk : Nat := 0
  kkFail : Nat := 0
  kkGK : Nat := 0

/-- consecutive ordered pairs (i, i+1) and (i+1, i) of NS sample points of the upper side:
failures of D ≥ cert, signs of the defects of the sources; all ordered pairs of the first 150
points of K -/
def sample (c : Cfg) (nS : Nat) (seed : UInt64) : Stat := Id.run do
  let pts := samplePts nS seed
  let ps := pts.map (fun z => mkPt z.1 z.2)
  let hs := ps.map (fun p => potJ c p)
  let mut st : Stat := { nearNeg := Array.replicate c.m 0, nearTot := Array.replicate c.m 0 }
  let mut kIdx : Array Nat := #[]
  for i in [0:nS] do
    if isK hs[i]! && kIdx.size < 150 then kIdx := kIdx.push i
    for dir in [0:2] do
      let i1 := if dir == 0 then i else (i + 1) % nS
      let i2 := if dir == 0 then (i + 1) % nS else i
      let p1 := ps[i1]!
      let p2 := ps[i2]!
      let t := tOf p1 p2 hs[i1]! hs[i2]!
      st := { st with pairs := st.pairs + 1, worst := min st.worst t.margin }
      if t.margin < tolV then st := { st with fail := st.fail + 1 }
      for k in [0:c.m] do
        let tk := tOf p1 p2 (srcJ p1 c.px[k]! c.py[k]! c.q[k]!) (srcJ p2 c.px[k]! c.py[k]! c.q[k]!)
        if c.py[k]! > z0 then
          st := { st with nearTot := st.nearTot.modify k (· + 1) }
          if tk.margin < tolV then st := { st with nearNeg := st.nearNeg.modify k (· + 1) }
        else
          st := { st with farTot := st.farTot + 1, farWorst := min st.farWorst tk.margin }
          if tk.margin < tolV then st := { st with farNeg := st.farNeg + 1 }
  for a in kIdx do
    for b in kIdx do
      if a != b then
        let t := tOf ps[a]! ps[b]! hs[a]! hs[b]!
        st := { st with kk := st.kk + 1 }
        if t.margin < tolV then st := { st with kkFail := st.kkFail + 1 }
        if t.d < z0 then st := { st with kkGK := st.kkGK + 1 }
  return st

def printStat (c : Cfg) (st : Stat) (tag : String) : IO Unit := do
  IO.println s!"sample {tag}: pairs {st.pairs} D<cert {st.fail} least margin {s3 st.worst}; far \
    defects negative {st.farNeg} of {st.farTot} (least margin {s3 st.farWorst}); K x K pairs \
    {st.kk}, cert fails {st.kkFail}, D < 0 {st.kkGK}"
  for k in [0:c.m] do
    if c.py[k]! > z0 then
      IO.println s!"    near source {k} ({s3 c.px[k]!}, {s3 c.py[k]!}) q {s3 c.q[k]!}: defect \
        negative on {st.nearNeg[k]!} of {st.nearTot[k]!}"

def runSamp (args : List String) : IO Unit := do
  let c ← readCfg args[1]!
  let nS := argN args 2 1500
  let seed := argN args 3 1
  printStat c (sample c nS seed.toUInt64) "H+"
  printStat c.flip (sample c.flip nS seed.toUInt64) "H- (mirrored)"

def runRand (args : List String) : IO Unit := do
  let m := argN args 1 3
  let mp := argN args 2 1
  let nCfg := argN args 3 20
  let seed := argN args 4 1
  let nS := argN args 5 1000
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut pairs := 0
  let mut fail := 0
  let mut farNeg := 0
  let mut farTot := 0
  let mut farWorst := huge
  let mut nearNeg := 0
  let mut nearTot := 0
  let mut kk := 0
  let mut kkFail := 0
  let mut kkGK := 0
  let mut worst := huge
  let mut hNeg : Array Nat := Array.replicate 8 0
  let mut hTot : Array Nat := Array.replicate 8 0
  for t in [0:nCfg] do
    let (c, s1) := randCfgB m mp s
    s := s1
    let st := sample c nS (seed + 1000*t).toUInt64
    pairs := pairs + st.pairs
    fail := fail + st.fail
    farNeg := farNeg + st.farNeg
    farTot := farTot + st.farTot
    farWorst := min farWorst st.farWorst
    worst := min worst st.worst
    kk := kk + st.kk
    kkFail := kkFail + st.kkFail
    kkGK := kkGK + st.kkGK
    for k in [0:mp] do
      nearNeg := nearNeg + st.nearNeg[k]!
      nearTot := nearTot + st.nearTot[k]!
      let b0 := (Float.floor ((Float.log10 c.py[k]! + 3.0) * 2.0)).toUInt64.toNat
      let b := if b0 > 7 then 7 else b0
      hNeg := hNeg.modify b (· + st.nearNeg[k]!)
      hTot := hTot.modify b (· + st.nearTot[k]!)
  IO.println s!"rand m={m} m+={mp} cfgs={nCfg} NS={nS}: pairs {pairs} D<cert {fail} least margin \
    {s3 worst}; far defects negative {farNeg} of {farTot} (least margin {s3 farWorst}); near \
    defects negative {nearNeg} of {nearTot}; K x K pairs {kk}, cert fails {kkFail}, D < 0 {kkGK}"
  IO.println s!"  near defect negative / total by height of the source, half decades from 1e-3: \
    {hNeg} / {hTot}"

-- ------------------------------------------------------------------ chk
def runChk (args : List String) : IO Unit := do
  let m := argN args 1 3
  let mp := argN args 2 1
  let nCfg := argN args 3 10
  let seed := argN args 4 1
  let nS := argN args 5 2000
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut nOsc := 0
  let mut badOsc := 0
  let mut worstOsc := huge
  let mut nCirc := 0
  let mut badCirc := 0
  let mut worstCirc := huge
  let mut errV := z0
  let mut errG := z0
  let mut errH := z0
  let mut errU := z0
  for _ in [0:nCfg] do
    let (c, s1) := randCfgA m mp s
    s := s1
    for _ in [0:nS] do
      let mut r : Array Float := #[]
      for _ in [0:9] do
        s := xs64 s
        r := r.push (unif s)
      let x0 := 6.0*r[0]! - 3.0
      let y0 := Float.exp (ln10 * (-1.3 + 1.8*r[1]!))
      let p1 := mkPt (6.0*r[2]! - 3.0) (Float.exp (ln10 * (-1.3 + 1.8*r[3]!)))
      let p2 := mkPt (6.0*r[4]! - 3.0) (Float.exp (ln10 * (-1.3 + 1.8*r[5]!)))
      let Q := oscC x0 y0
      match phiJ c p1 Q, phiJ c p2 Q with
      | some j1, some j2 =>
        let t := tOf p1 p2 j1 j2
        nOsc := nOsc + 1
        worstOsc := min worstOsc t.margin
        if t.margin < tolV then badOsc := badOsc + 1
      | _, _ => pure ()
      let Q2 := coefC (o2*r[6]! - o1) (o2*r[7]! - o1) (o3*r[8]! - o1)
      match phiJ c p1 Q2, phiJ c p2 Q2 with
      | some j1, some j2 =>
        let t := tOf p1 p2 j1 j2
        nCirc := nCirc + 1
        worstCirc := min worstCirc t.margin
        if t.margin < tolV then badCirc := badCirc + 1
      | _, _ => pure ()
      -- contact at the base point, in the chart (x, y) and in the chart u
      let b := mkPtX x0 y0
      match phiJ c b Q with
      | some a0 =>
        let p0 := potJ c b
        let yy := bigY c x0 y0 / y0
        errV := max errV (Float.abs (a0.v - p0.v) / Float.abs p0.v)
        errG := max errG ((Float.abs (a0.a - p0.a) + Float.abs (a0.b - p0.b))
          / (Float.abs p0.a + Float.abs p0.b + tiny))
        errH := max errH ((Float.abs (a0.aa - p0.aa - yy) + Float.abs (a0.bb - p0.bb - yy)
          + Float.abs (a0.ab - p0.ab))
          / (Float.abs p0.aa + Float.abs p0.bb + Float.abs p0.ab + Float.abs yy))
      | none => pure ()
      let bu := mkPt x0 y0
      match phiJ c bu Q with
      | some a0 =>
        let p0 := potJ c bu
        errU := max errU ((Float.abs (a0.a - p0.a) + Float.abs (a0.b - p0.b))
          / (Float.abs p0.a + Float.abs p0.b + tiny))
      | none => pure ()
  IO.println s!"chk m={m} m+={mp} cfgs={nCfg} NS={nS}: osculating pairs {nOsc} violations \
    {badOsc} least margin {s3 worstOsc}; circle-function pairs {nCirc} violations {badCirc} \
    least margin {s3 worstCirc}; contact at the base point: value {s3 errV} gradient {s3 errG} \
    Hessian - (Y/s) I {s3 errH}; u-gradient {s3 errU}"

-- ------------------------------------------------------------------ mono
def runMono (args : List String) : IO Unit := do
  let c ← specCfg args[1]!
  let nS := argN args 2 30000
  let seed := argN args 3 1
  IO.println (cfgLine c)
  for side in [0:2] do
    let cc := if side == 0 then c else c.flip
    let mut ps : Array Pt := #[]
    let mut hs : Array J := #[]
    let mut yPos := 0
    for z in samplePts nS seed.toUInt64 do
      let p := mkPt z.1 z.2
      let h := potJ cc p
      if isK h && ps.size < 400 then
        ps := ps.push p
        hs := hs.push h
        if bigY cc z.1 z.2 >= z0 then yPos := yPos + 1
    let n := ps.size
    let mut nPairs := 0
    let mut nNon := 0
    let mut nMutual := 0
    let mut nNonMutual := 0
    let mut nCert := 0
    let mut nBad := 0
    let mut worstId := z0
    for i in [0:n] do
      for k in [i+1:n] do
        nPairs := nPairs + 1
        let p1 := ps[i]!
        let p2 := ps[k]!
        let h1 := hs[i]!
        let h2 := hs[k]!
        let mono := (h1.a - h2.a)*(p1.ua - p2.ua) + (h1.b - h2.b)*(p1.ub - p2.ub)
        if !(mono < z0) then nNon := nNon + 1
        let a := oscTerms cc p1 p2
        let b := oscTerms cc p2 p1
        if a.ok && b.ok then
          nMutual := nMutual + 1
          if !(mono < z0) then nNonMutual := nNonMutual + 1
          let delta := a.t.c1 + a.t.c2 + b.t.c1 + b.t.c2 + a.gap + b.gap
          if delta > z0 then
            nCert := nCert + 1
            if !(mono < z0) then nBad := nBad + 1
          -- -mono = D_P(1→2) + D_P(2→1) = D_Φ₁ + gap₁ + D_Φ₂ + gap₂
          let lhs := a.t.d + a.gap + b.t.d + b.gap
          worstId := max worstId (Float.abs (lhs + mono) / (a.t.sc + b.t.sc + tiny))
    let tag := if side == 0 then "H+" else "H- (mirrored)"
    IO.println s!"mono {tag}: K points {n} (Y >= 0 on {yPos}), pairs {nPairs}: not monotone \
      {nNon}; mutual cells {nMutual}, not monotone there {nNonMutual}; Delta > 0 on {nCert}, \
      contradictions {nBad}; identity D_P = D_Phi + gap, largest error / scale {s3 worstId}"

-- ------------------------------------------------------------------ pmono
def runPmono (args : List String) : IO Unit := do
  let c ← specCfg args[1]!
  let nS := argN args 2 30000
  let seed := argN args 3 1
  let nTh := argN args 4 40
  let cap := argN args 5 80
  IO.println (cfgLine c)
  for side in [0:2] do
    let cc := if side == 0 then c else c.flip
    let mut ps : Array Pt := #[]
    let mut hs : Array J := #[]
    for z in samplePts nS seed.toUInt64 do
      let p := mkPt z.1 z.2
      let h := potJ cc p
      if isK h && ps.size < cap then
        ps := ps.push p
        hs := hs.push h
    let n := ps.size
    let mut nOrd := 0
    let mut nPos := 0
    let mut nLam := 0
    let mut nForbid := 0
    let mut nPairs := 0
    let mut nMono := 0
    let mut nMonoCert := 0
    let mut nBad := 0
    let mut worst := huge
    let mut worstId := z0
    for i in [0:n] do
      for k in [i+1:n] do
        let p1 := ps[i]!
        let p2 := ps[k]!
        let t12 := tOf p1 p2 hs[i]! hs[k]!
        let t21 := tOf p2 p1 hs[k]! hs[i]!
        let l12 := pencilSup cc p1 p2 nTh
        let l21 := pencilSup cc p2 p1 nTh
        nOrd := nOrd + 2
        if t12.d > z0 then nPos := nPos + 1
        if t21.d > z0 then nPos := nPos + 1
        if l12.lam > z0 then nLam := nLam + 1
        if l21.lam > z0 then nLam := nLam + 1
        if l12.lam > z0 && !(t12.d > z0) then nForbid := nForbid + 1
        if l21.lam > z0 && !(t21.d > z0) then nForbid := nForbid + 1
        let sc := Float.abs hs[i]!.v + Float.abs hs[k]!.v
        worst := min worst (min ((t12.d - l12.lam)/sc) ((t21.d - l21.lam)/sc))
        worstId := max worstId (max (Float.abs (t12.d - l12.dq - l12.bt) / (t12.sc + tiny))
          (Float.abs (t21.d - l21.dq - l21.bt) / (t21.sc + tiny)))
        nPairs := nPairs + 1
        if t12.d + t21.d > z0 then nMono := nMono + 1
        if l12.lam + l21.lam > z0 then
          nMonoCert := nMonoCert + 1
          if !(t12.d + t21.d > z0) then nBad := nBad + 1
    let tag := if side == 0 then "H+" else "H- (mirrored)"
    IO.println s!"pmono {tag}: K points {n}; ordered pairs {nOrd}: D_P > 0 on {nPos}, Lambda* > 0 \
      on {nLam}, forbidden {nForbid}, least (D_P - Lambda*)/scale {s3 worst}, identity error \
      {s3 worstId}; pairs {nPairs}: monotone {nMono}, certified {nMonoCert} (contradictions \
      {nBad})"

-- ------------------------------------------------------------------ four
/-- one source in the four atoms u_a, u_b, 1, y^(-1/2): the defect D̃ and the certificate of
Theorem A over the six edges, from the weights c = (λ_a r_a², λ_b r_b², λ_c, -2 η y)(x₁) -/
def fourAtoms (xi eta : Float) (p1 p2 : Pt) : Float × Float := Id.run do
  let ra1 := o1/(p1.ua*p1.ua)
  let rb1 := o1/(p1.ub*p1.ub)
  let cw : Array Float :=
    #[oH*(o1 - xi)*ra1, oH*(o1 + xi)*rb1, xi*xi + eta*eta - o1, -(o2*eta*p1.y)]
  let rho : Array Float := #[p2.ua/p1.ua, p2.ub/p1.ub, o1, Float.sqrt (p1.y/p2.y)]
  let mut l1 := z0
  let mut l2 := z0
  let mut lin := z0
  for i in [0:4] do
    l1 := l1 + cw[i]!
    l2 := l2 + cw[i]! / (rho[i]!*rho[i]!)
    lin := lin + cw[i]! * rho[i]!
  let mut e1 := z0
  let mut e2 := z0
  for i in [0:4] do
    for j in [i+1:4] do
      e1 := e1 + cw[i]!*cw[j]! * kA1 rho[i]! rho[j]!
      e2 := e2 + cw[i]!*cw[j]! * kA2 rho[i]! rho[j]! / (rho[i]!*rho[i]!*rho[j]!*rho[j]!)
  let s1 := Float.sqrt l1
  let s2 := Float.sqrt l2
  return (lin/(l1*s1) - o1/s2, e1/(l1*l1*s1) + e2/(l2*l2*s2))

def runFour (args : List String) : IO Unit := do
  let m := argN args 1 3
  let mp := argN args 2 1
  let nCfg := argN args 3 10
  let seed := argN args 4 1
  let nS := argN args 5 2000
  let mut s : UInt64 := seed.toUInt64 * 7919 + 31
  let mut errId := z0
  let mut nSrc := 0
  let mut badSrc := 0
  let mut worst := huge
  let mut nPair := 0
  let mut dipPos := 0
  let mut dipMax := -huge
  let mut errLin := z0
  let mut edNeg := 0
  let mut sqNeg := 0
  let mut sqMin := huge
  for _ in [0:nCfg] do
    let (c, s1) := randCfgA m mp s
    s := s1
    for _ in [0:nS] do
      let mut r : Array Float := #[]
      for _ in [0:4] do
        s := xs64 s
        r := r.push (unif s)
      let p1 := mkPt (6.0*r[0]! - 3.0) (Float.exp (ln10 * (-1.3 + 1.8*r[1]!)))
      let p2 := mkPt (6.0*r[2]! - 3.0) (Float.exp (ln10 * (-1.3 + 1.8*r[3]!)))
      let tP := tOf p1 p2 (potJ c p1) (potJ c p2)
      let tE := tOf p1 p2 (J.rsqrt p1.Y) (J.rsqrt p2.Y)
      let mut dT := z0
      let mut scT := z0
      for k in [0:c.m] do
        let (dk, ck) := fourAtoms c.px[k]! c.py[k]! p1 p2
        dT := dT + c.q[k]! * dk
        scT := scT + c.q[k]! * Float.abs dk
        nSrc := nSrc + 1
        let v := (dk - ck) / (Float.abs dk + Float.abs ck + tiny)
        worst := min worst v
        if v < tolV then badSrc := badSrc + 1
      let yTerm := o2 * p1.y * Float.sqrt p1.y * bigY c p1.x p1.y * tE.d
      errId := max errId (Float.abs (tP.d - (dT - yTerm)) / (tP.sc + scT + Float.abs yTerm + tiny))
      let ty := tOf p1 p2 p1.Y p2.Y
      let tx := tOf p1 p2 p1.X p2.X
      let tw := tOf p1 p2 p1.W p2.W
      -- T on a square of the span: l = r_a² - r_b² + |x|² (P1 (a): T[l²] ≥ 0)
      let l1 := J.add (J.sub (J.invsq p1.UA) (J.invsq p1.UB)) p1.W
      let l2 := J.add (J.sub (J.invsq p2.UA) (J.invsq p2.UB)) p2.W
      let tq := tOf p1 p2 (J.mul l1 l1) (J.mul l2 l2)
      nPair := nPair + 1
      if ty.t >= z0 then dipPos := dipPos + 1
      dipMax := max dipMax ty.margin
      errLin := max errLin (max (Float.abs tx.margin) (Float.abs tw.margin))
      if tE.d < z0 then edNeg := edNeg + 1
      if tq.margin < tolV then sqNeg := sqNeg + 1
      sqMin := min sqMin tq.margin
  IO.println s!"four m={m} m+={mp} cfgs={nCfg} NS={nS}: pairs {nPair}; four-atom identity, \
    largest error {s3 errId}; sources {nSrc}, four-atom Theorem A violated {badSrc}, least \
    margin {s3 worst}; T[y] >= 0 on {dipPos} pairs, largest T[y]/scale {s3 dipMax}; \
    |T[x]|, |T[|x|^2]| / scale at most {s3 errLin}; T[l^2] < 0 on {sqNeg} pairs (least margin \
    {s3 sqMin}); defect of y^(-1/2) negative on {edNeg} pairs"

-- ------------------------------------------------------------------ green
/-- U_T(ω) for the pair: T on x ↦ 1/|x - ω| -/
@[inline] def uT (p1 p2 : Pt) (w1 w2 w3 : Float) : TV :=
  tOf p1 p2 (J.rsqrt (radJ p1 w1 w2 w3)) (J.rsqrt (radJ p2 w1 w2 w3))

/-- ∂U_T/∂ω₂ at a point of the wall plane: T on x ↦ y / |x - ω|³ -/
@[inline] def duT (p1 p2 : Pt) (w1 w3 : Float) : TV :=
  tOf p1 p2 (J.mul p1.Y (J.cube (J.rsqrt (radJ p1 w1 z0 w3))))
    (J.mul p2.Y (J.cube (J.rsqrt (radJ p2 w1 z0 w3))))

def runGreen (args : List String) : IO Unit := do
  let nPair := argN args 1 6
  let seed := argN args 2 1
  let nPan := argN args 3 400
  let nTh := argN args 4 1024
  let gx : Array Float := #[-0.8611363115940526, -0.3399810435848563, 0.3399810435848563,
    0.8611363115940526]
  let gw : Array Float := #[0.3478548451374538, 0.6521451548625461, 0.6521451548625461,
    0.3478548451374538]
  let halfPi := oQ * twoPi
  let mut s : UInt64 := seed.toUInt64 * 1000003 + 777
  let mut worstRel := z0
  let mut dAmax := -huge
  let mut dBmax := -huge
  let mut tyMax := -huge
  let mut farMin := huge
  let mut abMax := z0
  for t in [0:nPair] do
    let mut r : Array Float := #[]
    for _ in [0:4] do
      s := xs64 s
      r := r.push (unif s)
    let p1 := mkPt (o4*r[0]! - o2) (Float.exp (ln10 * (-0.7 + r[1]!)))
    let p2 := mkPt (o4*r[2]! - o2) (Float.exp (ln10 * (-0.7 + r[3]!)))
    let ty := tOf p1 p2 p1.Y p2.Y
    -- the integral of U_T over the wall plane, polar about the midpoint, ρ = L tan s
    let cx := oH*(p1.x + p2.x)
    let L := oH*(p1.y + p2.y) + oH*Float.abs (p1.x - p2.x)
    let mut acc := z0
    for ip in [0:nPan] do
      for g in [0:4] do
        let sv := halfPi * (ip.toFloat + oH*(gx[g]! + o1)) / nPan.toFloat
        let ws := halfPi * oH * gw[g]! / nPan.toFloat
        let rho := L * Float.tan sv
        let jac := rho * L / (Float.cos sv * Float.cos sv)
        let mut ring := z0
        for it in [0:nTh] do
          let th := twoPi * (it.toFloat + oH) / nTh.toFloat
          ring := ring + (uT p1 p2 (cx + rho*Float.cos th) z0 (rho*Float.sin th)).t
        acc := acc + ws * jac * ring * twoPi / nTh.toFloat
    let rel := Float.abs (acc + twoPi*ty.t) / Float.abs (twoPi*ty.t)
    worstRel := max worstRel rel
    tyMax := max tyMax ty.margin
    -- normal derivatives at a and b
    let dA := duT p1 p2 (-o1) z0
    let dB := duT p1 p2 o1 z0
    dAmax := max dAmax dA.margin
    dBmax := max dBmax dB.margin
    let ua := uT p1 p2 (-o1) z0 z0
    let ub := uT p1 p2 o1 z0 z0
    abMax := max abMax (max (Float.abs ua.margin) (Float.abs ub.margin))
    -- U_T on the closed far half-space of space, 4000 points
    let mut fm := huge
    for _ in [0:4000] do
      let mut q : Array Float := #[]
      for _ in [0:3] do
        s := xs64 s
        q := q.push (unif s)
      let w := uT p1 p2 (o8*q[0]! - o4) (-(Float.exp (ln10 * (-3.0 + 4.0*q[1]!)))) (o8*q[2]! - o4)
      fm := min fm w.margin
    farMin := min farMin fm
    -- the sign of ∂U_T/∂ω₂ along the wall line ω₃ = 0
    let mut dmin := huge
    let mut dmax := -huge
    for i in [0:2401] do
      let d := duT p1 p2 (-12.0 + 0.01*i.toFloat) z0
      dmin := min dmin d.t
      dmax := max dmax d.t
    IO.println s!"pair {t}: x1 ({s3 p1.x}, {s3 p1.y}) x2 ({s3 p2.x}, {s3 p2.y}): T[y] {s15 ty.t} \
      -(1/2π)∫U_T {s15 (-(acc/twoPi))} relative difference {s3 rel}; dU_T/dω2 at a {s3 dA.t} at \
      b {s3 dB.t}; on the wall line min {s3 dmin} max {s3 dmax}; U_T/scale on the far half-space \
      at least {s3 fm}"
  IO.println s!"green pairs={nPair} panels={nPan} angles={nTh}: largest relative difference of \
    ∫U_T and -2π T[y] {s3 worstRel}; largest T[y]/scale {s3 tyMax}; largest normal derivative / \
    scale at a {s3 dAmax}, at b {s3 dBmax}; |U_T(a)|, |U_T(b)| / scale at most {s3 abMax}; least \
    U_T/scale on the far half-space {s3 farMin}"

-- ------------------------------------------------------------------ quant
/-- the defect of a unit source at (xi, eta) on the pair -/
@[inline] def psi (xi eta : Float) (p1 p2 : Pt) : TV :=
  tOf p1 p2 (J.rsqrt (radJ p1 xi eta z0)) (J.rsqrt (radJ p2 xi eta z0))

def runQuant (args : List String) : IO Unit := do
  let eps := argF args 1 0.01
  let nS := argN args 2 20000
  let seed := argN args 3 1
  let mut s : UInt64 := seed.toUInt64 * 1000003 + 4242
  for site in [0:2] do
    let xi := if site == 0 then -o1 else o1
    let mut posG := 0
    let mut posL := 0
    let mut posM := 0
    let mut bestL := -huge
    let mut wit : Array Float := #[z0, z0, z0, z0]
    for _ in [0:nS] do
      let mut r : Array Float := #[]
      for _ in [0:12] do
        s := xs64 s
        r := r.push (unif s)
      -- global pairs
      let g1 := mkPt (6.0*r[0]! - 3.0) (Float.exp (ln10 * (-2.0 + 2.6*r[1]!)))
      let g2 := mkPt (6.0*r[2]! - 3.0) (Float.exp (ln10 * (-2.0 + 2.6*r[3]!)))
      if (psi xi eps g1 g2).margin > 1e-9 then posG := posG + 1
      -- pairs at the scale of the source
      let l1 := mkPt (xi + eps*(20.0*r[4]! - 10.0)) (eps * Float.exp (ln10 * (-1.0 + 2.0*r[5]!)))
      let l2 := mkPt (xi + eps*(20.0*r[6]! - 10.0)) (eps * Float.exp (ln10 * (-1.0 + 2.0*r[7]!)))
      let tl := psi xi eps l1 l2
      if tl.margin > 1e-9 then posL := posL + 1
      if tl.margin > bestL then
        bestL := tl.margin
        wit := #[l1.x, l1.y, l2.x, l2.y]
      -- one point at the scale of the source, one anywhere
      let m2 := mkPt (6.0*r[8]! - 3.0) (Float.exp (ln10 * (-2.0 + 2.6*r[9]!)))
      if (psi xi eps l1 m2).margin > 1e-9 then posM := posM + 1
      if (psi xi eps m2 l1).margin > 1e-9 then posM := posM + 1
    IO.println s!"quant source ({s3 xi}, {s3 eps}): defect positive on {posG} of {nS} pairs of \
      all scales, on {posL} of {nS} pairs at the scale of the source, on {posM} of {2*nS} mixed \
      pairs; largest margin {s3 bestL} at x1 ({s15 wit[0]!}, {s15 wit[1]!}) x2 ({s15 wit[2]!}, \
      {s15 wit[3]!})"

-- ------------------------------------------------------------------ hcens
/-- the jet in (x, y) of h = Φ_Q - g_a u_a - g_b u_b; `none` off the domain -/
def hJet (c : Cfg) (Q : Circ) (ga gb x y : Float) : Option J :=
  let p := mkPtX x y
  match phiJ c p Q with
  | some j => some (J.sub (J.sub j (J.smul ga p.UA)) (J.smul gb p.UB))
  | none => none

/-- Newton iteration for a critical point of h inside the domain of Φ_Q -/
def newtonH (c : Cfg) (Q : Circ) (ga gb x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut calm := 0
  for _ in [0:200] do
    match hJet c Q ga gb x y with
    | none => return none
    | some h =>
      let gn := Float.sqrt (h.a*h.a + h.b*h.b)
      let hs := Float.abs h.aa + Float.abs h.bb + Float.abs h.ab + tiny
      if gn.isNaN then return none
      let det := h.aa*h.bb - h.ab*h.ab
      let mut sx := (h.bb*h.a - h.ab*h.b) / det
      let mut sy := (h.aa*h.b - h.ab*h.a) / det
      let sl := Float.sqrt (sx*sx + sy*sy)
      if sl.isNaN || sl.isInf then return none
      if sl <= 1e-13 * (Float.abs x + y) || gn <= 1e-14 * hs * y then
        calm := calm + 1
        if calm >= 3 then return some (x, y)
      let lim := 0.3 * y
      if sl > lim then
        sx := sx*lim/sl
        sy := sy*lim/sl
      -- stay inside the domain
      let mut t := o1
      let mut tries := 0
      while tries < 40 && (y - t*sy <= z0 || (hJet c Q ga gb (x - t*sx) (y - t*sy)).isNone) do
        t := t * oH
        tries := tries + 1
      if tries >= 40 then return none
      x := x - t*sx
      y := y - t*sy
      if Float.abs x > 1e3 || y > 1e3 then return none
  return none

def hcSide (c : Cfg) (mx : Array Crit) (tag : String) (grid : Nat) : IO Unit := do
  let up := mx.filter (fun o => o.y > z0)
  IO.println s!"side {tag}: {up.size} maxima"
  for o in up do
    let Q := oscC o.x o.y
    let pu := mkPt o.x o.y
    let hP := potJ c pu
    let ga := hP.a
    let gb := hP.b
    let mut found : Array (Float × Float × Float) := #[]
    let mut nCrit := 0
    let mut nStart := 0
    let mut crits : Array (Float × Float) := #[]
    for i in [0:grid] do
      for k in [0:grid] do
        -- a grid of the hyperbolic disc of radius 4 about x₀ (in geodesic polar coordinates)
        let rr := 4.0 * (i.toFloat + oH) / grid.toFloat
        let th := twoPi * (k.toFloat + 0.3) / grid.toFloat
        -- the point at hyperbolic distance rr from (x0, s0) in the direction th
        let tt := Float.tanh (oH*rr)
        let zr := tt * Float.cos th
        let zi := tt * Float.sin th
        -- the Cayley map of the disc to the half-plane, centre to i: w = i (1 + z)/(1 - z)
        let dn := (o1 - zr)*(o1 - zr) + zi*zi
        let wx := -(o2*zi) / dn
        let wy := (o1 - zr*zr - zi*zi) / dn
        let sx := o.x + o.y*wx
        let sy := o.y*wy
        if (hJet c Q ga gb sx sy).isSome then
          nStart := nStart + 1
          match newtonH c Q ga gb sx sy with
          | none => pure ()
          | some (x, y) =>
            let mut dup := false
            for z in crits do
              if Float.sqrt ((z.1 - x)*(z.1 - x) + (z.2 - y)*(z.2 - y)) < 1e-7 * y then
                dup := true
            if !dup then
              crits := crits.push (x, y)
              nCrit := nCrit + 1
              match hJet c Q ga gb x y with
              | some h =>
                if h.aa + h.bb < z0 && h.aa*h.bb - h.ab*h.ab > z0 then
                  found := found.push (x, y, h.v)
              | none => pure ()
    let mut line := ""
    for z in found do
      line := line ++ s!" ({s15 z.1}, {s15 z.2.1})"
    let hx := hJet c Q ga gb o.x o.y
    let eig := match hx with
      | some h =>
        let tr := h.aa + h.bb
        let ds := Float.sqrt ((h.aa - h.bb)*(h.aa - h.bb)/o4 + h.ab*h.ab)
        s!"{s3 (tr/o2 - ds)} {s3 (tr/o2 + ds)}"
      | none => "?"
    IO.println s!"  x0 ({s15 o.x}, {s15 o.y}) eig f {s3 o.l1} {s3 o.l2}, eig h {eig} (predicted \
      {s3 (o2*o.l1 + o.l2)} {s3 (o.l1 + o2*o.l2)}): {nStart} starts in the cell, {nCrit} critical \
      points of h, {found.size} nondegenerate maxima:{line}"

def runHcens (args : List String) : IO Unit := do
  let c ← readCfg args[1]!
  let grid := argN args 2 60
  IO.println (cfgLine c)
  let mx := census c 60
  hcSide c mx "H+" grid
  hcSide c.flip (mx.map (fun o => { o with y := -o.y })) "H- (mirrored)" grid

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "self" => runSelf args
  | some "beds" => runBeds args
  | some "samp" => runSamp args
  | some "rand" => runRand args
  | some "chk" => runChk args
  | some "mono" => runMono args
  | some "pmono" => runPmono args
  | some "four" => runFour args
  | some "green" => runGreen args
  | some "quant" => runQuant args
  | some "hcens" => runHcens args
  | _ => IO.println "usage: checkcells self|beds|samp|rand|chk|mono|pmono|four|green|quant|hcens \
      ... (see the module docstring)"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.CheckCells

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.CheckCells.run args
