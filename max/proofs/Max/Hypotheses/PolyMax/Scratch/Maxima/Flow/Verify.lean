/-! # Independent checks of the flow report (verifier, Lean `Float`, evidence only)

Own code of the verifier, sharing nothing with the prover's census. Subcommands:

- `v ident N SEED`: identities at random points: P1 (f_y = Y - W y, mirror gap), P3 (variance form,
charges, level, W = Y/y, Hess_u P, mixed form and its criterion), P6 (N1), (N2).
- `v cens N SEED M TWO EXT GRID` and `v censp ...` (maximum planted): censuses of random
configurations; P1(b), P1(c), P2, P6 (**), (S1), (S2), M <= m.
- `v geo N SEED NS`: extrema of V on geodesics of the upper half-space (P5a).
- `v chord N SEED NS TWO`: extrema of f on semicircles, circles about a, b and Apollonius circles
(P5b).
- `v ucv N SEED M NPTS NPAIRS TWO NEEDPOS`: u-convexity of the crest region, extreme ranges ((U)).
- `v fixed`: the examples R1, R2, R3 of the report; `v fixed2`: the configuration with M = 3 and two
maxima of equal charges and level (the false clause of P3); `v symgad`: the scan that found it; `v
pair`: the R6 control; `v sigma`: the R4 control; `v uline`: the R5 control; `v sym NC NH NG`:
point-symmetric pairs ((S1)).

Claims backed: the verifier's checks in `reports/FlowCheck.txt`. Written by the verifier of the flow
report (fifteenth session); the binaries v, v2, ..., v7 of the report are builds of successive
versions of this file, this is the final one (it has every subcommand).

The original header comment of the program:

Adversarial checks of the report max.JVwtkogh (verifier, own code; Lean 4 Float; evidence only).
Sites: a = (-1,0) charge -al, b = (1,0) charge -be, positives ps.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v.c Max/Hypotheses/PolyMax/Scratch/Maxima/Flow/Verify.lean` and
`leanc -O2 $TMPDIR/v.c -o $TMPDIR/v` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Verify

structure Pos where
  x : Float
  y : Float
  q : Float
deriving Inhabited

structure Cfg where
  al : Float
  be : Float
  ps : Array Pos
deriving Inhabited

structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  w : Float
  bigY : Float
  p : Float
  sc : Float
  sc3 : Float
  dn : Float
deriving Inhabited

def addSite (j : Jet) (sx sy q x y : Float) : Jet :=
  let dx := x - sx; let dy := y - sy
  let r2 := dx*dx + dy*dy
  let r := Float.sqrt r2
  let ir := 1.0 / r
  let ir3 := ir*ir*ir
  let ir5 := ir3*ir*ir
  { f := j.f + q*ir, gx := j.gx - q*dx*ir3, gy := j.gy - q*dy*ir3,
    hxx := j.hxx + q*(3.0*dx*dx*ir5 - ir3), hxy := j.hxy + q*3.0*dx*dy*ir5,
    hyy := j.hyy + q*(3.0*dy*dy*ir5 - ir3), w := j.w + q*ir3,
    bigY := j.bigY + q*sy*ir3, p := j.p,
    sc := j.sc + q.abs*ir*ir, sc3 := j.sc3 + q.abs*ir3, dn := if r < j.dn then r else j.dn }

def jet (c : Cfg) (x y : Float) : Jet := Id.run do
  let mut j : Jet := {f := 0.0, gx := 0.0, gy := 0.0, hxx := 0.0, hxy := 0.0, hyy := 0.0, w := 0.0,
                      bigY := 0.0, p := 0.0, sc := 0.0, sc3 := 0.0, dn := 1e300}
  for s in c.ps do j := addSite j s.x s.y s.q x y
  let p := j.f
  j := addSite j (-1.0) 0.0 (-c.al) x y
  j := addSite j 1.0 0.0 (-c.be) x y
  return {j with p := p}

def posPot (ps : Array Pos) (x y : Float) : Float := Id.run do
  let mut f := 0.0
  for s in ps do
    let dx := x - s.x; let dy := y - s.y
    f := f + s.q / Float.sqrt (dx*dx + dy*dy)
  return f

-- charge map F(x) = (alpha, beta)
def cmap (ps : Array Pos) (x y : Float) : Float × Float := Id.run do
  let mut sx := 0.0; let mut sy := 0.0
  for s in ps do
    let dx := x - s.x; let dy := y - s.y
    let r := Float.sqrt (dx*dx+dy*dy); let ir3 := 1.0/(r*r*r)
    sx := sx + s.q*dx*ir3; sy := sy + s.q*dy*ir3
  let ra := Float.sqrt ((x+1.0)*(x+1.0)+y*y); let rb := Float.sqrt ((x-1.0)*(x-1.0)+y*y)
  let vax := (x+1.0)/(ra*ra*ra); let vay := y/(ra*ra*ra)
  let vbx := (x-1.0)/(rb*rb*rb); let vby := y/(rb*rb*rb)
  let det := vax*vby - vay*vbx
  return ((sx*vby - sy*vbx)/det, (vax*sy - vay*sx)/det)

def eig2 (a b c : Float) : Float × Float :=
  let m := (a + c) / 2.0
  let d := Float.sqrt (((a - c)/2.0)^2 + b*b)
  (m - d, m + d)

def sci (x : Float) : String :=
  if x == 0.0 || x.isNaN || x.isInf then toString x else
  let e := (Float.log10 x.abs).floor
  let m := x / Float.exp (e * Float.log 10.0)
  s!"{m}e{e.toInt64}"

def rnd (r : IO.Ref UInt64) : IO Float := do
  let x ← r.get
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  r.set x
  return (x >>> 11).toFloat / 9007199254740992.0

def uni (r : IO.Ref UInt64) (lo hi : Float) : IO Float := do
  return lo + (hi-lo)*(← rnd r)

def logu (r : IO.Ref UInt64) (lo hi : Float) : IO Float := do
  return Float.exp (Float.log lo + (Float.log hi - Float.log lo)*(← rnd r))

-- random configuration; two = positives on both sides; ext = extreme ranges
def rcfg (r : IO.Ref UInt64) (m : Nat) (two ext : Bool) : IO Cfg := do
  let mut ps : Array Pos := #[]
  for _ in [0:m] do
    let x ← if ext then uni r (-6.0) 6.0 else uni r (-3.0) 3.0
    let h ← if ext then logu r 1e-3 10.0 else uni r 0.1 3.0
    let sgn ← rnd r
    let y := if two && sgn < 0.5 then h else -h
    let q ← if ext then logu r 1e-4 100.0 else logu r 0.1 3.0
    ps := ps.push {x, y, q}
  let al ← if ext then logu r 1e-3 30.0 else logu r 0.05 3.0
  let be ← if ext then logu r 1e-3 30.0 else logu r 0.05 3.0
  return {al, be, ps}

def showCfg (c : Cfg) : String := Id.run do
  let mut s := s!"CFG -1 0 0 {-c.al} 1 0 0 {-c.be}"
  for p in c.ps do s := s ++ s!" {p.x} {p.y} 0 {p.q}"
  return s

-- ------------------------------------------------------------------ identities (P1, P3, P6 N1 N2)
def xOfU (ua ub sgn : Float) : Option (Float × Float) :=
  let ra := 1.0/ua; let rb := 1.0/ub
  let xi := (ra*ra - rb*rb)/4.0
  let y2 := ra*ra - (xi+1.0)*(xi+1.0)
  if ua > 0.0 && ub > 0.0 && y2 > 0.0 then some (xi, sgn*Float.sqrt y2) else none

def xOfS (s1 s2 sgn : Float) : Option (Float × Float) :=
  let xi := (s1 - s2)/4.0
  let y2 := s1 - (xi+1.0)*(xi+1.0)
  if s1 > 0.0 && s2 > 0.0 && y2 > 0.0 then some (xi, sgn*Float.sqrt y2) else none

def pU (ps : Array Pos) (ua ub sgn : Float) : Float :=
  match xOfU ua ub sgn with
  | some (x, y) => posPot ps x y
  | none => 0.0/0.0

def pS (ps : Array Pos) (s1 s2 sgn : Float) : Float :=
  match xOfS s1 s2 sgn with
  | some (x, y) => posPot ps x y
  | none => 0.0/0.0

def ident (n seed : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed*7919 + 12345))
  let mut eFy := 0.0
  let mut eVar := 0.0
  let mut eAl := 0.0
  let mut eLev := 0.0
  let mut eW := 0.0
  let mut eU := 0.0; let mut eM := 0.0; let mut nM := 0; let mut critBad := 0; let mut critN := 0
  let mut gapMin := 1e300; let mut nK := 0; let mut n1Bad := 0; let mut n2Bad := 0
  let mut n1Max := 0.0; let mut n2Max := 0.0
  for it in [0:n] do
    let m := 1 + it % 5
    let c0 ← rcfg r m true false
    let x ← uni r (-4.0) 4.0
    let y0 ← uni r (-4.0) 4.0
    let y := if y0.abs < 0.02 then 0.02 else y0
    -- P1: finite difference of f in y against Y - W y, arbitrary alpha, beta
    let j0 := jet c0 x y
    let h := 1e-5
    let fd := ((jet c0 x (y+h)).f - (jet c0 x (y-h)).f) / (2.0*h)
    let e1 := (fd - (j0.bigY - j0.w*y)).abs / (j0.sc + 1e-300)
    if j0.dn > 0.05 && e1 > eFy then eFy := e1
    -- mirror gap by convexity: P(Rx) - P(x) + 2 y Y >= 0 for every x
    let gap := (posPot c0.ps x (-y) - j0.p + 2.0*y*j0.bigY) / j0.p
    if gap < gapMin then gapMin := gap
    -- P3 at the charges F(x)
    let (al, be) := cmap c0.ps x y
    let c : Cfg := {c0 with al := al, be := be}
    let j := jet c x y
    let th ← uni r 0.0 6.283185307179586
    let vx := Float.cos th; let vy := Float.sin th
    let vHv := j.hxx*vx*vx + 2.0*j.hxy*vx*vy + j.hyy*vy*vy
    let ax := -1.0 - x; let ay := -y; let bx := 1.0 - x; let by' := -y
    let ra := Float.sqrt (ax*ax+ay*ay); let rb := Float.sqrt (bx*bx+by'*by')
    let za := (ax*vx + ay*vy)/(ra*ra); let zb := (bx*vx + by'*vy)/(rb*rb)
    let det := ax*by' - ay*bx
    let mut sVar := 0.0
    let mut sTa := 0.0
    let mut sTb := 0.0
    let mut sLev := 0.0
    let mut sWl := 0.0
    for s in c.ps do
      let px := s.x - x; let py := s.y - y
      let la := (px*by' - py*bx)/det
      let lb := (ax*py - ay*px)/det
      let rk2 := px*px + py*py
      let rk := Float.sqrt rk2
      let om := s.q/rk
      let ta := la*ra*ra/rk2; let tb := lb*rb*rb/rk2
      let mean := ta*za + tb*zb
      sVar := sVar + om*(ta*za*za + tb*zb*zb - mean*mean)
      sTa := sTa + om*ta; sTb := sTb + om*tb
      sLev := sLev + om*(1.0 - ta - tb)
      sWl := sWl + (s.q/(rk2*rk))*(1.0 - la - lb)
    let rhs := -3.0*sVar - j.w
    let e2 := (vHv - rhs).abs / j.sc3
    if j.dn > 0.05 && e2 > eVar then eVar := e2
    let e3 := ((al/ra - sTa).abs + (be/rb - sTb).abs) / j.p
    if j.dn > 0.05 && e3 > eAl then eAl := e3
    let e4 := (j.f - sLev).abs / j.p
    if j.dn > 0.05 && e4 > eLev then eLev := e4
    let e5 := ((j.w - sWl).abs + (j.w - j.bigY/y).abs) / j.sc3
    if j.dn > 0.05 && e5 > eW then eW := e5
    -- gradient form: second difference of P along a u-line against v^T H v
    let sgn := if y > 0.0 then 1.0 else -1.0
    let ua := 1.0/ra; let ub := 1.0/rb
    let dua := ua*za; let dub := ub*zb
    let dnu := Float.sqrt (dua*dua + dub*dub)
    let ep := 1e-4 * (if ua < ub then ua else ub) * (if y.abs < 1.0 then y*y else 1.0) / dnu
    let pp := pU c.ps (ua + ep*dua) (ub + ep*dub) sgn
    let pm := pU c.ps (ua - ep*dua) (ub - ep*dub) sgn
    let p0 := pU c.ps ua ub sgn
    let d2 := (pp - 2.0*p0 + pm)/(ep*ep)
    if j.dn > 0.5 && y.abs > 0.5 && !d2.isNaN then
      let e6 := (d2 - vHv).abs / j.sc3
      if e6 > eU then eU := e6
    -- mixed-derivative form in s = (ra^2, rb^2)
    let s1 := ra*ra; let s2 := rb*rb
    let hh := 1e-4 * (if y.abs < 1.0 then y*y else 1.0)
    let h1 := hh; let h2 := hh
    let f00 := pS c.ps s1 s2 sgn
    let fp0 := pS c.ps (s1+h1) s2 sgn; let fm0 := pS c.ps (s1-h1) s2 sgn
    let f0p := pS c.ps s1 (s2+h2) sgn; let f0m := pS c.ps s1 (s2-h2) sgn
    let fpp := pS c.ps (s1+h1) (s2+h2) sgn; let fmm := pS c.ps (s1-h1) (s2-h2) sgn
    let fpm := pS c.ps (s1+h1) (s2-h2) sgn; let fmp := pS c.ps (s1-h1) (s2+h2) sgn
    let q1 := (fp0 - fm0)/(2.0*h1); let q2 := (f0p - f0m)/(2.0*h2)
    let q11 := (fp0 - 2.0*f00 + fm0)/(h1*h1); let q22 := (f0p - 2.0*f00 + f0m)/(h2*h2)
    let q12 := (fpp - fpm - fmp + fmm)/(4.0*h1*h2)
    let m12 := s1*s2*q12
    let m13 := s1*(-1.5*q1 - s1*q11 - s2*q12)
    let m23 := s2*(-1.5*q2 - s2*q22 - s1*q12)
    let form := -4.0*(m12*(za-zb)*(za-zb) + m13*za*za + m23*zb*zb)
    let ok := !(fpp.isNaN || fmm.isNaN || fpm.isNaN || fmp.isNaN ||
      fp0.isNaN || fm0.isNaN || f0p.isNaN || f0m.isNaN)
    let (l1, l2) := eig2 j.hxx j.hxy j.hyy
    if ok && j.dn > 0.5 && y.abs > 0.5 then
      nM := nM + 1
      let e7 := (form - vHv).abs / j.sc3
      if e7 > eM then eM := e7
      let e2s := m12*m23 + m23*m13 + m13*m12
      let e1s := m12 + m23 + m13
      let crit := e2s > 0.0 && e1s > 0.0
      let negdef := l2 < 0.0
      -- skip near-degenerate points
      if l2.abs > 1e-3*j.sc3 && l1.abs > 1e-3*j.sc3 then
        critN := critN + 1
        if crit != negdef then critBad := critBad + 1
    -- P6 (N1), (N2) at points of K
    if al > 0.0 && be > 0.0 && l2 < 0.0 then
      nK := nK + 1
      let bigA := al/(ra*ra*ra); let bigB := be/(rb*rb*rb)
      let cg := (ax*bx + ay*by')/(ra*rb)
      let sg2 := 1.0 - cg*cg
      let mn := if bigA < bigB then bigA else bigB
      let v1 := j.w.abs / (3.0*mn*sg2)
      if v1 > n1Max then n1Max := v1
      if !(j.w < 0.0 && v1 < 1.0) then n1Bad := n1Bad + 1
      let v2a := (al/ra)/j.p; let v2b := (be/rb)/j.p
      let v2 := if v2a > v2b then v2a else v2b
      if v2 > n2Max then n2Max := v2
      if !(v2 < 1.0) then n2Bad := n2Bad + 1
  IO.println s!"ident n={n} seed={seed}"
  IO.println s!"  P1  f_y = Y - W y : worst |fd - formula|/scale = {sci eFy}"
  IO.println s!"  P1b min of (P(Rx)-P(x)+2yY)/P over all samples = {sci gapMin}   (must be >= 0)"
  IO.println (s!"  P3  variance identity worst rel err = {sci eVar}; alpha/r_a, beta/r_b err = " ++
      s!"{sci eAl}; level err = {sci eLev}; W = sum w l_x = Y/y err = {sci eW}")
  IO.println (s!"  P3  Hess_u P (second difference along u-line) vs v^T H v: worst rel err = " ++
      s!"{sci eU}")
  IO.println (s!"  P3  mixed form -4 sum m_ij (z_i-z_j)^2 vs v^T H v: worst rel err = {sci eM} " ++
      s!"over {nM} samples; criterion mismatches {critBad} of {critN}")
  IO.println (s!"  P6  points in K: {nK}; N1 violations {n1Bad} (max |W|/(3 min(A,B) sin^2 g) = " ++
      s!"{n1Max}); N2 violations {n2Bad} (max of alpha/(r_a P), beta/(r_b P) = {n2Max})")

-- ------------------------------------------------------------------ planar census
structure Eq2 where
  x : Float
  y : Float
  w : Float
  l1 : Float
  l2 : Float
  f : Float
  sc3 : Float
deriving Inhabited

def newton (c : Cfg) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:120] do
    let j := jet c x y
    let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    if g < 1e-13 * j.sc then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    if det == 0.0 then return none
    let mut px := -(j.hyy*j.gx - j.hxy*j.gy)/det
    let mut py := -(-j.hxy*j.gx + j.hxx*j.gy)/det
    let pn := Float.sqrt (px*px+py*py)
    let cap := 0.3 * j.dn
    if pn > cap then
      px := px*cap/pn; py := py*cap/pn
    x := x + px; y := y + py
    if x.abs > 1e3 || y.abs > 1e3 || x.isNaN || y.isNaN then return none
  return none

def census (c : Cfg) (g : Nat) (box : Float) : Array Eq2 := Id.run do
  let mut out : Array Eq2 := #[]
  let mut starts : Array (Float × Float) := #[]
  for i in [0:g] do
    for k in [0:g] do
      starts := starts.push (-box + 2.0*box*(i.toFloat + 0.5)/g.toFloat,
        -box + 2.0*box*(k.toFloat + 0.37)/g.toFloat)
  let mut sites : Array (Float × Float) := #[(-1.0, 0.0), (1.0, 0.0)]
  for p in c.ps do sites := sites.push (p.x, p.y)
  for s in sites do
    for rr in [0.01, 0.03, 0.08, 0.2, 0.45] do
      for a in [0:12] do
        let th := 6.283185307179586 * (a.toFloat + 0.25) / 12.0
        starts := starts.push (s.1 + rr*Float.cos th, s.2 + rr*Float.sin th)
  for st in starts do
    match newton c st.1 st.2 with
    | none => pure ()
    | some (x, y) =>
      let mut dup := false
      for e in out do
        if (e.x - x).abs + (e.y - y).abs < 1e-6 * (1.0 + x.abs + y.abs) then dup := true
      if !dup then
        let j := jet c x y
        let (l1, l2) := eig2 j.hxx j.hxy j.hyy
        out := out.push {x, y, w := j.w, l1, l2, f := j.f, sc3 := j.sc3}
  return out

structure Counts where
  maxP : Nat := 0
  maxM : Nat := 0
  minP : Nat := 0
  minM : Nat := 0
  lsP : Nat := 0
  lsM : Nat := 0
  hsP : Nat := 0
  hsM : Nat := 0
  deg : Nat := 0
  onLine : Nat := 0
  lightM : Nat := 0   -- light equilibria in Pi-
  heavyP : Nat := 0   -- heavy equilibria in Pi+
deriving Inhabited

def classify (es : Array Eq2) : Counts := Id.run do
  let mut k : Counts := {}
  for e in es do
    let up := e.y > 0.0
    if e.y.abs < 1e-9 then k := {k with onLine := k.onLine + 1}
    if e.l1.abs < 1e-7*e.sc3 || e.l2.abs < 1e-7*e.sc3 || e.w.abs < 1e-9*e.sc3 then
      k := {k with deg := k.deg + 1}
    if e.w < 0.0 && !up then k := {k with lightM := k.lightM + 1}
    if e.w > 0.0 && up then k := {k with heavyP := k.heavyP + 1}
    if e.l2 < 0.0 then
      if up then k := {k with maxP := k.maxP + 1} else k := {k with maxM := k.maxM + 1}
    else if e.l1 > 0.0 then
      if up then k := {k with minP := k.minP + 1} else k := {k with minM := k.minM + 1}
    else if e.w < 0.0 then
      if up then k := {k with lsP := k.lsP + 1} else k := {k with lsM := k.lsM + 1}
    else
      if up then k := {k with hsP := k.hsP + 1} else k := {k with hsM := k.hsM + 1}
  return k

def showCounts (k : Counts) : String :=
  (s!"max +{k.maxP} -{k.maxM} | min +{k.minP} -{k.minM} | lightS +{k.lsP} -{k.lsM} | heavyS " ++
      s!"+{k.hsP} -{k.hsM} | deg {k.deg} onLine {k.onLine}")

-- pairs of light equilibria: (**) of P6 and the mirror gap of P1(b)
def pairChecks (c : Cfg) (es : Array Eq2) : Float × Float × Nat := Id.run do
  let mut worst := 0.0      -- max of LHS/RHS in (**), must be <= 1
  let mut gapMin := 1e300   -- min of (f(Rx) - f(x)) / (2 y^2 |W|), must be >= 1
  let mut np := 0
  for i in [0:es.size] do
    let e := es[i]!
    if e.w < 0.0 then
      let jr := jet c e.x (-e.y)
      let g := (jr.f - e.f) / (2.0*e.y*e.y*e.w.abs)
      if g < gapMin then gapMin := g
      for k in [i+1:es.size] do
        let d := es[k]!
        if d.w < 0.0 then
          np := np + 1
          let ra1 := Float.sqrt ((e.x+1.0)^2 + e.y^2); let rb1 := Float.sqrt ((e.x-1.0)^2 + e.y^2)
          let ra2 := Float.sqrt ((d.x+1.0)^2 + d.y^2); let rb2 := Float.sqrt ((d.x-1.0)^2 + d.y^2)
          let lhs := (e.w.abs + d.w.abs)*((e.x-d.x)^2 + (e.y-d.y)^2)
          let rhs := c.al*(1.0/ra1^3 - 1.0/ra2^3)*(ra2^2 - ra1^2) +
            c.be*(1.0/rb1^3 - 1.0/rb2^3)*(rb2^2 - rb1^2)
          let ratio := lhs/rhs
          if ratio > worst || rhs <= 0.0 then worst := if rhs <= 0.0 then 1e300 else ratio
  return (worst, gapMin, np)

def cens (n seed m : Nat) (two ext : Bool) (g : Nat) (plant : Bool := false) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed*104729 + 777))
  let mut nGood := 0; let mut nBadGlobal := 0; let mut nDeg := 0
  let mut p2Bad := 0; let mut p1cBad := 0; let mut lineBad := 0
  let mut worst := 0.0; let mut gapMin := 1e300; let mut npairs := 0
  let mut s1Bad := 0; let mut s2Bad := 0; let mut mBad := 0
  let mut histM : Array Nat := Array.replicate 8 0
  let mut tight := 0
  for _ in [0:n] do
    let c0 ← rcfg r m two ext
    let mut c := c0
    if plant then
      let mut found := false
      for _ in [0:4000] do
        if !found then
          let x ← uni r (-4.0) 4.0
          let y ← uni r (-5.0) 5.0
          let (al, be) := cmap c0.ps x y
          if al > 0.0 && be > 0.0 && y.abs > 1e-3 then
            let j := jet {c0 with al := al, be := be} x y
            let (_, l2) := eig2 j.hxx j.hxy j.hyy
            if l2 < -1e-4*j.sc3 then
              found := true
              c := {c0 with al := al, be := be}
    let es := census c g 8.0
    let k := classify es
    let mut q := -c.al - c.be
    let mut mp := 0; let mut mm := 0
    for p in c.ps do
      q := q + p.q
      if p.y > 0.0 then mp := mp + 1 else mm := mm + 1
    let bigM := k.maxP + k.maxM; let mu := k.minP + k.minM
    let sAll := k.lsP + k.lsM + k.hsP + k.hsM
    if k.deg > 0 then nDeg := nDeg + 1
    else if sAll != bigM + mu + m + 1 then nBadGlobal := nBadGlobal + 1
    else
      nGood := nGood + 1
      histM := histM.modify (if bigM < 7 then bigM else 7) (· + 1)
      let (w, gm, np) := pairChecks c es
      if w > worst then worst := w
      if gm < gapMin then gapMin := gm
      npairs := npairs + np
      if k.onLine > 0 then
        lineBad := lineBad + 1
        IO.println s!"  ON LINE: {showCfg c} :: {showCounts k}"
      if !two then
        -- P1(c): light iff Pi+ ; P2: half-plane relations
        if k.lightM > 0 || k.heavyP > 0 || k.maxM > 0 || k.minP > 0 then
          p1cBad := p1cBad + 1
          IO.println s!"  P1c VIOLATION: {showCfg c} :: {showCounts k}"
        let okP := if q > 0.0 then k.lsP == k.maxP + 2 else k.lsP == k.maxP + 1
        let okM := if q > 0.0 then k.hsM + 1 == m + k.minM else k.hsM == m + k.minM
        if !(okP && okM) then
          p2Bad := p2Bad + 1
          IO.println s!"  P2 VIOLATION Q={q}: {showCfg c} :: {showCounts k}"
      if k.maxP > 0 && k.maxM > 0 then
        s1Bad := s1Bad + 1
        IO.println s!"  S1 VIOLATION: {showCfg c} :: {showCounts k}"
      if k.maxP > 1 + mp || k.maxM > 1 + mm then
        s2Bad := s2Bad + 1
        IO.println s!"  S2 VIOLATION: {showCfg c} :: {showCounts k}"
      if (k.maxP == 1 + mp && k.maxP > 1) || (k.maxM == 1 + mm && k.maxM > 1) then
        tight := tight + 1
      if bigM > m then
        mBad := mBad + 1
        IO.println s!"  M > m: {showCfg c} :: {showCounts k}"
  IO.println (s!"cens n={n} seed={seed} m={m} two={two} ext={ext} grid={g}: good {nGood}, " ++
      s!"global Poincare-Hopf failed (census incomplete) {nBadGlobal}, degenerate {nDeg}")
  IO.println s!"  histogram of M (0..7+): {histM}"
  IO.println s!"  P1c violations {p1cBad}; P2 violations {p2Bad}; equilibria on the line {lineBad}"
  IO.println (s!"  P6(**) pairs of light equilibria {npairs}, worst LHS/RHS = {sci worst} (must " ++
      s!"be <= 1)")
  IO.println (s!"  P1(b) min of (f(Rx)-f(x))/(2 y^2 |W|) over light equilibria = {gapMin} (must " ++
      s!"be >= 1)")
  IO.println (s!"  S1 violations {s1Bad}; S2 violations {s2Bad} (tight with M_side >= 2: " ++
      s!"{tight}); M > m: {mBad}")

-- ------------------------------------------------------------------ P5: extrema on geodesics and
-- chords
def v3 (c : Cfg) (x y z : Float) : Float := Id.run do
  let mut f := 0.0
  for s in c.ps do
    f := f + s.q / Float.sqrt ((x-s.x)^2 + (y-s.y)^2 + z*z)
  f := f - c.al / Float.sqrt ((x+1.0)^2 + y*y + z*z) - c.be / Float.sqrt ((x-1.0)^2 + y*y + z*z)
  return f

def absSum (c : Cfg) (x y z : Float) : Float := Id.run do
  let mut f := 0.0
  for s in c.ps do
    f := f + s.q / Float.sqrt ((x-s.x)^2 + (y-s.y)^2 + z*z)
  f := f + c.al / Float.sqrt ((x+1.0)^2 + y*y + z*z) + c.be / Float.sqrt ((x-1.0)^2 + y*y + z*z)
  return f

-- number of sign changes of the increments of a sampled function (increments below noise ignored)
def extrema (vals scal : Array Float) : Nat := Id.run do
  let mut last := 0.0
  let mut cnt := 0
  for i in [0:vals.size - 1] do
    let d := vals[i+1]! - vals[i]!
    if d.abs > 1e-12 * scal[i]! then
      if last != 0.0 && (d > 0.0) != (last > 0.0) then cnt := cnt + 1
      last := d
  return cnt

def geo (n seed ns : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed*65537 + 99))
  let mut hist : Array Nat := Array.replicate 10 0
  let mut best := 0
  let mut bestS := ""
  for it in [0:n] do
    let m := 1 + it % 6
    let mut ps : Array Pos := #[]
    for _ in [0:m] do
      ps := ps.push {x := (← uni r (-3.0) 3.0), y := (← uni r (-3.0) 3.0),
                     q := (← logu r 0.01 10.0)}
    let c : Cfg := {al := (← logu r 0.01 10.0), be := (← logu r 0.01 10.0), ps}
    for _ in [0:20] do
      let x1 ← uni r (-4.0) 4.0; let y1 ← uni r (-4.0) 4.0
      let x2 ← uni r (-4.0) 4.0; let y2 ← uni r (-4.0) 4.0
      let cx := (x1+x2)/2.0; let cy := (y1+y2)/2.0
      let rho := Float.sqrt ((x2-x1)^2 + (y2-y1)^2)/2.0
      let ex := (x2-x1)/(2.0*rho); let ey := (y2-y1)/(2.0*rho)
      let mut vals : Array Float := Array.mkEmpty ns
      let mut scal : Array Float := Array.mkEmpty ns
      for i in [0:ns] do
        let th := 3.141592653589793 * (i.toFloat + 0.5) / ns.toFloat
        let px := cx - rho*Float.cos th*ex
        let py := cy - rho*Float.cos th*ey
        let pz := rho*Float.sin th
        vals := vals.push (v3 c px py pz); scal := scal.push (absSum c px py pz)
      let e := extrema vals scal
      hist := hist.modify (if e < 9 then e else 9) (· + 1)
      if e > best then
        best := e
        bestS := s!"{showCfg c} arc ({x1},{y1})-({x2},{y2})"
  IO.println (s!"geo n={n} seed={seed} ns={ns}: histogram of the number of local extrema of V " ++
      s!"on the open geodesic (0..9+): {hist}")
  IO.println s!"  largest {best} at {bestS}"

def chord (n seed ns : Nat) (two : Bool) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed*31337 + 5))
  let mut histS : Array Nat := Array.replicate 10 0
  let mut histA : Array Nat := Array.replicate 10 0
  let mut histAp : Array Nat := Array.replicate 10 0
  for it in [0:n] do
    let m := 1 + it % 5
    let c ← rcfg r m two true
    for kind in [0:3] do
      for _ in [0:8] do
        -- centre and radius of a semicircle centred on the line ab
        let mut cx := 0.0; let mut rho := 1.0
        if kind == 0 then
          cx ← uni r (-5.0) 5.0; rho ← logu r 0.05 6.0
        else if kind == 1 then
          let pick ← rnd r
          cx := if pick < 0.5 then -1.0 else 1.0
          rho ← logu r 0.05 6.0
        else
          let k ← logu r 0.2 5.0
          let k := if (k - 1.0).abs < 0.02 then 1.05 else k
          cx := -(1.0 + k*k)/(1.0 - k*k); rho := Float.sqrt (cx*cx - 1.0)
        let mut vals : Array Float := Array.mkEmpty ns
        let mut scal : Array Float := Array.mkEmpty ns
        for i in [0:ns] do
          let th := 3.141592653589793 * (i.toFloat + 0.5) / ns.toFloat
          let px := cx + rho*Float.cos th; let py := rho*Float.sin th
          vals := vals.push (v3 c px py 0.0); scal := scal.push (absSum c px py 0.0)
        let e := extrema vals scal
        let e := if e < 9 then e else 9
        if kind == 0 then histS := histS.modify e (· + 1)
        else if kind == 1 then histA := histA.modify e (· + 1)
        else histAp := histAp.modify e (· + 1)
  IO.println (s!"chord n={n} seed={seed} ns={ns} two={two}: local extrema of f on semicircles " ++
      s!"of Pi+ (histograms 0..9+)")
  IO.println s!"  centred anywhere on the line ab (bound 5): {histS}"
  IO.println s!"  centred at a or b (bound 3):              {histA}"
  IO.println s!"  Apollonius circles (bound 3):             {histAp}"

-- ------------------------------------------------------------------ (U): u-convexity of the crest
-- region, extreme ranges
def inKt (ps : Array Pos) (x y : Float) (needPos : Bool) : Bool × Float :=
  let (al, be) := cmap ps x y
  let j := jet {al, be, ps} x y
  let (_, l2) := eig2 j.hxx j.hxy j.hyy
  ((l2 < 0.0) && (!needPos || (al > 0.0 && be > 0.0)), l2 / j.sc3)

def ucv (n seed m npts npairs : Nat) (two needPos : Bool) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed*48271 + 31))
  let mut nCfg := 0
  let mut nPair := 0
  let mut failDom := 0
  let mut failK := 0
  let mut worst := -1e300
  let mut failCfg := 0
  let mut exmpl := ""
  for _ in [0:n] do
    let c ← rcfg r m two true
    -- sample points of Pi+ in the crest region
    let mut pts : Array (Float × Float) := #[]
    for _ in [0:npts] do
      let x ← uni r (-8.0) 8.0
      let y ← logu r 1e-3 40.0
      let (ink, _) := inKt c.ps x y needPos
      if ink && pts.size < 600 then pts := pts.push (x, y)
    if pts.size >= 2 then
      nCfg := nCfg + 1
      let mut bad := false
      for _ in [0:npairs] do
        let i := ((← rnd r) * pts.size.toFloat).floor.toUInt64.toNat % pts.size
        let k := ((← rnd r) * pts.size.toFloat).floor.toUInt64.toNat % pts.size
        if i != k then
          nPair := nPair + 1
          let (x0, y0) := pts[i]!; let (x1, y1) := pts[k]!
          let ua0 := 1.0/Float.sqrt ((x0+1.0)^2 + y0*y0)
          let ub0 := 1.0/Float.sqrt ((x0-1.0)^2 + y0*y0)
          let ua1 := 1.0/Float.sqrt ((x1+1.0)^2 + y1*y1)
          let ub1 := 1.0/Float.sqrt ((x1-1.0)^2 + y1*y1)
          for s in [1:8] do
            let t := s.toFloat/8.0
            match xOfU ((1.0-t)*ua0 + t*ua1) ((1.0-t)*ub0 + t*ub1) 1.0 with
            | none =>
              failDom := failDom + 1; bad := true
              if exmpl == "" then exmpl := (s!"{showCfg c} x0=({x0},{y0}) x1=({x1},{y1}) t={t} " ++
                  s!"leaves the domain")
            | some (x, y) =>
              let (ink, l2) := inKt c.ps x y needPos
              if !ink then
                if l2 > 1e-9 || needPos then
                  failK := failK + 1; bad := true
                  if exmpl == "" then exmpl := (s!"{showCfg c} x0=({x0},{y0}) x1=({x1},{y1}) " ++
                      s!"t={t} at ({x},{y}) lmax/scale={sci l2}")
                if l2 > worst then worst := l2
      if bad then failCfg := failCfg + 1
  IO.println (s!"ucv n={n} seed={seed} m={m} two={two} needPos={needPos}: configurations with " ++
      s!">= 2 crest points {nCfg}, pairs {nPair}")
  IO.println (s!"  u-segment leaves the domain: {failDom}; leaves the crest region: {failK} " ++
      s!"(worst lmax/scale {sci worst}); failing configurations {failCfg}")
  if exmpl != "" then IO.println s!"  first failure: {exmpl}"

-- ------------------------------------------------------------------ fixed examples of the report
-- (R1, R2, R3)
def fixed : IO Unit := do
  -- R1
  let c1 : Cfg := {al := 0.496830, be := 2.709866,
                   ps := #[{x := -0.979481, y := -0.501733, q := 0.467236},
                     {x := -0.006488, y := 0.075947, q := 9.750540}]}
  let es := census c1 120 8.0
  IO.println s!"R1 exmpl: {showCounts (classify es)}"
  for e in es do
    IO.println s!"   eq ({e.x}, {e.y}) W={e.w} l1={e.l1} l2={e.l2}"
  -- R2
  let c2 : Cfg := {al := 2.148992, be := 0.772326,
                   ps := #[{x := 0.868665, y := -2.425848, q := 0.066299},
                     {x := -0.533854, y := -0.543399, q := 3.504803}]}
  let ns := 200000
  let mut vals : Array Float := Array.mkEmpty ns
  let mut scal : Array Float := Array.mkEmpty ns
  for i in [0:ns] do
    let th := 3.141592653589793 * (i.toFloat + 0.5) / ns.toFloat
    let px := -4.156721 + 4.608186*Float.cos th; let py := 4.608186*Float.sin th
    vals := vals.push (v3 c2 px py 0.0); scal := scal.push (absSum c2 px py 0.0)
  let mut nmax := 0
  for i in [1:ns-1] do
    if vals[i]! > vals[i-1]! && vals[i]! > vals[i+1]! then
      nmax := nmax + 1
      let th := 3.141592653589793 * (i.toFloat + 0.5) / ns.toFloat
      IO.println s!"   R2 local max on the semicircle at theta={th} f={vals[i]!}"
  IO.println s!"R2 exmpl: local maxima on the semicircle {nmax}, local extrema {extrema vals scal}"
  -- R3
  let s3 := Float.sqrt 3.0
  let c3 : Cfg := {al := 1.0/(3.0*s3), be := 1.0/(3.0*s3), ps := #[{x := 0.0, y := -s3, q := 1.0}]}
  let es3 := census c3 120 8.0
  IO.println s!"R3 exmpl: {showCounts (classify es3)}"
  for e in es3 do
    IO.println s!"   eq ({e.x}, {e.y}) f={e.f} W={e.w} l1={e.l1} l2={e.l2}"
  IO.println s!"   f(0, 1e-9) = {(jet c3 0.0 1e-9).f}"

-- point-symmetric pair p1 = (c,-h), p2 = (-c,h), equal charges: a point x of K in Pi+ with alpha(x)
-- = beta(x)
-- would give maxima at x and -x of the same f (a counterexample to S1).  D = log(alpha/beta) on K.
def symScan (nc nh ng : Nat) (qr : Float) : IO Unit := do
  let mut nK := 0; let mut nBoth := 0; let mut nCross := 0; let mut minAbs := 1e300
  let mut ex := ""; let mut exMin := ""
  for ic in [0:nc] do
    for ih in [0:nh] do
      let c := -4.0 + 8.0*(ic.toFloat+0.5)/nc.toFloat
      let h := Float.exp (Float.log 0.02 +
        (Float.log 5.0 - Float.log 0.02)*(ih.toFloat+0.5)/nh.toFloat)
      let ps : Array Pos := #[{x := c, y := -h, q := 1.0}, {x := -c, y := h, q := qr}]
      let mut dd : Array Float := Array.replicate (ng*ng) (0.0/0.0)
      let mut lo := 1e300; let mut hi := -1e300; let mut cnt := 0
      for i in [0:ng] do
        for k in [0:ng] do
          let x := -6.0 + 12.0*(i.toFloat+0.5)/ng.toFloat
          let y := Float.exp (Float.log 0.01 +
            (Float.log 10.0 - Float.log 0.01)*(k.toFloat+0.5)/ng.toFloat)
          let (al, be) := cmap ps x y
          if al > 0.0 && be > 0.0 then
            let j := jet {al, be, ps} x y
            let (_, l2) := eig2 j.hxx j.hxy j.hyy
            if l2 < 0.0 then
              cnt := cnt + 1
              let d := Float.log (al/be)
              dd := dd.set! (i*ng + k) d
              if d < lo then lo := d
              if d > hi then hi := d
      if cnt > 0 then
        nK := nK + 1
        let a := if lo.abs < hi.abs then lo.abs else hi.abs
        let a := if lo < 0.0 && hi > 0.0 then 0.0 else a
        if lo < 0.0 && hi > 0.0 then nBoth := nBoth + 1
        else if a < minAbs then
          minAbs := a; exMin := s!"c={c} h={h} cells={cnt} D in [{lo},{hi}]"
        let mut cross := false
        for i in [0:ng-1] do
          for k in [0:ng-1] do
            let d0 := dd[i*ng+k]!; let d1 := dd[(i+1)*ng+k]!; let d2 := dd[i*ng+k+1]!
            if !d0.isNaN then
              if (!d1.isNaN && d0*d1 < 0.0) || (!d2.isNaN && d0*d2 < 0.0) then cross := true
        if cross then
          nCross := nCross + 1
          if ex == "" then ex := s!"c={c} h={h} cells={cnt} D in [{lo},{hi}]"
  IO.println (s!"symScan {nc} x {nh} configurations, grid {ng}, charge ratio {qr}: K nonempty " ++
      s!"in Pi+ {nK}; D takes both signs on K {nBoth}; sign change between adjacent K cells " ++
      s!"{nCross}")
  IO.println s!"  least |D| among configurations with one sign: {sci minAbs} at {exMin}"
  if ex != "" then IO.println s!"  first crossing: {ex}"

-- symmetric gadget: R3 example plus two small mirror-symmetric positive charges near the two
-- symmetric light saddles
def symGad : IO Unit := do
  let s3 := Float.sqrt 3.0
  let al := 1.0/(3.0*s3)
  let base : Cfg := {al := al, be := al, ps := #[{x := 0.0, y := -s3, q := 1.0}]}
  let some (sx, sy) := newton base 1.056122 2.019375 | IO.println "no saddle"
  let j := jet base sx sy
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  -- eigenvector of l1
  let ex0 := j.hxy; let ey0 := l1 - j.hxx
  let n := Float.sqrt (ex0*ex0 + ey0*ey0)
  let ex := ex0/n; let ey := ey0/n
  IO.println s!"saddle ({sx},{sy}) l1={l1} l2={l2} descending direction ({ex},{ey})"
  for kap in [0.134, 0.136, 0.138, 0.140, 0.142, 0.144, 0.146, 0.148] do
    for dd in [-0.2, -0.1, -0.05, 0.05, 0.1, 0.2] do
      let eps := kap * l1.abs * dd.abs^3
      let px := sx + dd*ex; let py := sy + dd*ey
      let c : Cfg :=
        {base with ps := #[{x := 0.0, y := -s3, q := 1.0}, {x := px, y := py, q := eps},
                           {x := -px, y := py, q := eps}]}
      let es := census c 80 8.0
      let k := classify es
      let bigM := k.maxP + k.maxM
      let sAll := k.lsP + k.lsM + k.hsP + k.hsM
      if bigM >= 2 then
        IO.println (s!"eps={eps} d={dd}: {showCounts k} " ++
            s!"globalPH={decide (sAll == bigM + k.minP + k.minM + 4)}")
        for e in es do
          if e.l2 < 0.0 then IO.println s!"     max ({e.x}, {e.y}) f={sci e.f} l2={sci e.l2}"

-- explicit mirror-symmetric example with two maxima of equal level and equal charges: T(x1) = T(x2)
def fixed2 : IO Unit := do
  let c : Cfg := {al := 0.1924500897, be := 0.1924500897,
                  ps := #[{x := 0.0, y := -1.7320508076, q := 1.0},
                    {x := 1.062079, y := 2.219286, q := 2.2188e-5},
                    {x := -1.062079, y := 2.219286, q := 2.2188e-5}]}
  let es := census c 100 8.0
  let k := classify es
  IO.println s!"{showCfg c}"
  IO.println (s!"  {showCounts k}  (planar relation S + S_h = M + mu + m + 1: " ++
      s!"{decide (k.lsP + k.lsM + k.hsP + k.hsM == k.maxP + k.maxM + k.minP + k.minM + 4)})")
  for e in es do
    if e.l2 < 0.0 then
      let (al, be) := cmap c.ps e.x e.y
      IO.println (s!"   max ({sci e.x}, {sci e.y}) f - 0.0946 = {sci (e.f - 0.0946)} " ++
          s!"l1/sc3={sci (e.l1/e.sc3)} l2/sc3={sci (e.l2/e.sc3)} F(x) - (al,be) = " ++
          s!"({sci (al - c.al)}, {sci (be - c.be)})")

-- control: a pair reported as failing by the author (two-sided, R6); my own crest test along the
-- u-segment
def pairChk : IO Unit := do
  let ps : Array Pos := #[{x := 0.208455, y := -1.874717, q := 1.821560},
    {x := 0.470303, y := 1.045078, q := 0.008651}]
  let x0 := -0.107143; let y0 := 1.178571; let x1 := 0.25; let y1 := 1.821429
  let ua0 := 1.0/Float.sqrt ((x0+1.0)^2 + y0*y0); let ub0 := 1.0/Float.sqrt ((x0-1.0)^2 + y0*y0)
  let ua1 := 1.0/Float.sqrt ((x1+1.0)^2 + y1*y1); let ub1 := 1.0/Float.sqrt ((x1-1.0)^2 + y1*y1)
  for s in [0:9] do
    let t := s.toFloat/8.0
    match xOfU ((1.0-t)*ua0 + t*ua1) ((1.0-t)*ub0 + t*ub1) 1.0 with
    | none => IO.println s!"t={t}: outside the domain"
    | some (x, y) =>
      let (al, be) := cmap ps x y
      let (ink, l2) := inKt ps x y false
      IO.println (s!"t={t}: x=({x},{y}) alpha={sci al} beta={sci be} in K~ = {ink} " ++
          s!"lmax/scale={sci l2}")

-- R4 control: point masses on the plane Sigma (xi_k, height z_k), kernel q / sqrt((xi-xi_k)^2 + y^2
-- + z_k^2)
-- returns (alpha, beta, lmax / scale) of f at its own charges
def sigmaState (ys : Array Pos) (x y : Float) : Float × Float × Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut sc := 0.0
  for s in ys do
    let dx := x - s.x
    let r2 := dx*dx + y*y + s.y*s.y
    let r := Float.sqrt r2; let ir3 := 1.0/(r2*r); let ir5 := ir3/r2
    gx := gx - s.q*dx*ir3; gy := gy - s.q*y*ir3
    hxx := hxx + s.q*(3.0*dx*dx*ir5 - ir3)
    hxy := hxy + s.q*3.0*dx*y*ir5
    hyy := hyy + s.q*(3.0*y*y*ir5 - ir3)
    sc := sc + s.q*ir3
  -- grad(-al/ra - be/rb) = al (x-a)/ra^3 + be (x-b)/rb^3 ; solve g + al va + be vb = 0
  let ra := Float.sqrt ((x+1.0)^2 + y*y); let rb := Float.sqrt ((x-1.0)^2 + y*y)
  let vax := (x+1.0)/ra^3; let vay := y/ra^3; let vbx := (x-1.0)/rb^3; let vby := y/rb^3
  let det := vax*vby - vay*vbx
  let al := ((-gx)*vby - (-gy)*vbx)/det
  let be := (vax*(-gy) - vay*(-gx))/det
  let dxa := x + 1.0; let dxb := x - 1.0
  hxx := hxx - al*(3.0*dxa*dxa/ra^5 - 1.0/ra^3) - be*(3.0*dxb*dxb/rb^5 - 1.0/rb^3)
  hxy := hxy - al*3.0*dxa*y/ra^5 - be*3.0*dxb*y/rb^5
  hyy := hyy - al*(3.0*y*y/ra^5 - 1.0/ra^3) - be*(3.0*y*y/rb^5 - 1.0/rb^3)
  let (_, l2) := eig2 hxx hxy hyy
  return (al, be, l2 / (sc + al.abs/ra^3 + be.abs/rb^3))

def sigmaChk : IO Unit := do
  let ys : Array Pos := #[{x := -1.107965, y := 2.563021, q := 0.230064},
    {x := 0.662326, y := 0.962780, q := 0.009962}]
  for pr in [((-0.291667, 0.458333), (3.291667, 0.458333)),
      ((-0.041667, 0.041667), (1.708333, 2.291667)),
      ((-0.125, 0.041667), (2.291667, 1.958333))] do
    let ((x0, y0), (x1, y1)) := pr
    IO.println s!"pair ({x0},{y0}) - ({x1},{y1})"
    let ua0 := 1.0/Float.sqrt ((x0+1.0)^2 + y0*y0); let ub0 := 1.0/Float.sqrt ((x0-1.0)^2 + y0*y0)
    let ua1 := 1.0/Float.sqrt ((x1+1.0)^2 + y1*y1); let ub1 := 1.0/Float.sqrt ((x1-1.0)^2 + y1*y1)
    for s in [0:17] do
      let t := s.toFloat/16.0
      match xOfU ((1.0-t)*ua0 + t*ua1) ((1.0-t)*ub0 + t*ub1) 1.0 with
      | none => IO.println s!"  t={t}: not a real point of Pi+"
      | some (x, y) =>
        let (al, be, l2) := sigmaState ys x y
        IO.println (s!"  t={t}: x=({x},{y}) alpha={sci al} beta={sci be} lmax/scale={sci l2} in " ++
            s!"K = {decide (al > 0.0 && be > 0.0 && l2 < 0.0)}")

-- R5 control: sign pattern of the second derivative of P along a u-line (one far charge)
def ulineChk : IO Unit := do
  let ps : Array Pos := #[{x := 0.904794, y := -1.059960, q := 0.034017}]
  let x0 := 2.154119; let y0 := 0.140571; let x1 := -2.203674; let y1 := 4.089273
  let ua0 := 1.0/Float.sqrt ((x0+1.0)^2 + y0*y0); let ub0 := 1.0/Float.sqrt ((x0-1.0)^2 + y0*y0)
  let ua1 := 1.0/Float.sqrt ((x1+1.0)^2 + y1*y1); let ub1 := 1.0/Float.sqrt ((x1-1.0)^2 + y1*y1)
  let n := 6000
  let h := 2e-4
  let mut last := 0   -- 0 non-real, 1 negative, 2 positive
  let mut out := ""
  for i in [0:n] do
    let t := -3.0 + 7.0*i.toFloat/n.toFloat
    let p0 := pU ps ((1.0-t)*ua0 + t*ua1) ((1.0-t)*ub0 + t*ub1) 1.0
    let pp := pU ps ((1.0-t-h)*ua0 + (t+h)*ua1) ((1.0-t-h)*ub0 + (t+h)*ub1) 1.0
    let pm := pU ps ((1.0-t+h)*ua0 + (t-h)*ua1) ((1.0-t+h)*ub0 + (t-h)*ub1) 1.0
    let d2 := pp - 2.0*p0 + pm
    let st := if d2.isNaN then 0 else if d2 < 0.0 then 1 else 2
    if st != last then
      out := out ++ (s!" " ++
          s!"t={t}:") ++ (if st == 0 then "non-real" else if st == 1 then "P''<0" else "P''>0")
      last := st
  IO.println s!"u-line of R5 example, sign pattern of P'' along the line:{out}"

def run (args : List String) : IO Unit := do
  match args with
  | ["ident", n, seed] => ident n.toNat! seed.toNat!
  | ["cens", n, seed, m, two, ext, g] =>
    cens n.toNat! seed.toNat! m.toNat! (two == "1") (ext == "1") g.toNat!
  | ["censp", n, seed, m, two, ext, g] =>
    cens n.toNat! seed.toNat! m.toNat! (two == "1") (ext == "1") g.toNat! true
  | ["geo", n, seed, ns] => geo n.toNat! seed.toNat! ns.toNat!
  | ["chord", n, seed, ns, two] => chord n.toNat! seed.toNat! ns.toNat! (two == "1")
  | ["ucv", n, seed, m, npts, npairs, two, needPos] =>
    ucv n.toNat! seed.toNat! m.toNat! npts.toNat! npairs.toNat! (two == "1") (needPos == "1")
  | ["fixed"] => fixed
  | ["uline"] => ulineChk
  | ["sigma"] => sigmaChk
  | ["pair"] => pairChk
  | ["fixed2"] => fixed2
  | ["symgad"] => symGad
  | ["sym", nc, nh, ng] => symScan nc.toNat! nh.toNat! ng.toNat! 1.0
  | _ => IO.println ("usage: v ident N SEED | cens N SEED M TWO EXT GRID | geo N SEED NS | " ++
      "chord N SEED NS TWO | ucv N SEED M NPTS NPAIRS TWO NEEDPOS | fixed")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Verify

open Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Verify in
/-- Entry point: `Verify.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
