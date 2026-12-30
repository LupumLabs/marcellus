/-! # Independent verifier of the crest records of the random census (Lean `Float`, evidence only)

Charges q_i at p_i in R³; V = Σ q_i / |x - p_i|, grad V = -Σ q_i d_i / r_i³,
Hess V = Σ q_i (3 d dᵀ / r⁵ - I / r³), w_i = q_i / r_i³, W = Σ w_i. Light: W ≤ 0. Crest: light,
Hessian with two negative eigenvalues; strict if W / Σ|w_i| < -10⁻¹²; crests counted as u-points
u = (1/ρ_a, 1/ρ_b), a, b the sites with negative charge.

Census: Newton on grad V with the exact 3×3 adjugate inverse, step at most 0.4 of the distance to
the nearest site, backtracking, convergence at relative residual 10⁻¹⁴ (accepted at 10⁻¹² after
three polishing steps); starts on log-uniform shells around the sites, in a near-plane box, a fat
box, near segments between sites and far away; a second pass of 400 starts around every
equilibrium found; deduplication at 10⁻⁷ of the nearest-site distance. Index from Jacobi
eigenvalues, cross-checked with the sign of det Hess. Degree check n1 - n2 = sign Q - (m - 2).
Ghosts: Newton in R⁴ for V4 = Σ q_i / sqrt(|x - p_i|² + t²); M4 (det Hess V4 > 0) and S4
(det < 0), ±t counted once. Morse check c - h + M4 - S4 = -1 - [Q > 0].

A record file has one configuration per line, `NAME N x y z q ...` (decimal) or
`NAME CFG N h_1 ... h_4N` (IEEE-754 hex), N sites with the negative charges first.
Modes (`main`), each running on every line of FILE whose first word is NAME:
- `census FILE NAME starts seed ghostStarts`: full report (census A with this seed, census B with
  a second seed, union, every equilibrium, degree, ghosts, Morse check, identity (*)), ending
  with a `SUMMARY` line.
- `perturb FILE NAME sigma trials starts seed`: random perturbations (coordinates + N(0, σ²),
  charges × (1 + σ N)); histogram of the strict crest count.
- `scan FILE NAME k axis lo hi steps starts ghostStarts`: move site k along axis 0, 1, 2 (or
  scale its charge, axis 3) by steps + 1 values from lo to hi; one `SCAN` line each.
- `gc FILE NAME k dz`: targeted ghost search on the (z, t) circle around site k after moving it by
  dz in height.
- `diff FILE A B`: largest coordinate difference between configurations A and B.

Claims it backs (see `README.md` in this directory): V1 (the records R2 .. R6 and T3 reproduce,
`census`), V3 (the lifted crests are fragile, `scan`, `perturb`, `gc`), V4 (the mean W of a
lifted pair is positive, `census` and `scan`), all on `records/cfg_all.txt`.

Written in the fifteenth session by the verifier as `V.lean`, the source of the binary `v`.
Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v.c Max/Hypotheses/PolyMax/Scratch/Census/Random/Verify.lean` and
`leanc -O2 $TMPDIR/v.c -o $TMPDIR/v` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Random.Verify

structure Cfg where
  name : String := ""
  px : Array Float := #[]
  py : Array Float := #[]
  pz : Array Float := #[]
  q  : Array Float := #[]
  deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.q.size
def Cfg.Q (c : Cfg) : Float := c.q.foldl (· + ·) 0.0
def Cfg.negIdx (c : Cfg) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:c.n] do
    if c.q[i]! < 0.0 then a := a.push i
  return a
def Cfg.m (c : Cfg) : Nat := c.n - c.negIdx.size

-- parsing -------------------------------------------------------------------
def parseDec (s : String) : Float := Id.run do
  -- [-]d.ddddde[-]dd
  let cs := s.toList
  let mut neg := false
  let mut mant : Nat := 0
  let mut fracDigits : Nat := 0
  let mut inFrac := false
  let mut inExp := false
  let mut eneg := false
  let mut ex : Nat := 0
  let mut first := true
  for ch in cs do
    if inExp then
      if ch == '-' then eneg := true
      else if ch == '+' then pure ()
      else ex := ex * 10 + (ch.toNat - 48)
    else if ch == '-' && first then neg := true
    else if ch == '.' then inFrac := true
    else if ch == 'e' || ch == 'E' then inExp := true
    else
      mant := mant * 10 + (ch.toNat - 48)
      if inFrac then fracDigits := fracDigits + 1
    first := false
  -- value = mant * 10^(sgn ex - fracDigits)
  let e : Int := (if eneg then -(ex : Int) else (ex : Int)) - (fracDigits : Int)
  let v := if e >= 0 then Float.ofScientific mant false e.toNat
    else Float.ofScientific mant true (-e).toNat
  return if neg then -v else v

def parseHex (s : String) : Float := Id.run do
  let mut b : UInt64 := 0
  for ch in s.toList do
    let d : UInt64 := if ch.isDigit then (ch.toNat - 48).toUInt64 else (ch.toNat - 87).toUInt64
    b := b * 16 + d
  return Float.ofBits b

/-- decimal line: name N x y z q ...;  hex line: name CFG N hx hy hz hq ... -/
def parseLine (line : String) : Cfg := Id.run do
  let ws := (line.splitOn " ").filter (· != "")
  let name := ws[0]!
  let hex := ws[1]! == "CFG"
  let off := if hex then 2 else 1
  let n := ws[off]!.toNat!
  let mut c : Cfg := { name := name }
  for i in [0:n] do
    let f := fun (k : Nat) =>
      let s := ws[off + 1 + 4*i + k]!; if hex then parseHex s else parseDec s
    c := { c with px := c.px.push (f 0), py := c.py.push (f 1), pz := c.pz.push (f 2),
                  q := c.q.push (f 3) }
  return c

-- formatting ----------------------------------------------------------------
def pow10 (e : Int) : Float :=
  if e >= 0 then Float.ofScientific 1 false e.toNat else Float.ofScientific 1 true (-e).toNat

def fmtE (x : Float) (d : Nat) : String := Id.run do
  if x.isNaN then return "NaN"
  if x == 0.0 then return "0"
  let s := if x < 0.0 then "-" else ""
  let a := x.abs
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mf := a / pow10 e
  if mf >= 10.0 then e := e + 1; mf := a / pow10 e
  if mf < 1.0 then e := e - 1; mf := a / pow10 e
  let mut k := (Float.round (mf * pow10 ((d : Int) - 1))).toUInt64.toNat
  if k >= 10 ^ d then k := k / 10; e := e + 1
  let ds := toString k
  let body := if d == 1 then ds
    else String.ofList (ds.toList.take 1) ++ "." ++ String.ofList (ds.toList.drop 1)
  return s ++ body ++ "e" ++ toString e

def f15 (x : Float) : String := fmtE x 15
def f4 (x : Float) : String := fmtE x 4

-- field ----------------------------------------------------------------------
structure Ev where
  g : Array Float     -- 3
  h : Array Float     -- 9
  scale : Float       -- sum |q|/r^2
  W : Float
  sabs : Float        -- sum |w|
  V : Float
  dmin : Float
  inear : Nat
  deriving Inhabited

def evalAt (c : Cfg) (x y z : Float) : Ev := Id.run do
  let mut gx := 0.0; let mut gy := 0.0; let mut gz := 0.0
  let mut hxx := 0.0; let mut hyy := 0.0; let mut hzz := 0.0
  let mut hxy := 0.0; let mut hxz := 0.0; let mut hyz := 0.0
  let mut sc := 0.0; let mut W := 0.0; let mut sa := 0.0; let mut V := 0.0
  let mut dmin := 1.0e300; let mut inear := 0
  for i in [0:c.n] do
    let dx := x - c.px[i]!; let dy := y - c.py[i]!; let dz := z - c.pz[i]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    if r < dmin then dmin := r; inear := i
    let qi := c.q[i]!
    let w := qi / (r2 * r)
    let t := 3.0 * w / r2
    gx := gx - w*dx; gy := gy - w*dy; gz := gz - w*dz
    hxx := hxx + t*dx*dx - w; hyy := hyy + t*dy*dy - w; hzz := hzz + t*dz*dz - w
    hxy := hxy + t*dx*dy; hxz := hxz + t*dx*dz; hyz := hyz + t*dy*dz
    sc := sc + qi.abs / r2; W := W + w; sa := sa + w.abs; V := V + qi / r
  return { g := #[gx, gy, gz], h := #[hxx, hxy, hxz, hxy, hyy, hyz, hxz, hyz, hzz],
           scale := sc, W := W, sabs := sa, V := V, dmin := dmin, inear := inear }

def det3 (h : Array Float) : Float :=
  h[0]! * (h[4]!*h[8]! - h[5]!*h[7]!) - h[1]! * (h[3]!*h[8]! - h[5]!*h[6]!) +
    h[2]! * (h[3]!*h[7]! - h[4]!*h[6]!)

/-- solve h s = b by adjugate -/
def solve3 (h : Array Float) (b : Array Float) : Option (Array Float) := Id.run do
  let d := det3 h
  if d == 0.0 || d.isNaN then return none
  let a00 := h[4]!*h[8]! - h[5]!*h[7]!
  let a01 := -(h[1]!*h[8]! - h[2]!*h[7]!)
  let a02 := h[1]!*h[5]! - h[2]!*h[4]!
  let a10 := -(h[3]!*h[8]! - h[5]!*h[6]!)
  let a11 := h[0]!*h[8]! - h[2]!*h[6]!
  let a12 := -(h[0]!*h[5]! - h[2]!*h[3]!)
  let a20 := h[3]!*h[7]! - h[4]!*h[6]!
  let a21 := -(h[0]!*h[7]! - h[1]!*h[6]!)
  let a22 := h[0]!*h[4]! - h[1]!*h[3]!
  let s0 := (a00*b[0]! + a01*b[1]! + a02*b[2]!) / d
  let s1 := (a10*b[0]! + a11*b[1]! + a12*b[2]!) / d
  let s2 := (a20*b[0]! + a21*b[1]! + a22*b[2]!) / d
  if s0.isNaN || s1.isNaN || s2.isNaN || s0.isInf || s1.isInf || s2.isInf then return none
  return some #[s0, s1, s2]

def nrm3 (v : Array Float) : Float := Float.sqrt (v[0]!*v[0]! + v[1]!*v[1]! + v[2]!*v[2]!)

/-- symmetric 3x3 eigenvalues, ascending, via cyclic Jacobi rotations (polished) -/
def eig3 (h0 : Array Float) : Array Float := Id.run do
  let mut a := h0
  for _ in [0:60] do
    let off := a[1]!*a[1]! + a[2]!*a[2]! + a[5]!*a[5]!
    let dg := a[0]!*a[0]! + a[4]!*a[4]! + a[8]!*a[8]!
    if off <= 1.0e-34 * dg then break
    for (p, qq) in [(0,1), (0,2), (1,2)] do
      let apq := a[3*p+qq]!
      if apq != 0.0 then
        let app := a[3*p+p]!; let aqq := a[3*qq+qq]!
        let th := (aqq - app) / (2.0 * apq)
        let t := (if th >= 0.0 then 1.0 else -1.0) / (th.abs + Float.sqrt (th*th + 1.0))
        let cs := 1.0 / Float.sqrt (t*t + 1.0); let sn := t * cs
        -- A <- J^T A J
        let mut b := a
        for k in [0:3] do
          let akp := a[3*k+p]!; let akq := a[3*k+qq]!
          b := b.set! (3*k+p) (cs*akp - sn*akq)
          b := b.set! (3*k+qq) (sn*akp + cs*akq)
        let mut c2 := b
        for k in [0:3] do
          let apk := b[3*p+k]!; let aqk := b[3*qq+k]!
          c2 := c2.set! (3*p+k) (cs*apk - sn*aqk)
          c2 := c2.set! (3*qq+k) (sn*apk + cs*aqk)
        a := c2
  let e := #[a[0]!, a[4]!, a[8]!]
  return e.qsort (· < ·)

-- RNG ------------------------------------------------------------------------
structure Rng where
  s : UInt64
def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)
def Rng.unif (r : Rng) : Float × Rng :=
  let (x, r) := r.next
  ((x >>> 11).toFloat / 9007199254740992.0, r)
def Rng.gauss (r : Rng) : Float × Rng :=
  let (u, r) := r.unif
  let (v, r) := r.unif
  (Float.sqrt (-2.0 * Float.log (u + 1.0e-300)) * Float.cos (6.283185307179586 * v), r)

-- Newton -----------------------------------------------------------------------
structure Eq3 where
  x : Array Float
  hits : Nat
  deriving Inhabited

def rel (c : Cfg) (x : Array Float) : Float :=
  let e := evalAt c x[0]! x[1]! x[2]!
  nrm3 e.g / e.scale

def newton (c : Cfg) (x0 : Array Float) (diam : Float) : Option (Array Float) := Id.run do
  let mut x := x0
  let mut e := evalAt c x[0]! x[1]! x[2]!
  let mut conv := false
  for _ in [0:200] do
    let gn := nrm3 e.g
    if gn <= 1.0e-14 * e.scale then conv := true; break
    match solve3 e.h #[-e.g[0]!, -e.g[1]!, -e.g[2]!] with
    | none => return none
    | some s =>
      let mut s := s
      let sn := nrm3 s
      let cap := 0.4 * e.dmin
      if sn > cap then s := s.map (· * (cap / sn))
      -- backtracking on |g|/scale
      let mut t := 1.0
      let mut xn := x
      let mut en := e
      let r0 := gn / e.scale
      for _ in [0:10] do
        xn := #[x[0]! + t*s[0]!, x[1]! + t*s[1]!, x[2]! + t*s[2]!]
        en := evalAt c xn[0]! xn[1]! xn[2]!
        if nrm3 en.g / en.scale < r0 then break
        t := 0.5 * t
      x := xn; e := en
      if nrm3 x > 200.0 * diam then return none
  if !conv then
    if nrm3 e.g > 1.0e-11 * e.scale then return none
  -- polish: 3 undamped steps
  for _ in [0:3] do
    match solve3 e.h #[-e.g[0]!, -e.g[1]!, -e.g[2]!] with
    | none => pure ()
    | some s =>
      let xn := #[x[0]! + s[0]!, x[1]! + s[1]!, x[2]! + s[2]!]
      let en := evalAt c xn[0]! xn[1]! xn[2]!
      if nrm3 en.g / en.scale <= nrm3 e.g / e.scale then x := xn; e := en
  if nrm3 e.g > 1.0e-12 * e.scale then return none
  if e.dmin < 1.0e-9 * diam then return none
  return some x


-- fast scalar Newton ------------------------------------------------------------
structure Fast where
  px : FloatArray
  py : FloatArray
  pz : FloatArray
  q  : FloatArray
  n  : Nat

def Cfg.fast (c : Cfg) : Fast :=
  { px := ⟨c.px⟩, py := ⟨c.py⟩, pz := ⟨c.pz⟩, q := ⟨c.q⟩, n := c.n }

structure E9 where
  gx : Float
  gy : Float
  gz : Float
  a : Float
  b : Float
  c : Float
  d : Float
  e : Float
  f : Float   -- H = [[a,b,c],[b,d,e],[c,e,f]]
  sc : Float
  dmin : Float

@[inline] def evalF (F : Fast) (x y z : Float) : E9 := Id.run do
  let mut gx := 0.0; let mut gy := 0.0; let mut gz := 0.0
  let mut a := 0.0; let mut b := 0.0; let mut cc := 0.0
  let mut d := 0.0; let mut e := 0.0; let mut f := 0.0
  let mut sc := 0.0; let mut dmin := 1.0e300
  for i in [0:F.n] do
    let dx := x - F.px[i]!; let dy := y - F.py[i]!; let dz := z - F.pz[i]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    if r < dmin then dmin := r
    let qi := F.q[i]!
    let w := qi / (r2 * r)
    let t := 3.0 * w / r2
    gx := gx - w*dx; gy := gy - w*dy; gz := gz - w*dz
    a := a + t*dx*dx - w; d := d + t*dy*dy - w; f := f + t*dz*dz - w
    b := b + t*dx*dy; cc := cc + t*dx*dz; e := e + t*dy*dz
    sc := sc + qi.abs / r2
  return ⟨gx, gy, gz, a, b, cc, d, e, f, sc, dmin⟩

@[inline] def E9.gn (E : E9) : Float := Float.sqrt (E.gx*E.gx + E.gy*E.gy + E.gz*E.gz)

/-- Newton step s = -H^{-1} g (adjugate); returns (sx, sy, sz, ok) -/
@[inline] def E9.step (E : E9) : Float × Float × Float × Bool :=
  let A00 := E.d*E.f - E.e*E.e
  let A01 := E.c*E.e - E.b*E.f
  let A02 := E.b*E.e - E.c*E.d
  let A11 := E.a*E.f - E.c*E.c
  let A12 := E.b*E.c - E.a*E.e
  let A22 := E.a*E.d - E.b*E.b
  let det := E.a*A00 + E.b*A01 + E.c*A02
  let sx := -(A00*E.gx + A01*E.gy + A02*E.gz) / det
  let sy := -(A01*E.gx + A11*E.gy + A12*E.gz) / det
  let sz := -(A02*E.gx + A12*E.gy + A22*E.gz) / det
  let ok := !(sx.isNaN || sy.isNaN || sz.isNaN || sx.isInf || sy.isInf || sz.isInf || det == 0.0)
  (sx, sy, sz, ok)

def newtonF (F : Fast) (x0 y0 z0 : Float) (diam : Float) : Option (Array Float) := Id.run do
  let mut x := x0; let mut y := y0; let mut z := z0
  let mut E := evalF F x y z
  let mut conv := false
  let mut best := 1.0e300
  let mut stall := 0
  for _ in [0:120] do
    let res := E.gn / E.sc
    if res <= 1.0e-14 then conv := true; break
    if res < 0.5 * best then best := res; stall := 0 else stall := stall + 1
    if stall > 25 then return none
    let (sx, sy, sz, ok) := E.step
    if !ok then return none
    let sn := Float.sqrt (sx*sx + sy*sy + sz*sz)
    let cap := 0.4 * E.dmin
    let k := if sn > cap then cap / sn else 1.0
    let mut t := k
    let mut xn := x; let mut yn := y; let mut zn := z
    let mut En := E
    for _ in [0:6] do
      xn := x + t*sx; yn := y + t*sy; zn := z + t*sz
      En := evalF F xn yn zn
      if En.gn / En.sc < res then break
      t := 0.5 * t
    x := xn; y := yn; z := zn; E := En
    if x.abs + y.abs + z.abs > 300.0 * diam then return none
  if !conv && E.gn > 1.0e-11 * E.sc then return none
  for _ in [0:3] do
    let (sx, sy, sz, ok) := E.step
    if ok then
      let En := evalF F (x+sx) (y+sy) (z+sz)
      if En.gn / En.sc <= E.gn / E.sc then x := x+sx; y := y+sy; z := z+sz; E := En
  if E.gn > 1.0e-12 * E.sc then return none
  if E.dmin < 1.0e-9 * diam then return none
  return some #[x, y, z]

def dist3 (a b : Array Float) : Float :=
  let d0 := a[0]!-b[0]!; let d1 := a[1]!-b[1]!; let d2 := a[2]!-b[2]!
  Float.sqrt (d0*d0 + d1*d1 + d2*d2)

def insertEq (c : Cfg) (eqs : Array Eq3) (x : Array Float) : Array Eq3 × Bool := Id.run do
  let e := evalAt c x[0]! x[1]! x[2]!
  for k in [0:eqs.size] do
    if dist3 eqs[k]!.x x < 1.0e-7 * e.dmin then
      return (eqs.set! k { eqs[k]! with hits := eqs[k]!.hits + 1 }, false)
  return (eqs.push { x := x, hits := 1 }, true)

def geom (c : Cfg) : Float × Array Float × Array Float := Id.run do
  -- diameter, centre, per-site nearest-neighbour separation
  let mut d := 0.0
  let mut cx := 0.0; let mut cy := 0.0; let mut cz := 0.0
  let mut sep := #[]
  for i in [0:c.n] do
    cx := cx + c.px[i]!; cy := cy + c.py[i]!; cz := cz + c.pz[i]!
    let mut s := 1.0e300
    for j in [0:c.n] do
      if i != j then
        let a0 := c.px[i]!-c.px[j]!; let a1 := c.py[i]!-c.py[j]!; let a2 := c.pz[i]!-c.pz[j]!
        let r := Float.sqrt (a0*a0 + a1*a1 + a2*a2)
        if r > d then d := r
        if r < s then s := r
    sep := sep.push s
  let nf := c.n.toFloat
  return (d, #[cx/nf, cy/nf, cz/nf], sep)

/-- a random start.  kinds: shells around sites (log radii, isotropic or z-squashed),
    near-plane box, fat box, segment points, far points. -/
def genStart (c : Cfg) (r : Rng) (diam : Float) (cen : Array Float) (sep : Array Float) :
    Array Float × Rng := Id.run do
  let mut r := r
  let (u, r1) := r.unif; r := r1
  if u < 0.40 then
    let (ui, r1) := r.unif; r := r1
    let i := min (c.n - 1) (ui * c.n.toFloat).toUInt64.toNat
    let (ue, r1) := r.unif; r := r1
    let rad := sep[i]! * pow10 0 * Float.exp (2.302585092994046 * (-3.5 + 3.8 * ue))
    let (g1, r1) := r.gauss; r := r1
    let (g2, r1) := r.gauss; r := r1
    let (g3, r1) := r.gauss; r := r1
    let (us, r1) := r.unif; r := r1
    let (uz, r1) := r.unif; r := r1
    let g3 := if us < 0.4 then g3 * Float.exp (2.302585092994046 * (-5.0 * uz)) else g3
    let nn := Float.sqrt (g1*g1 + g2*g2 + g3*g3) + 1.0e-300
    return (#[c.px[i]! + rad*g1/nn, c.py[i]! + rad*g2/nn, c.pz[i]! + rad*g3/nn], r)
  else if u < 0.75 then
    let (a, r1) := r.unif; r := r1
    let (b, r1) := r.unif; r := r1
    let (uz, r1) := r.unif; r := r1
    let (sg, r1) := r.unif; r := r1
    let zz := (if sg < 0.5 then -1.0 else 1.0) * diam *
      Float.exp (2.302585092994046 * (-7.0 + 7.3 * uz))
    return (#[cen[0]! + diam * 1.6 * (a - 0.5) * 2.0, cen[1]! + diam * 1.6 * (b - 0.5) * 2.0,
              cen[2]! + zz], r)
  else if u < 0.88 then
    let (a, r1) := r.unif; r := r1
    let (b, r1) := r.unif; r := r1
    let (z, r1) := r.unif; r := r1
    return (#[cen[0]! + diam * 2.0 * (a - 0.5) * 2.0, cen[1]! + diam * 2.0 * (b - 0.5) * 2.0,
              cen[2]! + diam * (z - 0.5) * 2.0], r)
  else if u < 0.97 then
    let (ui, r1) := r.unif; r := r1
    let (uj, r1) := r.unif; r := r1
    let (t, r1) := r.unif; r := r1
    let i := min (c.n - 1) (ui * c.n.toFloat).toUInt64.toNat
    let j := min (c.n - 1) (uj * c.n.toFloat).toUInt64.toNat
    let (g1, r1) := r.gauss; r := r1
    let (g3, r1) := r.gauss; r := r1
    let (uz, r1) := r.unif; r := r1
    let t := 1.6 * t - 0.3
    return (#[c.px[i]! + t * (c.px[j]! - c.px[i]!) + 0.05 * diam * g1,
              c.py[i]! + t * (c.py[j]! - c.py[i]!) + 0.05 * diam * g1,
              c.pz[i]! + t * (c.pz[j]! - c.pz[i]!) +
                diam * g3 * Float.exp (2.302585092994046 * (-6.0 * uz))], r)
  else
    let (g1, r1) := r.gauss; r := r1
    let (g2, r1) := r.gauss; r := r1
    let (g3, r1) := r.gauss; r := r1
    let (ue, r1) := r.unif; r := r1
    let s := diam * Float.exp (2.302585092994046 * (2.0 * ue))
    return (#[cen[0]! + s*g1, cen[1]! + s*g2, cen[2]! + s*g3], r)

/-- multistart census; afterwards a second pass seeded around every equilibrium found
    (small perturbations + z-mirror through the mean site height). -/
def census (c : Cfg) (nStarts : Nat) (seed : UInt64) : Array Eq3 × Nat := Id.run do
  let F := c.fast
  let (diam, cen, sep) := geom c
  let mut r : Rng := ⟨seed * 2654435761 + 88172645463325252⟩
  let mut eqs : Array Eq3 := #[]
  let mut conv := 0
  for _ in [0:nStarts] do
    let (x0, r1) := genStart c r diam cen sep; r := r1
    match newtonF F x0[0]! x0[1]! x0[2]! diam with
    | none => pure ()
    | some x => conv := conv + 1; eqs := (insertEq c eqs x).1
  -- pass 2: around each equilibrium
  let base := eqs
  for e in base do
    let ev := evalAt c e.x[0]! e.x[1]! e.x[2]!
    for k in [0:400] do
      let (g1, r1) := r.gauss; r := r1
      let (g2, r1) := r.gauss; r := r1
      let (g3, r1) := r.gauss; r := r1
      let (ue, r1) := r.unif; r := r1
      let s := ev.dmin * Float.exp (2.302585092994046 * (-4.0 + 4.0 * ue))
      let x0 := if k % 4 == 0 then #[e.x[0]! + s*g1, e.x[1]! + s*g2, 2.0*cen[2]! - e.x[2]! + s*g3]
                else #[e.x[0]! + s*g1, e.x[1]! + s*g2, e.x[2]! + s*g3]
      match newtonF F x0[0]! x0[1]! x0[2]! diam with
      | none => pure ()
      | some x => conv := conv + 1; eqs := (insertEq c eqs x).1
  return (eqs, conv)

-- R^4 ghosts -------------------------------------------------------------------
def eval4 (c : Cfg) (x : Array Float) : Array Float × Array Float × Float × Float := Id.run do
  let mut g := #[0.0, 0.0, 0.0, 0.0]
  let mut h := Array.replicate 16 0.0
  let mut sc := 0.0
  let mut dmin := 1.0e300
  for i in [0:c.n] do
    let d := #[x[0]! - c.px[i]!, x[1]! - c.py[i]!, x[2]! - c.pz[i]!, x[3]!]
    let r2 := d[0]!*d[0]! + d[1]!*d[1]! + d[2]!*d[2]! + d[3]!*d[3]!
    let r := Float.sqrt r2
    if r < dmin then dmin := r
    let w := c.q[i]! / (r2 * r)
    let t := 3.0 * w / r2
    sc := sc + c.q[i]!.abs / r2
    for a in [0:4] do
      g := g.set! a (g[a]! - w * d[a]!)
      for b in [0:4] do
        h := h.set! (4*a+b) (h[4*a+b]! + t * d[a]! * d[b]! - (if a == b then w else 0.0))
  return (g, h, sc, dmin)

/-- Gaussian elimination with partial pivoting; returns solution and determinant -/
def gauss4 (h : Array Float) (b : Array Float) : Option (Array Float) × Float := Id.run do
  let mut a := h
  let mut v := b
  let mut det := 1.0
  for k in [0:4] do
    let mut p := k
    for i in [k+1:4] do
      if a[4*i+k]!.abs > a[4*p+k]!.abs then p := i
    if a[4*p+k]! == 0.0 then return (none, 0.0)
    if p != k then
      det := -det
      for j in [0:4] do
        let t := a[4*k+j]!; a := a.set! (4*k+j) a[4*p+j]!; a := a.set! (4*p+j) t
      let t := v[k]!; v := v.set! k v[p]!; v := v.set! p t
    det := det * a[4*k+k]!
    for i in [k+1:4] do
      let f := a[4*i+k]! / a[4*k+k]!
      for j in [k:4] do
        a := a.set! (4*i+j) (a[4*i+j]! - f * a[4*k+j]!)
      v := v.set! i (v[i]! - f * v[k]!)
  let mut s := #[0.0, 0.0, 0.0, 0.0]
  for kk in [0:4] do
    let k := 3 - kk
    let mut acc := v[k]!
    for j in [k+1:4] do
      acc := acc - a[4*k+j]! * s[j]!
    s := s.set! k (acc / a[4*k+k]!)
  return (some s, det)

def nrm4 (v : Array Float) : Float :=
  Float.sqrt (v[0]!*v[0]! + v[1]!*v[1]! + v[2]!*v[2]! + v[3]!*v[3]!)

def newton4 (c : Cfg) (x0 : Array Float) (diam : Float) : Option (Array Float) := Id.run do
  let mut x := x0
  for _ in [0:200] do
    let (g, h, sc, dmin) := eval4 c x
    if nrm4 g <= 1.0e-13 * sc then return some x
    match (gauss4 h (g.map (- ·))).1 with
    | none => return none
    | some s =>
      let mut s := s
      let sn := nrm4 s
      if sn > 0.4 * dmin then s := s.map (· * (0.4 * dmin / sn))
      let r0 := nrm4 g / sc
      let mut t := 1.0
      let mut xn := x
      for _ in [0:10] do
        xn := #[x[0]! + t*s[0]!, x[1]! + t*s[1]!, x[2]! + t*s[2]!, x[3]! + t*s[3]!]
        let (g2, _, sc2, _) := eval4 c xn
        if nrm4 g2 / sc2 < r0 then break
        t := 0.5 * t
      x := xn
      if nrm4 x > 200.0 * diam then return none
  return none

def ghosts (c : Cfg) (eqs : Array Eq3) (nStarts : Nat) (seed : UInt64) :
    Array (Array Float) := Id.run do
  let (diam, cen, sep) := geom c
  let mut r : Rng := ⟨seed * 0x9E3779B97F4A7C15 + 1234567⟩
  let mut found : Array (Array Float) := #[]
  let total := nStarts + eqs.size * 60
  for k in [0:total] do
    let mut x0 := #[]
    if k < nStarts then
      let (y, r1) := genStart c r diam cen sep; r := r1
      let (ut, r1) := r.unif; r := r1
      let (sg, r1) := r.unif; r := r1
      let t := (if sg < 0.5 then -1.0 else 1.0) * diam *
        Float.exp (2.302585092994046 * (-4.0 + 4.3 * ut))
      x0 := y.push t
    else
      let e := eqs[(k - nStarts) / 60]!
      let (ut, r1) := r.unif; r := r1
      let (g1, r1) := r.gauss; r := r1
      let ev := evalAt c e.x[0]! e.x[1]! e.x[2]!
      let s := ev.dmin * Float.exp (2.302585092994046 * (-3.0 + 3.0 * ut))
      -- rotate the R^3 offset from the site plane into the 4th axis, or plain offset
      x0 := #[e.x[0]! + 0.1*s*g1, e.x[1]!, cen[2]!, (e.x[2]! - cen[2]!).abs + s]
    match newton4 c x0 diam with
    | none => pure ()
    | some x =>
      let (_, _, _, dmin) := eval4 c x
      if x[3]!.abs > 1.0e-6 * dmin then
        let xa := #[x[0]!, x[1]!, x[2]!, x[3]!.abs]
        let mut dup := false
        for f in found do
          if nrm4 #[f[0]!-xa[0]!, f[1]!-xa[1]!, f[2]!-xa[2]!, f[3]!-xa[3]!] < 1.0e-7 * dmin then
            dup := true
        if !dup then found := found.push xa
  return found

-- report ----------------------------------------------------------------------
structure Cls where
  x : Array Float
  idx : Nat
  detSign : Int
  W : Float
  Wr : Float
  eig : Array Float
  ratio : Float
  V : Float
  u : Float × Float
  res : Float
  dmin : Float
  inear : Nat
  hits : Nat
  deriving Inhabited

def classify (c : Cfg) (e : Eq3) : Cls := Id.run do
  let ev := evalAt c e.x[0]! e.x[1]! e.x[2]!
  let eg := eig3 ev.h
  let idx := (eg.filter (· < 0.0)).size
  let d := det3 ev.h
  let ng := c.negIdx
  let ra := dist3 e.x #[c.px[ng[0]!]!, c.py[ng[0]!]!, c.pz[ng[0]!]!]
  let rb := dist3 e.x #[c.px[ng[1]!]!, c.py[ng[1]!]!, c.pz[ng[1]!]!]
  let mx := eg.foldl (fun a v => max a v.abs) 0.0
  let mn := eg.foldl (fun a v => min a v.abs) 1.0e300
  return { x := e.x, idx := idx, detSign := if d > 0.0 then 1 else if d < 0.0 then -1 else 0,
           W := ev.W, Wr := ev.W / ev.sabs, eig := eg, ratio := mn / mx, V := ev.V,
           u := (1.0 / ra, 1.0 / rb), res := nrm3 ev.g / ev.scale, dmin := ev.dmin,
           inear := ev.inear, hits := e.hits }

def fmtX (x : Array Float) : String := s!"({f15 x[0]!}, {f15 x[1]!}, {f15 x[2]!})"

structure Summary where
  E : Nat
  n1 : Nat
  n2 : Nat
  other : Nat
  crests : Nat      -- u-points, W <= 0
  strict : Nat
  zeroW : Nat
  h : Nat           -- index 1, W < 0
  heavy : Nat
  H1 : Nat
  minRatio : Float
  minRatioCrest : Float
  detMismatch : Nat
  deriving Inhabited

def summarize (c : Cfg) (cl : Array Cls) : Summary := Id.run do
  let mut n1 := 0; let mut n2 := 0; let mut oth := 0
  let mut h := 0; let mut heavy := 0; let mut H1 := 0
  let mut mr := 1.0e300; let mut mrc := 1.0e300; let mut dm := 0
  let mut us : Array (Float × Float) := #[]
  let mut strict := 0; let mut zw := 0
  for e in cl do
    if e.idx == 1 then n1 := n1 + 1 else if e.idx == 2 then n2 := n2 + 1 else oth := oth + 1
    if (e.idx == 2 && e.detSign != 1) || (e.idx == 1 && e.detSign != -1) then dm := dm + 1
    mr := min mr e.ratio
    let light := e.Wr <= 1.0e-12
    if !light then heavy := heavy + 1
    if !light && e.idx == 1 then H1 := H1 + 1
    if e.idx == 1 && e.Wr < -1.0e-12 then h := h + 1
    if e.idx == 2 && light then
      mrc := min mrc e.ratio
      let mut dup := false
      for v in us do
        if (v.1 - e.u.1).abs <= 1.0e-8 * v.1 && (v.2 - e.u.2).abs <= 1.0e-8 * v.2 then dup := true
      if !dup then
        us := us.push e.u
        if e.Wr < -1.0e-12 then strict := strict + 1 else zw := zw + 1
  let _ := c
  return { E := cl.size, n1 := n1, n2 := n2, other := oth, crests := us.size, strict := strict,
           zeroW := zw, h := h, heavy := heavy, H1 := H1, minRatio := mr, minRatioCrest := mrc,
           detMismatch := dm }

def sortCls (cl : Array Cls) : Array Cls :=
  cl.qsort (fun a b => a.x[0]! < b.x[0]! || (a.x[0]! == b.x[0]! && a.x[1]! < b.x[1]!))

def fullReport (c : Cfg) (nStarts : Nat) (seed : UInt64) (nGhost : Nat) : IO Unit := do
  IO.println s!"== {c.name}   N = {c.n}  m = {c.m}  Q = {f15 c.Q}"
  for i in [0:c.n] do
    IO.println s!"   site {i}: p = {fmtX #[c.px[i]!, c.py[i]!, c.pz[i]!]}  q = {f15 c.q[i]!}"
  let (diam, _, sep) := geom c
  let minsep := sep.foldl min 1.0e300
  let zs := c.pz
  let zmean := zs.foldl (· + ·) 0.0 / c.n.toFloat
  let zdev := zs.foldl (fun a z => max a (z - zmean).abs) 0.0
  IO.println s!"   diameter {f4 diam}  min separation {f4 minsep}  max |z - mean z| {f4 zdev}"
  let (eqs, conv) := census c nStarts seed
  let cl := sortCls (eqs.map (classify c))
  let s := summarize c cl
  IO.println (s!"   census A (seed {seed}): starts {nStarts} (+400 per equilibrium in pass 2), " ++
      s!"converged {conv}")
  for e in cl do
    let tag := if e.idx == 2 && e.Wr <= 1.0e-12 then "CREST"
      else if e.idx == 1 && e.Wr < -1.0e-12 then "lsad "
      else if e.Wr > 1.0e-12 then "heavy" else "light"
    IO.println (s!"   {tag} x={fmtX e.x} idx={e.idx} detsign={e.detSign} W={f4 e.W} " ++
        s!"W/sum|w|={f4 e.Wr} eig=({f4 e.eig[0]!}, {f4 e.eig[1]!}, {f4 e.eig[2]!}) " ++
        s!"ratio={f4 e.ratio} V={f15 e.V} u=({f15 e.u.1}, {f15 e.u.2}) res={f4 e.res} " ++
        s!"dnear={f4 e.dmin}(site {e.inear}) hits={e.hits}")
  IO.println (s!"   counts: E={s.E} n1={s.n1} n2={s.n2} other-index={s.other} " ++
      s!"detsign-mismatch={s.detMismatch} heavy={s.heavy} H1={s.H1} light={s.E - s.heavy} " ++
      s!"crests(u-points)={s.crests} strict={s.strict} W=0-crests={s.zeroW} h(light idx1 " ++
      s!"W<0)={s.h}")
  let sq : Int := if c.Q > 0.0 then 1 else if c.Q < 0.0 then -1 else 0
  let lhs : Int := (s.n1 : Int) - (s.n2 : Int)
  let rhs : Int := sq - ((c.m : Int) - 2)
  IO.println (s!"   degree check: n1 - n2 = {lhs}, sign(Q) - (m-2) = {rhs}  " ++
      s!"{if lhs == rhs && s.other == 0 then "OK" else "FAIL"}")
  IO.println s!"   min|eig|/max|eig|: all equilibria {f4 s.minRatio}, crests {f4 s.minRatioCrest}"
  -- second independent census
  let (eqs2, _) := census c nStarts (seed + 7919)
  let s2 := summarize c (eqs2.map (classify c))
  IO.println (s!"   census B (seed {seed + 7919}): E={s2.E} n1={s2.n1} n2={s2.n2} " ++
      s!"crests={s2.crests} strict={s2.strict} h={s2.h}")
  -- union
  let mut un := eqs
  for e in eqs2 do un := (insertEq c un e.x).1
  IO.println s!"   union of A and B: E={un.size}"
  -- ghosts
  let gh := ghosts c un nGhost (seed + 31)
  let mut M4 := 0; let mut S4 := 0
  for g in gh do
    let (gg, h, sc, _) := eval4 c g
    let d := (gauss4 h #[1.0, 0.0, 0.0, 0.0]).2
    IO.println (s!"   ghost x=({f15 g[0]!}, {f15 g[1]!}, {f15 g[2]!}, t={f15 g[3]!}) det={f4 d} " ++
        s!"res={f4 (nrm4 gg / sc)}")
    if d > 0.0 then M4 := M4 + 1 else S4 := S4 + 1
  let qpos : Int := if c.Q > 0.0 then 1 else 0
  let ml : Int := (s.strict : Int) - (s.h : Int) + (M4 : Int) - (S4 : Int)
  IO.println s!"   ghost search ({nGhost} + 60 per equilibrium starts): M4={M4} S4={S4}"
  IO.println (s!"   Morse check: c - h + M4 - S4 = {s.strict} - {s.h} + {M4} - {S4} = {ml}, " ++
      s!"expected -1 - [Q>0] = {-1 - qpos}  {if ml == -1 - qpos then "OK" else "FAIL"}")
  let excess : Int := (s.E : Int) - 3 * (c.m : Int) - 1
  IO.println (s!"   identity (*): c - m = {(s.strict : Int) - (c.m : Int)};  (E - 3m - 1)/2 - " ++
      s!"H1 + (S4 - M4) = {excess}/2 - {s.H1} + {(S4 : Int) - (M4 : Int)}")
  IO.println (s!"   SUMMARY {c.name} m={c.m} E={s.E} n1={s.n1} n2={s.n2} crests={s.crests} " ++
      s!"strict={s.strict} zeroW={s.zeroW} h={s.h} heavy={s.heavy} " ++
      s!"degOK={lhs == rhs && s.other == 0} morseOK={ml == -1 - qpos} minRatio={f4 s.minRatio} " ++
      s!"B:E={s2.E},crests={s2.crests} union={un.size}")

/-- perturb sites (absolute Gaussian sigma on every coordinate) and charges (relative sigma);
    recount with a census -/
def perturbRun (c : Cfg) (sig : Float) (trials nStarts : Nat) (seed : UInt64) : IO Unit := do
  let mut r : Rng := ⟨seed * 6364136223846793005 + 1442695040888963407⟩
  let mut hist : Array Nat := Array.replicate 12 0
  let mut nfail := 0
  let mut worst := -1.0e300
  for _ in [0:trials] do
    let mut d := c
    for i in [0:c.n] do
      let (g1, r1) := r.gauss; r := r1
      let (g2, r1) := r.gauss; r := r1
      let (g3, r1) := r.gauss; r := r1
      let (g4, r1) := r.gauss; r := r1
      d := { d with px := d.px.set! i (d.px[i]! + sig*g1), py := d.py.set! i (d.py[i]! + sig*g2),
                    pz := d.pz.set! i (d.pz[i]! + sig*g3),
                    q := d.q.set! i (d.q[i]! * (1.0 + sig*g4)) }
    let (s1, r1) := r.next; r := r1
    let (eqs, _) := census d nStarts (s1 % 1000000)
    let cl := eqs.map (classify d)
    let s := summarize d cl
    let sq : Int := if d.Q > 0.0 then 1 else -1
    let ok := (s.n1 : Int) - (s.n2 : Int) == sq - ((d.m : Int) - 2) && s.other == 0
    if !ok then nfail := nfail + 1
    else hist := hist.set! (min 11 s.strict) (hist[min 11 s.strict]! + 1)
    -- most marginal crest
    for e in cl do
      if e.idx == 2 && e.Wr <= 0.0 then worst := max worst e.Wr
  IO.println (s!"PERTURB {c.name} sigma={f4 sig} trials={trials} degree-fail={nfail} " ++
      s!"strict-crest histogram {hist.toList} ; largest crest W/sum|w| seen {f4 worst}")

def main1 (args : List String) : IO Unit := do
  match args with
  | ["census", file, name, ns, sd, ng] =>
    let ls := (← IO.FS.lines file).filter (fun l => ((l.splitOn " ").head?.getD "") == name)
    for l in ls do fullReport (parseLine l) ns.toNat! sd.toNat!.toUInt64 ng.toNat!
  | ["perturb", file, name, sg, tr, ns, sd] =>
    let ls := (← IO.FS.lines file).filter (fun l => ((l.splitOn " ").head?.getD "") == name)
    for l in ls do perturbRun (parseLine l) (parseDec sg) tr.toNat! ns.toNat! sd.toNat!.toUInt64
  | ["diff", file, a, b] =>
    let ls ← IO.FS.lines file
    let ca := parseLine ((ls.filter (fun l => ((l.splitOn " ").head?.getD "") == a))[0]!)
    let cb := parseLine ((ls.filter (fun l => ((l.splitOn " ").head?.getD "") == b))[0]!)
    let mut mx := 0.0
    for i in [0:ca.n] do
      mx := max mx (max (ca.px[i]! - cb.px[i]!).abs (max (ca.py[i]! - cb.py[i]!).abs
        (max (ca.pz[i]! - cb.pz[i]!).abs (ca.q[i]! - cb.q[i]!).abs)))
    IO.println s!"max |{a} - {b}| over coordinates and charges = {f4 mx}"
  | _ => IO.println "usage"

/-- move site k along axis (0,1,2) by delta, or scale its charge by (1+delta) (axis 3); census;
print pair data -/
def scanRun (c : Cfg) (k ax : Nat) (lo hi : Float) (steps nStarts nGhost : Nat) : IO Unit := do
  for j in [0:steps+1] do
    let dl := lo + (hi - lo) * j.toFloat / steps.toFloat
    let d : Cfg := if ax == 0 then { c with px := c.px.set! k (c.px[k]! + dl) }
      else if ax == 1 then { c with py := c.py.set! k (c.py[k]! + dl) }
      else if ax == 2 then { c with pz := c.pz.set! k (c.pz[k]! + dl) }
      else { c with q := c.q.set! k (c.q[k]! * (1.0 + dl)) }
    let (eqs, _) := census d nStarts (j.toUInt64 + 101)
    let cl := eqs.map (classify d)
    let s := summarize d cl
    let gh := ghosts d eqs nGhost (j.toUInt64 + 5)
    let mut M4 := 0; let mut S4 := 0
    for g in gh do
      let (_, h, _, _) := eval4 d g
      if (gauss4 h #[1.0, 0.0, 0.0, 0.0]).2 > 0.0 then M4 := M4 + 1 else S4 := S4 + 1
    let mut pair := ""
    for e in cl do
      if e.idx == 2 && e.inear == k then pair := pair ++ s!" [z={f4 e.x[2]!} W={f4 e.W}]"
    let sq : Int := if d.Q > 0.0 then 1 else -1
    let degOK := (s.n1 : Int) - (s.n2 : Int) == sq - ((d.m : Int) - 2) && s.other == 0
    let qpos : Int := if d.Q > 0.0 then 1 else 0
    let ml : Int := (s.strict : Int) - (s.h : Int) + (M4 : Int) - (S4 : Int)
    IO.println (s!"SCAN {c.name} site {k} axis {ax} delta={f4 dl} E={s.E} crests={s.crests} " ++
        s!"strict={s.strict} h={s.h} M4={M4} S4={S4} deg={degOK} morse={ml == -1 - qpos} " ++
        s!"minRatio={f4 s.minRatio} idx2-near-site:{pair}")
    (← IO.getStdout).flush

def main2 (args : List String) : IO Unit := do
  match args with
  | ["scan", file, name, k, ax, lo, hi, st, ns, ng] =>
    let ls := (← IO.FS.lines file).filter (fun l => ((l.splitOn " ").head?.getD "") == name)
    for l in ls do
      scanRun (parseLine l) k.toNat! ax.toNat! (parseDec lo) (parseDec hi) st.toNat! ns.toNat!
        ng.toNat!
  | _ => main1 args


def ghostCircle (c : Cfg) (k : Nat) (dz : Float) : IO Unit := do
  let d : Cfg := { c with pz := c.pz.set! k (c.pz[k]! + dz) }
  let (diam, _, _) := geom d
  let (eqs, _) := census d 3000 77
  let mut found : Array (Array Float) := #[]
  for e in eqs do
    let ev := evalAt d e.x[0]! e.x[1]! e.x[2]!
    if ev.inear == k then
      let rr := (e.x[2]! - d.pz[k]!).abs
      if rr > 0.01 then
        for j in [1:90] do
          let th := 3.141592653589793 * j.toFloat / 90.0
          let x0 := #[e.x[0]!, e.x[1]!, d.pz[k]! + rr * Float.cos th, rr * Float.sin th]
          match newton4 d x0 diam with
          | none => pure ()
          | some x =>
            if x[3]!.abs > 1.0e-6 then
              let xa := #[x[0]!, x[1]!, x[2]!, x[3]!.abs]
              let mut dup := false
              for f in found do
                if nrm4 #[f[0]!-xa[0]!, f[1]!-xa[1]!, f[2]!-xa[2]!, f[3]!-xa[3]!] < 1.0e-8 then
                  dup := true
              if !dup then found := found.push xa
  IO.println s!"GHOSTCIRCLE {c.name} site {k} dz={f4 dz}: {found.size} ghost pair(s)"
  for g in found do
    let (gg, h, sc, _) := eval4 d g
    IO.println (s!"   ghost ({f15 g[0]!}, {f15 g[1]!}, {f15 g[2]!}, t={f15 g[3]!}) " ++
        s!"det={f4 (gauss4 h #[1.0,0.0,0.0,0.0]).2} res={f4 (nrm4 gg / sc)}")

def main3 (args : List String) : IO Unit := do
  match args with
  | ["gc", file, name, k, dz] =>
    let ls := (← IO.FS.lines file).filter (fun l => ((l.splitOn " ").head?.getD "") == name)
    for l in ls do ghostCircle (parseLine l) k.toNat! (parseDec dz)
  | _ => main2 args

end Max.Hypotheses.PolyMax.Scratch.Census.Random.Verify

open Max.Hypotheses.PolyMax.Scratch.Census.Random.Verify in
def main (args : List String) : IO Unit := main3 args
