/-! # Random census of nearly flat configurations of two negative and m positive charges
(Lean `Float`, evidence only)

Equilibria of V = Σ q_i / |x - p_i| in R³ for two negative charges (sites 0, 1) and m positive
ones (sites 2 .. m+1): analytic gradient and Hessian, 3-D Newton (step at most half the distance
to the nearest site), deduplication at 10⁻⁷ of that distance, Jacobi eigenvalues, index = number
of negative eigenvalues. A crest is an equilibrium of index 2 with W / Σ|w_i| ≤ 10⁻⁹
(W = Σ q_i / r_i³), strict if W / Σ|w_i| < -10⁻⁹; crests are counted as u-points
u = (1/ρ_a, 1/ρ_b). Every census checks the degree n1 - n2 = sign Q - (m - 2) and reruns with six
times the starts if it fails. The ghost search runs 4-D Newton for the potential on R⁴ and the
Morse check is c - h + M4 - S4 = -1 - [Q > 0].

A record file has lines `CFG N h_1 ... h_4N`: N sites, each x y z q as IEEE-754 hex (16 digits).

Modes (`main`):
- `check`: full report of the sixth-session record (m = 2, three crests) with 20000 starts.
- `rand m mode seed K S pf`: K random nearly flat configurations (mode 0 random charges, 1 seeded
  light point, 2 lifts at W < 0 saddles), census with S starts each; prints a `HIT` line with the
  configuration when the crest count is at least pf, `PROGRESS` every 200 and a `SUMMARY`
  histogram.
- `climb FILE idx seed steps S`: plateau climb from configuration idx of FILE.
- `report FILE S`: full report of every configuration of FILE (census with S starts, a second
  census with a new seed, degree check, ghost search, Morse check, every equilibrium).
- `chain FILE idx steps S dfac`: lift chain, one small charge at a W < 0 saddle per step.
- `scaleh FILE idx f S`: full report with the heights scaled by f (f = 0: coplanar).
- `add FILE idx seed K S`: K random additions of one positive charge; crest histogram.
- `degen m d seed tries K S`, `gadget m d seed tries K S`, `unfold FILE idx seed K S dlo dhi hlo
  hhi`, `unfolds FILE d seed K S elo ehi`, `gad m g seed tries K S elo ehi`: coplanar degenerate
  points of order d (cubic d = 3, quartic d = 4) or g separate cubic points by
  Levenberg-Marquardt, and censuses of their random unfoldings.

Claims it backs (see `README.md` in this directory): F1 (records R2 .. R6 by `report`), F2 (the
random census `rand`, climbs, additions, lift chains, unfoldings), F3 (lifting keeps c - m, seen
in `chain`), and the evidence of sections A to E of `reports/Random.txt`.

Written in the fifteenth session as `X.lean` (= `Lib.lean`, `MainLib.lean`, `Degen.lean`,
`Gad.lean`, `MainCmd.lean`), the source of the binary `cen10`. Compile from `proofs/` to a binary
under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/fc.c Max/Hypotheses/PolyMax/Scratch/Census/Random/FlatCensus.lean` and
`leanc -O2 $TMPDIR/fc.c -o $TMPDIR/fc` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Random.FlatCensus

instance : HPow Float Nat Float := ⟨fun x n => if n == 2 then x * x else Float.pow x n.toFloat⟩

/-! ## random numbers (splitmix64) -/
abbrev Rng := StateM UInt64

def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def unif : Rng Float := modifyGet fun s =>
  let s' := s + 0x9E3779B97F4A7C15
  (((mix64 s') >>> 11).toFloat / 9007199254740992.0, s')

def unifIn (a b : Float) : Rng Float := do
  let u ← unif
  return a + (b - a) * u

def logU (a b : Float) : Rng Float := do
  let e ← unifIn a b
  return Float.pow 10.0 e

def gauss : Rng Float := do
  let u1 ← unif
  let u2 ← unif
  return Float.sqrt (-2.0 * Float.log (1.0 - u1)) * Float.cos (6.283185307179586 * u2)

def randIdx (n : Nat) : Rng Nat := do
  let u ← unif
  let k := (u * n.toFloat).floor.toUInt64.toNat
  return if k ≥ n then n - 1 else k

def sgnr : Rng Float := do
  let u ← unif
  return if u < 0.5 then -1.0 else 1.0

/-! ## configurations -/
structure Cfg where
  px : FloatArray
  py : FloatArray
  pz : FloatArray
  q : FloatArray

instance : Inhabited Cfg := ⟨⟨.empty, .empty, .empty, .empty⟩⟩

def Cfg.n (c : Cfg) : Nat := c.q.size
def Cfg.m (c : Cfg) : Nat := c.q.size - 2
def Cfg.Q (c : Cfg) : Float := Id.run do
  let mut s := 0.0
  for i in [0:c.n] do s := s + c.q[i]!
  return s

def Cfg.push (c : Cfg) (x y z qq : Float) : Cfg :=
  ⟨c.px.push x, c.py.push y, c.pz.push z, c.q.push qq⟩

def Cfg.normalize (c : Cfg) : Cfg := Id.run do
  let mut mx := 0.0
  for i in [0:c.n] do mx := max mx (Float.abs c.q[i]!)
  let mut q := FloatArray.empty
  for i in [0:c.n] do q := q.push (c.q[i]! / mx)
  return { c with q }

def Cfg.dist (c : Cfg) (i j : Nat) : Float :=
  let dx := c.px[i]! - c.px[j]!
  let dy := c.py[i]! - c.py[j]!
  let dz := c.pz[i]! - c.pz[j]!
  Float.sqrt (dx*dx + dy*dy + dz*dz)

def Cfg.minSep (c : Cfg) : Float := Id.run do
  let mut d := 1e300
  for i in [0:c.n] do
    for j in [0:c.n] do
      if i < j then d := min d (c.dist i j)
  return d

/-! ## jets -/
structure Jet where
  gx : Float
  gy : Float
  gz : Float
  hxx : Float
  hxy : Float
  hxz : Float
  hyy : Float
  hyz : Float
  hzz : Float
  v : Float
  w : Float
  wabs : Float
  gs : Float
  dmin : Float
deriving Inhabited

def jet (c : Cfg) (x y z : Float) : Jet := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut gz := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hxz := 0.0
  let mut hyy := 0.0
  let mut hyz := 0.0
  let mut hzz := 0.0
  let mut v := 0.0
  let mut w := 0.0
  let mut wabs := 0.0
  let mut gs := 0.0
  let mut dmin := 1e300
  for i in [0:c.q.size] do
    let dx := x - c.px[i]!
    let dy := y - c.py[i]!
    let dz := z - c.pz[i]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    let ir := 1.0 / r
    let ir3 := ir * ir * ir
    let ir5 := ir3 * ir * ir
    let qi := c.q[i]!
    let a := qi * ir3
    let b := 3.0 * qi * ir5
    gx := gx - a * dx
    gy := gy - a * dy
    gz := gz - a * dz
    hxx := hxx + b * dx * dx - a
    hxy := hxy + b * dx * dy
    hxz := hxz + b * dx * dz
    hyy := hyy + b * dy * dy - a
    hyz := hyz + b * dy * dz
    hzz := hzz + b * dz * dz - a
    v := v + qi * ir
    w := w + a
    wabs := wabs + Float.abs a
    gs := gs + Float.abs qi * ir * ir
    dmin := min dmin r
  return { gx, gy, gz, hxx, hxy, hxz, hyy, hyz, hzz, v, w, wabs, gs, dmin }

def Jet.det (j : Jet) : Float :=
  j.hxx * (j.hyy * j.hzz - j.hyz * j.hyz) - j.hxy * (j.hxy * j.hzz - j.hyz * j.hxz)
    + j.hxz * (j.hxy * j.hyz - j.hyy * j.hxz)

def Jet.gnorm (j : Jet) : Float := Float.sqrt (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)

/-- Newton step s = H^{-1} g -/
def Jet.step (j : Jet) : Float × Float × Float :=
  let a := j.hxx
  let b := j.hxy
  let c := j.hxz
  let d := j.hyy
  let e := j.hyz
  let f := j.hzz
  let A11 := d*f - e*e
  let A12 := c*e - b*f
  let A13 := b*e - c*d
  let A22 := a*f - c*c
  let A23 := b*c - a*e
  let A33 := a*d - b*b
  let det := a*A11 + b*A12 + c*A13
  let g1 := j.gx
  let g2 := j.gy
  let g3 := j.gz
  ((A11*g1 + A12*g2 + A13*g3) / det, (A12*g1 + A22*g2 + A23*g3) / det,
   (A13*g1 + A23*g2 + A33*g3) / det)

def isFin (x : Float) : Bool := !(x.isNaN || x.isInf)

structure NRes where
  ok : Bool
  x : Float
  y : Float
  z : Float
  res : Float
deriving Inhabited

def newton (c : Cfg) (x0 y0 z0 bound : Float) (maxIt : Nat := 150) : NRes := Id.run do
  let mut x := x0
  let mut y := y0
  let mut z := z0
  let mut conv := false
  let mut pol := 0
  for _ in [0:maxIt] do
    let j := jet c x y z
    let g := j.gnorm
    if !(isFin g) then return ⟨false, x, y, z, 1.0⟩
    if conv || g <= 1e-12 * j.gs then
      conv := true
      pol := pol + 1
      if pol > 3 then break
    let (sx, sy, sz) := j.step
    if !(isFin sx && isFin sy && isFin sz) then return ⟨false, x, y, z, 1.0⟩
    let ns := Float.sqrt (sx*sx + sy*sy + sz*sz)
    let cap := 0.5 * j.dmin
    let f := if ns > cap then cap / ns else 1.0
    x := x - f * sx
    y := y - f * sy
    z := z - f * sz
    if x*x + y*y + z*z > bound * bound then return ⟨false, x, y, z, 1.0⟩
  let j := jet c x y z
  let res := j.gnorm / j.gs
  return ⟨conv && res < 1e-10, x, y, z, res⟩

/-! ## symmetric 3x3 eigenvalues (cyclic Jacobi) -/
def jacobi3 (a0 : Array (Array Float)) : Array Float := Id.run do
  let mut a := a0
  for _ in [0:50] do
    let off := Float.abs a[0]![1]! + Float.abs a[0]![2]! + Float.abs a[1]![2]!
    let dg := Float.abs a[0]![0]! + Float.abs a[1]![1]! + Float.abs a[2]![2]!
    if off <= 1e-18 * dg then break
    for (p, q) in [(0,1), (0,2), (1,2)] do
      let apq := a[p]![q]!
      if Float.abs apq > 1e-300 then
        let app := a[p]![p]!
        let aqq := a[q]![q]!
        let theta := (aqq - app) / (2.0 * apq)
        let t := (if theta >= 0.0 then 1.0 else -1.0) /
          (Float.abs theta + Float.sqrt (theta*theta + 1.0))
        let c := 1.0 / Float.sqrt (t*t + 1.0)
        let s := t * c
        let mut b := a
        for k in [0:3] do
          let akp := a[k]![p]!
          let akq := a[k]![q]!
          b := b.set! k ((b[k]!.set! p (c*akp - s*akq)).set! q (s*akp + c*akq))
        let mut d := b
        for k in [0:3] do
          let bpk := b[p]![k]!
          let bqk := b[q]![k]!
          d := d.set! p (d[p]!.set! k (c*bpk - s*bqk))
          d := d.set! q (d[q]!.set! k (s*bpk + c*bqk))
        a := d
  let e := #[a[0]![0]!, a[1]![1]!, a[2]![2]!]
  return e.qsort (· < ·)

def Jet.eig (j : Jet) : Array Float :=
  jacobi3 #[#[j.hxx, j.hxy, j.hxz], #[j.hxy, j.hyy, j.hyz], #[j.hxz, j.hyz, j.hzz]]

/-! ## equilibria -/
structure Eqm where
  x : Float
  y : Float
  z : Float
  idx : Nat
  ev : Array Float
  w : Float
  wrel : Float
  v : Float
  ua : Float
  ub : Float
  hits : Nat
  res : Float
  eratio : Float
  dmin : Float
deriving Inhabited

def mkEqm (c : Cfg) (x y z res : Float) : Eqm :=
  let j := jet c x y z
  let ev := j.eig
  let idx := ev.foldl (fun n e => if e < 0.0 then n + 1 else n) 0
  let amax := ev.foldl (fun m e => max m (Float.abs e)) 0.0
  let amin := ev.foldl (fun m e => min m (Float.abs e)) 1e300
  let ra := Float.sqrt ((x - c.px[0]!)^2 + (y - c.py[0]!)^2 + (z - c.pz[0]!)^2)
  let rb := Float.sqrt ((x - c.px[1]!)^2 + (y - c.py[1]!)^2 + (z - c.pz[1]!)^2)
  { x, y, z, idx, ev, w := j.w, wrel := j.w / j.wabs, v := j.v, ua := 1.0 / ra, ub := 1.0 / rb,
    hits := 1, res, eratio := amin / amax, dmin := j.dmin }

/-- W treated as zero below this relative size (exactly coplanar off-plane equilibria). -/
def wzero : Float := 1e-9

def Eqm.light (e : Eqm) : Bool := e.wrel <= wzero
def Eqm.crest (e : Eqm) : Bool := e.idx == 2 && e.light
def Eqm.strictCrest (e : Eqm) : Bool := e.idx == 2 && e.wrel < 0.0 - wzero
def Eqm.hsad (e : Eqm) : Bool := e.idx == 1 && e.wrel < 0.0 - wzero

/-! ## geometry for starts -/
structure Geo where
  cx : Float
  cy : Float
  cz : Float
  diam : Float
  hz : Float
  dsep : FloatArray
deriving Inhabited

def mkGeo (c : Cfg) : Geo := Id.run do
  let n := c.n
  let mut cx := 0.0
  let mut cy := 0.0
  let mut cz := 0.0
  for i in [0:n] do
    cx := cx + c.px[i]!
    cy := cy + c.py[i]!
    cz := cz + c.pz[i]!
  cx := cx / n.toFloat
  cy := cy / n.toFloat
  cz := cz / n.toFloat
  let mut diam := 0.0
  let mut hz := 0.0
  let mut dsep := FloatArray.empty
  for i in [0:n] do
    hz := max hz (Float.abs (c.pz[i]! - cz))
    let mut d := 1e300
    for j in [0:n] do
      if i != j then
        d := min d (c.dist i j)
        diam := max diam (c.dist i j)
    dsep := dsep.push d
  return { cx, cy, cz, diam, hz, dsep }

def unitVec : Rng (Float × Float × Float) := do
  let a ← gauss
  let b ← gauss
  let c ← gauss
  let n := Float.sqrt (a*a + b*b + c*c)
  return (a / n, b / n, c / n)

def genStart (c : Cfg) (g : Geo) : Rng (Float × Float × Float) := do
  let u ← unif
  let squash ← unif
  let zs ← logU (-5.0) 0.0
  let zf := if squash < 0.5 then zs else 1.0
  if u < 0.35 then
    let i ← randIdx c.n
    let r ← logU (-2.5) 0.5
    let (a, b, d) ← unitVec
    let rr := r * g.dsep[i]!
    return (c.px[i]! + rr * a, c.py[i]! + rr * b, c.pz[i]! + rr * d * zf)
  else if u < 0.75 then
    let D := g.diam
    let x ← unifIn (g.cx - D) (g.cx + D)
    let y ← unifIn (g.cy - D) (g.cy + D)
    let s ← sgnr
    let zz ← logU (-5.0) 0.0
    let ga ← gauss
    let v ← unif
    let z := if v < 0.7 then g.cz + s * D * zz else g.cz + 0.5 * D * ga
    return (x, y, z)
  else if u < 0.95 then
    let i ← randIdx c.n
    let j ← randIdx c.n
    let t ← unifIn (-0.5) 1.5
    let (a, b, d) ← unitVec
    let s ← logU (-2.0) (-0.3)
    let dd := s * min g.dsep[i]! g.dsep[j]!
    return (c.px[i]! + t * (c.px[j]! - c.px[i]!) + dd * a,
            c.py[i]! + t * (c.py[j]! - c.py[i]!) + dd * b,
            c.pz[i]! + t * (c.pz[j]! - c.pz[i]!) + dd * d * zf)
  else
    let R ← logU 0.0 2.0
    let (a, b, d) ← unitVec
    let rr := R * g.diam
    return (g.cx + rr * a, g.cy + rr * b, g.cz + rr * d * zf)

/-- insert, deduplicating -/
def addEq (c : Cfg) (eqs : Array Eqm) (r : NRes) : Array Eqm := Id.run do
  let j := jet c r.x r.y r.z
  let tol := 1e-7 * j.dmin
  for k in [0:eqs.size] do
    let e := eqs[k]!
    let d := Float.sqrt ((e.x - r.x)^2 + (e.y - r.y)^2 + (e.z - r.z)^2)
    if d < tol then
      return eqs.set! k { e with hits := e.hits + 1 }
  return eqs.push (mkEqm c r.x r.y r.z r.res)

def findAll (c : Cfg) (nStarts : Nat) (seed : UInt64) (extra : Array (Float × Float × Float)) :
    Array Eqm × Nat := Id.run do
  let g := mkGeo c
  let bound := 1e4 * g.diam + 1e4 * Float.sqrt (g.cx*g.cx + g.cy*g.cy + g.cz*g.cz)
  let mut eqs : Array Eqm := #[]
  let mut conv := 0
  let mut s := seed
  for (x, y, z) in extra do
    let r := newton c x y z bound
    if r.ok then
      conv := conv + 1
      eqs := addEq c eqs r
  for _ in [0:nStarts] do
    let ((x, y, z), s') := (genStart c g).run s
    s := s'
    let r := newton c x y z bound
    if r.ok then
      conv := conv + 1
      eqs := addEq c eqs r
  return (eqs, conv)

/-! ## degree check -/
def expectedDeg (c : Cfg) : Int :=
  let Q := c.Q
  let sQ : Int := if Q > 0.0 then 1 else if Q < 0.0 then -1 else 0
  sQ - (Int.ofNat c.m - 2)

def degSum (eqs : Array Eqm) : Int :=
  eqs.foldl (fun a e => a + (if e.idx == 1 then (1 : Int) else if e.idx == 2 then -1 else 0)) 0

def badIdx (eqs : Array Eqm) : Nat :=
  eqs.foldl (fun n e => if e.idx == 1 || e.idx == 2 then n else n + 1) 0

structure Census where
  eqs : Array Eqm
  conv : Nat
  starts : Nat
  degOK : Bool
  firstOK : Bool
deriving Inhabited

def census (c : Cfg) (nStarts : Nat) (seed : UInt64)
    (extra : Array (Float × Float × Float) := #[]) : Census := Id.run do
  let (eqs, conv) := findAll c nStarts seed extra
  let ex := expectedDeg c
  if degSum eqs == ex && badIdx eqs == 0 then
    return ⟨eqs, conv, nStarts, true, true⟩
  let (eqs2, conv2) :=
    findAll c (6 * nStarts) (mix64 (seed + 777)) (extra ++ eqs.map (fun e => (e.x, e.y, e.z)))
  return ⟨eqs2, conv2, 6 * nStarts, degSum eqs2 == ex && badIdx eqs2 == 0, false⟩

/-- crest u-points (deduplicated by u) -/
def uDedup (es : Array Eqm) : Array Eqm := Id.run do
  let mut out : Array Eqm := #[]
  for e in es do
    if !(out.any fun f =>
        Float.abs (f.ua - e.ua) + Float.abs (f.ub - e.ub) < 1e-8 * (e.ua + e.ub)) then
      out := out.push e
  return out

structure Counts where
  crests : Nat      -- u-points
  strict : Nat      -- u-points with W < 0
  crestPts : Nat    -- points of R^3
  h : Nat           -- light index-1 with W<0
  n1 : Nat
  n2 : Nat
  heavy : Nat
  minEr : Float     -- min eig ratio over crests
  minErAll : Float
deriving Inhabited

def counts (eqs : Array Eqm) : Counts :=
  let cr := eqs.filter (·.crest)
  let cu := uDedup cr
  let su := uDedup (eqs.filter (·.strictCrest))
  { crests := cu.size, strict := su.size, crestPts := cr.size,
    h := (eqs.filter (·.hsad)).size,
    n1 := (eqs.filter (·.idx == 1)).size, n2 := (eqs.filter (·.idx == 2)).size,
    heavy := (eqs.filter (fun e => !e.light)).size,
    minEr := cr.foldl (fun m e => min m e.eratio) 1.0,
    minErAll := eqs.foldl (fun m e => min m e.eratio) 1.0 }

/-! ## R^4 ghosts: equilibria of V4 = sum q/|X - p| on R^4 = R^3 x R with t != 0 -/
structure G4 where
  x : Float
  y : Float
  z : Float
  t : Float
  det : Float
  res : Float
  neg : Nat
  eratio : Float
  w : Float
deriving Inhabited

def jet4 (c : Cfg) (X : Array Float) :
    Array Float × Array (Array Float) × Float × Float × Float := Id.run do
  let mut g := #[0.0, 0.0, 0.0, 0.0]
  let mut H := #[#[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0]]
  let mut gs := 0.0
  let mut dmin := 1e300
  let mut w := 0.0
  for i in [0:c.n] do
    let d := #[X[0]! - c.px[i]!, X[1]! - c.py[i]!, X[2]! - c.pz[i]!, X[3]!]
    let r := Float.sqrt (d[0]!^2 + d[1]!^2 + d[2]!^2 + d[3]!^2)
    let ir3 := 1.0 / (r*r*r)
    let qi := c.q[i]!
    w := w + qi * ir3
    for a in [0:4] do
      g := g.set! a (g[a]! - qi * d[a]! * ir3)
      for b in [0:4] do
        let dab := if a == b then 1.0 else 0.0
        H := H.set! a (H[a]!.set! b
          (H[a]![b]! + qi * (3.0 * d[a]! * d[b]! * ir3 / (r*r) - dab * ir3)))
    gs := gs + Float.abs qi / (r*r)
    dmin := min dmin r
  return (g, H, gs, dmin, w)

/-- solve 4x4 with partial pivoting; returns solution and determinant -/
def solve4 (A0 : Array (Array Float)) (b0 : Array Float) : Array Float × Float := Id.run do
  let n := 4
  let mut A := A0
  let mut b := b0
  let mut det := 1.0
  for k in [0:n] do
    let mut p := k
    for i in [k+1:n] do
      if Float.abs A[i]![k]! > Float.abs A[p]![k]! then p := i
    if p != k then
      let t := A[p]!
      A := (A.set! p A[k]!).set! k t
      let tb := b[p]!
      b := (b.set! p b[k]!).set! k tb
      det := 0.0 - det
    let piv := A[k]![k]!
    det := det * piv
    for i in [k+1:n] do
      let f := A[i]![k]! / piv
      let mut row := A[i]!
      for j in [k:n] do
        row := row.set! j (row[j]! - f * A[k]![j]!)
      A := A.set! i row
      b := b.set! i (b[i]! - f * b[k]!)
  let mut x := #[0.0, 0.0, 0.0, 0.0]
  for ii in [0:n] do
    let i := n - 1 - ii
    let mut s := b[i]!
    for j in [i+1:n] do
      s := s - A[i]![j]! * x[j]!
    x := x.set! i (s / A[i]![i]!)
  return (x, det)

/-- symmetric 4x4 eigenvalues by cyclic Jacobi -/
def jacobi4 (a0 : Array (Array Float)) : Array Float := Id.run do
  let n := 4
  let mut a := a0
  for _ in [0:60] do
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := a[p]![q]!
        if Float.abs apq > 1e-300 then
          let app := a[p]![p]!
          let aqq := a[q]![q]!
          let theta := (aqq - app) / (2.0 * apq)
          let t := (if theta >= 0.0 then 1.0 else -1.0) /
            (Float.abs theta + Float.sqrt (theta*theta + 1.0))
          let c := 1.0 / Float.sqrt (t*t + 1.0)
          let s := t * c
          let mut b := a
          for k in [0:n] do
            let akp := a[k]![p]!
            let akq := a[k]![q]!
            b := b.set! k ((b[k]!.set! p (c*akp - s*akq)).set! q (s*akp + c*akq))
          let mut d := b
          for k in [0:n] do
            let bpk := b[p]![k]!
            let bqk := b[q]![k]!
            d := d.set! p (d[p]!.set! k (c*bpk - s*bqk))
            d := d.set! q (d[q]!.set! k (s*bpk + c*bqk))
          a := d
  return (#[a[0]![0]!, a[1]![1]!, a[2]![2]!, a[3]![3]!]).qsort (· < ·)

def newton4 (c : Cfg) (X0 : Array Float) (bound : Float) : Option G4 := Id.run do
  let mut X := X0
  let mut conv := false
  let mut pol := 0
  for _ in [0:150] do
    let (g, H, gs, dmin, _) := jet4 c X
    let gn := Float.sqrt (g[0]!^2 + g[1]!^2 + g[2]!^2 + g[3]!^2)
    if !(isFin gn) then return none
    if conv || gn <= 1e-12 * gs then
      conv := true
      pol := pol + 1
      if pol > 3 then break
    let (s, _) := solve4 H g
    let ns := Float.sqrt (s[0]!^2 + s[1]!^2 + s[2]!^2 + s[3]!^2)
    if !(isFin ns) then return none
    let f := if ns > 0.5 * dmin then 0.5 * dmin / ns else 1.0
    X := #[X[0]! - f * s[0]!, X[1]! - f * s[1]!, X[2]! - f * s[2]!, X[3]! - f * s[3]!]
    if X[0]!^2 + X[1]!^2 + X[2]!^2 + X[3]!^2 > bound * bound then return none
  let (g, H, gs, dmin, w) := jet4 c X
  let gn := Float.sqrt (g[0]!^2 + g[1]!^2 + g[2]!^2 + g[3]!^2)
  if !conv || gn > 1e-10 * gs then return none
  if Float.abs X[3]! < 1e-6 * dmin then return none
  let (_, det) := solve4 H g
  let ev := jacobi4 H
  let neg := ev.foldl (fun n e => if e < 0.0 then n + 1 else n) 0
  let amax := ev.foldl (fun m e => max m (Float.abs e)) 0.0
  let amin := ev.foldl (fun m e => min m (Float.abs e)) 1e300
  return some { x := X[0]!, y := X[1]!, z := X[2]!, t := Float.abs X[3]!, det, res := gn / gs, neg,
                eratio := amin / amax, w }

def ghosts (c : Cfg) (eqs : Array Eqm) (nStarts : Nat) (seed : UInt64) : Array G4 := Id.run do
  let g := mkGeo c
  let bound := 1e4 * g.diam
  let mut out : Array G4 := #[]
  let mut s := seed
  let mut starts : Array (Array Float) := #[]
  -- rotations of the R^3 equilibria about the mean plane
  for e in eqs do
    let h := e.z - g.cz
    for k in [0:8] do
      let th := 0.19634954084936207 * (2 * k + 1).toFloat
      starts := starts.push #[e.x, e.y, g.cz + h * Float.cos th, h * Float.sin th]
      starts := starts.push #[e.x, e.y, e.z, (0.1 + 0.2 * k.toFloat) * e.dmin]
  for _ in [0:nStarts] do
    let (((x, y, z), t), s') := (do
        let p ← genStart c g
        let tt ← logU (-4.0) 0.3
        let sg ← sgnr
        return (p, sg * tt * g.diam)).run s
    s := s'
    starts := starts.push #[x, y, z, t]
  for X in starts do
    match newton4 c X bound with
    | none => pure ()
    | some r =>
      let tol := 1e-7 * (min (Float.abs r.t) 1.0)
      if !(out.any fun o => Float.abs (o.x - r.x) + Float.abs (o.y - r.y) + Float.abs (o.z - r.z)
            + Float.abs (o.t - r.t) < tol + 1e-9 * Float.abs o.t) then
        out := out.push r
  return out

/-! ## printing -/
def fmtE (x : Float) (digs : Nat) : String :=
  if x.isNaN then "nan" else if x.isInf then (if x > 0.0 then "inf" else "-inf") else
  if x == 0.0 then "0" else Id.run do
    let neg := x < 0.0
    let a := Float.abs x
    let mut e := Float.floor (Float.log10 a)
    let scale := Float.pow 10.0 (digs.toFloat - 1.0)
    let mut m := Float.round (a / Float.pow 10.0 e * scale)
    if m >= 10.0 * scale then
      e := e + 1.0
      m := Float.round (a / Float.pow 10.0 e * scale)
    if m < scale then
      e := e - 1.0
      m := Float.round (a / Float.pow 10.0 e * scale)
    let ds := toString m.toUInt64.toNat
    let ei : Int :=
      if e >= 0.0 then Int.ofNat e.toUInt64.toNat else -Int.ofNat (0.0 - e).toUInt64.toNat
    let body := String.ofList (ds.toList.take 1) ++ "." ++ String.ofList (ds.toList.drop 1)
    return (if neg then "-" else "") ++ body ++ "e" ++ toString ei

def f15 (x : Float) : String := fmtE x 15
def f4 (x : Float) : String := fmtE x 4

def hexOf (x : Float) : String :=
  let b := x.toBits
  String.ofList ((List.range 16).map fun k =>
    let d := ((b >>> (4 * (15 - k).toUInt64)) &&& 15).toNat
    if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d))

def parseHex (s : String) : Float := Id.run do
  let mut b : UInt64 := 0
  for ch in s.toList do
    let d : UInt64 := if ch.isDigit then (ch.toNat - 48).toUInt64 else (ch.toNat - 87).toUInt64
    b := b * 16 + d
  return Float.ofBits b

def Cfg.line (c : Cfg) : String := Id.run do
  let mut s := s!"CFG {c.n}"
  for i in [0:c.n] do
    s := s ++ s!" {hexOf c.px[i]!} {hexOf c.py[i]!} {hexOf c.pz[i]!} {hexOf c.q[i]!}"
  return s

def parseCfg (line : String) : Cfg := Id.run do
  let ws := (line.splitOn " ").filter (· != "")
  let n := ws[1]!.toNat!
  let mut c : Cfg := default
  for i in [0:n] do
    c := c.push (parseHex ws[2 + 4*i]!) (parseHex ws[3 + 4*i]!) (parseHex ws[4 + 4*i]!)
      (parseHex ws[5 + 4*i]!)
  return c

def printCfg (c : Cfg) : IO Unit := do
  for i in [0:c.n] do
    IO.println (s!"    site {i}: p = ({f15 c.px[i]!}, {f15 c.py[i]!}, {f15 c.pz[i]!})  q = " ++
        s!"{f15 c.q[i]!}")
  IO.println s!"    Q = {f15 c.Q}  m = {c.m}"
  IO.println s!"    {c.line}"

def printEq (e : Eqm) : String :=
  (s!"x=({f15 e.x}, {f15 e.y}, {f15 e.z}) idx={e.idx} W={f4 e.w} W/sum|w|={f4 e.wrel} " ++
      s!"eig=({f4 e.ev[0]!}, {f4 e.ev[1]!}, {f4 e.ev[2]!}) min|eig|/max={f4 e.eratio} " ++
      s!"V={f15 e.v} u=({f15 e.ua}, {f15 e.ub}) relres={f4 e.res} hits={e.hits}")

/-! ## reading a configuration back from printed numbers -/
def parseDec (s : String) : Float := Id.run do
  let cs := s.toList
  let mut neg := false
  let mut m : Nat := 0
  let mut f : Nat := 0
  let mut inFrac := false
  let mut inExp := false
  let mut eneg := false
  let mut e : Nat := 0
  let mut first := true
  for c in cs do
    if inExp then
      if c == '-' then eneg := true
      else if c.isDigit then e := e * 10 + (c.toNat - '0'.toNat)
    else if c == 'e' || c == 'E' then inExp := true
    else if c == '-' && first then neg := true
    else if c == '.' then inFrac := true
    else if c.isDigit then
      m := m * 10 + (c.toNat - '0'.toNat)
      if inFrac then f := f + 1
    first := false
  let E : Int := (if eneg then -(Int.ofNat e) else Int.ofNat e) - Int.ofNat f
  let v := if E < 0 then Float.ofScientific m true E.natAbs else Float.ofScientific m false E.natAbs
  return if neg then 0.0 - v else v

/-- largest |sin| of the angle between two site directions seen from the origin -/
def angSpread (c : Cfg) : Float := Id.run do
  let mut s := 0.0
  for i in [0:c.n] do
    for j in [0:c.n] do
      let ri := Float.sqrt (c.px[i]!^2 + c.py[i]!^2)
      let rj := Float.sqrt (c.px[j]!^2 + c.py[j]!^2)
      s := max s (Float.abs (c.px[i]! * c.py[j]! - c.py[i]! * c.px[j]!) / (ri * rj))
  return s
/-! drivers -/

def recordM2 : Cfg := Id.run do
  let mut c : Cfg := default
  c := c.push (-1.33739555536858e-1) 9.28384720546903e-1 1.30933636120507e-4 (-1.39743796686395e-1)
  c := c.push 2.42855264685701e-1 (-3.39612533617100e-1) 2.06128790760482e-4 (-5.37692087823243e-1)
  c := c.push 6.99838061265984e-1 (-8.99964514160021e-4) (-5.54878242025544e-4) 1.0
  c := c.push (-8.08953770414827e-1) (-5.87872222415643e-1) 2.17815815144555e-4 4.69042628055609e-3
  return c

/-! ## generators -/
def genSites (m : Nat) : Rng Cfg := do
  let n := m + 2
  let hs ← logU (-5.0) (-2.0)
  let mut c : Cfg := default
  let mut tries := 0
  repeat
    c := default
    for _ in [0:n] do
      let x ← unifIn (-1.0) 1.0
      let y ← unifIn (-1.0) 1.0
      let z ← gauss
      c := c.push x y (hs * z) 0.0
    tries := tries + 1
    if c.minSep > 0.08 || tries > 100 then break
  return c

def setQ (c : Cfg) (q : Array Float) : Cfg := { c with q := ⟨q⟩ }

def pickKs (m : Nat) : Rng Nat := do
  let u ← unif
  let k := if m == 2 then (if u < 0.75 then 1 else 2)
    else if m == 3 then (if u < 0.5 then 1 else if u < 0.85 then 2 else 3)
    else (if u < 0.4 then 1 else if u < 0.75 then 2 else 3)
  return min k m

def genRand (m : Nat) : Rng Cfg := do
  let c ← genSites m
  let ks ← pickKs m
  let a ← logU (-1.5) 0.5
  let b ← logU (-1.5) 0.5
  let mut q : Array Float := #[0.0 - a, 0.0 - b]
  for _ in [0:m - ks] do
    let v ← logU (-0.5) 0.5
    q := q.push v
  let mx := q.foldl (fun m v => max m (Float.abs v)) 0.0
  for _ in [0:ks] do
    let r ← logU (-4.0) (-1.0)
    q := q.push (r * mx)
  return (setQ c q).normalize

/-- generalised seedLight: a chosen point x0 is a light equilibrium (W < 0) -/
def genSeed (m : Nat) : Rng Cfg := do
  let mut c ← genSites m
  let n := m + 2
  let mut found := false
  let mut tries := 0
  let mut best : Array Float := #[]
  while !found && tries < 200 do
    tries := tries + 1
    let x0 ← unifIn (-1.5) 1.5
    let y0 ← unifIn (-1.5) 1.5
    let gz ← gauss
    let hz := (mkGeo c).hz
    let z0 := hz * gz
    let mut lam : Array Float := #[0.0, 0.0, 0.0, 0.0]
    let mut rhs := #[1.0, 0.0, 0.0, 0.0]
    for k in [4:n] do
      let l ← logU (-3.0) 0.0
      let lk := 0.0 - l
      lam := lam.push lk
      rhs := #[rhs[0]! - lk, rhs[1]! - lk * (c.px[k]! - x0), rhs[2]! - lk * (c.py[k]! - y0),
               rhs[3]! - lk * (c.pz[k]! - z0)]
    let A := #[#[1.0, 1.0, 1.0, 1.0],
               (List.range 4).toArray.map (fun i => c.px[i]! - x0),
               (List.range 4).toArray.map (fun i => c.py[i]! - y0),
               (List.range 4).toArray.map (fun i => c.pz[i]! - z0)]
    let (sol, _) := solve4 A rhs
    if sol[0]! > 0.0 && sol[1]! > 0.0 && sol[2]! < 0.0 && sol[3]! < 0.0 then
      for i in [0:4] do lam := lam.set! i sol[i]!
      found := true
      best := (List.range n).toArray.map fun i =>
        let r := Float.sqrt ((c.px[i]! - x0)^2 + (c.py[i]! - y0)^2 + (c.pz[i]! - z0)^2)
        0.0 - lam[i]! * r * r * r
  if !found then genRand m else
  return (setQ c best).normalize

/-- base with m - ks positive charges; small charges at its light W<0 saddles -/
def genLift (m : Nat) (S : Nat) : Rng Cfg := do
  let ks ← pickKs m
  let ks := if ks >= m then m - 1 else ks
  let ks := max ks 1
  let mb := m - ks
  let base ← genRand mb
  -- make the base charges all "big": regenerate charges
  let a ← logU (-1.5) 0.5
  let b ← logU (-1.5) 0.5
  let mut q : Array Float := #[0.0 - a, 0.0 - b]
  for _ in [0:mb] do
    let v ← logU (-0.5) 0.5
    q := q.push v
  let base := (setQ base q).normalize
  let sd ← modifyGet fun s => (s, mix64 s)
  let cen := census base S sd
  let mut sads := cen.eqs.filter (·.hsad)
  let mut c := base
  let g := mkGeo base
  for _ in [0:ks] do
    if sads.size > 0 then
      let k ← randIdx sads.size
      let e := sads[k]!
      sads := sads.eraseIdx! k
      let dfac ← logU (-0.7) 0.7
      let d := 0.05 * e.dmin * dfac
      let efac ← logU (-1.0) 0.5
      let eps := Float.abs e.w * d * d * d * efac
      let ox ← gauss
      let oy ← gauss
      let oz ← gauss
      let of ← logU (-3.0) (-0.5)
      c := c.push (e.x + of * d * ox) (e.y + of * d * oy) (e.z + of * d * oz * 0.1) eps
    else
      let x ← unifIn (-1.0) 1.0
      let y ← unifIn (-1.0) 1.0
      let z ← gauss
      let r ← logU (-4.0) (-1.0)
      c := c.push x y (g.cz + g.hz * z) r
  return c.normalize

def genCfg (m mode S : Nat) : Rng Cfg := do
  match mode with
  | 0 => genRand m
  | 1 => genSeed m
  | 2 => genLift m S
  | _ =>
    let u ← unif
    if u < 0.4 then genRand m else if u < 0.7 then genSeed m else genLift m S

def modeName (k : Nat) : String := match k with
  | 0 => "rand" | 1 => "seed" | 2 => "lift" | _ => "mixed"

/-! ## reporting -/
def fullReport (c : Cfg) (S : Nat) (seed : UInt64) (label : String) (ghostStarts : Nat := 4000) :
    IO Unit := do
  let cen := census c S seed
  -- second, independent census
  let cen2 := census c S (mix64 (seed + 99991))
  let k := counts cen.eqs
  let k2 := counts cen2.eqs
  IO.println s!"== {label}"
  printCfg c
  let g := mkGeo c
  IO.println (s!"    planar diameter {f4 g.diam}, max |z - mean z| {f4 g.hz}, min site " ++
      s!"separation {f4 c.minSep}")
  IO.println (s!"    census: starts {cen.starts} converged {cen.conv} equilibria {cen.eqs.size} " ++
      s!"degOK {cen.degOK} (first pass {cen.firstOK})")
  IO.println (s!"    counts: n1 (one negative eig) {k.n1}, n2 (two) {k.n2}, heavy (W>0) " ++
      s!"{k.heavy}, light {cen.eqs.size - k.heavy}, crests (u-points) {k.crests}, strict crests " ++
      s!"{k.strict}, crest points {k.crestPts}, light W<0 index-1 h {k.h}")
  IO.println (s!"    degree check: n1 - n2 = {Int.ofNat k.n1 - Int.ofNat k.n2}, expected " ++
      s!"sign(Q) - (m-2) = {expectedDeg c}")
  IO.println (s!"    second census (new seed): equilibria {cen2.eqs.size} n1 {k2.n1} n2 {k2.n2} " ++
      s!"crests {k2.crests} strict {k2.strict} degOK {cen2.degOK}")
  IO.println s!"    min |eig|/max over crests {f4 k.minEr}, over all equilibria {f4 k.minErAll}"
  let es := cen.eqs.qsort (fun a b => a.x < b.x || (a.x == b.x && a.z < b.z))
  for e in es do
    let tag := if e.crest then (if e.strictCrest then "CREST " else "CREST0")
      else if e.hsad then "hsad  " else if e.light then "light " else "heavy "
    IO.println s!"    {tag} {printEq e}"
  let gh := ghosts c cen.eqs ghostStarts (mix64 (seed + 4242))
  let M4 := (gh.filter (·.det > 0.0)).size
  let S4 := (gh.filter (·.det < 0.0)).size
  for r in gh do
    IO.println (s!"    ghost X=({f15 r.x}, {f15 r.y}, {f15 r.z}, +-{f15 r.t}) det={f4 r.det} " ++
        s!"neg={r.neg} min|eig|/max={f4 r.eratio} W={f4 r.w} relres={f4 r.res}")
  let lhs : Int := Int.ofNat k.strict - Int.ofNat k.h + Int.ofNat M4 - Int.ofNat S4
  let rhs : Int := -1 - (if c.Q > 0.0 then 1 else 0)
  IO.println (s!"    Morse relation: c={k.strict} h={k.h} M4={M4} S4={S4}: c - h + M4 - S4 = " ++
      s!"{lhs}, expected -1 - [Q>0] = {rhs}  {if lhs == rhs then "OK" else "MISMATCH"}")

/-! ## random census -/
def runRand (m mode : Nat) (seed : UInt64) (K S : Nat) (printFrom : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut hist : Array Nat := Array.replicate 20 0
  let mut histS : Array Nat := Array.replicate 20 0
  let mut fails := 0
  let mut best := 0
  let mut nPrinted := 0
  let mut s := mix64 (seed * 0x9E3779B97F4A7C15 + m.toUInt64 * 1000 + mode.toUInt64)
  for kk in [0:K] do
    let (c, s') := (genCfg m mode S).run s
    s := s'
    let cen := census c S (mix64 (s + 31))
    let k := counts cen.eqs
    if !cen.degOK then
      fails := fails + 1
    else
      hist := hist.modify (min k.crests 19) (· + 1)
      histS := histS.modify (min k.strict 19) (· + 1)
      if k.crests >= printFrom && k.minEr > 1e-6 then
        nPrinted := nPrinted + 1
        IO.println (s!"HIT m={m} mode={modeName mode} k={kk} crests={k.crests} " ++
            s!"strict={k.strict} eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} heavy={k.heavy} " ++
            s!"minEr={f4 k.minEr} Q={f4 c.Q}")
        IO.println s!"  {c.line}"
        (← IO.getStdout).flush
      best := max best k.crests
    if (kk + 1) % 200 == 0 then
      IO.println (s!"PROGRESS k={kk + 1} degFail={fails} best={best} " ++
          s!"hist={(List.range 12).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)} " ++
          s!"strict={(List.range 12).map (fun i => (i, histS[i]!)) |>.filter (·.2 > 0)}")
      (← IO.getStdout).flush
  let t1 ← IO.monoMsNow
  IO.println (s!"SUMMARY m={m} mode={modeName mode} seed={seed} K={K} S={S} degFail={fails} " ++
      s!"best={best} ms={t1 - t0}")
  IO.println (s!"  hist crests (u-points): " ++
      s!"{(List.range 12).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
  IO.println (s!"  hist strict crests:     " ++
      s!"{(List.range 12).map (fun i => (i, histS[i]!)) |>.filter (·.2 > 0)}")

/-! ## plateau walk -/
def perturb (c : Cfg) (hzScale : Float) : Rng Cfg := do
  let u ← unif
  let sz ← logU (-3.5) (-1.0)
  let n := c.n
  let mut c := c
  if u < 0.35 then
    let i ← randIdx n
    let a ← gauss
    let b ← gauss
    let d ← gauss
    c := { c with px := c.px.set! i (c.px[i]! + sz * a), py := c.py.set! i (c.py[i]! + sz * b),
                  pz := c.pz.set! i (c.pz[i]! + sz * hzScale * d) }
  else if u < 0.6 then
    let i ← randIdx n
    let a ← gauss
    c := { c with q := c.q.set! i (c.q[i]! * Float.exp (5.0 * sz * a)) }
  else if u < 0.8 then
    for i in [0:n] do
      let a ← gauss
      let b ← gauss
      let d ← gauss
      c := { c with px := c.px.set! i (c.px[i]! + 0.3 * sz * a),
                    py := c.py.set! i (c.py[i]! + 0.3 * sz * b),
                    pz := c.pz.set! i (c.pz[i]! + 0.3 * sz * hzScale * d) }
  else
    -- heights only
    let i ← randIdx n
    let d ← gauss
    let f ← logU (-1.0) 1.0
    c := { c with pz := c.pz.set! i (c.pz[i]! * f + sz * hzScale * d) }
  return c.normalize

def runClimb (c0 : Cfg) (seed : UInt64) (steps S : Nat) (label : String) : IO Cfg := do
  let mut c := c0
  let cen0 := census c (2 * S) seed
  let mut eqs := cen0.eqs
  let mut k := counts eqs
  let mut bestC := c
  let mut bestK := k
  let mut s := mix64 (seed + 5)
  IO.println s!"CLIMB {label} start crests={k.crests} strict={k.strict} degOK={cen0.degOK}"
  for st in [0:steps] do
    let hzs := max 1e-5 (mkGeo c).hz
    let (c2, s') := (perturb c hzs).run s
    s := s'
    if c2.minSep < 1e-3 then continue
    let cen := census c2 S (mix64 (s + 17)) (eqs.map fun e => (e.x, e.y, e.z))
    let k2 := counts cen.eqs
    if !cen.degOK then continue
    if k2.minEr < 1e-5 then continue
    let sc (k : Counts) : Nat := 64 * k.crests + 4 * k.strict + k.n1 + k.n2
    if sc k2 >= sc k then
      c := c2
      eqs := cen.eqs
      k := k2
      if sc k2 > sc bestK then
        bestK := k2
        bestC := c2
        IO.println (s!"  step {st} new best crests={k2.crests} strict={k2.strict} " ++
            s!"eqs={cen.eqs.size} h={k2.h} minEr={f4 k2.minEr}")
        IO.println s!"  {c2.line}"
        (← IO.getStdout).flush
  IO.println s!"CLIMB {label} end best crests={bestK.crests} strict={bestK.strict}"
  IO.println s!"  {bestC.line}"
  return bestC

def readCfgs (path : String) : IO (Array Cfg) := do
  let txt ← IO.FS.readFile path
  let ls := (txt.splitOn "\n").filter (fun l => (l.trimAsciiStart.toString.startsWith "CFG"))
  return ls.toArray.map (fun l => parseCfg l.trimAsciiStart.toString)

/-! ## lifting W<0 saddles by small charges -/
def liftAt (c : Cfg) (e : Eqm) (dfac : Float) : Cfg :=
  let d := dfac * e.dmin
  c.push e.x e.y e.z (Float.abs e.w * d * d * d)

def liftAll (c : Cfg) (S : Nat) (seed : UInt64) (dfac : Float) :
    IO (Array (Cfg × Counts × Bool)) := do
  let cen := census c S seed
  let sads := cen.eqs.filter (·.hsad)
  let mut out := #[]
  for e in sads do
    let c2 := liftAt c e dfac
    let cen2 := census c2 S (mix64 (seed + 3)) (cen.eqs.map fun f => (f.x, f.y, f.z))
    let k := counts cen2.eqs
    IO.println (s!"  lift at ({f4 e.x}, {f4 e.y}, {f4 e.z}) eig=({f4 e.ev[0]!}, {f4 e.ev[1]!}, " ++
        s!"{f4 e.ev[2]!}) |W|={f4 (Float.abs e.w)} -> m={c2.m} crests={k.crests} " ++
        s!"strict={k.strict} eqs={cen2.eqs.size} degOK={cen2.degOK} minEr={f4 k.minEr}")
    out := out.push (c2.normalize, k, cen2.degOK)
  return out

def runChain (c0 : Cfg) (steps S : Nat) (dfac : Float) : IO Unit := do
  let mut c := c0
  for st in [0:steps] do
    IO.println s!"CHAIN step {st} from m={c.m}"
    let res ← liftAll c S (mix64 (st.toUInt64 + 11)) dfac
    let ok := res.filter (fun (_, k, d) => d && k.minEr > 1e-4)
    if ok.size == 0 then
      IO.println "  no admissible lift"
      return
    let mut best := ok[0]!
    for r in ok do
      if r.2.1.crests > best.2.1.crests ||
          (r.2.1.crests == best.2.1.crests && r.2.1.minEr > best.2.1.minEr) then best := r
    c := best.1
    IO.println (s!"  chosen: m={c.m} crests={best.2.1.crests} strict={best.2.1.strict} " ++
        s!"minEr={f4 best.2.1.minEr}")
    IO.println s!"  {c.line}"
    (← IO.getStdout).flush

def flatten (c : Cfg) (f : Float) : Cfg := Id.run do
  let g := mkGeo c
  let mut pz := FloatArray.empty
  for i in [0:c.n] do pz := pz.push (g.cz + f * (c.pz[i]! - g.cz))
  return { c with pz }


/-- add one random positive charge to a configuration; histogram of crest counts -/
def runAdd (c0 : Cfg) (seed : UInt64) (K S : Nat) (label : String) : IO Unit := do
  let g := mkGeo c0
  let cen0 := census c0 (2 * S) seed
  let k0 := counts cen0.eqs
  let mut qmax := 0.0
  let mut xmin := 1e300
  let mut xmax := -1e300
  let mut ymin := 1e300
  let mut ymax := -1e300
  for i in [0:c0.n] do
    qmax := max qmax (Float.abs c0.q[i]!)
    xmin := min xmin c0.px[i]!
    xmax := max xmax c0.px[i]!
    ymin := min ymin c0.py[i]!
    ymax := max ymax c0.py[i]!
  -- the crests and light equilibria of the base are natural places
  let lightPts := cen0.eqs.filter (·.light)
  IO.println s!"ADD {label} base m={c0.m} crests={k0.crests} eqs={cen0.eqs.size}"
  let mut s := mix64 (seed + 1)
  let mut hist : Array Nat := Array.replicate 30 0
  let mut best := 0
  for kk in [0:K] do
    let (c, s') := (show Rng Cfg from do
        let u ← unif
        let mut x := 0.0
        let mut y := 0.0
        if u < 0.5 || lightPts.size == 0 then
          let wx := xmax - xmin
          let wy := ymax - ymin
          x ← unifIn (xmin - 0.75 * wx) (xmax + 0.75 * wx)
          y ← unifIn (ymin - 0.75 * wy) (ymax + 0.75 * wy)
        else
          let j ← randIdx lightPts.size
          let e := lightPts[j]!
          let r ← logU (-2.0) 0.3
          let ph ← unifIn 0.0 6.283185307179586
          x := e.x + r * e.dmin * Float.cos ph
          y := e.y + r * e.dmin * Float.sin ph
        let z ← gauss
        let q ← logU (-5.0) 0.3
        return (c0.push x y (g.cz + g.hz * z) (q * qmax)).normalize).run s
    s := s'
    let cen := census c S (mix64 (s + 3)) (cen0.eqs.map fun e => (e.x, e.y, e.z))
    if !cen.degOK then continue
    let k := counts cen.eqs
    if k.minEr < 1e-6 then continue
    hist := hist.modify (min k.crests 29) (· + 1)
    if k.crests > best then best := k.crests
    if k.crests >= c.m + 2 then
      IO.println (s!"  ADDHIT {label} k={kk} m={c.m} crests={k.crests} strict={k.strict} " ++
          s!"eqs={cen.eqs.size} h={k.h} minEr={f4 k.minEr}")
      IO.println s!"  {c.line}"
      (← IO.getStdout).flush
  IO.println (s!"ADDEND {label} best={best} " ++
      s!"hist={(List.range 30).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
/-! Degenerate light points: planar configurations (2 negative, m positive charges, all in the plane
z = 0) such that at the origin all in-plane derivatives of f = V|plane of orders 1 .. d-1 vanish.
For coplanar sites the 3-D jet of V at an in-plane point is determined by the in-plane jet, so the
origin is then a critical point of V whose Taylor expansion starts at degree d (a harmonic
polynomial even in z).  Conditions (Legendre expansion of 1/|x - p| about 0, p = R e^{i theta}):
   M_{n,k} = sum_i q_i R_i^{-(n+1)} e^{i k theta_i} = 0,  1 <= n <= d-1, k = n, n-2, ... >= 0.
(n = 2, k = 0 is W(0) = 0.) -/

def nSites (m : Nat) := m + 2
def sgnOf (i : Nat) : Float := if i < 2 then -1.0 else 1.0

/-- full parameter vector (logR, theta, logq) per site from the free vector (site 2 fixed) -/
def fullP (m : Nat) (u : Array Float) : Array Float := Id.run do
  let n := nSites m
  let mut p : Array Float := #[]
  let mut k := 0
  for i in [0:n] do
    if i == 2 then
      p := p ++ #[0.0, 0.0, 0.0]
    else
      p := p ++ #[u[k]!, u[k+1]!, u[k+2]!]
      k := k + 3
  return p

def cfgOfP (m : Nat) (p : Array Float) : Cfg := Id.run do
  let mut c : Cfg := default
  for i in [0:nSites m] do
    let R := Float.exp p[3*i]!
    let th := p[3*i+1]!
    c := c.push (R * Float.cos th) (R * Float.sin th) 0.0 (sgnOf i * Float.exp p[3*i+2]!)
  return c

def resid (m d : Nat) (u : Array Float) : Array Float := Id.run do
  let p := fullP m u
  let n := nSites m
  let mut r : Array Float := #[]
  for nn in [1:d] do
    let mut S := 0.0
    for i in [0:n] do
      S := S + Float.exp (p[3*i+2]! - (nn.toFloat + 1.0) * p[3*i]!)
    let mut k := nn % 2
    while k <= nn do
      let mut re := 0.0
      let mut im := 0.0
      for i in [0:n] do
        let a := sgnOf i * Float.exp (p[3*i+2]! - (nn.toFloat + 1.0) * p[3*i]!)
        re := re + a * Float.cos (k.toFloat * p[3*i+1]!)
        im := im + a * Float.sin (k.toFloat * p[3*i+1]!)
      r := r.push (re / S)
      if k > 0 then r := r.push (im / S)
      k := k + 2
  return r

def nrm2 (v : Array Float) : Float := v.foldl (fun s x => s + x * x) 0.0

/-- dense solve (Gaussian elimination with partial pivoting) -/
def solveN (A0 : Array (Array Float)) (b0 : Array Float) : Array Float := Id.run do
  let n := b0.size
  let mut A := A0
  let mut b := b0
  for k in [0:n] do
    let mut p := k
    for i in [k+1:n] do
      if Float.abs A[i]![k]! > Float.abs A[p]![k]! then p := i
    if p != k then
      let t := A[p]!
      A := (A.set! p A[k]!).set! k t
      let tb := b[p]!
      b := (b.set! p b[k]!).set! k tb
    let piv := A[k]![k]!
    for i in [k+1:n] do
      let f := A[i]![k]! / piv
      let mut row := A[i]!
      for j in [k:n] do
        row := row.set! j (row[j]! - f * A[k]![j]!)
      A := A.set! i row
      b := b.set! i (b[i]! - f * b[k]!)
  let mut x := Array.replicate n 0.0
  for ii in [0:n] do
    let i := n - 1 - ii
    let mut s := b[i]!
    for j in [i+1:n] do
      s := s - A[i]![j]! * x[j]!
    x := x.set! i (s / A[i]![i]!)
  return x

/-- Levenberg-Marquardt on the normalised moment residual -/
def lm (m d : Nat) (u0 : Array Float) (iters : Nat) : Array Float × Float := Id.run do
  let mut u := u0
  let mut r := resid m d u
  let mut f := nrm2 r
  let mut lam := 1e-3
  let nu := u.size
  for _ in [0:iters] do
    if f < 1e-30 then break
    -- Jacobian by central differences
    let mut J : Array (Array Float) := #[]   -- columns
    for j in [0:nu] do
      let h := 1e-7
      let rp := resid m d (u.set! j (u[j]! + h))
      let rm := resid m d (u.set! j (u[j]! - h))
      J := J.push ((List.range rp.size).toArray.map fun k => (rp[k]! - rm[k]!) / (2.0 * h))
    let nr := r.size
    let mut A : Array (Array Float) := #[]
    let mut g : Array Float := #[]
    for a in [0:nu] do
      let mut row : Array Float := #[]
      for b in [0:nu] do
        let mut s := 0.0
        for k in [0:nr] do s := s + J[a]![k]! * J[b]![k]!
        row := row.push s
      A := A.push row
      let mut s := 0.0
      for k in [0:nr] do s := s + J[a]![k]! * r[k]!
      g := g.push (0.0 - s)
    let mut improved := false
    for _ in [0:12] do
      let Al := (List.range nu).toArray.map fun a => A[a]!.set! a (A[a]![a]! * (1.0 + lam) + 1e-14)
      let du := solveN Al g
      let un := (List.range nu).toArray.map fun a => u[a]! + du[a]!
      let rn := resid m d un
      let fn := nrm2 rn
      if isFin fn && fn < f then
        u := un
        r := rn
        f := fn
        lam := max 1e-12 (lam / 5.0)
        improved := true
        break
      else
        lam := lam * 8.0
    if !improved then break
  return (u, f)

def relSep (c : Cfg) : Float := Id.run do
  -- min site separation relative to the min distance of a site to the origin
  let mut dmin := 1e300
  for i in [0:c.n] do
    dmin := min dmin (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
  return c.minSep / dmin

def maxR (c : Cfg) : Float := Id.run do
  let mut r := 0.0
  let mut r0 := 1e300
  for i in [0:c.n] do
    r := max r (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
    r0 := min r0 (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
  return r / r0

/-- search for degenerate points; returns solutions (as configurations, origin = degenerate
point) -/
def findDegen (m d : Nat) (seed : UInt64) (tries : Nat) : IO (Array Cfg) := do
  let n := nSites m
  let mut s := seed
  let mut sols : Array Cfg := #[]
  for t in [0:tries] do
    let (u0, s') := (show Rng (Array Float) from do
        let mut u : Array Float := #[]
        for _ in [0:n - 1] do
          let a ← unifIn (-1.0) 1.0
          let b ← unifIn 0.0 6.283185307179586
          let c ← unifIn (-2.0) 1.0
          u := u ++ #[a, b, c]
        return u).run s
    s := s'
    let (u, f) := lm m d u0 300
    let c := cfgOfP m (fullP m u)
    let ok := f < 1e-26 && relSep c > 0.02 && maxR c < 100.0 && angSpread c > 0.05
    if ok then
      sols := sols.push c.normalize
      IO.println (s!"DEGEN m={m} d={d} try={t} spread={f4 (angSpread c)} " ++
          s!"resid={f4 (Float.sqrt f)} relSep={f4 (relSep c)} Rmax/Rmin={f4 (maxR c)} " ++
          s!"Q={f4 c.normalize.Q}")
      IO.println s!"  {c.normalize.line}"
      (← IO.getStdout).flush
  return sols

/-- random unfoldings of a degenerate configuration; census with extra starts near the origin -/
def unfold (c0 : Cfg) (seed : UInt64) (K S : Nat) (dlo dhi hlo hhi : Float) (label : String) :
    IO (Nat × Cfg) := do
  let mut s := seed
  let mut best := 0
  let mut bestC := c0
  let mut hist : Array Nat := Array.replicate 40 0
  let mut r0 := 1e300
  for i in [0:c0.n] do r0 := min r0 (Float.sqrt (c0.px[i]!^2 + c0.py[i]!^2))
  for kk in [0:K] do
    let (pr, s') := (show Rng (Cfg × Array (Float × Float × Float) × Float × Float) from do
        let dl ← logU dlo dhi
        let hl ← logU hlo hhi
        let mut c := c0
        for i in [0:c0.n] do
          let a ← gauss
          let b ← gauss
          let e ← gauss
          let z ← gauss
          let R := Float.sqrt (c0.px[i]!^2 + c0.py[i]!^2)
          c := { c with px := c.px.set! i (c.px[i]! + dl * R * a),
                        py := c.py.set! i (c.py[i]! + dl * R * b),
                        pz := c.pz.set! i (hl * R * z),
                        q := c.q.set! i (c.q[i]! * Float.exp (dl * e)) }
        let mut ex : Array (Float × Float × Float) := #[]
        for _ in [0:S] do
          let (a, b, e) ← unitVec
          let r ← logU (-4.0) (-0.3)
          let zf ← logU (-4.0) 0.0
          ex := ex.push (r * r0 * a, r * r0 * b, r * r0 * e * zf)
        return (c.normalize, ex, dl, hl)).run s
    s := s'
    let (c, ex, dl, hl) := pr
    let cen := census c S (mix64 (s + 9)) ex
    if !cen.degOK then continue
    let k := counts cen.eqs
    if k.minEr < 1e-6 then continue
    hist := hist.modify (min k.crests 39) (· + 1)
    if k.crests > best then
      best := k.crests
      bestC := c
      IO.println (s!"  UNF {label} k={kk} delta={f4 dl} h={f4 hl} crests={k.crests} " ++
          s!"strict={k.strict} eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} heavy={k.heavy} " ++
          s!"minEr={f4 k.minEr}")
      IO.println s!"  {c.line}"
      (← IO.getStdout).flush
  IO.println (s!"UNFOLD {label} best={best} " ++
      s!"hist={(List.range 40).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
  return (best, bestC)

/-- base with a degenerate point at the origin, plus one small positive charge nearby (unfolding) -/
def gadget (c0 : Cfg) (seed : UInt64) (K S : Nat) (label : String) : IO (Nat × Cfg) := do
  let mut s := seed
  let mut best := 0
  let mut bestC := c0
  let mut hist : Array Nat := Array.replicate 40 0
  let mut r0 := 1e300
  let mut qmax := 0.0
  for i in [0:c0.n] do
    r0 := min r0 (Float.sqrt (c0.px[i]!^2 + c0.py[i]!^2))
    qmax := max qmax (Float.abs c0.q[i]!)
  for kk in [0:K] do
    let (pr, s') := (show Rng (Cfg × Array (Float × Float × Float) × Float × Float × Float) from do
        let dl ← logU (-5.0) (-1.5)
        let hl ← logU (-6.0) (-3.0)
        let mut c := c0
        for i in [0:c0.n] do
          let a ← gauss
          let b ← gauss
          let e ← gauss
          let z ← gauss
          let R := Float.sqrt (c0.px[i]!^2 + c0.py[i]!^2)
          c := { c with px := c.px.set! i (c.px[i]! + dl * R * a),
                        py := c.py.set! i (c.py[i]! + dl * R * b),
                        pz := c.pz.set! i (hl * R * z),
                        q := c.q.set! i (c.q[i]! * Float.exp (dl * e)) }
        let rr ← logU (-1.5) 0.3
        let ph ← unifIn 0.0 6.283185307179586
        let qs ← logU (-5.0) (-1.0)
        let z ← gauss
        c := c.push (rr * r0 * Float.cos ph) (rr * r0 * Float.sin ph) (hl * r0 * z) (qs * qmax)
        let mut ex : Array (Float × Float × Float) := #[]
        for _ in [0:S] do
          let (a, b, e) ← unitVec
          let r ← logU (-3.0) 0.0
          let zf ← logU (-4.0) 0.0
          ex := ex.push (r * r0 * a, r * r0 * b, r * r0 * e * zf)
        return (c.normalize, ex, dl, rr, qs)).run s
    s := s'
    let (c, ex, dl, rr, qs) := pr
    let cen := census c S (mix64 (s + 9)) ex
    if !cen.degOK then continue
    let k := counts cen.eqs
    if k.minEr < 1e-6 then continue
    hist := hist.modify (min k.crests 39) (· + 1)
    if k.crests > best || (k.crests >= c.m + 1 && k.crests == best) then
      best := max best k.crests
      bestC := c
      IO.println (s!"  GAD {label} k={kk} delta={f4 dl} r/r0={f4 rr} qsmall={f4 qs} " ++
          s!"crests={k.crests} strict={k.strict} eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} " ++
          s!"heavy={k.heavy} minEr={f4 k.minEr} Q={f4 c.Q}")
      IO.println s!"  {c.line}"
      (← IO.getStdout).flush
  IO.println (s!"GADGET {label} best={best} " ++
      s!"hist={(List.range 40).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
  return (best, bestC)

/-- free parameter vector of a planar configuration (sites in the plane, degenerate point at 0) -/
def uOfCfg (c : Cfg) : Array Float := Id.run do
  let R2 := Float.sqrt (c.px[2]!^2 + c.py[2]!^2)
  let t2 := Float.atan2 c.py[2]! c.px[2]!
  let q2 := c.q[2]!
  let mut u : Array Float := #[]
  for i in [0:c.n] do
    if i != 2 then
      let R := Float.sqrt (c.px[i]!^2 + c.py[i]!^2)
      let t := Float.atan2 c.py[i]! c.px[i]!
      u := u ++ #[Float.log (R / R2), t - t2, Float.log (Float.abs c.q[i]! / q2)]
  return u

/-- the moment index n of each residual component -/
def resOrders (d : Nat) : Array Nat := Id.run do
  let mut o : Array Nat := #[]
  for nn in [1:d] do
    let mut k := nn % 2
    while k <= nn do
      o := o.push nn
      if k > 0 then o := o.push nn
      k := k + 2
  return o

def lmT (m d : Nat) (u0 T : Array Float) (iters : Nat) : Array Float × Float := Id.run do
  let rf (u : Array Float) : Array Float :=
    let r := resid m d u
    (List.range r.size).toArray.map fun k => r[k]! - T[k]!
  let mut u := u0
  let mut r := rf u
  let mut f := nrm2 r
  let mut lam := 1e-6
  let nu := u.size
  for _ in [0:iters] do
    if f < 1e-30 then break
    let mut J : Array (Array Float) := #[]
    for j in [0:nu] do
      let h := 1e-7
      let rp := rf (u.set! j (u[j]! + h))
      let rm := rf (u.set! j (u[j]! - h))
      J := J.push ((List.range rp.size).toArray.map fun k => (rp[k]! - rm[k]!) / (2.0 * h))
    let nr := r.size
    let mut A : Array (Array Float) := #[]
    let mut g : Array Float := #[]
    for a in [0:nu] do
      let mut row : Array Float := #[]
      for b in [0:nu] do
        let mut s := 0.0
        for k in [0:nr] do s := s + J[a]![k]! * J[b]![k]!
        row := row.push s
      A := A.push row
      let mut s := 0.0
      for k in [0:nr] do s := s + J[a]![k]! * r[k]!
      g := g.push (0.0 - s)
    let mut improved := false
    for _ in [0:12] do
      let Al := (List.range nu).toArray.map fun a => A[a]!.set! a (A[a]![a]! * (1.0 + lam) + 1e-16)
      let du := solveN Al g
      let un := (List.range nu).toArray.map fun a => u[a]! + du[a]!
      let fn := nrm2 (rf un)
      if isFin fn && fn < f then
        u := un
        r := rf un
        f := fn
        lam := max 1e-14 (lam / 5.0)
        improved := true
        break
      else
        lam := lam * 8.0
    if !improved then break
  return (u, f)

/-- scaled unfoldings: lower-order jet targets of size eps^(d-n) -/
def unfoldS (c0 : Cfg) (d : Nat) (seed : UInt64) (K S : Nat) (elo ehi : Float) (label : String) :
    IO (Nat × Cfg) := do
  let m := c0.m
  let u0 := uOfCfg c0
  let ords := resOrders d
  let mut s := seed
  let mut best := 0
  let mut bestC := c0
  let mut hist : Array Nat := Array.replicate 40 0
  let mut nfail := 0
  for kk in [0:K] do
    let (pr, s') := (show Rng (Array Float × Float × Float × Array (Float × Float × Float)) from do
        let eps ← logU elo ehi
        let hl ← logU (-7.0) (-4.0)
        let mut T : Array Float := #[]
        for o in ords do
          let g ← gauss
          T := T.push (g * Float.pow eps (d - o).toFloat)
        let mut ex : Array (Float × Float × Float) := #[]
        for _ in [0:S] do
          let (a, b, e) ← unitVec
          let r ← logU (-4.0) 0.0
          let zf ← logU (-4.0) 0.0
          ex := ex.push (r * a, r * b, r * e * zf)
        return (T, eps, hl, ex)).run s
    s := s'
    let (T, eps, hl, ex0) := pr
    let (u, f) := lmT m d u0 T 60
    if f > 1e-24 then
      nfail := nfail + 1
      continue
    let c1 := cfgOfP m (fullP m u)
    -- tiny heights
    let (c, s2) := (show Rng Cfg from do
        let mut c := c1
        for i in [0:c1.n] do
          let z ← gauss
          c := { c with pz := c.pz.set! i (hl * z) }
        return c).run s
    s := s2
    let mut r0 := 1e300
    for i in [0:c.n] do r0 := min r0 (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
    let ex := ex0.map fun (a, b, e) => (a * r0, b * r0, e * r0)
    let cen := census c.normalize S (mix64 (s + 9)) ex
    if !cen.degOK then continue
    let k := counts cen.eqs
    if k.minEr < 1e-7 then continue
    hist := hist.modify (min k.crests 39) (· + 1)
    if k.crests > best then
      best := k.crests
      bestC := c.normalize
      IO.println (s!"  UNFS {label} k={kk} eps={f4 eps} crests={k.crests} strict={k.strict} " ++
          s!"eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} heavy={k.heavy} minEr={f4 k.minEr} " ++
          s!"Q={f4 c.Q}")
      IO.println s!"  {c.normalize.line}"
      (← IO.getStdout).flush
  IO.println (s!"UNFOLDS {label} best={best} lmfail={nfail} " ++
      s!"hist={(List.range 40).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
  return (best, bestC)
/-! Several cubic degenerate points: coplanar configuration (2 negative, m positive charges in the
plane) and g in-plane points x_1..x_g at which grad V = 0 and Hess V = 0 (then W = 0 there).
Unknowns: free configuration parameters (as in Degen.lean) followed by the g points (x, y).
Residual per point: grad / sum|q|/r^2 (2 components), in-plane Hessian / sum|q|/r^3 (3). -/

def ptJet2 (c : Cfg) (x y : Float) : Array Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut s2 := 0.0
  let mut s3 := 0.0
  for i in [0:c.n] do
    let dx := x - c.px[i]!
    let dy := y - c.py[i]!
    let r := Float.sqrt (dx*dx + dy*dy)
    let ir3 := 1.0 / (r*r*r)
    let ir5 := ir3 / (r*r)
    let q := c.q[i]!
    gx := gx - q * dx * ir3
    gy := gy - q * dy * ir3
    hxx := hxx + q * (3.0 * dx * dx * ir5 - ir3)
    hxy := hxy + q * 3.0 * dx * dy * ir5
    hyy := hyy + q * (3.0 * dy * dy * ir5 - ir3)
    s2 := s2 + Float.abs q / (r*r)
    s3 := s3 + Float.abs q * ir3
  return #[gx / s2, gy / s2, hxx / s3, hxy / s3, hyy / s3]

def nFree (m : Nat) : Nat := 3 * (m + 2) - 3

def residG (m g : Nat) (v : Array Float) : Array Float := Id.run do
  let nf := nFree m
  let c := cfgOfP m (fullP m (v.extract 0 nf))
  let mut r : Array Float := #[]
  for j in [0:g] do
    r := r ++ ptJet2 c v[nf + 2*j]! v[nf + 2*j + 1]!
  return r

def lmG (m g : Nat) (v0 T : Array Float) (iters : Nat) (lam0 : Float := 1e-3) :
    Array Float × Float := Id.run do
  let rf (v : Array Float) : Array Float :=
    let r := residG m g v
    (List.range r.size).toArray.map fun k => r[k]! - T[k]!
  let mut v := v0
  let mut r := rf v
  let mut f := nrm2 r
  let mut lam := lam0
  let nu := v.size
  for _ in [0:iters] do
    if f < 1e-30 then break
    let mut J : Array (Array Float) := #[]
    for j in [0:nu] do
      let h := 1e-7
      let rp := rf (v.set! j (v[j]! + h))
      let rm := rf (v.set! j (v[j]! - h))
      J := J.push ((List.range rp.size).toArray.map fun k => (rp[k]! - rm[k]!) / (2.0 * h))
    let nr := r.size
    let mut A : Array (Array Float) := #[]
    let mut gg : Array Float := #[]
    for a in [0:nu] do
      let mut row : Array Float := #[]
      for b in [0:nu] do
        let mut s := 0.0
        for k in [0:nr] do s := s + J[a]![k]! * J[b]![k]!
        row := row.push s
      A := A.push row
      let mut s := 0.0
      for k in [0:nr] do s := s + J[a]![k]! * r[k]!
      gg := gg.push (0.0 - s)
    let mut improved := false
    for _ in [0:14] do
      let Al := (List.range nu).toArray.map fun a =>
        A[a]!.set! a (A[a]![a]! * (1.0 + lam) + 1e-12 * lam)
      let du := solveN Al gg
      let un := (List.range nu).toArray.map fun a => v[a]! + du[a]!
      let fn := nrm2 (rf un)
      if isFin fn && fn < f then
        v := un
        r := rf un
        f := fn
        lam := max 1e-14 (lam / 5.0)
        improved := true
        break
      else
        lam := lam * 8.0
    if !improved then break
  return (v, f)

/-- checks: points apart from each other and from sites, configuration not collinear -/
def gadOK (m g : Nat) (v : Array Float) : Bool := Id.run do
  let nf := nFree m
  let c := cfgOfP m (fullP m (v.extract 0 nf))
  let sep := c.minSep
  let mut ok := true
  let mut mx := 0.0
  for j in [0:g] do
    let x := v[nf + 2*j]!
    let y := v[nf + 2*j + 1]!
    mx := max mx (Float.sqrt (x*x + y*y))
    for i in [0:c.n] do
      let d := Float.sqrt ((x - c.px[i]!)^2 + (y - c.py[i]!)^2)
      if d < 0.05 * sep then ok := false
    for k in [0:j] do
      let d := Float.sqrt ((x - v[nf + 2*k]!)^2 + (y - v[nf + 2*k + 1]!)^2)
      if d < 0.05 * sep then ok := false
  -- collinearity of the sites
  let mut col := 0.0
  for i in [0:c.n] do
    for j in [0:c.n] do
      for k in [0:c.n] do
        let ax := c.px[j]! - c.px[i]!
        let ay := c.py[j]! - c.py[i]!
        let bx := c.px[k]! - c.px[i]!
        let by_ := c.py[k]! - c.py[i]!
        let na := Float.sqrt (ax*ax + ay*ay)
        let nb := Float.sqrt (bx*bx + by_*by_)
        if na > 0.0 && nb > 0.0 then col := max col (Float.abs (ax * by_ - ay * bx) / (na * nb))
  let mut maxSite := 0.0
  for i in [0:c.n] do maxSite := max maxSite (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
  return ok && col > 0.05 && sep > 0.01 * maxSite && maxSite / sep < 200.0 && mx < 20.0 * maxSite

def findGad (m g : Nat) (seed : UInt64) (tries : Nat) : IO (Array (Array Float)) := do
  let n := m + 2
  let mut s := seed
  let mut sols : Array (Array Float) := #[]
  for t in [0:tries] do
    let (v0, s') := (show Rng (Array Float) from do
        let mut u : Array Float := #[]
        for _ in [0:n - 1] do
          let a ← unifIn (-0.7) 0.7
          let b ← unifIn 0.0 6.283185307179586
          let c ← unifIn (-2.0) 1.0
          u := u ++ #[a, b, c]
        for _ in [0:g] do
          let x ← unifIn (-2.0) 2.0
          let y ← unifIn (-2.0) 2.0
          u := u ++ #[x, y]
        return u).run s
    s := s'
    let T := Array.replicate (5 * g) 0.0
    let (v, f) := lmG m g v0 T 400
    if f < 1e-26 && gadOK m g v then
      sols := sols.push v
      let nf := nFree m
      let c := cfgOfP m (fullP m (v.extract 0 nf))
      IO.println (s!"GAD m={m} g={g} try={t} resid={f4 (Float.sqrt f)} " ++
          s!"Q/max|q|={f4 c.normalize.Q} " ++
          s!"pts={(List.range g).map fun j => (f4 v[nf+2*j]!, f4 v[nf+2*j+1]!)}")
      IO.println s!"  {c.line}"
      IO.println s!"  V {(v.toList.map hexOf)}"
      (← IO.getStdout).flush
  return sols

/-- scaled unfoldings of a g-point degenerate configuration: grad targets eps^2, Hessian targets
eps -/
def unfoldG (m g : Nat) (v0 : Array Float) (seed : UInt64) (K S : Nat) (elo ehi : Float)
    (label : String) : IO (Nat × Cfg) := do
  let nf := nFree m
  let mut s := seed
  let mut best := 0
  let mut bestC : Cfg := default
  let mut hist : Array Nat := Array.replicate 40 0
  let mut nfail := 0
  for kk in [0:K] do
    let (pr, s') := (show Rng (Array Float × Float × Float × Array Float) from do
        let eps ← logU elo ehi
        let hl ← logU (-7.0) (-4.0)
        let mut T : Array Float := #[]
        for _ in [0:g] do
          for k in [0:5] do
            let x ← gauss
            T := T.push (x * (if k < 2 then eps * eps else eps))
        let mut zs : Array Float := #[]
        for _ in [0:m+2] do
          let z ← gauss
          zs := zs.push (hl * z)
        return (T, eps, hl, zs)).run s
    s := s'
    let (T, eps, hl, zs) := pr
    let (v, f) := lmG m g v0 T 40 1e-6
    if f > 1e-24 then
      nfail := nfail + 1
      continue
    let c1 := cfgOfP m (fullP m (v.extract 0 nf))
    let mut c := c1
    for i in [0:c1.n] do c := { c with pz := c.pz.set! i zs[i]! }
    -- extra starts around the points
    let (ex, s2) := (show Rng (Array (Float × Float × Float)) from do
        let mut ex : Array (Float × Float × Float) := #[]
        for j in [0:g] do
          let x := v[nf + 2*j]!
          let y := v[nf + 2*j + 1]!
          let mut dmin := 1e300
          for i in [0:c.n] do dmin := min dmin (Float.sqrt ((x - c.px[i]!)^2 + (y - c.py[i]!)^2))
          for _ in [0:S / 2] do
            let (a, b, e) ← unitVec
            let r ← logU (-3.0) (-0.3)
            let zf ← logU (-3.0) 0.0
            ex := ex.push (x + r * dmin * a, y + r * dmin * b, r * dmin * e * zf)
        return ex).run s
    s := s2
    let cn := c.normalize
    let cen := census cn S (mix64 (s + 9)) ex
    if !cen.degOK then continue
    let k := counts cen.eqs
    if k.minEr < 1e-7 then continue
    hist := hist.modify (min k.crests 39) (· + 1)
    if k.crests > best then
      best := k.crests
      bestC := cn
      IO.println (s!"  UNFG {label} k={kk} eps={f4 eps} h={f4 hl} crests={k.crests} " ++
          s!"strict={k.strict} eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} heavy={k.heavy} " ++
          s!"minEr={f4 k.minEr} Q={f4 cn.Q}")
      IO.println s!"  {cn.line}"
      (← IO.getStdout).flush
  IO.println (s!"UNFOLDG {label} best={best} lmfail={nfail} " ++
      s!"hist={(List.range 40).map (fun i => (i, hist[i]!)) |>.filter (·.2 > 0)}")
  return (best, bestC)

end Max.Hypotheses.PolyMax.Scratch.Census.Random.FlatCensus

open Max.Hypotheses.PolyMax.Scratch.Census.Random.FlatCensus in
def main (args : List String) : IO Unit := do
  match args with
  | ["check"] =>
    fullReport recordM2 20000 1 "sixth-session record m=2 (k=11663)"
  | ["rand", m, mode, seed, K, S, pf] =>
    runRand m.toNat! mode.toNat! seed.toNat!.toUInt64 K.toNat! S.toNat! pf.toNat!
  | ["climb", file, idx, seed, steps, S] =>
    let cs ← readCfgs file
    let _ ← runClimb cs[idx.toNat!]! seed.toNat!.toUInt64 steps.toNat! S.toNat! s!"{file}#{idx}"
  | ["report", file, S] =>
    let cs ← readCfgs file
    let mut i := 0
    for c in cs do
      fullReport c S.toNat! (77 + i.toUInt64) s!"{file}#{i}"
      i := i + 1
  | ["chain", file, idx, steps, S, dfac] =>
    let cs ← readCfgs file
    runChain cs[idx.toNat!]! steps.toNat! S.toNat! (parseDec dfac)
  | ["scaleh", file, idx, f, S] =>
    let cs ← readCfgs file
    let c := flatten cs[idx.toNat!]! (parseDec f)
    fullReport c S.toNat! 5 s!"heights x {f4 (parseDec f)}"
  | ["degen", m, d, seed, tries, K, S] =>
    let sols ← findDegen m.toNat! d.toNat! seed.toNat!.toUInt64 tries.toNat!
    let mut i := 0
    for c in sols do
      let _ ← unfold c (mix64 (i.toUInt64 + 1)) K.toNat! S.toNat! (-4.0) (-1.0) (-7.0) (-3.0)
        s!"sol{i}"
      i := i + 1
  | ["unfold", file, idx, seed, K, S, dlo, dhi, hlo, hhi] =>
    let cs ← readCfgs file
    let _ ← unfold cs[idx.toNat!]! seed.toNat!.toUInt64 K.toNat! S.toNat! (parseDec dlo)
      (parseDec dhi) (parseDec hlo) (parseDec hhi) s!"{file}#{idx}"
  | ["gadget", m, d, seed, tries, K, S] =>
    let sols ← findDegen m.toNat! d.toNat! seed.toNat!.toUInt64 tries.toNat!
    let mut i := 0
    for c in sols do
      let _ ← gadget c (mix64 (i.toUInt64 + 1)) K.toNat! S.toNat! s!"sol{i}"
      i := i + 1
  | ["unfolds", file, d, seed, K, S, elo, ehi] =>
    let cs ← readCfgs file
    let mut i := 0
    for c in cs do
      let _ ← unfoldS c d.toNat! (seed.toNat!.toUInt64 + i.toUInt64) K.toNat! S.toNat!
        (parseDec elo) (parseDec ehi) s!"{file}#{i}"
      i := i + 1
  | ["gad", m, g, seed, tries, K, S, elo, ehi] =>
    let sols ← findGad m.toNat! g.toNat! seed.toNat!.toUInt64 tries.toNat!
    let mut i := 0
    for v in sols do
      let _ ← unfoldG m.toNat! g.toNat! v (mix64 (i.toUInt64 + 7)) K.toNat! S.toNat!
        (parseDec elo) (parseDec ehi) s!"sol{i}"
      i := i + 1
  | ["add", file, idx, seed, K, S] =>
    let cs ← readCfgs file
    runAdd cs[idx.toNat!]! seed.toNat!.toUInt64 K.toNat! S.toNat! s!"{file}#{idx}"
  | _ => IO.println "usage"
