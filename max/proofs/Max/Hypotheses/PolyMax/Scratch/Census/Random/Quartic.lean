/-! # In-plane quartic part at the quartic degenerate points, and their unfoldings
(Lean `Float`, evidence only)

A coplanar configuration of two negative charges (sites 0, 1) and m positive ones with a quartic
degenerate point at the origin (all in-plane derivatives of V of orders 1 to 3 vanish there) has
an in-plane quartic part h4. For every configuration of FILE this program prints
`Q4 label gmin gmax localMinima`: the minimum and maximum over 720 directions φ of
g(φ) = -h4(cos φ, sin φ) = -Σ q_i R_i⁻⁵ (9/64 + (5/16) cos 2ψ + (35/64) cos 4ψ), ψ = φ - θ_i,
and the number of its local minima. If gmin > 0 (h4 negative definite) it then tries K unfoldings
with an isotropic positive quadratic part (Levenberg-Marquardt on the moment equations, random
heights) and a census of each with S starts, printing every new best crest count (`Q4U`) and
`Q4END label best`.

Arguments: `FILE seed K S`. FILE has lines `CFG N h_1 ... h_4N`: N sites, each x y z q as
IEEE-754 hex (16 digits), the degenerate point at the origin.

Claim it backs (see `README.md` in this directory): in section E of `reports/Random.txt`, the 43
non-collinear quartic points of m = 3 (`records/d4m3.txt`) all have an in-plane quartic part of
both signs (gmin < 0 < gmax), so the unfolding with four maxima is not available; part of the
evidence for F2. Run with K = 0, only the `Q4` lines are printed.

Written in the fifteenth session as `Q4.lean`, compiled with the census library of
`FlatCensus.lean`; the parts it uses (`Lib.lean`, `readCfgs` of `MainLib.lean`, the moment
equations and `lmT` of `Degen.lean`) are inlined here. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/q4.c Max/Hypotheses/PolyMax/Scratch/Census/Random/Quartic.lean` and
`leanc -O2 $TMPDIR/q4.c -o $TMPDIR/q4` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Random.Quartic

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

/-! ## reading records (from `MainLib.lean`) -/
def readCfgs (path : String) : IO (Array Cfg) := do
  let txt ← IO.FS.readFile path
  let ls := (txt.splitOn "\n").filter (fun l => (l.trimAsciiStart.toString.startsWith "CFG"))
  return ls.toArray.map (fun l => parseCfg l.trimAsciiStart.toString)

/-! ## moment equations of a degenerate point (from `Degen.lean`) -/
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

/-! ## the quartic part and its unfoldings -/

/-- in-plane quartic part g(phi) = -h4(cos phi, sin phi) of a degenerate point at the origin -/
def gAng (c : Cfg) (ph : Float) : Float := Id.run do
  let mut s := 0.0
  for i in [0:c.n] do
    let R := Float.sqrt (c.px[i]!^2 + c.py[i]!^2)
    let th := Float.atan2 c.py[i]! c.px[i]!
    let psi := ph - th
    let p4 := 9.0/64.0 + (5.0/16.0) * Float.cos (2.0 * psi) + (35.0/64.0) * Float.cos (4.0 * psi)
    s := s + c.q[i]! / (R*R*R*R*R) * p4
  return 0.0 - s

def gInfo (c : Cfg) : Float × Float × Nat := Id.run do
  let n := 720
  let vals := (List.range n).toArray.map fun k => gAng c (6.283185307179586 * k.toFloat / n.toFloat)
  let mn := vals.foldl min 1e300
  let mx := vals.foldl max (-1e300)
  let mut nmin := 0
  for k in [0:n] do
    let a := vals[(k + n - 1) % n]!
    let b := vals[k]!
    let d := vals[(k + 1) % n]!
    if b < a && b < d then nmin := nmin + 1
  return (mn, mx, nmin)

def q4test (c0 : Cfg) (seed : UInt64) (K S : Nat) (label : String) : IO Unit := do
  let (mn, mx, nmin) := gInfo c0
  IO.println s!"Q4 {label} gmin={f4 mn} gmax={f4 mx} localMinima={nmin}"
  (← IO.getStdout).flush
  if mn <= 0.0 then return
  let u0 := uOfCfg c0
  let m := c0.m
  let mut s := seed
  let mut best := 0
  for kk in [0:K] do
    let (pr, s') := (show Rng (Float × Float × Float × Array Float) from do
        let dl ← logU (-6.0) (-2.0)
        let hl ← logU (-7.0) (-4.0)
        let nz ← logU (-3.0) 0.0
        let mut T : Array Float := #[]
        for k in [0:9] do
          let g ← gauss
          -- isotropic positive quadratic part, small noise elsewhere
          T := T.push (if k == 2 then dl else
            nz * dl * g * (if k < 2 then dl else if k < 5 then 1.0 else Float.sqrt dl))
        return (dl, hl, nz, T)).run s
    s := s'
    let (dl, hl, nz, T) := pr
    let (u, f) := lmT m 4 u0 T 80
    if f > 1e-26 then continue
    let c1 := cfgOfP m (fullP m u)
    let (c, s2) := (show Rng Cfg from do
        let mut c := c1
        for i in [0:c1.n] do
          let z ← gauss
          c := { c with pz := c.pz.set! i (hl * z) }
        return c).run s
    s := s2
    let mut r0 := 1e300
    for i in [0:c.n] do r0 := min r0 (Float.sqrt (c.px[i]!^2 + c.py[i]!^2))
    let (ex, s3) := (show Rng (Array (Float × Float × Float)) from do
        let mut ex : Array (Float × Float × Float) := #[]
        for _ in [0:S] do
          let (a, b, e) ← unitVec
          let r ← logU (-4.0) (-0.5)
          let zf ← logU (-4.0) 0.0
          ex := ex.push (r * r0 * a, r * r0 * b, r * r0 * e * zf)
        return ex).run s
    s := s3
    let cn := c.normalize
    let cen := census cn S (mix64 (s + 9)) ex
    let k := counts cen.eqs
    if cen.degOK && k.minEr > 1e-7 && k.crests > best then
      best := k.crests
      IO.println (s!"  Q4U {label} k={kk} delta={f4 dl} noise={f4 nz} crests={k.crests} " ++
          s!"strict={k.strict} eqs={cen.eqs.size} n1={k.n1} n2={k.n2} h={k.h} heavy={k.heavy} " ++
          s!"minEr={f4 k.minEr} Q={f4 cn.Q}")
      IO.println s!"  {cn.line}"
      (← IO.getStdout).flush
  IO.println s!"Q4END {label} best={best}"

end Max.Hypotheses.PolyMax.Scratch.Census.Random.Quartic

open Max.Hypotheses.PolyMax.Scratch.Census.Random.Quartic in
def main (args : List String) : IO Unit := do
  match args with
  | [file, seed, K, S] =>
    let cs ← readCfgs file
    let mut i := 0
    for c in cs do
      q4test c (seed.toNat!.toUInt64 + i.toUInt64) K.toNat! S.toNat! s!"{file}#{i}"
      i := i + 1
  | _ => IO.println "usage"
