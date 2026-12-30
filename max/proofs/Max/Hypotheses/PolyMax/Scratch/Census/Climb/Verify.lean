/-! # Independent recheck of the climb records (Lean `Float`, evidence only)

`v FILE NBOX NSHELL SEED [MODE] [LINE]` reads the `CFG` lines of FILE (label after `#`) and, for
each (or only the one numbered LINE, from 0), runs its own census of the equilibria of
V = Σ q_i / |x - p_i|: NBOX box starts at three scales, NSHELL starts per site on log-radius
shells (10⁻⁹ L to 2 L), NSHELL/4 starts per pair of sites along their segment, then reseeding
with 60 starts around every equilibrium found until nothing new appears (splitmix64 RNG; Newton
by Cramer, step capped at 0.3 of the distance to the nearest site, accepted after three iterates
with |grad| ≤ 10⁻¹⁴ Σ|q|/r²; merging at 10⁻⁷ of that distance). It prints the counts by index
and class (light W/Σ|w| < -10⁻⁹, W0, heavy), the crest u-points, the degree check, the smallest
eigenvalue ratio, the largest Kantorovich number and the smallest separation, the coplanar
identity for coplanar sites, and every equilibrium. MODE: `plain` (default) also runs a 4-D
census off R³ (6000 starts) and the Morse check for sites off a plane; `no4` skips it; `rot`
first applies a random rotation, a shift, a scaling by 1.7 and charges × 3; `force4` runs the
4-D census also for coplanar sites (validation of the 4-D solver).

This is the verifier's program `V.lean` of the climb inquiry, written independently of the
agent's code: only the `CFG` lines were shared.

Backs the verifier's checks K1 (all 13 records reproduce with seeds 11, 23, 47 and rotated),
K2 (the 4-D solver finds the circle of the off-plane W = 0 crest pair) and K3 (nondegeneracy
and separation). See `README.md` in this directory.

Written in the fifteenth session. Compile from `proofs/` to a binary under `$TMPDIR`, never in
the tree:
`lake env lean -c $TMPDIR/v.c Max/Hypotheses/PolyMax/Scratch/Census/Climb/Verify.lean` and
`leanc -O2 $TMPDIR/v.c -o $TMPDIR/v` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Climb.Verify

-- Independent verifier census (Lean 4 Float).  Usage: ./v FILE NBOX NSHELL SEED [rot]
-- FILE: lines "CFG x y z q ... # name".  One census per line.

-- ---------- RNG (splitmix64) ----------
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z, ⟨s⟩)

def Rng.unif (g : Rng) : Float × Rng :=
  let (z, g) := g.next
  ((z >>> 11).toFloat / 9007199254740992.0, g)

def Rng.gauss (g : Rng) : Float × Rng :=
  let (a, g) := g.unif
  let (b, g) := g.unif
  let a := if a < 1e-300 then 1e-300 else a
  (Float.sqrt (-2.0 * Float.log a) * Float.cos (6.283185307179586 * b), g)

instance : HPow Float Nat Float := ⟨fun x k => Id.run do
  let mut r := 1.0
  for _ in [0:k] do r := r * x
  return r⟩

-- ---------- parsing ----------
def pf (s : String) : Float := Id.run do
  let mut neg := false
  let mut m : Nat := 0
  let mut fd : Int := 0
  let mut seenDot := false
  let mut inExp := false
  let mut eneg := false
  let mut e : Int := 0
  let mut first := true
  for c in s.toList do
    if inExp then
      if c == '-' then eneg := true
      else if c == '+' then pure ()
      else if c.isDigit then e := e * 10 + ((c.toNat - '0'.toNat : Nat) : Int)
    else
      if c == '-' && first then neg := true
      else if c == '+' && first then pure ()
      else if c == '.' then seenDot := true
      else if c == 'e' || c == 'E' then inExp := true
      else if c.isDigit then
        m := m * 10 + (c.toNat - '0'.toNat)
        if seenDot then fd := fd + 1
    first := false
  let E : Int := (if eneg then -e else e) - fd
  let v := if E < 0 then Float.ofScientific m true E.natAbs else Float.ofScientific m false E.natAbs
  return (if neg then -v else v)

structure Cfg where
  x : Array Float
  y : Array Float
  z : Array Float
  q : Array Float
  name : String
deriving Inhabited

def parseLine (s : String) : Option Cfg := Id.run do
  if !s.startsWith "CFG" then return none
  let parts := s.splitOn "#"
  let body := parts.headD ""
  let name := (parts.drop 1).foldl (· ++ ·) ""
  let ws := ((body.splitOn " ").filter (fun w => w != "" && w != "CFG")).toArray
  let vs := ws.map pf
  let n := vs.size / 4
  let mut c : Cfg := ⟨#[], #[], #[], #[], name⟩
  for i in [0:n] do
    c := { c with x := c.x.push vs[4*i]!, y := c.y.push vs[4*i+1]!, z := c.z.push vs[4*i+2]!,
                  q := c.q.push vs[4*i+3]! }
  return some c

-- ---------- 3-vectors and 3x3 ----------
structure Jet where
  V : Float
  gx : Float
  gy : Float
  gz : Float
  hxx : Float
  hxy : Float
  hxz : Float
  hyy : Float
  hyz : Float
  hzz : Float
  W : Float
  Wabs : Float
  gscale : Float
  dmin : Float

def jet (c : Cfg) (x y z : Float) : Jet := Id.run do
  let mut V := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut gz := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hxz := 0.0
  let mut hyy := 0.0
  let mut hyz := 0.0
  let mut hzz := 0.0
  let mut W := 0.0
  let mut Wa := 0.0
  let mut gs := 0.0
  let mut dmin := 1e300
  for i in [0:c.q.size] do
    let q := c.q[i]!
    let dx := x - c.x[i]!
    let dy := y - c.y[i]!
    let dz := z - c.z[i]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    if r < dmin then dmin := r
    let r3 := r2 * r
    let r5 := r3 * r2
    let w := q / r3
    V := V + q / r
    gx := gx - w * dx
    gy := gy - w * dy
    gz := gz - w * dz
    let t := 3.0 * q / r5
    hxx := hxx + t*dx*dx - w
    hyy := hyy + t*dy*dy - w
    hzz := hzz + t*dz*dz - w
    hxy := hxy + t*dx*dy
    hxz := hxz + t*dx*dz
    hyz := hyz + t*dy*dz
    W := W + w
    Wa := Wa + Float.abs w
    gs := gs + Float.abs q / r2
  return ⟨V, gx, gy, gz, hxx, hxy, hxz, hyy, hyz, hzz, W, Wa, gs, dmin⟩

-- solve symmetric 3x3 H d = b by Cramer
def solve3 (a b c d e f : Float) (r1 r2 r3 : Float) : Option (Float × Float × Float) :=
  -- matrix [[a,b,c],[b,d,e],[c,e,f]]
  let det := a*(d*f - e*e) - b*(b*f - e*c) + c*(b*e - d*c)
  let sc := Float.abs a + Float.abs b + Float.abs c + Float.abs d + Float.abs e + Float.abs f
  if Float.abs det < 1e-300 || Float.abs det < 1e-30 * sc*sc*sc then none else
  let x1 := (r1*(d*f - e*e) - b*(r2*f - e*r3) + c*(r2*e - d*r3)) / det
  let x2 := (a*(r2*f - e*r3) - r1*(b*f - e*c) + c*(b*r3 - r2*c)) / det
  let x3 := (a*(d*r3 - r2*e) - b*(b*r3 - r2*c) + r1*(b*e - d*c)) / det
  some (x1, x2, x3)

-- Jacobi eigenvalues of symmetric n x n (row-major array)
def jacobiEig (n : Nat) (A0 : Array Float) : Array Float := Id.run do
  let mut A := A0
  for _ in [0:100] do
    let mut off := 0.0
    let mut tot := 0.0
    for i in [0:n] do
      for j in [0:n] do
        tot := tot + A[i*n+j]! * A[i*n+j]!
        if i != j then off := off + A[i*n+j]! * A[i*n+j]!
    if off <= 1e-34 * tot then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := A[p*n+q]!
        if apq != 0.0 then
          let app := A[p*n+p]!
          let aqq := A[q*n+q]!
          let th := (aqq - app) / (2.0 * apq)
          let t := (if th >= 0.0 then 1.0 else -1.0) / (Float.abs th + Float.sqrt (th*th + 1.0))
          let cs := 1.0 / Float.sqrt (t*t + 1.0)
          let sn := t * cs
          -- rotate rows/cols p,q
          for k in [0:n] do
            let akp := A[k*n+p]!
            let akq := A[k*n+q]!
            A := A.set! (k*n+p) (cs*akp - sn*akq)
            A := A.set! (k*n+q) (sn*akp + cs*akq)
          for k in [0:n] do
            let apk := A[p*n+k]!
            let aqk := A[q*n+k]!
            A := A.set! (p*n+k) (cs*apk - sn*aqk)
            A := A.set! (q*n+k) (sn*apk + cs*aqk)
  let mut ev : Array Float := #[]
  for i in [0:n] do ev := ev.push A[i*n+i]!
  return ev.qsort (· < ·)

-- ---------- Newton ----------
-- returns some (x,y,z,residualRel) if converged
def newton (c : Cfg) (x0 y0 z0 : Float) (maxIt : Nat) : Option (Float × Float × Float) :=
    Id.run do
  let mut x := x0
  let mut y := y0
  let mut z := z0
  let mut conv := 0
  for _ in [0:maxIt] do
    let J := jet c x y z
    let gn := Float.sqrt (J.gx*J.gx + J.gy*J.gy + J.gz*J.gz)
    if gn <= 1e-14 * J.gscale then
      conv := conv + 1
      if conv >= 3 then return some (x, y, z)
    match solve3 J.hxx J.hxy J.hxz J.hyy J.hyz J.hzz (-J.gx) (-J.gy) (-J.gz) with
    | none => return none
    | some (dx, dy, dz) =>
      let st := Float.sqrt (dx*dx + dy*dy + dz*dz)
      let cap := 0.3 * J.dmin
      let f := if st > cap then cap / st else 1.0
      x := x + f*dx
      y := y + f*dy
      z := z + f*dz
      if x.isNaN || y.isNaN || z.isNaN then return none
      if x*x + y*y + z*z > 1e8 then return none
  return none

structure Pt where
  x : Float
  y : Float
  z : Float
  hits : Nat
deriving Inhabited

def addEq (es : Array Pt) (x y z : Float) (dmin : Float) : Array Pt × Bool := Id.run do
  for i in [0:es.size] do
    let e := es[i]!
    let d := Float.sqrt ((e.x-x)*(e.x-x) + (e.y-y)*(e.y-y) + (e.z-z)*(e.z-z))
    if d <= 1e-7 * dmin + 1e-15 then
      return (es.set! i { e with hits := e.hits + 1 }, false)
  return (es.push ⟨x, y, z, 1⟩, true)

-- 3D starts and census
def census (c : Cfg) (nbox nshell : Nat) (seed : UInt64) : Array Pt := Id.run do
  let n := c.q.size
  let mut g : Rng := ⟨seed⟩
  let mut es : Array Pt := #[]
  -- bounding box
  let mut lo := #[1e300, 1e300, 1e300]
  let mut hi := #[-1e300, -1e300, -1e300]
  for i in [0:n] do
    let p := #[c.x[i]!, c.y[i]!, c.z[i]!]
    for k in [0:3] do
      if p[k]! < lo[k]! then lo := lo.set! k p[k]!
      if p[k]! > hi[k]! then hi := hi.set! k p[k]!
  let mut L := 0.0
  for k in [0:3] do
    if hi[k]! - lo[k]! > L then L := hi[k]! - lo[k]!
  let mut starts : Array (Float × Float × Float) := #[]
  -- (A) box starts at three scales; z drawn with log-scale flattening half the time
  for k in [0:nbox] do
    let (a, g1) := g.unif
    let (b, g2) := g1.unif
    let (cc, g3) := g2.unif
    let (sgn, g4) := g3.unif
    let (lz, g5) := g4.unif
    g := g5
    let sc := if k % 3 == 0 then 0.75 else if k % 3 == 1 then 2.0 else 6.0
    let cx := (lo[0]! + hi[0]!) / 2.0
    let cy := (lo[1]! + hi[1]!) / 2.0
    let cz := (lo[2]! + hi[2]!) / 2.0
    let zz := if k % 2 == 0 then (2.0*cc - 1.0) * sc * L
              else (if sgn < 0.5 then -1.0 else 1.0) * L * Float.exp (-20.0 * lz)
    starts := starts.push (cx + (2.0*a - 1.0) * sc * L, cy + (2.0*b - 1.0) * sc * L, cz + zz)
  -- (B) shells around each site, radius log-uniform in [1e-9 L, 2 L]
  for i in [0:n] do
    for k in [0:nshell] do
      let (u1, g1) := g.gauss
      let (u2, g2) := g1.gauss
      let (u3, g3) := g2.gauss
      let (lr, g4) := g3.unif
      let (fl, g5) := g4.unif
      g := g5
      let nn := Float.sqrt (u1*u1 + u2*u2 + u3*u3) + 1e-300
      let r := L * Float.exp (Float.log 1e-9 * (1.0 - lr) + Float.log 2.0 * lr)
      let zf := if k % 2 == 0 then 1.0 else Float.exp (-12.0 * fl)
      starts := starts.push (c.x[i]! + r*u1/nn, c.y[i]! + r*u2/nn, c.z[i]! + r*zf*u3/nn)
  -- (C) along segments between sites, small offsets
  for i in [0:n] do
    for j in [i+1:n] do
      for _ in [0:nshell/4] do
        let (t, g1) := g.unif
        let (u1, g2) := g1.gauss
        let (u2, g3) := g2.gauss
        let (u3, g4) := g3.gauss
        let (lr, g5) := g4.unif
        g := g5
        let dd := Float.sqrt ((c.x[i]!-c.x[j]!)^2 + (c.y[i]!-c.y[j]!)^2 + (c.z[i]!-c.z[j]!)^2)
        let r := dd * Float.exp (-12.0 * lr)
        starts := starts.push (c.x[i]! + t*(c.x[j]!-c.x[i]!) + r*u1,
                               c.y[i]! + t*(c.y[j]!-c.y[i]!) + r*u2,
                               c.z[i]! + t*(c.z[j]!-c.z[i]!) + r*u3)
  for (sx, sy, sz) in starts do
    match newton c sx sy sz 150 with
    | none => pure ()
    | some (x, y, z) =>
      let J := jet c x y z
      if J.dmin > 1e-12 * L then
        es := (addEq es x y z J.dmin).1
  -- (D) re-seeding around every found equilibrium, repeated until nothing new
  let mut frontier := es
  for _round in [0:4] do
    let mut newOnes : Array Pt := #[]
    for e in frontier do
      let J := jet c e.x e.y e.z
      for k in [0:60] do
        let (u1, g1) := g.gauss
        let (u2, g2) := g1.gauss
        let (u3, g3) := g2.gauss
        let (lr, g4) := g3.unif
        g := g4
        let r := J.dmin * Float.exp (-9.0 * lr) * (if k % 2 == 0 then 1.0 else 3.0)
        match newton c (e.x + r*u1) (e.y + r*u2) (e.z + r*u3) 150 with
        | none => pure ()
        | some (x, y, z) =>
          let J2 := jet c x y z
          if J2.dmin > 1e-12 * L then
            let (es2, isNew) := addEq es x y z J2.dmin
            es := es2
            if isNew then newOnes := newOnes.push ⟨x, y, z, 1⟩
    frontier := newOnes
    if newOnes.size == 0 then break
  return es

-- ---------- 4-D census off R^3: unknowns x,y,z,s=t^2>0 ----------
def f4 (c : Cfg) (x y z s : Float) : Array Float × Array Float := Id.run do
  -- F = (dV4/dx, dV4/dy, dV4/dz, W4) and Jacobian 4x4 row-major
  let mut F := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
  let mut Jm := Array.replicate 16 0.0
  for i in [0:c.q.size] do
    let q := c.q[i]!
    let d := #[x - c.x[i]!, y - c.y[i]!, z - c.z[i]!]
    let R2 := d[0]!*d[0]! + d[1]!*d[1]! + d[2]!*d[2]! + s
    let R := Float.sqrt R2
    let R3 := R2*R
    let R5 := R3*R2
    for a in [0:3] do
      F := F.set! a (F[a]! - q*d[a]!/R3)
      for b in [0:3] do
        let v := 3.0*q*d[a]!*d[b]!/R5 - (if a == b then q/R3 else 0.0)
        Jm := Jm.set! (a*4+b) (Jm[a*4+b]! + v)
      Jm := Jm.set! (a*4+3) (Jm[a*4+3]! + 1.5*q*d[a]!/R5)
      Jm := Jm.set! (3*4+a) (Jm[3*4+a]! - 3.0*q*d[a]!/R5)
    F := F.set! 3 (F[3]! + q/R3)
    F := F.set! 4 (F[4]! + Float.abs q/R2)
    F := F.set! 5 (F[5]! + Float.abs q/R3)
    Jm := Jm.set! 15 (Jm[15]! - 1.5*q/R5)
  return (F, Jm)

def gauss4 (A0 : Array Float) (b0 : Array Float) : Option (Array Float) := Id.run do
  let mut A := A0
  let mut b := b0
  for col in [0:4] do
    let mut piv := col
    for r in [col+1:4] do
      if Float.abs A[r*4+col]! > Float.abs A[piv*4+col]! then piv := r
    if Float.abs A[piv*4+col]! < 1e-300 then return none
    if piv != col then
      for k in [0:4] do
        let t := A[col*4+k]!
        A := A.set! (col*4+k) A[piv*4+k]!
        A := A.set! (piv*4+k) t
      let t := b[col]!
      b := b.set! col b[piv]!
      b := b.set! piv t
    for r in [col+1:4] do
      let f := A[r*4+col]! / A[col*4+col]!
      for k in [col:4] do
        A := A.set! (r*4+k) (A[r*4+k]! - f*A[col*4+k]!)
      b := b.set! r (b[r]! - f*b[col]!)
  let mut xs := Array.replicate 4 0.0
  for ii in [0:4] do
    let i := 3 - ii
    let mut s := b[i]!
    for k in [i+1:4] do s := s - A[i*4+k]!*xs[k]!
    xs := xs.set! i (s / A[i*4+i]!)
  return some xs

def newton4 (c : Cfg) (x0 y0 z0 s0 : Float) : Option (Array Float) := Id.run do
  let mut v := #[x0, y0, z0, s0]
  let mut conv := 0
  for _ in [0:200] do
    let (F, Jm) := f4 c v[0]! v[1]! v[2]! v[3]!
    let J := jet c v[0]! v[1]! v[2]!
    let fn := Float.sqrt (F[0]!^2 + F[1]!^2 + F[2]!^2)
    let wscale := F[5]!
    if fn <= 1e-13 * F[4]! && Float.abs F[3]! <= 1e-12 * wscale then
      conv := conv + 1
      if conv >= 3 then return some v
    match gauss4 Jm #[-F[0]!, -F[1]!, -F[2]!, -F[3]!] with
    | none => return none
    | some d =>
      let st := Float.sqrt (d[0]!^2 + d[1]!^2 + d[2]!^2)
      let R := Float.sqrt (J.dmin*J.dmin + v[3]!)
      let cap := 0.3 * R
      let mut f := if st > cap then cap / st else 1.0
      -- keep s positive
      let s := v[3]!
      if s + f*d[3]! <= 0.1 * s then f := min f (0.9 * s / Float.abs d[3]!)
      v := #[v[0]! + f*d[0]!, v[1]! + f*d[1]!, v[2]! + f*d[2]!, s + f*d[3]!]
      if v[0]!.isNaN || v[3]!.isNaN then return none
      if v[0]!^2 + v[1]!^2 + v[2]!^2 + v[3]! > 1e4 then return none
      if v[3]! < 1e-40 then return none
  return none

def hess4Index (c : Cfg) (x y z s : Float) : Nat × Array Float := Id.run do
  let t := Float.sqrt s
  let mut H := Array.replicate 16 0.0
  for i in [0:c.q.size] do
    let q := c.q[i]!
    let d := #[x - c.x[i]!, y - c.y[i]!, z - c.z[i]!, t]
    let R2 := d[0]!*d[0]! + d[1]!*d[1]! + d[2]!*d[2]! + s
    let R := Float.sqrt R2
    let R3 := R2*R
    let R5 := R3*R2
    for a in [0:4] do
      for b in [0:4] do
        let v := 3.0*q*d[a]!*d[b]!/R5 - (if a == b then q/R3 else 0.0)
        H := H.set! (a*4+b) (H[a*4+b]! + v)
  let ev := jacobiEig 4 H
  let mut k := 0
  for e in ev do
    if e < 0.0 then k := k + 1
  return (k, ev)

def census4 (c : Cfg) (nst : Nat) (seed : UInt64) : Array (Array Float) := Id.run do
  let n := c.q.size
  let mut g : Rng := ⟨seed⟩
  let mut out : Array (Array Float) := #[]
  for k in [0:nst] do
    let (i0, g1) := g.unif
    let (u1, g2) := g1.gauss
    let (u2, g3) := g2.gauss
    let (u3, g4) := g3.gauss
    let (lr, g5) := g4.unif
    let (ls, g6) := g5.unif
    g := g6
    let i := (i0 * n.toFloat).toUInt64.toNat % n
    let r := Float.exp (Float.log 1e-6 * (1.0 - lr) + Float.log 3.0 * lr)
    let s := Float.exp (Float.log 1e-12 * (1.0 - ls) + Float.log 9.0 * ls)
    let zf := if k % 2 == 0 then 1.0 else 0.01
    match newton4 c (c.x[i]! + r*u1) (c.y[i]! + r*u2) (c.z[i]! + r*zf*u3) s with
    | none => pure ()
    | some v =>
      let mut dup := false
      for w in out do
        let dd := Float.sqrt ((w[0]!-v[0]!)^2 + (w[1]!-v[1]!)^2 + (w[2]!-v[2]!)^2
          + (Float.sqrt w[3]! - Float.sqrt v[3]!)^2)
        if dd < 1e-7 then dup := true
      if !dup then out := out.push v
  return out

-- ---------- reporting ----------
def fmt (x : Float) : String := Id.run do
  if x == 0.0 then return "0"
  if x.isNaN then return "NaN"
  let neg := x < 0.0
  let a := Float.abs x
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let p10 (k : Int) : Float :=
    if k >= 0 then Float.ofScientific 1 false k.toNat else Float.ofScientific 1 true k.natAbs
  let mut m := a / p10 e
  if m >= 10.0 then
    m := m / 10.0
    e := e + 1
  if m < 1.0 then
    m := m * 10.0
    e := e - 1
  let mut N := (Float.round (m * 1e14)).toUInt64.toNat
  if N >= 1000000000000000 then
    N := N / 10
    e := e + 1
  let ds := toString N
  let s := (ds.take 1).toString ++ "." ++ (ds.drop 1).toString ++ "e" ++ toString e
  return (if neg then "-" ++ s else s)

def sgnQ (Q : Float) : Int := if Q > 0.0 then 1 else if Q < 0.0 then -1 else 0

def analyse (c : Cfg) (nbox nshell : Nat) (seed : UInt64) (verbose : Bool) (do4 : Bool)
    (forced4 : Bool := false) : IO Unit := do
  let n := c.q.size
  let mut negs : Array Nat := #[]
  let mut Q := 0.0
  for i in [0:n] do
    Q := Q + c.q[i]!
    if c.q[i]! < 0.0 then negs := negs.push i
  let m := n - negs.size
  let ia := negs[0]!
  let ib := negs[1]!
  let mut planar := true
  for i in [0:n] do
    if c.z[i]! != c.z[0]! then planar := false
  IO.println (s!"==== {c.name} | n={n} m={m} Q={fmt Q} planar={planar} seed={seed} " ++
    s!"nbox={nbox} nshell={nshell}")
  let es := census c nbox nshell seed
  let mut idx := #[0, 0, 0, 0]
  let mut lightS1 := 0
  let mut lightS2 := 0
  let mut w01 := 0
  let mut w02 := 0
  let mut hv1 := 0
  let mut hv2 := 0
  let mut minRatio := 1.0
  let mut crestU : Array (Float × Float) := #[]
  let mut strictU : Array (Float × Float) := #[]
  let mut maxKant := 0.0
  let mut minSep := 1e300
  -- coplanar identity ingredients (per side z>0)
  let mut n12 := 0
  let mut n21 := 0
  let mut Mpl := 0
  let mut Spl := 0
  let mut lines : Array String := #[]
  for i in [0:es.size] do
    for j in [i+1:es.size] do
      let a := es[i]!
      let b := es[j]!
      let d := Float.sqrt ((a.x-b.x)^2 + (a.y-b.y)^2 + (a.z-b.z)^2)
      if d < minSep then minSep := d
  for e in es do
    let J := jet c e.x e.y e.z
    let ev := jacobiEig 3 #[J.hxx, J.hxy, J.hxz, J.hxy, J.hyy, J.hyz, J.hxz, J.hyz, J.hzz]
    let mut k := 0
    for v in ev do
      if v < 0.0 then k := k + 1
    idx := idx.set! k (idx[k]! + 1)
    let mx := max (Float.abs ev[0]!) (max (Float.abs ev[1]!) (Float.abs ev[2]!))
    let mn := min (Float.abs ev[0]!) (min (Float.abs ev[1]!) (Float.abs ev[2]!))
    let ratio := mn / mx
    if ratio < minRatio then minRatio := ratio
    -- Kantorovich-type constant: eta = |H^-1 g|, beta = 1/mn,
    -- Lip of Hessian on ball dmin/2 <= sum 24|q|/(d/2)^4
    let gn := Float.sqrt (J.gx*J.gx + J.gy*J.gy + J.gz*J.gz)
    let eta := gn / mn
    let mut Lip := 0.0
    for i in [0:n] do
      let d := Float.sqrt ((e.x-c.x[i]!)^2 + (e.y-c.y[i]!)^2 + (e.z-c.z[i]!)^2)
      Lip := Lip + 24.0 * Float.abs c.q[i]! / ((d/2.0)^4)
    let hK := eta * Lip / mn
    if hK > maxKant then maxKant := hK
    let Wrel := J.W / J.Wabs
    let ra := Float.sqrt ((e.x-c.x[ia]!)^2 + (e.y-c.y[ia]!)^2 + (e.z-c.z[ia]!)^2)
    let rb := Float.sqrt ((e.x-c.x[ib]!)^2 + (e.y-c.y[ib]!)^2 + (e.z-c.z[ib]!)^2)
    let u := (1.0/ra, 1.0/rb)
    let cls := if Wrel < -1e-9 then "light" else if Float.abs Wrel <= 1e-9 then "W0" else "heavy"
    if cls == "light" && k == 1 then lightS1 := lightS1 + 1
    if cls == "light" && k == 2 then lightS2 := lightS2 + 1
    if cls == "W0" && k == 1 then w01 := w01 + 1
    if cls == "W0" && k == 2 then w02 := w02 + 1
    if cls == "heavy" && k == 1 then hv1 := hv1 + 1
    if cls == "heavy" && k == 2 then hv2 := hv2 + 1
    let isCrest := k == 2 && (cls == "light" || cls == "W0")
    if isCrest then
      let mut dup := false
      for (a, b) in crestU do
        if Float.abs (a - u.1) <= 1e-7 * a && Float.abs (b - u.2) <= 1e-7 * b then dup := true
      if !dup then crestU := crestU.push u
      if cls == "light" then
        let mut dup2 := false
        for (a, b) in strictU do
          if Float.abs (a - u.1) <= 1e-7 * a && Float.abs (b - u.2) <= 1e-7 * b then dup2 := true
        if !dup2 then strictU := strictU.push u
    if planar then
      let zr := e.z - c.z[0]!
      let inpl := Float.abs zr <= 1e-9 * J.dmin
      if !inpl && zr > 0.0 then
        if k == 2 then n12 := n12 + 1
        if k == 1 then n21 := n21 + 1
      if inpl && cls == "light" then
        if k == 2 then Mpl := Mpl + 1
        if k == 1 then Spl := Spl + 1
    let tag := if isCrest then "CREST" else "eq   "
    lines := lines.push (s!"  {tag} idx={k} {cls} x=({fmt e.x}, {fmt e.y}, {fmt e.z}) " ++
      s!"W={fmt J.W} Wrel={fmt Wrel} eig=({fmt ev[0]!}, {fmt ev[1]!}, {fmt ev[2]!}) " ++
      s!"ratio={fmt ratio} V={fmt J.V} u=({fmt u.1}, {fmt u.2}) " ++
      s!"|g|rel={fmt (gn / J.gscale)} kant={fmt hK} dmin={fmt J.dmin} hits={e.hits}")
  let degL : Int := (idx[1]! : Int) - (idx[2]! : Int)
  let degR : Int := sgnQ Q - ((m : Int) - 2)
  IO.println (s!"equilibria={es.size} idx0={idx[0]!} idx1={idx[1]!} idx2={idx[2]!} " ++
    s!"idx3={idx[3]!} | light(1,2)=({lightS1},{lightS2}) W0(1,2)=({w01},{w02}) " ++
    s!"heavy(1,2)=({hv1},{hv2}) | crestU={crestU.size} strictU={strictU.size} | " ++
    s!"degree {degL} vs {degR}: {degL == degR} | minRatio={fmt minRatio} " ++
    s!"maxKantorovich={fmt maxKant} minSeparation={fmt minSep}")
  if planar then
    let lhs : Int := (n21 : Int) - (n12 : Int)
    let rhs : Int := 2 - (if Q < 0.0 then 1 else 0) + (Mpl : Int) - (Spl : Int)
    IO.println (s!"coplanar identity per side: n12={n12} n21={n21} M={Mpl} S={Spl}: " ++
      s!"{lhs} vs {rhs}: {lhs == rhs}")
  if verbose then
    for l in lines do IO.println l
  if do4 && (!planar || forced4) then
    let p4 := census4 c 6000 (seed + 777)
    let mut s4 : Int := 0
    for v in p4 do
      let (k4, ev4) := hess4Index c v[0]! v[1]! v[2]! v[3]!
      s4 := s4 + (if k4 % 2 == 0 then 1 else -1)
      IO.println (s!"  4D x=({fmt v[0]!}, {fmt v[1]!}, {fmt v[2]!}) t={fmt (Float.sqrt v[3]!)} " ++
        s!"idx4={k4} eig={ev4.map fmt}")
    let lhs : Int := (lightS2 : Int) - (lightS1 : Int) + s4
    let rhs : Int := -1 - (if Q > 0.0 then 1 else 0)
    IO.println (s!"4D off-R3 equilibria={p4.size} sum(-1)^idx4={s4} | " ++
      s!"Morse c-h+sum = {lightS2}-{lightS1}+{s4} = {lhs} vs -1-[Q>0] = {rhs}: {lhs == rhs}")

-- rigid motion + scaling of a configuration (robustness test)
def transform (c : Cfg) (seed : UInt64) : Cfg := Id.run do
  let g : Rng := ⟨seed⟩
  let (a, g1) := g.gauss
  let (b, g2) := g1.gauss
  let (cc, g3) := g2.gauss
  let (d, _) := g3.gauss
  let nn := Float.sqrt (a*a + b*b + cc*cc + d*d)
  let (w, x, y, z) := (a/nn, b/nn, cc/nn, d/nn)
  let R := #[1-2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w),
             2*(x*y+z*w), 1-2*(x*x+z*z), 2*(y*z-x*w),
             2*(x*z-y*w), 2*(y*z+x*w), 1-2*(x*x+y*y)]
  let sc := 1.7
  let sh := #[0.31, -0.27, 0.13]
  let mut out : Cfg := ⟨#[], #[], #[], #[], c.name ++ " [rotated+shifted+scaled]"⟩
  for i in [0:c.q.size] do
    let p := #[c.x[i]!, c.y[i]!, c.z[i]!]
    let mut v := #[0.0, 0.0, 0.0]
    for r in [0:3] do
      v := v.set! r (sc * (R[3*r]!*p[0]! + R[3*r+1]!*p[1]! + R[3*r+2]!*p[2]!) + sh[r]!)
    out := { out with x := out.x.push v[0]!, y := out.y.push v[1]!, z := out.z.push v[2]!,
                      q := out.q.push (c.q[i]! * 3.0) }
  return out

end Max.Hypotheses.PolyMax.Scratch.Census.Climb.Verify

open Max.Hypotheses.PolyMax.Scratch.Census.Climb.Verify in
def main (args : List String) : IO Unit := do
  let file := args[0]!
  let nbox := args[1]!.toNat!
  let nshell := args[2]!.toNat!
  let seed := args[3]!.toNat!.toUInt64
  let mode := args.getD 4 "plain"
  let only := (args.getD 5 "-1").toInt!
  let txt ← IO.FS.readFile file
  let mut li : Int := 0
  for l in txt.splitOn "\n" do
    match parseLine l with
    | none => pure ()
    | some c =>
      if only < 0 || only == li then
        if mode == "rot" then
          analyse (transform c (seed + 99)) nbox nshell seed true false
        else
          analyse c nbox nshell seed true (mode != "no4") (mode == "force4")
      li := li + 1
