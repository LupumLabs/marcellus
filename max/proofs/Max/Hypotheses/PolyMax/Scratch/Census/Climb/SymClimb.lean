/-! # Climb inside the mirror-symmetric family (Lean `Float`, evidence only)

`symclimb pattern seed steps S T zmode nInit` works in the family symmetric under x ↦ -x: the
negative charges -1 at (∓1, 0, 0), and positive charges given by `pattern`, a word in `c` (a
charge on the plane x = 0, parameters y, z, q) and `p` (a mirror pair at (±x, y, z), parameters
x, y, z, q); for example `cp` has m = 3 and `cpp` has m = 5. It starts from the best of nInit
random members, then climbs on the score crest u-count + surrogate bonus (as in `Climb.lean`) by
changing one parameter at a time, Metropolis at temperature T, returning to the best state after
300 steps without progress. `zmode` 0 keeps z = 0. A new record count is rechecked with 10S
starts and printed with its `CFG` line (`RECORD`); every 100 steps a status line is printed.
(The usage line of the original driver, kept below, mentions `[startfile line]`; the code does
not read them.)

This is the agent's `symclimb` binary of the climb inquiry (sources: the early `Lib.lean`,
`Ghost.lean`, `SymClimb.lean`); its library is the early one described in `Scan.lean`, except
that damped Newton takes at most 60 capped steps (as compiled for this binary).

Backs claim C8 (c): the best count in the symmetric family was 2. See `README.md` in this
directory.

Written in the fifteenth session. Compile from `proofs/` to a binary under `$TMPDIR`, never in
the tree:
`lake env lean -c $TMPDIR/symclimb.c Max/Hypotheses/PolyMax/Scratch/Census/Climb/SymClimb.lean`
and `leanc -O2 $TMPDIR/symclimb.c -o $TMPDIR/symclimb` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Climb.SymClimb

/-! Crest census library (Float).  Sites 0,1 negative, others positive. -/

@[inline] def sq (x : Float) : Float := x * x

structure Cfg where
  px : Array Float
  py : Array Float
  pz : Array Float
  q  : Array Float
deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.q.size
def Cfg.m (c : Cfg) : Nat := c.q.size - 2
def Cfg.Q (c : Cfg) : Float := c.q.foldl (· + ·) 0.0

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
  w : Float
  wabs : Float
  v : Float
  gs : Float
  dmin : Float
deriving Inhabited

def jet (c : Cfg) (x y z : Float) : Jet := Id.run do
  let mut gx := 0.0; let mut gy := 0.0; let mut gz := 0.0
  let mut hxx := 0.0; let mut hxy := 0.0; let mut hxz := 0.0
  let mut hyy := 0.0; let mut hyz := 0.0; let mut hzz := 0.0
  let mut w := 0.0; let mut wa := 0.0; let mut v := 0.0; let mut gs := 0.0
  let mut dm := 1e300
  for i in [0:c.n] do
    let dx := x - c.px[i]!; let dy := y - c.py[i]!; let dz := z - c.pz[i]!
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    let qi := c.q[i]!
    let i3 := 1.0 / (r2 * r)
    let i5 := i3 / r2
    v := v + qi / r
    gx := gx - qi * dx * i3; gy := gy - qi * dy * i3; gz := gz - qi * dz * i3
    let a := 3.0 * qi * i5
    hxx := hxx + a*dx*dx - qi*i3; hyy := hyy + a*dy*dy - qi*i3; hzz := hzz + a*dz*dz - qi*i3
    hxy := hxy + a*dx*dy; hxz := hxz + a*dx*dz; hyz := hyz + a*dy*dz
    w := w + qi * i3; wa := wa + Float.abs qi * i3
    gs := gs + Float.abs qi / r2
    if r < dm then dm := r
  return ⟨gx, gy, gz, hxx, hxy, hxz, hyy, hyz, hzz, w, wa, v, gs, dm⟩

def Jet.det (j : Jet) : Float :=
  j.hxx * (j.hyy * j.hzz - j.hyz * j.hyz) - j.hxy * (j.hxy * j.hzz - j.hyz * j.hxz)
    + j.hxz * (j.hxy * j.hyz - j.hyy * j.hxz)

/-- Newton step s solving H s = -g (Cramer, symmetric). -/
def Jet.step (j : Jet) : Option (Float × Float × Float) :=
  let d := j.det
  if d == 0.0 || d.isNaN then none else
  let c00 := j.hyy * j.hzz - j.hyz * j.hyz
  let c01 := j.hxz * j.hyz - j.hxy * j.hzz
  let c02 := j.hxy * j.hyz - j.hyy * j.hxz
  let c11 := j.hxx * j.hzz - j.hxz * j.hxz
  let c12 := j.hxy * j.hxz - j.hxx * j.hyz
  let c22 := j.hxx * j.hyy - j.hxy * j.hxy
  let sx := -(c00 * j.gx + c01 * j.gy + c02 * j.gz) / d
  let sy := -(c01 * j.gx + c11 * j.gy + c12 * j.gz) / d
  let sz := -(c02 * j.gx + c12 * j.gy + c22 * j.gz) / d
  some (sx, sy, sz)

/-- Jacobi eigenvalues of a symmetric n x n matrix (row-major), sorted ascending. -/
def jacobiEig (n : Nat) (a0 : Array Float) : Array Float := Id.run do
  let mut a := a0
  for _ in [0:100] do
    let mut off := 0.0
    for p in [0:n] do
      for q in [p+1:n] do
        off := off + a[p*n+q]! * a[p*n+q]!
    if off < 1e-300 then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := a[p*n+q]!
        if Float.abs apq > 1e-300 then
          let app := a[p*n+p]!
          let aqq := a[q*n+q]!
          let theta := (aqq - app) / (2.0 * apq)
          let t := (if theta >= 0.0 then 1.0 else -1.0) /
            (Float.abs theta + Float.sqrt (theta*theta + 1.0))
          let cs := 1.0 / Float.sqrt (t*t + 1.0)
          let sn := t * cs
          -- columns
          for k in [0:n] do
            let akp := a[k*n+p]!
            let akq := a[k*n+q]!
            a := (a.set! (k*n+p) (cs*akp - sn*akq)).set! (k*n+q) (sn*akp + cs*akq)
          for k in [0:n] do
            let apk := a[p*n+k]!
            let aqk := a[q*n+k]!
            a := (a.set! (p*n+k) (cs*apk - sn*aqk)).set! (q*n+k) (sn*apk + cs*aqk)
  let mut ev := (List.range n).toArray.map fun i => a[i*n+i]!
  ev := ev.qsort (· < ·)
  return ev

def Jet.eig (j : Jet) : Array Float :=
  jacobiEig 3 #[j.hxx, j.hxy, j.hxz, j.hxy, j.hyy, j.hyz, j.hxz, j.hyz, j.hzz]

structure Sol where
  x : Float
  y : Float
  z : Float
  w : Float
  wrel : Float
  v : Float
  ev : Array Float
  nneg : Nat
  ua : Float
  ub : Float
  dmin : Float
  res : Float
  hits : Nat
deriving Inhabited

def Sol.ratio (s : Sol) : Float :=
  let mx := s.ev.foldl (fun a e => max a (Float.abs e)) 0.0
  let mn := s.ev.foldl (fun a e => min a (Float.abs e)) 1e300
  mn / mx

-- light: W <= 0 up to 1e-9 relative
def Sol.light (s : Sol) : Bool := s.wrel < 1e-9
def Sol.strict (s : Sol) : Bool := s.wrel <= -1e-9
def Sol.zero (s : Sol) : Bool := Float.abs s.wrel < 1e-9
def Sol.crest (s : Sol) : Bool := s.light && s.nneg == 2

/-- damped Newton; returns converged point -/
def newton (c : Cfg) (x0 y0 z0 far : Float) : Option (Float × Float × Float) := Id.run do
  let mut x := x0; let mut y := y0; let mut z := z0
  let mut conv := 0
  for _ in [0:60] do
    let j := jet c x y z
    let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)
    if g.isNaN then return none
    if g < 1e-13 * j.gs then conv := conv + 1
    if conv >= 3 then return some (x, y, z)
    match j.step with
    | none => return none
    | some (sx, sy, sz) =>
      let sn := Float.sqrt (sx*sx + sy*sy + sz*sz)
      let cap := 0.4 * j.dmin
      let f := if sn > cap then cap / sn else 1.0
      x := x + f*sx; y := y + f*sy; z := z + f*sz
      if x*x + y*y + z*z > far*far then return none
  -- accept if residual small
  let j := jet c x y z
  let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)
  if g < 1e-11 * j.gs then return some (x, y, z) else return none

def mkSol (c : Cfg) (x y z : Float) : Sol :=
  let j := jet c x y z
  let ev := j.eig
  let nneg := ev.foldl (fun n e => if e < 0.0 then n + 1 else n) 0
  let ra := Float.sqrt (sq (x-c.px[0]!) + sq (y-c.py[0]!) + sq (z-c.pz[0]!))
  let rb := Float.sqrt (sq (x-c.px[1]!) + sq (y-c.py[1]!) + sq (z-c.pz[1]!))
  let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)
  ⟨x, y, z, j.w, j.w / j.wabs, j.v, ev, nneg, 1.0/ra, 1.0/rb, j.dmin, g / j.gs, 1⟩

/-! random numbers: xorshift64* -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * 2685821657736338717, ⟨x⟩)

def Rng.u (r : Rng) : Float × Rng :=
  let (v, r) := r.next
  (Float.ofNat (v >>> 11).toNat / 9007199254740992.0, r)

def Rng.unif (r : Rng) (a b : Float) : Float × Rng :=
  let (u, r) := r.u
  (a + (b - a) * u, r)

def Rng.gauss (r : Rng) : Float × Rng :=
  let (u1, r) := r.u
  let (u2, r) := r.u
  (Float.sqrt (-2.0 * Float.log (u1 + 1e-300)) * Float.cos (6.283185307179586 * u2), r)

def Rng.dir (r : Rng) : (Float × Float × Float) × Rng :=
  let (a, r) := r.gauss
  let (b, r) := r.gauss
  let (c, r) := r.gauss
  let n := Float.sqrt (a*a + b*b + c*c) + 1e-300
  ((a/n, b/n, c/n), r)

def Rng.nat (r : Rng) (k : Nat) : Nat × Rng :=
  let (v, r) := r.next
  ((v.toNat % k), r)

def mkRng (seed : Nat) : Rng := Id.run do
  let mut r : Rng := ⟨UInt64.ofNat (seed * 6364136223846793005 + 1442695040888963407) ||| 1⟩
  for _ in [0:20] do r := r.next.2
  return r

def Cfg.size (c : Cfg) : Float := Id.run do
  let mut L := 0.0
  for i in [0:c.n] do
    for j in [i+1:c.n] do
      let d := Float.sqrt (sq (c.px[i]!-c.px[j]!) + sq (c.py[i]!-c.py[j]!) + sq (c.pz[i]!-c.pz[j]!))
      if d > L then L := d
  return L

def Cfg.center (c : Cfg) : Float × Float × Float :=
  let n := Float.ofNat c.n
  (c.px.foldl (·+·) 0.0 / n, c.py.foldl (·+·) 0.0 / n, c.pz.foldl (·+·) 0.0 / n)

def Cfg.planar (c : Cfg) : Bool := c.pz.all (· == 0.0)

def sameSol (a : Sol) (x y z : Float) : Bool :=
  let d := Float.sqrt (sq (a.x-x) + sq (a.y-y) + sq (a.z-z))
  d < 1e-7 * a.dmin

/-- multi-start census. extra = additional seeds. -/
def census (c : Cfg) (S : Nat) (seed : Nat) (extra : Array (Float × Float × Float)) :
    Array Sol × Nat := Id.run do
  let L := c.size
  let (cx, cy, cz) := c.center
  let far := 1e4 * L + Float.sqrt (cx*cx+cy*cy+cz*cz)
  let mut r := mkRng seed
  let mut sols : Array Sol := #[]
  let mut conv := 0
  let n := c.n
  for k in [0:extra.size + S] do
    let mut x := 0.0; let mut y := 0.0; let mut z := 0.0
    if k < extra.size then
      let (a, b, d) := extra[k]!
      x := a; y := b; z := d
    else
      let (t, r1) := r.nat 6; r := r1
      let (fl, r2) := r.u; r := r2
      let (zs, r3) := r.unif (-9.0) 0.0; r := r3
      let zf := if fl < 0.5 then Float.exp zs else 1.0
      if t <= 2 then
        let (i, r4) := r.nat n; r := r4
        let (ls, r5) := r.unif (-9.0) 0.7; r := r5
        let ((dx, dy, dz), r6) := r.dir; r := r6
        let rad := L * Float.exp ls
        x := c.px[i]! + rad*dx; y := c.py[i]! + rad*dy; z := c.pz[i]! + rad*dz*zf
      else if t == 3 then
        let (a, r4) := r.unif (-2.0) 2.0; r := r4
        let (b, r5) := r.unif (-2.0) 2.0; r := r5
        let (d, r6) := r.unif (-2.0) 2.0; r := r6
        x := cx + L*a; y := cy + L*b; z := cz + L*d*zf
      else if t == 4 then
        let (i, r4) := r.nat n; r := r4
        let (j, r5) := r.nat n; r := r5
        let (tt, r6) := r.unif (-0.6) 1.6; r := r6
        let (ls, r7) := r.unif (-9.0) (-0.5); r := r7
        let ((dx, dy, dz), r8) := r.dir; r := r8
        let rad := L * Float.exp ls
        x := c.px[i]! + tt*(c.px[j]!-c.px[i]!) + rad*dx
        y := c.py[i]! + tt*(c.py[j]!-c.py[i]!) + rad*dy
        z := c.pz[i]! + tt*(c.pz[j]!-c.pz[i]!) + rad*dz*zf
      else
        let (a, r4) := r.unif (-6.0) 6.0; r := r4
        let (b, r5) := r.unif (-6.0) 6.0; r := r5
        let (d, r6) := r.unif (-6.0) 6.0; r := r6
        x := cx + L*a; y := cy + L*b; z := cz + L*d*zf
    match newton c x y z far with
    | none => pure ()
    | some (a, b, d) =>
      conv := conv + 1
      match sols.findIdx? (fun s => sameSol s a b d) with
      | some i => sols := sols.modify i (fun s => { s with hits := s.hits + 1 })
      | none => sols := sols.push (mkSol c a b d)
  return (sols, conv)

structure Counts where
  n1 : Nat := 0      -- index 1 (all)
  n2 : Nat := 0      -- index 2 (all)
  bad : Nat := 0     -- index 0 or 3
  ls1 : Nat := 0     -- light strict index 1
  ls2 : Nat := 0     -- light strict index 2
  lz1 : Nat := 0     -- W = 0 index 1
  lz2 : Nat := 0     -- W = 0 index 2
  h1 : Nat := 0      -- heavy index 1
  h2 : Nat := 0
  crestU : Nat := 0  -- crest u-points
  strictU : Nat := 0 -- strict crest u-points
  minRatio : Float := 1.0  -- over all equilibria
  minCrestRatio : Float := 1.0
  degOK : Bool := false
deriving Inhabited

def sgn (x : Float) : Int := if x > 0.0 then 1 else if x < 0.0 then -1 else 0

def crestU (ss : Array Sol) : Array Sol := Id.run do
  let mut out : Array Sol := #[]
  for s in ss do
    if s.crest then
      if !(out.any fun t =>
          Float.abs (t.ua - s.ua) < 1e-7 * s.ua && Float.abs (t.ub - s.ub) < 1e-7 * s.ub) then
        out := out.push s
  return out

def counts (c : Cfg) (ss : Array Sol) : Counts := Id.run do
  let mut k : Counts := {}
  for s in ss do
    if s.nneg == 1 then k := { k with n1 := k.n1 + 1 }
    else if s.nneg == 2 then k := { k with n2 := k.n2 + 1 }
    else k := { k with bad := k.bad + 1 }
    if s.strict then
      if s.nneg == 1 then k := { k with ls1 := k.ls1 + 1 }
      else if s.nneg == 2 then k := { k with ls2 := k.ls2 + 1 }
    else if s.zero then
      if s.nneg == 1 then k := { k with lz1 := k.lz1 + 1 }
      else if s.nneg == 2 then k := { k with lz2 := k.lz2 + 1 }
    else
      if s.nneg == 1 then k := { k with h1 := k.h1 + 1 }
      else if s.nneg == 2 then k := { k with h2 := k.h2 + 1 }
    k := { k with minRatio := min k.minRatio s.ratio }
    if s.crest then k := { k with minCrestRatio := min k.minCrestRatio s.ratio }
  let cu := crestU ss
  let target : Int := sgn c.Q - (Int.ofNat c.m - 2)
  let deg : Int := Int.ofNat k.n1 - Int.ofNat k.n2
  k := { k with crestU := cu.size, strictU := (cu.filter Sol.strict).size,
                 degOK := deg == target && k.bad == 0 }
  return k

def Counts.str (k : Counts) : String :=
  s!"idx1={k.n1} idx2={k.n2} bad={k.bad} | lightStrict(1,2)=({k.ls1},{k.ls2}) " ++
  s!"W0(1,2)=({k.lz1},{k.lz2}) heavy(1,2)=({k.h1},{k.h2}) | " ++
  s!"crestU={k.crestU} strictU={k.strictU} | deg {k.degOK} minRatio={k.minRatio}"

/-! ## 4-D census: off-R^3 equilibria of V4 on R^4 (unknowns x,y,z,s=sq t) -/

def solve4 (A : Array Float) (b : Array Float) : Option (Array Float) := Id.run do
  let n := 4
  let mut a := A
  let mut v := b
  for col in [0:n] do
    let mut piv := col
    for r in [col+1:n] do
      if Float.abs a[r*n+col]! > Float.abs a[piv*n+col]! then piv := r
    if Float.abs a[piv*n+col]! < 1e-300 then return none
    if piv != col then
      for k in [0:n] do
        let t := a[col*n+k]!
        a := (a.set! (col*n+k) a[piv*n+k]!).set! (piv*n+k) t
      let t := v[col]!
      v := (v.set! col v[piv]!).set! piv t
    for r in [col+1:n] do
      let f := a[r*n+col]! / a[col*n+col]!
      for k in [col:n] do
        a := a.set! (r*n+k) (a[r*n+k]! - f * a[col*n+k]!)
      v := v.set! r (v[r]! - f * v[col]!)
  let mut x := #[0.0, 0.0, 0.0, 0.0]
  for i' in [0:n] do
    let i := n - 1 - i'
    let mut s := v[i]!
    for k in [i+1:n] do
      s := s - a[i*n+k]! * x[k]!
    x := x.set! i (s / a[i*n+i]!)
  return some x

/-- F(x,s) = (sum q d/R^3, sq L * sum q /R^3) and Jacobian. -/
def F4 (c : Cfg) (x y z s : Float) : Array Float × Array Float × Float × Float := Id.run do
  let mut f := #[0.0, 0.0, 0.0, 0.0]
  let mut J := Array.replicate 16 0.0
  let mut sc := 0.0
  let mut dm := 1e300
  for i in [0:c.n] do
    let d := #[x - c.px[i]!, y - c.py[i]!, z - c.pz[i]!]
    let R2 := sq d[0]! + sq d[1]! + sq d[2]! + s
    let R := Float.sqrt R2
    let qi := c.q[i]!
    let i3 := 1.0 / (R2 * R)
    let i5 := i3 / R2
    for k in [0:3] do
      f := f.set! k (f[k]! + qi * d[k]! * i3)
      for jj in [0:3] do
        let dl := if k == jj then 1.0 else 0.0
        J := J.set! (k*4+jj) (J[k*4+jj]! + qi * (dl * i3 - 3.0 * d[k]! * d[jj]! * i5))
      J := J.set! (k*4+3) (J[k*4+3]! - 1.5 * qi * d[k]! * i5)
    f := f.set! 3 (f[3]! + qi * i3 * R)  -- scaled: sum q / sq R ... see below
    -- row 3: G = sum q / R^3 * R0 where we use plain sum q/R^3 below (overwrite after loop)
    sc := sc + Float.abs qi / R2
    if R < dm then dm := R
  return (f, J, sc, dm)

/-- separate function for the W4 row: sum q/R^3 and its gradient in (x,y,z,s). -/
def W4row (c : Cfg) (x y z s : Float) : Float × Array Float × Float := Id.run do
  let mut w := 0.0
  let mut wa := 0.0
  let mut g := #[0.0, 0.0, 0.0, 0.0]
  for i in [0:c.n] do
    let dx := x - c.px[i]!; let dy := y - c.py[i]!; let dz := z - c.pz[i]!
    let R2 := dx*dx + dy*dy + dz*dz + s
    let R := Float.sqrt R2
    let qi := c.q[i]!
    let i3 := 1.0 / (R2 * R)
    let i5 := i3 / R2
    w := w + qi * i3; wa := wa + Float.abs qi * i3
    g := g.set! 0 (g[0]! - 3.0 * qi * dx * i5)
    g := g.set! 1 (g[1]! - 3.0 * qi * dy * i5)
    g := g.set! 2 (g[2]! - 3.0 * qi * dz * i5)
    g := g.set! 3 (g[3]! - 1.5 * qi * i5)
  return (w, g, wa)

def newton4 (c : Cfg) (x0 y0 z0 s0 far : Float) : Option (Array Float) := Id.run do
  let mut p := #[x0, y0, z0, s0]
  let mut conv := 0
  for _ in [0:150] do
    let (f, J, sc, dm) := F4 c p[0]! p[1]! p[2]! p[3]!
    let (w, gw, wa) := W4row c p[0]! p[1]! p[2]! p[3]!
    -- scale row 3 by typical distance dm so units match row 0..2 (q/sq R)
    let f := f.set! 3 (w * dm)
    let mut J := J
    for k in [0:4] do J := J.set! (12+k) (gw[k]! * dm)
    let res := Float.sqrt (sq f[0]! + sq f[1]! + sq f[2]!) / sc + Float.abs w / wa
    if res.isNaN then return none
    if res < 1e-13 then conv := conv + 1
    if conv >= 3 then return some p
    match solve4 J (f.map (0.0 - ·)) with
    | none => return none
    | some st =>
      let sn := Float.sqrt (sq st[0]! + sq st[1]! + sq st[2]!)
      let cap := 0.4 * dm
      let mut fac := if sn > cap then cap / sn else 1.0
      -- keep s from collapsing too fast
      if p[3]! + fac * st[3]! < 0.0 then
        let alt := 0.7 * p[3]! / Float.abs st[3]!
        if alt < fac then fac := alt
      p := #[p[0]! + fac*st[0]!, p[1]! + fac*st[1]!, p[2]! + fac*st[2]!, p[3]! + fac*st[3]!]
      if p[3]! <= 0.0 then return none
      if sq p[0]! + sq p[1]! + sq p[2]! > far*far then return none
  return none

/-- 4-D Hessian of V4 at (x,y,z,t), index. -/
def hess4idx (c : Cfg) (x y z t : Float) : Array Float := Id.run do
  let mut H := Array.replicate 16 0.0
  for i in [0:c.n] do
    let d := #[x - c.px[i]!, y - c.py[i]!, z - c.pz[i]!, t]
    let R2 := sq d[0]! + sq d[1]! + sq d[2]! + t*t
    let R := Float.sqrt R2
    let qi := c.q[i]!
    let i3 := 1.0 / (R2 * R)
    let i5 := i3 / R2
    for a in [0:4] do
      for b in [0:4] do
        let dl := if a == b then 1.0 else 0.0
        H := H.set! (a*4+b) (H[a*4+b]! + qi * (3.0 * d[a]! * d[b]! * i5 - dl * i3))
  return jacobiEig 4 H

structure Sol4 where
  x : Float
  y : Float
  z : Float
  t : Float
  ev : Array Float
  nneg : Nat
deriving Inhabited

def census4 (c : Cfg) (S : Nat) (seed : Nat) : Array Sol4 := Id.run do
  let L := c.size
  let (cx, cy, cz) := c.center
  let far := 1e3 * L + Float.sqrt (cx*cx+cy*cy+cz*cz)
  let mut r := mkRng (seed + 77)
  let mut out : Array Sol4 := #[]
  for _ in [0:S] do
    let (t, r1) := r.nat 3; r := r1
    let mut x := 0.0; let mut y := 0.0; let mut z := 0.0
    if t <= 1 then
      let (i, r4) := r.nat c.n; r := r4
      let (ls, r5) := r.unif (-8.0) 0.7; r := r5
      let ((dx, dy, dz), r6) := r.dir; r := r6
      let rad := L * Float.exp ls
      x := c.px[i]! + rad*dx; y := c.py[i]! + rad*dy; z := c.pz[i]! + rad*dz
    else
      let (a, r4) := r.unif (-2.5) 2.5; r := r4
      let (b, r5) := r.unif (-2.5) 2.5; r := r5
      let (d, r6) := r.unif (-2.5) 2.5; r := r6
      x := cx + L*a; y := cy + L*b; z := cz + L*d
    let (ts, r7) := r.unif (-8.0) 0.7; r := r7
    let s := sq (L * Float.exp ts)
    match newton4 c x y z s far with
    | none => pure ()
    | some p =>
      let tt := Float.sqrt p[3]!
      if tt > 1e-9 * L then
        let dm := (jet c p[0]! p[1]! p[2]!).dmin
        let dup := out.any fun o =>
          Float.sqrt (sq (o.x-p[0]!) + sq (o.y-p[1]!) + sq (o.z-p[2]!) + sq (o.t-tt))
            < 1e-7 * (dm + tt)
        if !dup then
          let ev := hess4idx c p[0]! p[1]! p[2]! tt
          out := out.push
            ⟨p[0]!, p[1]!, p[2]!, tt, ev, ev.foldl (fun n e => if e < 0.0 then n+1 else n) 0⟩
  return out

/-! ## formatting and parsing -/

def pow10 (e : Int) : Float :=
  if e >= 0 then Float.ofScientific 1 false e.toNat else Float.ofScientific 1 true e.natAbs

/-- 15 significant digits scientific -/
def sci (x : Float) : String := Id.run do
  if x == 0.0 then return "0"
  if x.isNaN then return "NaN"
  let neg := x < 0.0
  let a := Float.abs x
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mant := a / pow10 e
  if mant >= 10.0 then mant := mant / 10.0; e := e + 1
  if mant < 1.0 then mant := mant * 10.0; e := e - 1
  let mut N := (Float.round (mant * 1e14)).toUInt64.toNat
  if N >= 1000000000000000 then N := N / 10; e := e + 1
  let ds := toString N
  let s := (ds.take 1).toString ++ "." ++ (ds.drop 1).toString ++ "e" ++ toString e
  return (if neg then "-" else "") ++ s

/-- short format, 4 significant digits -/
def sh (x : Float) : String := Id.run do
  if x == 0.0 then return "0"
  if x.isNaN then return "NaN"
  let neg := x < 0.0
  let a := Float.abs x
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mant := a / pow10 e
  if mant >= 10.0 then mant := mant / 10.0; e := e + 1
  if mant < 1.0 then mant := mant * 10.0; e := e - 1
  let mut N := (Float.round (mant * 1e3)).toUInt64.toNat
  if N >= 10000 then N := N / 10; e := e + 1
  let ds := toString N
  return (if neg then "-" else "") ++ (ds.take 1).toString ++ "." ++ (ds.drop 1).toString ++
    "e" ++ toString e

def parseFloat (s : String) : Float := Id.run do
  let cs := s.trimAscii.toString.toList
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

/-- config line format: "x y z q" per site, sites 0,1 negative -/
def Cfg.str (c : Cfg) : String := Id.run do
  let mut s := ""
  for i in [0:c.n] do
    s := s ++ s!"  site {i}: {sci c.px[i]!} {sci c.py[i]!} {sci c.pz[i]!}  q={sci c.q[i]!}\n"
  return s

def Cfg.line (c : Cfg) : String := Id.run do
  let mut s := "CFG"
  for i in [0:c.n] do
    s := s ++ s!" {sci c.px[i]!} {sci c.py[i]!} {sci c.pz[i]!} {sci c.q[i]!}"
  return s

def parseCfg (s : String) : Cfg := Id.run do
  let ws := (s.splitOn " ").filter (fun w => w != "" && w != "CFG")
  let vs := ws.toArray.map parseFloat
  let n := vs.size / 4
  let mut c : Cfg := ⟨#[], #[], #[], #[]⟩
  for i in [0:n] do
    c := ⟨c.px.push vs[4*i]!, c.py.push vs[4*i+1]!, c.pz.push vs[4*i+2]!, c.q.push vs[4*i+3]!⟩
  return c

def Sol.str (s : Sol) : String :=
  s!"x=({sci s.x}, {sci s.y}, {sci s.z}) W={sci s.w} W/sum|w|={sci s.wrel} " ++
  s!"eig=({sci s.ev[0]!}, {sci s.ev[1]!}, {sci s.ev[2]!}) ratio={sh s.ratio} V={sci s.v} " ++
  s!"u=({sci s.ua}, {sci s.ub}) res={sh s.res} hits={s.hits}"

/-- Morse check (non-coplanar): c - h + (4-D off-R^3 sum of (-1)^idx) = -1 - [Q>0] -/
def morse (c : Cfg) (ss : Array Sol) (s4 : Array Sol4) : Int × Int := Id.run do
  let mut tot : Int := 0
  for s in ss do
    if s.strict then
      if s.nneg == 2 then tot := tot + 1 else if s.nneg == 1 then tot := tot - 1
  for o in s4 do
    tot := tot + (if o.nneg % 2 == 0 then 1 else -1)
  let target : Int := -1 - (if c.Q > 0.0 then 1 else 0)
  return (tot, target)

/-! Ghosts: stationary points of |grad V|^2 that are not equilibria (near-folds).
Levenberg-Marquardt. -/

structure Ghost where
  x : Float
  y : Float
  z : Float
  depth : Float   -- |g| / sum |q|/r^2
  wrel : Float
deriving Inhabited

def solveSym3 (a00 a01 a02 a11 a12 a22 b0 b1 b2 : Float) : Option (Float × Float × Float) :=
  let c00 := a11 * a22 - a12 * a12
  let c01 := a02 * a12 - a01 * a22
  let c02 := a01 * a12 - a11 * a02
  let c11 := a00 * a22 - a02 * a02
  let c12 := a01 * a02 - a00 * a12
  let c22 := a00 * a11 - a01 * a01
  let d := a00 * c00 + a01 * c01 + a02 * c02
  if d == 0.0 || d.isNaN then none else
  some ((c00*b0 + c01*b1 + c02*b2)/d, (c01*b0 + c11*b1 + c12*b2)/d, (c02*b0 + c12*b1 + c22*b2)/d)

/-- LM on phi = |g|^2/2; returns (point, isGhost) -/
def lmGhost (c : Cfg) (x0 y0 z0 far : Float) : Option Ghost := Id.run do
  let mut x := x0; let mut y := y0; let mut z := z0
  let mut j := jet c x y z
  let mut phi := 0.5 * (j.gx*j.gx + j.gy*j.gy + j.gz*j.gz)
  let fro := j.hxx*j.hxx + j.hyy*j.hyy + j.hzz*j.hzz + 2.0*(j.hxy*j.hxy + j.hxz*j.hxz + j.hyz*j.hyz)
  let mut mu := 1e-3 * fro
  for _ in [0:250] do
    let gn := Float.sqrt (2.0 * phi)
    if gn < 1e-12 * j.gs then return none   -- a true equilibrium
    -- H g
    let hg0 := j.hxx*j.gx + j.hxy*j.gy + j.hxz*j.gz
    let hg1 := j.hxy*j.gx + j.hyy*j.gy + j.hyz*j.gz
    let hg2 := j.hxz*j.gx + j.hyz*j.gy + j.hzz*j.gz
    let hgn := Float.sqrt (hg0*hg0 + hg1*hg1 + hg2*hg2)
    let fr := Float.sqrt (j.hxx*j.hxx + j.hyy*j.hyy + j.hzz*j.hzz
      + 2.0*(j.hxy*j.hxy + j.hxz*j.hxz + j.hyz*j.hyz))
    if hgn < 1e-10 * fr * gn then
      return some ⟨x, y, z, gn / j.gs, j.w / j.wabs⟩
    -- H^2
    let a00 := j.hxx*j.hxx + j.hxy*j.hxy + j.hxz*j.hxz
    let a01 := j.hxx*j.hxy + j.hxy*j.hyy + j.hxz*j.hyz
    let a02 := j.hxx*j.hxz + j.hxy*j.hyz + j.hxz*j.hzz
    let a11 := j.hxy*j.hxy + j.hyy*j.hyy + j.hyz*j.hyz
    let a12 := j.hxy*j.hxz + j.hyy*j.hyz + j.hyz*j.hzz
    let a22 := j.hxz*j.hxz + j.hyz*j.hyz + j.hzz*j.hzz
    let mut accepted := false
    for _ in [0:12] do
      if !accepted then
        match solveSym3 (a00+mu) a01 a02 (a11+mu) a12 (a22+mu) (-hg0) (-hg1) (-hg2) with
        | none => mu := mu * 10.0
        | some (sx, sy, sz) =>
          let sn := Float.sqrt (sx*sx + sy*sy + sz*sz)
          let cap := 0.3 * j.dmin
          let f := if sn > cap then cap / sn else 1.0
          let nx := x + f*sx; let ny := y + f*sy; let nz := z + f*sz
          let j2 := jet c nx ny nz
          let phi2 := 0.5 * (j2.gx*j2.gx + j2.gy*j2.gy + j2.gz*j2.gz)
          if phi2 < phi then
            x := nx; y := ny; z := nz; j := j2; phi := phi2; mu := mu * 0.3; accepted := true
          else mu := mu * 6.0
    if !accepted then
      -- stalled: treat as stationary if relative H g small-ish
      if hgn < 1e-6 * fr * gn then return some ⟨x, y, z, gn / j.gs, j.w / j.wabs⟩
      return none
    if x*x + y*y + z*z > far*far then return none
  return none

def ghosts (c : Cfg) (S : Nat) (seed : Nat) (extra : Array (Float × Float × Float)) :
    Array Ghost := Id.run do
  let L := c.size
  let (cx, cy, cz) := c.center
  let far := 50.0 * L + Float.sqrt (cx*cx+cy*cy+cz*cz)
  let mut r := mkRng (seed + 4242)
  let mut out : Array Ghost := #[]
  for k in [0:extra.size + S] do
    let mut x := 0.0; let mut y := 0.0; let mut z := 0.0
    if k < extra.size then
      let (a, b, d) := extra[k]!
      x := a; y := b; z := d
    else
      let (t, r1) := r.nat 3; r := r1
      let (fl, r2) := r.u; r := r2
      let (zs, r3) := r.unif (-9.0) 0.0; r := r3
      let zf := if fl < 0.5 then Float.exp zs else 1.0
      if t <= 1 then
        let (i, r4) := r.nat c.n; r := r4
        let (ls, r5) := r.unif (-6.0) 0.7; r := r5
        let ((dx, dy, dz), r6) := r.dir; r := r6
        let rad := L * Float.exp ls
        x := c.px[i]! + rad*dx; y := c.py[i]! + rad*dy; z := c.pz[i]! + rad*dz*zf
      else
        let (a, r4) := r.unif (-2.0) 2.0; r := r4
        let (b, r5) := r.unif (-2.0) 2.0; r := r5
        let (d, r6) := r.unif (-2.0) 2.0; r := r6
        x := cx + L*a; y := cy + L*b; z := cz + L*d*zf
    match lmGhost c x y z far with
    | none => pure ()
    | some g =>
      if g.depth > 1e-9 && g.depth < 0.5 then
        let dm := (jet c g.x g.y g.z).dmin
        if !(out.any fun o =>
            Float.sqrt (sq (o.x-g.x) + sq (o.y-g.y) + sq (o.z-g.z)) < 1e-5 * dm) then
          out := out.push g
  return out

/-! Climb inside the mirror-symmetric family (x -> -x swaps a=(-1,0,0) and b=(1,0,0),
alpha=beta=1).
Parameters: central charges (y,z,q) on x = 0, mirror pairs (x,y,z,q) -> (+-x,y,z,q).
usage: symclimb pattern seed steps S T zmode nInit [startfile line]
  zmode 0: coplanar (z = 0); 1: 3-D (z free, mirror keeps z) -/

structure SP where
  pat : String
  v : Array Float   -- per item: c -> y,z,q ; p -> x,y,z,q
deriving Inhabited

def SP.toCfg (s : SP) : Cfg := Id.run do
  let mut c : Cfg := ⟨#[-1.0, 1.0], #[0.0, 0.0], #[0.0, 0.0], #[-1.0, -1.0]⟩
  let mut k := 0
  for ch in s.pat.toList do
    if ch == 'c' then
      c := ⟨c.px.push 0.0, c.py.push s.v[k]!, c.pz.push s.v[k+1]!, c.q.push s.v[k+2]!⟩
      k := k + 3
    else
      let x := s.v[k]!; let y := s.v[k+1]!; let z := s.v[k+2]!; let q := s.v[k+3]!
      c := ⟨(c.px.push x).push (0.0 - x), (c.py.push y).push y, (c.pz.push z).push z,
        (c.q.push q).push q⟩
      k := k + 4
  return c

/-- kind of parameter j: 0 = position, 1 = charge, 2 = height -/
def SP.kinds (s : SP) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for ch in s.pat.toList do
    if ch == 'c' then out := out ++ #[0, 2, 1] else out := out ++ #[0, 0, 2, 1]
  return out

def randSP (pat : String) (r0 : Rng) (zmode : Nat) : SP × Rng := Id.run do
  let mut r := r0
  let mut v : Array Float := #[]
  for ch in pat.toList do
    let (ly, r1) := r.unif (-1.5) 2.5; r := r1
    let (sy, r2) := r.u; r := r2
    let y := (if sy < 0.5 then -1.0 else 1.0) * Float.exp ly
    let (lq, r3) := r.unif (-8.0) 5.0; r := r3
    let (gz, r4) := r.gauss; r := r4
    let z := if zmode == 0 then 0.0 else gz * 0.01
    if ch == 'c' then v := v ++ #[y, z, Float.exp lq]
    else
      let (lx, r5) := r.unif (-2.0) 1.5; r := r5
      v := v ++ #[Float.exp lx, y, z, Float.exp lq]
  return (⟨pat, v⟩, r)

def clamp01 (x : Float) : Float := if x < 0.0 then 0.0 else if x > 1.0 then 1.0 else x

def bonusOf (ss : Array Sol) (gs : Array Ghost) : Float := Id.run do
  let mut b := 0.0
  for g in gs do
    if g.wrel < 0.0 then
      b := b + clamp01 ((0.0 - Float.log10 g.depth - 1.5) / 4.5)
  for s in ss do
    if s.nneg == 2 && !s.light then
      b := b + clamp01 ((0.0 - Float.log10 s.wrel - 1.0) / 4.0)
  return min 0.9 (0.45 * b)

def minSep (c : Cfg) : Float := Id.run do
  let mut d := 1e300
  for i in [0:c.n] do
    for j in [i+1:c.n] do
      let e :=
        Float.sqrt (sq (c.px[i]!-c.px[j]!) + sq (c.py[i]!-c.py[j]!) + sq (c.pz[i]!-c.pz[j]!))
      if e < d then d := e
  return d

def evalSP (s : SP) (S seed : Nat) (prev : Array (Float × Float × Float))
    (pg : Array (Float × Float × Float)) (useG : Bool) :
    Option (Array Sol × Array Ghost × Counts × Float) :=
  let c := s.toCfg
  if minSep c < 1e-6 || !(c.q.all fun q => q != 0.0)
      || (List.range (c.n-2)).any (fun i => c.q[i+2]! <= 0.0) then none else
  let (ss, _) := census c S seed prev
  let k := counts c ss
  if !k.degOK || k.minRatio < 1e-5 then none else
  let gs := if useG then ghosts c (S / 3) (seed + 5) pg else #[]
  some (ss, gs, k, Float.ofNat k.crestU + bonusOf ss gs)

end Max.Hypotheses.PolyMax.Scratch.Census.Climb.SymClimb

open Max.Hypotheses.PolyMax.Scratch.Census.Climb.SymClimb in
def main (args : List String) : IO Unit := do
  let pat := args.getD 0 "cp"
  let seed := (args.getD 1 "1").toNat!
  let steps := (args.getD 2 "1000").toNat!
  let S := (args.getD 3 "400").toNat!
  let T := parseFloat (args.getD 4 "0.05")
  let zmode := (args.getD 5 "0").toNat!
  let nInit := (args.getD 6 "200").toNat!
  let mut r := mkRng (seed * 7907 + 1)
  -- initial: best of nInit random samples
  let mut cur : SP := default
  let mut curSs : Array Sol := #[]
  let mut curGs : Array Ghost := #[]
  let mut curSc := -1.0
  for t in [0:nInit] do
    let (s, r1) := randSP pat r zmode; r := r1
    match evalSP s S (seed * 999 + t) #[] #[] false with
    | none => pure ()
    | some (ss, _, k, _) =>
      let sc := Float.ofNat k.crestU + 0.01 * Float.ofNat (k.ls1 + k.ls2 + k.lz1 + k.lz2)
      if sc > curSc then cur := s; curSs := ss; curSc := sc
  match evalSP cur S seed (curSs.map fun s => (s.x, s.y, s.z)) #[] true with
  | none => pure ()
  | some (ss, gs, _, sc) => curSs := ss; curGs := gs; curSc := sc
  IO.println s!"init score {curSc} {(counts cur.toCfg curSs).str}"
  let kinds := cur.kinds
  let mut best := cur; let mut bestSc := curSc; let mut bestSs := curSs; let mut bestGs := curGs
  let mut since := 0
  let mut recd := 0
  for step in [0:steps] do
    since := since + 1
    if since > 300 then
      cur := best; curSc := bestSc; curSs := bestSs; curGs := bestGs; since := 0
    let (j, r1) := r.nat cur.v.size; r := r1
    let kd := kinds[j]!
    if zmode == 0 && kd == 2 then continue
    let (ls, r2) := r.unif (-10.0) (-1.0); r := r2
    let (g, r3) := r.gauss; r := r3
    let c := cur.toCfg
    let scale := if kd == 1 then cur.v[j]!
      else if kd == 2 then (max (Float.abs cur.v[j]!) 1e-4) else (max (minSep c) 1e-3)
    let nv := if kd == 1 then cur.v[j]! * Float.exp (g * Float.exp ls)
      else cur.v[j]! + g * Float.exp ls * scale
    let s2 : SP := ⟨cur.pat, cur.v.set! j nv⟩
    match evalSP s2 S (seed * 100003 + step) (curSs.map fun s => (s.x, s.y, s.z))
        (curGs.map fun s => (s.x, s.y, s.z)) true with
    | none => pure ()
    | some (ss, gs, k, sc) =>
      let (u, r4) := r.u; r := r4
      if sc >= curSc || u < Float.exp ((sc - curSc) / T) then
        cur := s2; curSs := ss; curGs := gs; curSc := sc
        if sc > bestSc then
          best := s2; bestSc := sc; bestSs := ss; bestGs := gs; since := 0
        if k.crestU > recd then
          let c2 := s2.toCfg
          let (ssv, _) := census c2 (10*S) (seed * 31 + step) (ss.map fun s => (s.x, s.y, s.z))
          let kv := counts c2 ssv
          if kv.degOK && kv.crestU == k.crestU && ssv.size == ss.size then
            recd := k.crestU
            IO.println (s!"step {step} RECORD m={c2.m} crests={k.crestU} strict={k.strictU} " ++
              s!"[{kv.str}]")
            IO.println (s!"{c2.line} # symclimb {pat} seed {seed} step {step} m={c2.m} " ++
              s!"crests={k.crestU} strict={k.strictU}")
    if step % 100 == 0 then
      IO.println s!"step {step} score={curSc} best={bestSc} [{(counts cur.toCfg curSs).str}]"
      (← IO.getStdout).flush
  IO.println s!"{best.toCfg.line} # final best {bestSc}"
