/-! # Lifting chains from the record k = 11663: census and searches (Lean `Float`, evidence only)

Sites p_i with charges q_i, the first two sites negative (a, b), the rest positive.
V = Σ q_i / |x - p_i|, W = Σ q_i / r_i³. A crest is an equilibrium with W ≤ 0 and Hessian index
2; `crestU` counts the distinct u = (1/ρ_a, 1/ρ_b) among crests (relative tolerance 10⁻⁸),
`strictU` the same for W < 0 only. A census is a multi-start capped Newton search in R³ with
Jacobi eigenvalues, plus a Newton search for ghosts (equilibria of
V4(x, w) = Σ q_i / √(|x - p_i|² + w²) with w ≠ 0); it prints the degree check, the Morse check
c - h + M4 - S4 = -1 - [Q > 0] and every equilibrium. Configuration files have lines
`site x y z q` (exactly five tokens; other lines are ignored).

One binary, the first argument picks the tool (`CFG` a configuration file, `S` the number of R³
Newton starts of each census, `OUT` an output prefix for `.cfg` files):

- `check CFG S S4 SEED`: full census with `S4` R⁴ ghost starts (records, flat and scaled copies).
- `grow CFG SEED TRIALS S TOPK OUT FLAT HZ`: add one positive charge (anchored at an
  equilibrium, a site or a random point), census each candidate, histogram of `crestU`, the best
  `TOPK` written to `OUT_i.cfg`; `FLAT = 1` puts the new site at height at most `HZ`, else in the
  plane.
- `climb CFG SEED STEPS S OUT FLAT`: plateau hill climb of the crest count.
- `tilt CFG SEED TRIALS S OUT`: heights for a coplanar configuration killing the first-order
  splitting A_j(h) = Σ q_i h_i / R_ij³ of chosen mirror crest pairs, scanning the size eps.
- `split CFG SEED TRIALS`: per mirror crest pair j, heights in the kernel of A_j; W/Σ|w| and
  index at the two halves.
- `split2 CFG SEED TRIALS OUT`: subsets T of mirror pairs, heights in the kernel of the rigid
  tilts and of A_j (j ∈ T); histogram of doubled pairs.
- `scan2 CFG Q X0 X1 Y0 Y1 NX NY S OUT Z0`: a new charge `Q` on an `NX` × `NY` grid in z = `Z0`.
- `sym SEED NA NP NR NC S OUT COP`: configurations symmetric under x ↦ -x (swapping a and b).
- `climbW CFG SEED STEPS S OUT`: climb with tie-break pushing the heavy index-2 point of
  smallest W/Σ|w| towards W < 0.
- `climbS CFG SEED STEPS S OUT`: climb with tie-break the smallest Newton-stall residual in the
  light region.
- `qscan CFG SEED NPOS NQ LQ0 LQ1 S OUT HZ`: `NPOS` random positions of a new charge, its
  charge on a log grid of `NQ` values 10^`LQ0` .. 10^`LQ1`, with continuation.
- `degen M SEED NSTART NUNF S OUT`: Levenberg-Marquardt for an equilibrium with vanishing
  Hessian, then `NUNF` random unfoldings.
- `symq SEED NS NQ S OUT`: symmetric family (axis charge and a mirror pair), fine charge scan.

Claims backed (see `README.md` in this directory; the agent's report is `reports/Lift.txt`):
F1 (records m = 2 .. 6, by `check`), F2 (nothing above m + 1: `grow`, `qscan`, `scan2`, `symq`,
`climb`, `climbW`, `climbS`), F3 (anatomy of k = 11663 and its flat and tripled-height copies,
by `check`), F4 (the q4 scan of the flat record, by `check`), F5 (pair doubling fails: `split`,
`split2`, `tilt`), P1 corollary (b) (`degen`). This is the agent's final cumulative tool
(`Search11.lean` of the source directory): every earlier binary `search`, `search2` ..
`search10` and the first checker `check` run a subset of the same code with the same output.

Written in the fifteenth session. Compile from `proofs/` to a binary under `$TMPDIR`, never in
the tree: `lake env lean -c $TMPDIR/search.c Max/Hypotheses/PolyMax/Scratch/Census/Lift/Search.lean`
and `leanc -O2 $TMPDIR/search.c -o $TMPDIR/search` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Lift.Search

structure V3 where
  x : Float
  y : Float
  z : Float
deriving Inhabited

namespace V3
@[inline] def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[inline] def sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
@[inline] def smul (s : Float) (a : V3) : V3 := ⟨s * a.x, s * a.y, s * a.z⟩
@[inline] def dot (a b : V3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
@[inline] def norm (a : V3) : Float := Float.sqrt (a.dot a)
@[inline] def cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
end V3

instance : Add V3 := ⟨V3.add⟩
instance : Sub V3 := ⟨V3.sub⟩
instance : HMul Float V3 V3 := ⟨V3.smul⟩

def zero3 : V3 := ⟨0.0, 0.0, 0.0⟩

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

/-- 10 ^ U(a, b) -/
def logU (a b : Float) : Rng Float := do
  let e ← unifIn a b
  return Float.pow 10.0 e

def gauss : Rng Float := do
  let u1 ← unif
  let u2 ← unif
  return Float.sqrt (-2.0 * Float.log (1.0 - u1)) * Float.cos (6.283185307179586 * u2)

def gvec : Rng V3 := do
  let a ← gauss
  let b ← gauss
  let c ← gauss
  return ⟨a, b, c⟩

def unitVec : Rng V3 := do
  let v ← gvec
  let n := v.norm
  if n < 1e-12 then return ⟨1.0, 0.0, 0.0⟩ else return (1.0 / n) * v

def inBall (r : Float) : Rng V3 := do
  let u ← unitVec
  let t ← unif
  return (r * Float.pow t (1.0 / 3.0)) * u

def cubePt : Rng V3 := do
  let a ← unifIn (-1.0) 1.0
  let b ← unifIn (-1.0) 1.0
  let c ← unifIn (-1.0) 1.0
  return ⟨a, b, c⟩

def randIdx (n : Nat) : Rng Nat := do
  let u ← unif
  let k := (u * n.toFloat).floor.toUInt64.toNat
  return if k ≥ n then n - 1 else k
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
def f3 (x : Float) : String := fmtE x 3
def v15 (v : V3) : String := s!"({f15 v.x}, {f15 v.y}, {f15 v.z})"
def v4 (v : V3) : String := s!"({fmtE v.x 4}, {fmtE v.y 4}, {fmtE v.z 4})"

/-! Generic census of equilibria of V = sum q_i/|x-p_i| in R^3 (Float evidence only), with
the R^4 ghost search for V4(x,w) = sum q_i / sqrt(|x-p_i|^2 + w^2).
Convention: sites 0 and 1 carry the two negative charges (a, b); the rest are positive. -/

structure Cfg where
  p : Array V3
  q : Array Float
deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.p.size
def Cfg.m (c : Cfg) : Nat := c.p.size - 2
def Cfg.Q (c : Cfg) : Float := c.q.foldl (· + ·) 0.0
def Cfg.centroid (c : Cfg) : V3 := Id.run do
  let mut s := zero3
  for x in c.p do s := s + x
  return (1.0 / c.n.toFloat) * s
def Cfg.scale (c : Cfg) : Float := Id.run do
  let g := c.centroid
  let mut r := 0.0
  for x in c.p do r := max r (x - g).norm
  return r
def Cfg.add (c : Cfg) (x : V3) (q : Float) : Cfg := ⟨c.p.push x, c.q.push q⟩

structure Jet where
  v : Float
  g : V3
  hxx : Float
  hyy : Float
  hzz : Float
  hxy : Float
  hxz : Float
  hyz : Float
  w : Float
  wabs : Float
  gs : Float
  dmin : Float
deriving Inhabited

def jet (c : Cfg) (x : V3) : Jet := Id.run do
  let mut v := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut gz := 0.0
  let mut hxx := 0.0
  let mut hyy := 0.0
  let mut hzz := 0.0
  let mut hxy := 0.0
  let mut hxz := 0.0
  let mut hyz := 0.0
  let mut w := 0.0
  let mut wa := 0.0
  let mut gs := 0.0
  let mut dm := 1e300
  for i in [0:c.p.size] do
    let q := c.q[i]!
    let d := x - c.p[i]!
    let r2 := d.dot d
    let r := Float.sqrt r2
    let ir := 1.0 / r
    let ir3 := ir * ir * ir
    let ir5 := ir3 * ir * ir
    v := v + q * ir
    gx := gx - q * d.x * ir3
    gy := gy - q * d.y * ir3
    gz := gz - q * d.z * ir3
    hxx := hxx + q * (3.0 * d.x * d.x * ir5 - ir3)
    hyy := hyy + q * (3.0 * d.y * d.y * ir5 - ir3)
    hzz := hzz + q * (3.0 * d.z * d.z * ir5 - ir3)
    hxy := hxy + q * (3.0 * d.x * d.y * ir5)
    hxz := hxz + q * (3.0 * d.x * d.z * ir5)
    hyz := hyz + q * (3.0 * d.y * d.z * ir5)
    w := w + q * ir3
    wa := wa + Float.abs q * ir3
    gs := gs + Float.abs q * ir * ir
    dm := min dm r
  return ⟨v, ⟨gx, gy, gz⟩, hxx, hyy, hzz, hxy, hxz, hyz, w, wa, gs, dm⟩

def Jet.det (j : Jet) : Float :=
  j.hxx * (j.hyy * j.hzz - j.hyz * j.hyz) - j.hxy * (j.hxy * j.hzz - j.hyz * j.hxz)
    + j.hxz * (j.hxy * j.hyz - j.hyy * j.hxz)

/-- solve H s = g (symmetric) by adjugate -/
def Jet.solve (j : Jet) : Option V3 :=
  let a := j.hxx; let b := j.hxy; let cc := j.hxz; let d := j.hyy; let e := j.hyz; let f := j.hzz
  let c00 := d * f - e * e
  let c01 := cc * e - b * f
  let c02 := b * e - cc * d
  let c11 := a * f - cc * cc
  let c12 := b * cc - a * e
  let c22 := a * d - b * b
  let det := a * c00 + b * c01 + cc * c02
  let sc := Float.abs a + Float.abs d + Float.abs f + Float.abs b + Float.abs cc + Float.abs e
  if Float.abs det < 1e-30 * sc * sc * sc || det.isNaN then none else
  let g := j.g
  some ⟨(c00 * g.x + c01 * g.y + c02 * g.z) / det,
        (c01 * g.x + c11 * g.y + c12 * g.z) / det,
        (c02 * g.x + c12 * g.y + c22 * g.z) / det⟩

/-- capped Newton; returns the converged point (relative residual < 1e-12) -/
def newton3 (c : Cfg) (x0 : V3) (far : Float) (maxIt : Nat := 120) : Option V3 := Id.run do
  let mut x := x0
  let mut good := 0
  for _ in [0:maxIt] do
    let j := jet c x
    let res := j.g.norm / j.gs
    if res.isNaN then return none
    if res < 1e-13 then
      good := good + 1
      if good ≥ 3 then return some x
    match j.solve with
    | none => return none
    | some s =>
      let sn := s.norm
      let cap := 0.5 * j.dmin
      let s := if sn > cap then (cap / sn) * s else s
      x := x - s
      if x.norm > far then return none
  let j := jet c x
  if j.g.norm / j.gs < 1e-11 then return some x else return none

/-! ## symmetric eigenvalues by cyclic Jacobi (general n) -/
def jacobiEig (a0 : Array (Array Float)) : Array Float := Id.run do
  let n := a0.size
  let mut a := a0
  for _ in [0:80] do
    let mut off := 0.0
    let mut tot := 0.0
    for i in [0:n] do
      for k in [0:n] do
        if i != k then off := off + a[i]![k]! * a[i]![k]!
        tot := tot + a[i]![k]! * a[i]![k]!
    if off <= 1e-30 * tot then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := a[p]![q]!
        if Float.abs apq > 1e-300 then
          let app := a[p]![p]!
          let aqq := a[q]![q]!
          let theta := (aqq - app) / (2.0 * apq)
          let t := (if theta >= 0.0 then 1.0 else -1.0) /
            (Float.abs theta + Float.sqrt (theta*theta + 1.0))
          let cs := 1.0 / Float.sqrt (t*t + 1.0)
          let sn := t * cs
          let mut b := a
          for k in [0:n] do
            let akp := a[k]![p]!
            let akq := a[k]![q]!
            b := b.set! k ((b[k]!.set! p (cs*akp - sn*akq)).set! q (sn*akp + cs*akq))
          let mut d := b
          for k in [0:n] do
            let bpk := b[p]![k]!
            let bqk := b[q]![k]!
            d := d.set! p (d[p]!.set! k (cs*bpk - sn*bqk))
            d := d.set! q (d[q]!.set! k (sn*bpk + cs*bqk))
          a := d
  let mut ev : Array Float := #[]
  for i in [0:n] do ev := ev.push a[i]![i]!
  return ev.qsort (· < ·)

def Jet.eig (j : Jet) : Array Float :=
  jacobiEig #[#[j.hxx, j.hxy, j.hxz], #[j.hxy, j.hyy, j.hyz], #[j.hxz, j.hyz, j.hzz]]

structure Eqm where
  x : V3
  idx : Nat         -- number of negative Hessian eigenvalues
  w : Float
  wrel : Float      -- W / sum |w_i|
  v : Float
  eig : Array Float
  ratio : Float     -- min|eig| / max|eig|
  ua : Float
  ub : Float
  hits : Nat
deriving Inhabited

def mkEqm (c : Cfg) (x : V3) : Eqm :=
  let j := jet c x
  let ev := j.eig
  let neg := ev.foldl (fun n e => if e < 0.0 then n + 1 else n) 0
  let mx := ev.foldl (fun m e => max m (Float.abs e)) 0.0
  let mn := ev.foldl (fun m e => min m (Float.abs e)) 1e300
  ⟨x, neg, j.w, j.w / j.wabs, j.v, ev, mn / mx, 1.0 / (x - c.p[0]!).norm,
    1.0 / (x - c.p[1]!).norm, 1⟩

/-- light: W <= 0 up to rounding (|W|/Wabs < 1e-10 is treated as W = 0) -/
def Eqm.zeroW (e : Eqm) : Bool := Float.abs e.wrel < 1e-10
def Eqm.light (e : Eqm) : Bool := e.w <= 0.0 || e.zeroW
def Eqm.strict (e : Eqm) : Bool := e.w < 0.0 && !e.zeroW
def Eqm.crest (e : Eqm) : Bool := e.light && e.idx == 2

/-! ## ghosts: equilibria of V4 with w != 0 -/
structure G4 where
  x : V3
  w : Float
deriving Inhabited

/-- gradient (4) and Hessian (4x4) of V4 -/
def jet4 (c : Cfg) (x : V3) (w : Float) :
    Array Float × Array (Array Float) × Float × Float × Float := Id.run do
  let mut g := #[0.0, 0.0, 0.0, 0.0]
  let mut h := #[#[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0], #[0.0,0.0,0.0,0.0]]
  let mut gs := 0.0
  let mut dm := 1e300
  let mut wsum := 0.0
  for i in [0:c.p.size] do
    let q := c.q[i]!
    let d3 := x - c.p[i]!
    let d := #[d3.x, d3.y, d3.z, w]
    let r := Float.sqrt (d3.dot d3 + w * w)
    let ir := 1.0 / r
    let ir3 := ir * ir * ir
    let ir5 := ir3 * ir * ir
    for a in [0:4] do
      g := g.set! a (g[a]! - q * d[a]! * ir3)
      for b in [0:4] do
        let del := if a == b then 1.0 else 0.0
        h := h.set! a (h[a]!.set! b (h[a]![b]! + q * (3.0 * d[a]! * d[b]! * ir5 - del * ir3)))
    gs := gs + Float.abs q * ir * ir
    dm := min dm r
    wsum := wsum + q * ir3
  return (g, h, gs, dm, wsum)

/-- Gaussian elimination with partial pivoting, n x n -/
def gsolve (a0 : Array (Array Float)) (b0 : Array Float) : Option (Array Float) := Id.run do
  let n := b0.size
  let mut a := a0
  let mut b := b0
  let mut sc := 0.0
  for i in [0:n] do
    for k in [0:n] do sc := max sc (Float.abs a[i]![k]!)
  for col in [0:n] do
    let mut piv := col
    for r in [col+1:n] do
      if Float.abs a[r]![col]! > Float.abs a[piv]![col]! then piv := r
    if Float.abs a[piv]![col]! < 1e-14 * sc then return none
    let tr := a[col]!
    a := (a.set! col a[piv]!).set! piv tr
    let tb := b[col]!
    b := (b.set! col b[piv]!).set! piv tb
    for r in [col+1:n] do
      let f := a[r]![col]! / a[col]![col]!
      let mut row := a[r]!
      for k in [col:n] do row := row.set! k (row[k]! - f * a[col]![k]!)
      a := a.set! r row
      b := b.set! r (b[r]! - f * b[col]!)
  let mut x := Array.replicate n 0.0
  for ii in [0:n] do
    let i := n - 1 - ii
    let mut s := b[i]!
    for k in [i+1:n] do s := s - a[i]![k]! * x[k]!
    x := x.set! i (s / a[i]![i]!)
  return some x

def newton4 (c : Cfg) (x0 : V3) (w0 : Float) (far : Float) : Option G4 := Id.run do
  let mut x := x0
  let mut w := w0
  let mut good := 0
  for _ in [0:150] do
    let (g, h, gs, dm, _) := jet4 c x w
    let gn := Float.sqrt (g.foldl (fun s t => s + t*t) 0.0)
    let res := gn / gs
    if res.isNaN then return none
    if res < 1e-13 then
      good := good + 1
      if good ≥ 3 then return some ⟨x, w⟩
    match gsolve h g with
    | none => return none
    | some s =>
      let sn := Float.sqrt (s.foldl (fun t u => t + u*u) 0.0)
      let cap := 0.5 * dm
      let f := if sn > cap then cap / sn else 1.0
      x := x - ⟨f * s[0]!, f * s[1]!, f * s[2]!⟩
      w := w - f * s[3]!
      if x.norm + Float.abs w > far then return none
  let (g, _, gs, _, _) := jet4 c x w
  let gn := Float.sqrt (g.foldl (fun s t => s + t*t) 0.0)
  if gn / gs < 1e-11 then return some ⟨x, w⟩ else return none

structure Ghost where
  x : V3
  w : Float
  idx : Nat
  ratio : Float
  eig : Array Float
deriving Inhabited

def mkGhost (c : Cfg) (g : G4) : Ghost :=
  let (_, h, _, _, _) := jet4 c g.x g.w
  let ev := jacobiEig h
  let neg := ev.foldl (fun n e => if e < 0.0 then n + 1 else n) 0
  let mx := ev.foldl (fun m e => max m (Float.abs e)) 0.0
  let mn := ev.foldl (fun m e => min m (Float.abs e)) 1e300
  ⟨g.x, Float.abs g.w, neg, mn / mx, ev⟩

/-! ## census -/
structure Census where
  eqs : Array Eqm
  ghosts : Array Ghost
  conv : Nat
  conv4 : Nat
deriving Inhabited

def Census.crests (r : Census) : Array Eqm := r.eqs.filter (·.crest)

/-- u-point dedup of crests (mirror pairs give the same u) -/
def Census.crestU (r : Census) : Nat := Id.run do
  let cs := r.crests
  let mut us : Array (Float × Float) := #[]
  for e in cs do
    if !(us.any fun (a, b) =>
        Float.abs (a - e.ua) < 1e-8 * e.ua && Float.abs (b - e.ub) < 1e-8 * e.ub) then
      us := us.push (e.ua, e.ub)
  return us.size

def Census.strictU (r : Census) : Nat := Id.run do
  let cs := r.crests.filter (·.strict)
  let mut us : Array (Float × Float) := #[]
  for e in cs do
    if !(us.any fun (a, b) =>
        Float.abs (a - e.ua) < 1e-8 * e.ua && Float.abs (b - e.ub) < 1e-8 * e.ub) then
      us := us.push (e.ua, e.ub)
  return us.size

def Census.n1 (r : Census) : Nat := (r.eqs.filter (·.idx == 1)).size
def Census.n2 (r : Census) : Nat := (r.eqs.filter (·.idx == 2)).size
def Census.nOther (r : Census) : Nat := (r.eqs.filter fun e => e.idx != 1 && e.idx != 2).size
def Census.h (r : Census) : Nat := (r.eqs.filter fun e => e.idx == 1 && e.strict).size
def Census.cStrict (r : Census) : Nat := (r.eqs.filter fun e => e.idx == 2 && e.strict).size
def Census.nZeroW (r : Census) : Nat := (r.eqs.filter (·.zeroW)).size
def Census.M4 (r : Census) : Nat := (r.ghosts.filter fun g => g.idx % 2 == 0).size
def Census.S4 (r : Census) : Nat := (r.ghosts.filter fun g => g.idx % 2 == 1).size
def Census.minRatio (r : Census) : Float := r.eqs.foldl (fun m e => min m e.ratio) 1.0
def Census.minRatioCrest (r : Census) : Float := r.crests.foldl (fun m e => min m e.ratio) 1.0
def Census.minRatio4 (r : Census) : Float := r.ghosts.foldl (fun m e => min m e.ratio) 1.0

def sgnQ (c : Cfg) : Int := if c.Q > 0.0 then 1 else if c.Q < 0.0 then -1 else 0
/-- degree identity: #idx1 - #idx2 = sign Q - (m - 2) -/
def Census.degOK (c : Cfg) (r : Census) : Bool :=
  r.nOther == 0 && (Int.ofNat r.n1 - Int.ofNat r.n2 == sgnQ c - (Int.ofNat c.m - 2))
/-- Morse (R^4 Poincare-Hopf): c - h + M4 - S4 = -1 - [Q>0]; c, h with W<0 strictly -/
def Census.morseLHS (r : Census) : Int :=
  Int.ofNat r.cStrict - Int.ofNat r.h + Int.ofNat r.M4 - Int.ofNat r.S4
def Census.morseRHS (c : Cfg) : Int := if c.Q > 0.0 then -2 else -1
def Census.morseOK (c : Cfg) (r : Census) : Bool := r.nZeroW == 0 && r.morseLHS == Census.morseRHS c

def startPt (c : Cfg) (g : V3) (L : Float) (zsc : Float) : Rng V3 := do
  let k ← randIdx 4
  if k ≤ 1 then
    let i ← randIdx c.n
    let r ← unifIn (-7.0) 0.5
    let u ← unitVec
    return c.p[i]! + (L * Float.exp r) * u
  else if k == 2 then
    let a ← unifIn (-2.5) 2.5
    let b ← unifIn (-2.5) 2.5
    let s ← unifIn (-1.0) 1.0
    let e ← unifIn (-9.0) 0.0
    return g + ⟨a * L, b * L, zsc + s * L * Float.exp e⟩
  else
    -- between two sites
    let i ← randIdx c.n
    let j ← randIdx c.n
    let t ← unifIn (-0.5) 1.5
    let u ← unitVec
    let r ← unifIn (-6.0) (-0.5)
    return c.p[i]! + t * (c.p[j]! - c.p[i]!) + (L * Float.exp r) * u

def insertEq (c : Cfg) (es : Array Eqm) (x : V3) : Array Eqm := Id.run do
  let j := jet c x
  let tol := 1e-7 * j.dmin
  for k in [0:es.size] do
    if (es[k]!.x - x).norm < tol then
      return es.set! k { es[k]! with hits := es[k]!.hits + 1 }
  return es.push (mkEqm c x)

def insertGhost (c : Cfg) (gs : Array Ghost) (g : G4) : Array Ghost := Id.run do
  let (_, _, _, dm, _) := jet4 c g.x g.w
  if Float.abs g.w < 1e-7 * dm then return gs
  let tol := 1e-7 * dm
  for k in [0:gs.size] do
    let o := gs[k]!
    if (o.x - g.x).norm + Float.abs (o.w - Float.abs g.w) < tol then return gs
  return gs.push (mkGhost c g)

def census (c : Cfg) (S S4 : Nat) (seed : UInt64) (extra : Array V3 := #[]) : Census := Id.run do
  let g := c.centroid
  let L := c.scale
  let far := 1e3 * (L + g.norm)
  let mut zsc := 0.0
  for x in c.p do zsc := zsc + x.z
  zsc := zsc / c.n.toFloat
  let mut st := seed
  let mut es : Array Eqm := #[]
  let mut conv := 0
  for x0 in extra do
    match newton3 c x0 far with
    | some x => es := insertEq c es x; conv := conv + 1
    | none => pure ()
  for _ in [0:S] do
    let (x0, st') := (startPt c g L zsc).run st
    st := st'
    match newton3 c x0 far with
    | some x => es := insertEq c es x; conv := conv + 1
    | none => pure ()
  let mut gh : Array Ghost := #[]
  let mut conv4 := 0
  for k in [0:S4] do
    let (x0, st') := (startPt c g L zsc).run st
    st := st'
    let (e, st'') := (unifIn (-7.0) 0.5).run st
    st := st''
    -- also start near found equilibria
    let x1 := if k % 3 == 0 && es.size > 0 then es[k % es.size]!.x else x0
    match newton4 c x1 (L * Float.exp e) far with
    | some g4 => gh := insertGhost c gh g4; conv4 := conv4 + 1
    | none => pure ()
  return ⟨es, gh, conv, conv4⟩

/-! ## printing and I/O -/
def fmtCfg (c : Cfg) : String := Id.run do
  let mut s := ""
  for i in [0:c.n] do
    let p := c.p[i]!
    s := s ++ s!"site {fmtE p.x 17} {fmtE p.y 17} {fmtE p.z 17} {fmtE c.q[i]! 17}\n"
  return s

def cfg15 (c : Cfg) : String := Id.run do
  let mut s := ""
  for i in [0:c.n] do
    s := s ++ s!"    p{i+1} = {v15 c.p[i]!}  q{i+1} = {f15 c.q[i]!}\n"
  return s ++ s!"    Q = {f15 c.Q}\n"

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.trimAscii.copy.toList
  let mut i := 0
  let mut neg := false
  if cs.length == 0 then return none
  if cs[0]! == '-' then neg := true; i := 1
  else if cs[0]! == '+' then i := 1
  let mut man : Nat := 0
  let mut dexp : Int := 0
  let mut seenDot := false
  let mut nd := 0
  while i < cs.length && (cs[i]!.isDigit || cs[i]! == '.') do
    if cs[i]! == '.' then seenDot := true
    else
      man := man * 10 + (cs[i]!.toNat - '0'.toNat)
      nd := nd + 1
      if seenDot then dexp := dexp - 1
    i := i + 1
  if nd == 0 then return none
  if i < cs.length && (cs[i]! == 'e' || cs[i]! == 'E') then
    i := i + 1
    let mut eneg := false
    if i < cs.length && cs[i]! == '-' then eneg := true; i := i + 1
    else if i < cs.length && cs[i]! == '+' then i := i + 1
    let mut ev : Nat := 0
    while i < cs.length && cs[i]!.isDigit do
      ev := ev * 10 + (cs[i]!.toNat - '0'.toNat)
      i := i + 1
    dexp := dexp + (if eneg then -Int.ofNat ev else Int.ofNat ev)
  let f := if dexp >= 0 then Float.ofScientific man false dexp.toNat
    else Float.ofScientific man true (-dexp).toNat
  return some (if neg then -f else f)

def parseCfg (txt : String) : Cfg := Id.run do
  let mut c : Cfg := ⟨#[], #[]⟩
  for ln in txt.splitOn "\n" do
    let ws := (ln.splitOn " ").filter (· != "")
    if ws.length == 5 && ws[0]! == "site" then
      let xs := (ws.drop 1).map fun t => (parseFloat t).getD 0.0
      c := c.add ⟨xs[0]!, xs[1]!, xs[2]!⟩ xs[3]!
  return c

def printCensus (c : Cfg) (r : Census) (full : Bool) : IO Unit := do
  IO.println (s!"  m={c.m} Q={f15 c.Q} converged={r.conv} distinct={r.eqs.size} " ++
    s!"idx1={r.n1} idx2={r.n2} other={r.nOther} light-idx1(W<0) h={r.h} " ++
    s!"crests(W<0)={r.cStrict} zeroW={r.nZeroW} crestU={r.crestU} strictU={r.strictU}")
  IO.println (s!"  degree check: #idx1-#idx2 = {Int.ofNat r.n1 - Int.ofNat r.n2} vs " ++
    s!"signQ-(m-2) = {sgnQ c - (Int.ofNat c.m - 2)} -> {r.degOK c}")
  IO.println (s!"  ghosts (w>0 reps): {r.ghosts.size} M4(even idx)={r.M4} " ++
    s!"S4(odd idx)={r.S4} conv4={r.conv4} minRatio4={f3 r.minRatio4}")
  IO.println (s!"  Morse: c-h+M4-S4 = {r.morseLHS} vs -1-[Q>0] = {Census.morseRHS c} -> " ++
    s!"{r.morseOK c}")
  IO.println (s!"  min|eig|/max|eig| over all eqs = {f3 r.minRatio}, " ++
    s!"over crests = {f3 r.minRatioCrest}")
  if full then
    let sorted := r.eqs.qsort (fun a b => a.x.x < b.x.x)
    for e in sorted do
      let tag := if e.crest then "CREST" else if e.light then "light" else "heavy"
      IO.println (s!"    {tag} idx={e.idx} x={v15 e.x} W={f15 e.w} W/sum|w|={f15 e.wrel} " ++
        s!"V={f15 e.v} eig=({f15 e.eig[0]!}, {f15 e.eig[1]!}, {f15 e.eig[2]!}) " ++
        s!"ratio={f3 e.ratio} u=({f15 e.ua}, {f15 e.ub}) hits={e.hits}")
    for gg in r.ghosts do
      IO.println (s!"    ghost idx4={gg.idx} x={v15 gg.x} w=+-{f15 gg.w} " ++
        s!"eig=({f3 gg.eig[0]!}, {f3 gg.eig[1]!}, {f3 gg.eig[2]!}, {f3 gg.eig[3]!}) " ++
        s!"ratio={f3 gg.ratio}")

/-! grow: add one positive charge to a configuration (many trials), census each candidate.
    climb: plateau hill climb of the crest count. -/

structure Score where
  cu : Nat
  su : Nat
  ok : Bool
  mr : Float     -- min ratio over crests
  mrAll : Float
deriving Inhabited

def scoreOf (c : Cfg) (r : Census) : Score :=
  ⟨r.crestU, r.strictU, r.degOK c && r.minRatio > 1e-4, r.minRatioCrest, r.minRatio⟩

def better (a b : Score) : Bool :=
  a.ok && (!b.ok || a.cu > b.cu || (a.cu == b.cu && a.su > b.su) ||
    (a.cu == b.cu && a.su == b.su && a.mr > b.mr))

def eqPts (r : Census) : Array V3 := r.eqs.map (·.x)

def pickAnchor (c : Cfg) (r : Census) : Rng (V3 × Float × Float) := do
  -- returns anchor point, local length d, local charge scale
  let k ← randIdx 10
  if k < 6 && r.eqs.size > 0 then
    let i ← randIdx r.eqs.size
    let e := r.eqs[i]!
    let j := jet c e.x
    return (e.x, j.dmin, j.wabs * j.dmin * j.dmin * j.dmin)
  else if k < 8 then
    let i ← randIdx c.n
    let p := c.p[i]!
    -- distance to the nearest other site
    let mut d := 1e300
    for j in [0:c.n] do
      if j != i then d := min d (c.p[j]! - p).norm
    return (p, d, Float.abs c.q[i]!)
  else
    -- random point in the bounding box of the equilibria and sites
    let mut lo : V3 := c.p[0]!
    let mut hi : V3 := c.p[0]!
    for x in c.p ++ eqPts r do
      lo := ⟨min lo.x x.x, min lo.y x.y, min lo.z x.z⟩
      hi := ⟨max hi.x x.x, max hi.y x.y, max hi.z x.z⟩
    let a ← unif
    let b ← unif
    let x : V3 := ⟨lo.x + a * (hi.x - lo.x), lo.y + b * (hi.y - lo.y), 0.0⟩
    let j := jet c x
    return (x, j.dmin, j.wabs * j.dmin * j.dmin * j.dmin)

/-- flat: 0 = new site at z = 0; 1 = z = U(-1,1) * hs; 2 = full 3-D offsets allowed -/
def candidate (c : Cfg) (r : Census) (flat : Nat) (hs : Float) : Rng (V3 × Float) := do
  let (a, d, qs) ← pickAnchor c r
  let lo ← unifIn (-7.0) (-0.3)
  let u ← unitVec
  let off := (d * Float.exp lo) * u
  let mut x := a + off
  let s ← unifIn (-1.0) 1.0
  if flat == 0 then x := ⟨x.x, x.y, 0.0⟩
  else if flat == 1 then x := ⟨x.x, x.y, s * hs⟩
  let le ← unifIn (-12.0) 1.0
  let q := qs * Float.exp le
  return (x, q)

def growMain (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let nt := args[2]!.toNat!
  let S := args[3]!.toNat!
  let topK := args[4]!.toNat!
  let outp := args[5]!
  let flat := args[6]!.toNat!
  let hs := (parseFloat args[7]!).getD 1e-4
  let r0 := census c (3 * S) 0 (seed + 77)
  IO.println s!"grow from {args[0]!}: parent census"
  printCensus c r0 false
  let mut st : UInt64 := seed * 7919 + 13
  let mut best : Array (Score × Cfg) := #[]
  let mut hist : Array Nat := Array.replicate 20 0
  for t in [0:nt] do
    let ((x, q), st') := (candidate c r0 flat hs).run st
    st := st'
    let c2 := c.add x q
    let r := census c2 S 0 (seed * 1000003 + t.toUInt64) (eqPts r0 ++ #[x + ⟨1e-3, 0.0, 0.0⟩])
    let sc := scoreOf c2 r
    if sc.ok then hist := hist.set! (min sc.cu 19) (hist[min sc.cu 19]! + 1)
    if sc.ok then
      -- keep the topK
      let worst := if best.size < topK then none else some best[best.size - 1]!.1
      let keep := match worst with | none => true | some w => better sc w
      if keep then
        if best.size == 0 || better sc best[0]!.1 then
          IO.println (s!"  trial {t}: crestU={sc.cu} strictU={sc.su} " ++
            s!"minRatioCrest={f3 sc.mr} minRatio={f3 sc.mrAll} new site {v15 x} q={f15 q}")
          (← IO.getStdout).flush
        best := (best.push (sc, c2)).qsort (fun a b => better a.1 b.1)
        if best.size > topK then best := best.pop
  IO.println s!"  histogram of crestU over ok candidates: {hist.toList.take 10}"
  for i in [0:best.size] do
    let (sc, cb) := best[i]!
    IO.FS.writeFile s!"{outp}_{i}.cfg" (fmtCfg cb)
    IO.println (s!"  best {i}: crestU={sc.cu} strictU={sc.su} minRatioCrest={f3 sc.mr} " ++
      s!"-> {outp}_{i}.cfg")

def perturb (c : Cfg) (flat : Nat) : Rng Cfg := do
  let L := c.scale
  let k ← randIdx 10
  let i ← randIdx c.n
  let mut p := c.p
  let mut q := c.q
  if k < 4 then
    let s ← unifIn (-5.0) (-1.0)
    let a ← gauss
    let b ← gauss
    p := p.set! i (p[i]! + ⟨L * Float.pow 10.0 s * a, L * Float.pow 10.0 s * b, 0.0⟩)
  else if k < 6 then
    if flat != 0 then
      let s ← unifIn (-7.0) (-2.0)
      let a ← gauss
      p := p.set! i (p[i]! + ⟨0.0, 0.0, L * Float.pow 10.0 s * a⟩)
    else
      let s ← unifIn (-4.0) 0.0
      let a ← gauss
      q := q.set! i (q[i]! * Float.exp (Float.pow 10.0 s * a))
  else if k < 9 then
    let s ← unifIn (-4.0) 0.0
    let a ← gauss
    q := q.set! i (q[i]! * Float.exp (Float.pow 10.0 s * a))
  else
    let s ← unifIn (-5.0) (-2.0)
    for j in [0:c.n] do
      let a ← gauss
      let b ← gauss
      let e ← gauss
      let hz ← gauss
      let dz := if flat != 0 then L * Float.pow 10.0 (s - 2.0) * hz else 0.0
      p := p.set! j (p[j]! + ⟨L * Float.pow 10.0 s * a, L * Float.pow 10.0 s * b, dz⟩)
      q := q.set! j (q[j]! * Float.exp (Float.pow 10.0 s * e))
  -- keep scale: charge 0..1 negative, others positive (multiplicative changes keep signs)
  return ⟨p, q⟩

def climbMain (args : List String) : IO Unit := do
  let c0 ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let steps := args[2]!.toNat!
  let S := args[3]!.toNat!
  let outp := args[4]!
  let flat := args[5]!.toNat!
  let mut c := c0
  let mut r := census c (3 * S) 0 (seed + 5)
  let mut sc := scoreOf c r
  IO.println s!"climb from {args[0]!}: start crestU={sc.cu} strictU={sc.su} ok={sc.ok}"
  let mut st : UInt64 := seed * 104729 + 3
  let mut bestCu := sc.cu
  let mut acc := 0
  for t in [0:steps] do
    let (c2, st') := (perturb c flat).run st
    st := st'
    let r2 := census c2 S 0 (seed * 999983 + t.toUInt64) (eqPts r)
    let s2 := scoreOf c2 r2
    if s2.ok && (s2.cu > sc.cu || (s2.cu == sc.cu && s2.su >= sc.su)) then
      c := c2; r := r2; sc := s2; acc := acc + 1
      if s2.cu > bestCu then
        -- confirm with a bigger census
        let rc := census c2 (4 * S) 0 (seed * 31 + t.toUInt64) (eqPts r2)
        let sconf := scoreOf c2 rc
        IO.println (s!"  step {t}: crestU {bestCu} -> {s2.cu} (strict {s2.su}); " ++
          s!"confirm crestU={sconf.cu} ok={sconf.ok} minRatioCrest={f3 sconf.mr}")
        (← IO.getStdout).flush
        bestCu := s2.cu
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c)
  IO.println s!"  accepted {acc} of {steps}; final crestU={sc.cu} strictU={sc.su}"
  IO.FS.writeFile s!"{outp}_final.cfg" (fmtCfg c)
  printCensus c r true

def mainX (args : List String) : IO Unit := do
  match args with
  | "grow" :: rest => growMain rest
  | "climb" :: rest => climbMain rest
  | "check" :: f :: s :: s4 :: sd :: _ =>
    let c ← parseCfg <$> IO.FS.readFile f
    IO.println s!"config {f}:"
    IO.print (cfg15 c)
    let r := census c s.toNat! s4.toNat! sd.toNat!.toUInt64
    printCensus c r true
  | _ => IO.println "usage"

/-! split: for each mirror crest pair j, heights in the kernel of A_j (non-rigid part), scan eps,
    report W/sum|w| and index at the two halves (Newton from (x_j, y_j, +-z_j)). -/
def splitMain (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let ntr := args[2]!.toNat!
  let L := c.scale
  let r0 := census c 6000 0 (seed + 1)
  printCensus c r0 false
  let pairs := r0.eqs.filter fun e => e.crest && e.zeroW && e.x.z > 0.0
  let avec : Array (Array Float) := pairs.map fun e =>
    (Array.range c.n).map fun i => c.q[i]! / Float.pow (e.x - c.p[i]!).norm 3.0
  -- rigid directions: 1, x_i, y_i
  let rig : Array (Array Float) := #[(Array.range c.n).map (fun _ => 1.0),
     (Array.range c.n).map (fun i => c.p[i]!.x), (Array.range c.n).map (fun i => c.p[i]!.y)]
  let gs (vs : Array (Array Float)) : Array (Array Float) := Id.run do
    let mut Bs : Array (Array Float) := #[]
    for a in vs do
      let mut v := a
      for b in Bs do
        let d := (Array.range c.n).foldl (fun s i => s + v[i]! * b[i]!) 0.0
        v := (Array.range c.n).map fun i => v[i]! - d * b[i]!
      let nv := Float.sqrt (v.foldl (fun s x => s + x * x) 0.0)
      if nv > 1e-12 then Bs := Bs.push (v.map (· / nv))
    return Bs
  let mut st := seed
  for j in [0:pairs.size] do
    IO.println s!"pair {j}: x={v15 pairs[j]!.x}"
    for tr in [0:ntr] do
      let Bs := gs (rig ++ #[avec[j]!])
      let mut h : Array Float := #[]
      for _ in [0:c.n] do
        let (g, s') := gauss.run st
        st := s'
        h := h.push g
      for b in Bs do
        let d := (Array.range c.n).foldl (fun s i => s + h[i]! * b[i]!) 0.0
        h := (Array.range c.n).map fun i => h[i]! - d * b[i]!
      let hm := h.foldl (fun m x => max m (Float.abs x)) 0.0
      h := h.map (· / hm)
      IO.println s!"  trial {tr} h={h.toList.map f3}"
      for le in [-4.0, -3.5, -3.0, -2.5, -2.0, -1.5] do
        let eps := L * Float.pow 10.0 le
        let p2 := (Array.range c.n).map fun i => (⟨c.p[i]!.x, c.p[i]!.y, eps * h[i]!⟩ : V3)
        let c2 : Cfg := ⟨p2, c.q⟩
        let far := 1e3
        let mut line := s!"    eps={f3 eps}:"
        for sg in [1.0, -1.0] do
          let x0 := pairs[j]!.x
          match newton3 c2 ⟨x0.x, x0.y, sg * x0.z⟩ far with
          | some x =>
            let e := mkEqm c2 x
            line := line ++ s!" [{if sg > 0.0 then "+" else "-"} idx={e.idx} " ++
              s!"W/|w|={f3 e.wrel} z={f3 x.z}]"
          | none => line := line ++ " [none]"
        let ex := eqPts r0 ++ (eqPts r0).map (fun x => (⟨x.x, x.y, -x.z⟩ : V3))
        let r := census c2 1500 0 (seed + tr.toUInt64) ex
        line := line ++ s!" census strictU={r.strictU} deg={r.degOK c2}"
        IO.println line

/-! split2: for subsets T of mirror crest pairs, random heights h in the kernel of the rigid
    tilts and of A_j (j in T); count halves with W < 0; full census of the best. -/
def gsOrth (n : Nat) (vs : Array (Array Float)) : Array (Array Float) := Id.run do
  let mut Bs : Array (Array Float) := #[]
  for a in vs do
    let mut v := a
    for b in Bs do
      let d := (Array.range n).foldl (fun s i => s + v[i]! * b[i]!) 0.0
      v := (Array.range n).map fun i => v[i]! - d * b[i]!
    let nv := Float.sqrt (v.foldl (fun s x => s + x * x) 0.0)
    if nv > 1e-10 then Bs := Bs.push (v.map (· / nv))
  return Bs

def halfW (c2 : Cfg) (x0 : V3) (sg : Float) : Option Eqm :=
  match newton3 c2 ⟨x0.x, x0.y, sg * x0.z⟩ 1e3 with
  | some x => some (mkEqm c2 x)
  | none => none

def split2Main (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let ntr := args[2]!.toNat!
  let outp := args[3]!
  let n := c.n
  let L := c.scale
  let r0 := census c 6000 0 (seed + 1)
  printCensus c r0 false
  let pairs := r0.eqs.filter fun e => e.crest && e.zeroW && e.x.z > 0.0
  let np := pairs.size
  IO.println s!"pairs: {np}"
  let avec : Array (Array Float) := pairs.map fun e =>
    (Array.range n).map fun i => c.q[i]! / Float.pow (e.x - c.p[i]!).norm 3.0
  let rig : Array (Array Float) := #[(Array.range n).map (fun _ => 1.0),
     (Array.range n).map (fun i => c.p[i]!.x), (Array.range n).map (fun i => c.p[i]!.y)]
  let mut st := seed
  let mut bestAll := 0
  for mask in [1:(1 <<< np)] do
    let T := (List.range np).filter fun j => (mask >>> j) % 2 == 1
    if T.length + 1 > c.m then continue
    let Bs := gsOrth n (rig ++ (T.toArray.map fun j => avec[j]!))
    let mut bestT := 0
    let mut doubledHist := Array.replicate (np + 1) 0
    for tr in [0:ntr] do
      let mut h : Array Float := #[]
      for _ in [0:n] do
        let (g, s') := gauss.run st
        st := s'
        h := h.push g
      for b in Bs do
        let d := (Array.range n).foldl (fun s i => s + h[i]! * b[i]!) 0.0
        h := (Array.range n).map fun i => h[i]! - d * b[i]!
      let hm := h.foldl (fun m x => max m (Float.abs x)) 0.0
      if hm < 1e-12 then continue
      h := h.map (· / hm)
      let (le, s') := (unifIn (-3.5) (-1.5)).run st
      st := s'
      let eps := L * Float.pow 10.0 le
      let p2 := (Array.range n).map fun i => (⟨c.p[i]!.x, c.p[i]!.y, eps * h[i]!⟩ : V3)
      let c2 : Cfg := ⟨p2, c.q⟩
      -- doubled pairs in T
      let mut nd := 0
      for j in T do
        match halfW c2 pairs[j]!.x 1.0, halfW c2 pairs[j]!.x (-1.0) with
        | some a, some b =>
          if a.crest && a.strict && b.crest && b.strict && (a.x - b.x).norm > 1e-6 then nd := nd + 1
        | _, _ => pure ()
      doubledHist := doubledHist.set! nd (doubledHist[nd]! + 1)
      if nd > 0 && nd + np + 2 > bestT then
        let ex := eqPts r0 ++ (eqPts r0).map (fun x => (⟨x.x, x.y, -x.z⟩ : V3))
        let r := census c2 2000 0 (seed + tr.toUInt64) ex
        let sc := scoreOf c2 r
        if sc.ok && sc.su > bestT then
          bestT := sc.su
          IO.println (s!"  T={T} trial {tr} eps={f3 eps} doubled={nd} " ++
            s!"census strictU={sc.su} minRatioCrest={f3 sc.mr} minRatio={f3 sc.mrAll}")
          (← IO.getStdout).flush
          if sc.su > bestAll then
            bestAll := sc.su
            IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c2)
    IO.println s!" T={T}: histogram of doubled pairs {doubledHist.toList}, best census {bestT}"
    (← IO.getStdout).flush
  IO.println s!"best overall strict crests {bestAll}"

/-! scan2: add one charge q at the points of a grid in the plane z = z0; census each. -/
def scan2Main (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let q := (parseFloat args[1]!).get!
  let x0 := (parseFloat args[2]!).get!
  let x1 := (parseFloat args[3]!).get!
  let y0 := (parseFloat args[4]!).get!
  let y1 := (parseFloat args[5]!).get!
  let nx := args[6]!.toNat!
  let ny := args[7]!.toNat!
  let S := args[8]!.toNat!
  let outp := args[9]!
  let z0 := (parseFloat args[10]!).get!
  let r0 := census c (3 * S) 0 5
  let mut best := 0
  let mut hist := Array.replicate 20 0
  for i in [0:nx] do
    let mut row := ""
    for j in [0:ny] do
      let x : V3 := ⟨x0 + (x1 - x0) * i.toFloat / (nx - 1).toFloat,
        y0 + (y1 - y0) * j.toFloat / (ny - 1).toFloat, z0⟩
      let c2 := c.add x q
      let r := census c2 S 0 (i * 1000 + j).toUInt64 (eqPts r0)
      let sc := scoreOf c2 r
      let k := if sc.ok then sc.cu else 0
      hist := hist.set! (min k 19) (hist[min k 19]! + 1)
      row := row ++ (if sc.ok then toString sc.cu else "?")
      if sc.ok && sc.cu > best then
        best := sc.cu
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c2)
      if sc.ok && sc.cu ≥ best then
        IO.println s!"  hit crestU={sc.cu} strictU={sc.su} at {v15 x} minRatioCrest={f3 sc.mr}"
    IO.println s!"row {i}: {row}"
    (← IO.getStdout).flush
  IO.println s!"histogram {hist.toList.take 10} best {best}"

/-! sym: configurations symmetric under x -> -x, a = (-1,0,0), b = (1,0,0), alpha = beta = 1;
    nA positive charges on the plane x = 0, nP mirror pairs. Random search then plateau climb. -/
structure SymP where
  ax : Array (Float × Float × Float)       -- (y, z, q) on x = 0
  pr : Array (Float × Float × Float × Float) -- (x, y, z, q) and its mirror (-x, y, z, q)
deriving Inhabited

def SymP.cfg (s : SymP) : Cfg := Id.run do
  let mut c : Cfg := ⟨#[⟨-1.0, 0.0, 0.0⟩, ⟨1.0, 0.0, 0.0⟩], #[-1.0, -1.0]⟩
  for (y, z, q) in s.ax do c := c.add ⟨0.0, y, z⟩ q
  for (x, y, z, q) in s.pr do
    c := c.add ⟨x, y, z⟩ q
    c := c.add ⟨-x, y, z⟩ q
  return c

def randSym (nA nP : Nat) (cop : Bool) : Rng SymP := do
  let mut ax := #[]
  for _ in [0:nA] do
    let sgn ← unif
    let ly ← unifIn (-1.0) 1.0
    let y := (if sgn < 0.5 then -1.0 else 1.0) * Float.pow 10.0 ly
    let z ← unifIn (-1.0) 1.0
    let lq ← unifIn (-1.0) 2.0
    ax := ax.push (y, (if cop then 0.0 else z), Float.pow 10.0 lq)
  let mut pr := #[]
  for _ in [0:nP] do
    let x ← unifIn 0.05 2.5
    let y ← unifIn (-3.0) 3.0
    let z ← unifIn (-1.0) 1.0
    let lq ← unifIn (-5.0) 1.0
    pr := pr.push (x, y, (if cop then 0.0 else z), Float.pow 10.0 lq)
  return ⟨ax, pr⟩

def pertSym (s : SymP) (cop : Bool) : Rng SymP := do
  let ls ← unifIn (-4.0) (-0.5)
  let sig := Float.pow 10.0 ls
  let k ← randIdx (s.ax.size + s.pr.size)
  let mut ax := s.ax
  let mut pr := s.pr
  let g1 ← gauss
  let g2 ← gauss
  let g3 ← gauss
  let g4 ← gauss
  if k < s.ax.size then
    let (y, z, q) := ax[k]!
    ax := ax.set! k (y + sig * g1 * (1.0 + Float.abs y), (if cop then 0.0 else z + sig * g2),
      q * Float.exp (sig * g3))
  else
    let j := k - s.ax.size
    let (x, y, z, q) := pr[j]!
    pr := pr.set! j (Float.abs (x + sig * g1), y + sig * g2,
      (if cop then 0.0 else z + sig * g4), q * Float.exp (sig * 3.0 * g3))
  return ⟨ax, pr⟩

def symMain (args : List String) : IO Unit := do
  let seed := args[0]!.toNat!.toUInt64
  let nA := args[1]!.toNat!
  let nP := args[2]!.toNat!
  let nR := args[3]!.toNat!
  let nC := args[4]!.toNat!
  let S := args[5]!.toNat!
  let outp := args[6]!
  let cop := args[7]! == "1"
  let mut st : UInt64 := seed * 2862933555777941757 + 3037000493
  let mut best : SymP := default
  let mut bsc : Score := ⟨0, 0, false, 0.0, 0.0⟩
  let mut bres : Census := default
  let mut hist := Array.replicate 20 0
  for t in [0:nR] do
    let (s, st') := (randSym nA nP cop).run st
    st := st'
    let c := s.cfg
    let r := census c S 0 (seed + t.toUInt64)
    let sc := scoreOf c r
    if sc.ok then hist := hist.set! (min sc.cu 19) (hist[min sc.cu 19]! + 1)
    if better sc bsc then
      best := s; bsc := sc; bres := r
      IO.println s!"  random {t}: crestU={sc.cu} strictU={sc.su} minRatioCrest={f3 sc.mr}"
      (← IO.getStdout).flush
  IO.println s!"random phase histogram {hist.toList.take 12}"
  IO.FS.writeFile s!"{outp}_rand.cfg" (fmtCfg best.cfg)
  let mut cur := best
  let mut csc := bsc
  let mut cres := bres
  for t in [0:nC] do
    let (s, st') := (pertSym cur cop).run st
    st := st'
    let c := s.cfg
    let r := census c S 0 (seed * 77 + t.toUInt64) (eqPts cres)
    let sc := scoreOf c r
    if sc.ok && (sc.cu > csc.cu || (sc.cu == csc.cu && sc.su >= csc.su)) then
      if sc.cu > csc.cu then
        IO.println (s!"  climb {t}: crestU {csc.cu} -> {sc.cu} strictU={sc.su} " ++
          s!"minRatioCrest={f3 sc.mr}")
        (← IO.getStdout).flush
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c)
      cur := s; csc := sc; cres := r
  IO.println s!"final crestU={csc.cu} strictU={csc.su}"
  IO.FS.writeFile s!"{outp}_final.cfg" (fmtCfg cur.cfg)

/-! climbW: crest count first; tiebreak: push the heavy index-2 equilibrium with the smallest
    W/sum|w| towards W < 0 (it becomes a crest when W crosses 0; m >= 3 only, via a ghost). -/
def heavyT (r : Census) : Float :=
  r.eqs.foldl (fun t e => if e.idx == 2 && !e.light then min t e.wrel else t) 1.0

def pert3 (c : Cfg) : Rng Cfg := do
  let L := c.scale
  let k ← randIdx 10
  let i ← randIdx c.n
  let mut p := c.p
  let mut q := c.q
  let s ← unifIn (-5.0) (-1.0)
  let sg := L * Float.pow 10.0 s
  let a ← gauss
  let b ← gauss
  let e ← gauss
  if k < 4 then
    p := p.set! i (p[i]! + ⟨sg * a, sg * b, sg * e⟩)
  else if k < 6 then
    p := p.set! i (p[i]! + ⟨0.0, 0.0, sg * e⟩)
  else if k < 9 then
    q := q.set! i (q[i]! * Float.exp (10.0 * Float.pow 10.0 s * a))
  else
    for j in [0:c.n] do
      let a ← gauss
      let b ← gauss
      let e ← gauss
      let f ← gauss
      p := p.set! j (p[j]! + ⟨0.1 * sg * a, 0.1 * sg * b, 0.1 * sg * e⟩)
      q := q.set! j (q[j]! * Float.exp (Float.pow 10.0 s * f))
  return ⟨p, q⟩

def climbWMain (args : List String) : IO Unit := do
  let c0 ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let steps := args[2]!.toNat!
  let S := args[3]!.toNat!
  let outp := args[4]!
  let mut c := c0
  let mut r := census c (3 * S) 0 (seed + 5)
  let mut sc := scoreOf c r
  let mut t0 := heavyT r
  IO.println (s!"climbW from {args[0]!}: start crestU={sc.cu} strictU={sc.su} ok={sc.ok} " ++
    s!"heavyT={f3 t0}")
  (← IO.getStdout).flush
  let mut st : UInt64 := seed * 104729 + 3
  let mut bestCu := sc.cu
  let mut acc := 0
  for t in [0:steps] do
    let (c2, st') := (pert3 c).run st
    st := st'
    let r2 := census c2 S 0 (seed * 999983 + t.toUInt64) (eqPts r)
    let s2 := scoreOf c2 r2
    let t2 := heavyT r2
    let (u, st'') := unif.run st
    st := st''
    if s2.ok && (s2.cu > sc.cu || (s2.cu == sc.cu && (t2 < t0 || (u < 0.05 && t2 < 1.2 * t0)))) then
      c := c2; r := r2; sc := s2; t0 := t2; acc := acc + 1
      if t % 50 == 0 || s2.cu > bestCu then
        IO.println (s!"  step {t}: crestU={s2.cu} strictU={s2.su} heavyT={f3 t2} " ++
          s!"minRatio={f3 s2.mrAll}")
        (← IO.getStdout).flush
      if s2.cu > bestCu then
        bestCu := s2.cu
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c)
  IO.println s!"  accepted {acc} of {steps}; final crestU={sc.cu} strictU={sc.su} heavyT={f3 t0}"
  IO.FS.writeFile s!"{outp}_final.cfg" (fmtCfg c)
  printCensus c r true

/-! climbS: crest count first; tiebreak: the smallest Newton-stall residual among stalls in the
    light region (W < 0). A stall with residual -> 0 is a saddle-node birth, which in R^3 always
    creates an index-1/index-2 pair; born at W < 0 it adds a crest. -/
inductive NR where
  | conv (x : V3)
  | stall (x : V3) (rho : Float)
  | fail

def newtonLS (c : Cfg) (x0 : V3) (far : Float) : NR := Id.run do
  let mut x := x0
  let mut good := 0
  let mut j := jet c x
  let mut rho := j.g.norm / j.gs
  for _ in [0:150] do
    if rho.isNaN then return .fail
    if rho < 1e-13 then
      good := good + 1
      if good ≥ 3 then return .conv x
    match j.solve with
    | none => return .stall x rho
    | some s =>
      let sn := s.norm
      let cap := 0.5 * j.dmin
      let s := if sn > cap then (cap / sn) * s else s
      -- backtracking on |g| (unnormalised)
      let g0 := j.g.norm
      let mut t := 1.0
      let mut ok := false
      let mut xn := x
      let mut jn := j
      for _ in [0:30] do
        xn := x - t * s
        jn := jet c xn
        if jn.g.norm < (1.0 - 1e-4 * t) * g0 || rho < 1e-10 then
          ok := true
          break
        t := 0.5 * t
      if !ok then
        return (if rho < 1e-11 then .conv x else .stall x rho)
      x := xn
      j := jn
      rho := j.g.norm / j.gs
      if x.norm > far then return .fail
  if rho < 1e-11 then return .conv x else return .stall x rho

structure SCensus where
  r : Census
  stallMin : Float      -- smallest stall residual among light stalls
  stallX : V3
  nStall : Nat
deriving Inhabited

def censusS (c : Cfg) (S : Nat) (seed : UInt64) (extra : Array V3 := #[]) : SCensus := Id.run do
  let g := c.centroid
  let L := c.scale
  let far := 1e3 * (L + g.norm)
  let mut zsc := 0.0
  for x in c.p do zsc := zsc + x.z
  zsc := zsc / c.n.toFloat
  let mut st := seed
  let mut es : Array Eqm := #[]
  let mut conv := 0
  let mut smin := 1.0
  let mut sx := zero3
  let mut ns := 0
  let mut starts := extra
  for _ in [0:S] do
    let (x0, st') := (startPt c g L zsc).run st
    st := st'
    starts := starts.push x0
  for x0 in starts do
    match newtonLS c x0 far with
    | .conv x => es := insertEq c es x; conv := conv + 1
    | .stall x rho =>
      ns := ns + 1
      let j := jet c x
      if j.w < 0.0 && rho < smin then
        smin := rho; sx := x
    | .fail => pure ()
  return ⟨⟨es, #[], conv, 0⟩, smin, sx, ns⟩

def climbSMain (args : List String) : IO Unit := do
  let c0 ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let steps := args[2]!.toNat!
  let S := args[3]!.toNat!
  let outp := args[4]!
  let mut c := c0
  let mut R := censusS c (3 * S) (seed + 5)
  let mut sc := scoreOf c R.r
  IO.println (s!"climbS from {args[0]!}: start crestU={sc.cu} strictU={sc.su} ok={sc.ok} " ++
    s!"stallMin={f3 R.stallMin} at {v4 R.stallX} nStall={R.nStall}")
  (← IO.getStdout).flush
  let mut st : UInt64 := seed * 104729 + 3
  let mut bestCu := sc.cu
  let mut acc := 0
  for t in [0:steps] do
    let (c2, st') := (pert3 c).run st
    st := st'
    let R2 := censusS c2 S (seed * 999983 + t.toUInt64) (eqPts R.r ++ #[R.stallX])
    let s2 := scoreOf c2 R2.r
    let (u, st'') := unif.run st
    st := st''
    if s2.ok && (s2.cu > sc.cu || (s2.cu == sc.cu && (R2.stallMin < R.stallMin ||
        (u < 0.03 && R2.stallMin < 1.5 * R.stallMin)))) then
      c := c2; R := R2; sc := s2; acc := acc + 1
      if t % 25 == 0 || s2.cu > bestCu then
        IO.println (s!"  step {t}: crestU={s2.cu} strictU={s2.su} " ++
          s!"stallMin={f3 R2.stallMin} at {v4 R2.stallX} minRatio={f3 s2.mrAll}")
        (← IO.getStdout).flush
      if s2.cu > bestCu then
        bestCu := s2.cu
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c)
  IO.println s!"  accepted {acc} of {steps}; final crestU={sc.cu} strictU={sc.su}"
  IO.FS.writeFile s!"{outp}_final.cfg" (fmtCfg c)
  printCensus c R.r true

/-! qscan: for random positions of a new charge (near the sites/equilibria, height hz), scan its
    charge over a fine log grid with continuation; report the largest crest count. -/
def qscanMain (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let npos := args[2]!.toNat!
  let nq := args[3]!.toNat!
  let lq0 := (parseFloat args[4]!).get!
  let lq1 := (parseFloat args[5]!).get!
  let S := args[6]!.toNat!
  let outp := args[7]!
  let hz := (parseFloat args[8]!).get!
  let r0 := census c (3 * S) 0 (seed + 9)
  let base := scoreOf c r0
  IO.println s!"qscan {args[0]!}: base crestU={base.cu}"
  let mut lo : V3 := c.p[0]!
  let mut hi : V3 := c.p[0]!
  for x in c.p ++ eqPts r0 do
    lo := ⟨min lo.x x.x, min lo.y x.y, min lo.z x.z⟩
    hi := ⟨max hi.x x.x, max hi.y x.y, max hi.z x.z⟩
  let ex := 0.3 * max (hi.x - lo.x) (hi.y - lo.y)
  let mut st : UInt64 := seed * 1442695040888963407 + 7
  let mut best := 0
  for k in [0:npos] do
    let (a, s1) := unif.run st
    let (b, s2) := unif.run s1
    let (hs, s3) := unifIn (-1.0) 1.0 |>.run s2
    st := s3
    let x : V3 := ⟨lo.x - ex + a * (hi.x - lo.x + 2.0 * ex),
      lo.y - ex + b * (hi.y - lo.y + 2.0 * ex), hs * hz⟩
    let mut prev := eqPts r0
    let mut row := ""
    let mut mx := 0
    for i in [0:nq] do
      let lq := lq0 + (lq1 - lq0) * i.toFloat / (nq - 1).toFloat
      let c2 := c.add x (Float.pow 10.0 lq)
      let r := census c2 S 0 (seed + (k * 7919 + i).toUInt64) prev
      prev := eqPts r
      let sc := scoreOf c2 r
      let ch := if sc.ok then (if sc.su < 10 then toString sc.su else "+") else "?"
      row := row ++ ch
      if sc.ok && sc.su > mx then mx := sc.su
      if sc.ok && sc.su > best then
        best := sc.su
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c2)
        IO.println (s!"  new best strict crests {sc.su} at pos {k} x={v15 x} " ++
          s!"q={f15 (Float.pow 10.0 lq)} minRatioCrest={f3 sc.mr}")
    IO.println s!"pos {k} x={v4 x}: max {mx} {row}"
    (← IO.getStdout).flush
  IO.println s!"best {best}"

/-! degen: find configurations with an equilibrium x0 where the whole Hessian vanishes
    (grad V = 0, Hess V = 0: 8 independent conditions) and W(x0) < 0, by Levenberg-Marquardt;
    then unfold by random small perturbations and count crests (census). -/
-- parameter vector: [x0 (3), log beta, then per positive charge: p (3), log q]
def dcfg (m : Nat) (v : Array Float) : Cfg := Id.run do
  let mut c : Cfg := ⟨#[⟨-1.0, 0.0, 0.0⟩, ⟨1.0, 0.0, 0.0⟩], #[-1.0, -Float.exp v[3]!]⟩
  for k in [0:m] do
    let o := 4 + 4 * k
    c := c.add ⟨v[o]!, v[o+1]!, v[o+2]!⟩ (Float.exp v[o+3]!)
  return c

def dres (m : Nat) (v : Array Float) : Array Float :=
  let c := dcfg m v
  let x : V3 := ⟨v[0]!, v[1]!, v[2]!⟩
  let j := jet c x
  let a := 1.0 / j.gs
  let b := 1.0 / j.wabs
  #[a * j.g.x, a * j.g.y, a * j.g.z, b * j.hxx, b * j.hyy, b * j.hzz, b * j.hxy, b * j.hxz,
    b * j.hyz]

def nrm2 (a : Array Float) : Float := a.foldl (fun s t => s + t * t) 0.0

def lm (m : Nat) (v0 : Array Float) (iters : Nat) : Array Float × Float := Id.run do
  let n := v0.size
  let mut v := v0
  let mut F := dres m v
  let mut f := nrm2 F
  let mut lam := 1e-3
  for _ in [0:iters] do
    if f < 1e-26 then break
    -- Jacobian by central differences
    let mut J : Array (Array Float) := #[]   -- J[k] = dF/dv_k
    for k in [0:n] do
      let h := 1e-6 * (1.0 + Float.abs v[k]!)
      let Fp := dres m (v.set! k (v[k]! + h))
      let Fm := dres m (v.set! k (v[k]! - h))
      J := J.push ((Array.range F.size).map fun i => (Fp[i]! - Fm[i]!) / (2.0 * h))
    let mut A : Array (Array Float) := Array.replicate n (Array.replicate n 0.0)
    let mut g : Array Float := Array.replicate n 0.0
    for k in [0:n] do
      for l in [0:n] do
        A := A.set! k (A[k]!.set! l
          ((Array.range F.size).foldl (fun s i => s + J[k]![i]! * J[l]![i]!) 0.0))
      g := g.set! k (-((Array.range F.size).foldl (fun s i => s + J[k]![i]! * F[i]!) 0.0))
    let mut improved := false
    for _ in [0:12] do
      let Al := (Array.range n).map fun k => A[k]!.set! k (A[k]![k]! * (1.0 + lam) + 1e-14)
      match gsolve Al g with
      | none => lam := lam * 10.0
      | some d =>
        let vn := (Array.range n).map fun k => v[k]! + d[k]!
        let Fn := dres m vn
        let fn := nrm2 Fn
        if fn < f && !fn.isNaN then
          v := vn; F := Fn; f := fn; lam := max 1e-12 (lam * 0.3); improved := true
          break
        else lam := lam * 10.0
    if !improved then break
  return (v, f)

def okCfg (c : Cfg) (x : V3) : Bool := Id.run do
  for i in [0:c.n] do
    if (c.p[i]! - x).norm < 0.05 then return false
    for k in [i+1:c.n] do
      if (c.p[i]! - c.p[k]!).norm < 0.05 then return false
    if c.p[i]!.norm > 20.0 then return false
  return true

def degenMain (args : List String) : IO Unit := do
  let m := args[0]!.toNat!
  let seed := args[1]!.toNat!.toUInt64
  let nstart := args[2]!.toNat!
  let nunf := args[3]!.toNat!
  let S := args[4]!.toNat!
  let outp := args[5]!
  let mut st : UInt64 := seed * 0x9E3779B97F4A7C15 + 11
  let mut bestAll := 0
  let mut nsol := 0
  for t in [0:nstart] do
    -- random start
    let mut vs : Array Float := #[]
    for _ in [0:3] do
      let (a, s') := (unifIn (-2.0) 2.0).run st
      st := s'
      vs := vs.push a
    let (lb, s1) := (unifIn (-1.0) 1.0).run st
    st := s1
    vs := vs.push lb
    for _ in [0:m] do
      for _ in [0:3] do
        let (a, s') := (unifIn (-2.5) 2.5).run st
        st := s'
        vs := vs.push a
      let (lq, s') := (unifIn (-2.0) 1.5).run st
      st := s'
      vs := vs.push lq
    let (v, f) := lm m vs 300
    let c := dcfg m v
    let x0 : V3 := ⟨v[0]!, v[1]!, v[2]!⟩
    if f > 1e-22 || !okCfg c x0 then continue
    let j := jet c x0
    nsol := nsol + 1
    IO.println (s!"start {t}: degenerate point res={f3 (Float.sqrt f)} " ++
      s!"W/sum|w|={f3 (j.w / j.wabs)} x0={v4 x0}")
    (← IO.getStdout).flush
    if j.w >= 0.0 then continue
    IO.FS.writeFile s!"{outp}_deg{t}.cfg" (fmtCfg c)
    -- unfold
    let r0 := census c S 0 (seed + t.toUInt64)
    let mut best := 0
    let mut hist := Array.replicate 20 0
    for u in [0:nunf] do
      let (le, s2) := (unifIn (-6.0) (-2.0)).run st
      st := s2
      let eps := Float.pow 10.0 le
      let mut w := v
      for k in [3:v.size] do
        let (gk, s') := gauss.run st
        st := s'
        w := w.set! k (w[k]! + eps * gk)
      let c2 := dcfg m w
      let rr := Float.sqrt eps
      let mut ex : Array V3 := eqPts r0
      for _ in [0:200] do
        let (uv, s') := unitVec.run st
        let (sc, s'') := (unifIn 0.1 3.0).run s'
        st := s''
        ex := ex.push (x0 + (rr * sc) * uv)
      let r := census c2 S 0 (seed * 31 + u.toUInt64) ex
      let s := scoreOf c2 r
      if s.ok then hist := hist.set! (min s.su 19) (hist[min s.su 19]! + 1)
      if s.ok && s.su > best then
        best := s.su
        let near := (r.crests.filter fun e => (e.x - x0).norm < 30.0 * rr).size
        IO.println (s!"   unfold {u} eps={f3 eps}: strict crests {s.su} (near x0 {near}) " ++
          s!"N={r.eqs.size} m={m} minRatioCrest={f3 s.mr} minRatio={f3 s.mrAll}")
        (← IO.getStdout).flush
        if s.su > bestAll then
          bestAll := s.su
          IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c2)
    IO.println s!"   unfold histogram (strict crests) {hist.toList.take 12}"
  IO.println s!"solutions {nsol}, best {bestAll}"

/-! symq: a = (-1,0,0), b = (1,0,0), alpha = beta = 1, one charge qP at (0, yP, 0) and a mirror pair
    q at (+-x, y, 0) (coplanar, symmetric under x -> -x which swaps a and b). For random
    (yP, qP, x, y), scan q over a fine log grid; report the largest crest count (u-points). -/
def symqMain (args : List String) : IO Unit := do
  let seed := args[0]!.toNat!.toUInt64
  let ns := args[1]!.toNat!
  let nq := args[2]!.toNat!
  let S := args[3]!.toNat!
  let outp := args[4]!
  let mut st : UInt64 := seed * 0x2545F4914F6CDD1D + 5
  let mut best := 0
  for k in [0:ns] do
    let (ly, s1) := (unifIn 0.0 1.0).run st
    let (lqP0, s2) := (unifIn (-0.3) 0.3).run s1
    let (x, s3) := (unifIn 0.05 3.0).run s2
    let (y, s4) := (unifIn (-3.0) 3.0).run s3
    st := s4
    let yP := -Float.pow 10.0 ly
    let qP := Float.pow 10.0 lqP0 * yP * yP
    let base : Cfg := ⟨#[⟨-1.0, 0.0, 0.0⟩, ⟨1.0, 0.0, 0.0⟩, ⟨0.0, yP, 0.0⟩], #[-1.0, -1.0, qP]⟩
    let rb := census base S 0 (seed + k.toUInt64)
    let sb := scoreOf base rb
    if sb.cu == 0 then continue
    let mut prev := eqPts rb
    let mut row := ""
    let mut mx := 0
    for i in [0:nq] do
      let lq := -5.0 + 5.5 * i.toFloat / (nq - 1).toFloat
      let q := Float.pow 10.0 lq * qP
      let c := (base.add ⟨x, y, 0.0⟩ q).add ⟨-x, y, 0.0⟩ q
      let r := census c S 0 (seed * 13 + (k * 1000 + i).toUInt64) prev
      prev := eqPts r
      let sc := scoreOf c r
      row := row ++ (if sc.ok then (if sc.cu < 10 then toString sc.cu else "+") else "?")
      if sc.ok && sc.cu > mx then mx := sc.cu
      if sc.ok && sc.cu > best then
        best := sc.cu
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c)
        IO.println (s!"  new best crestU={sc.cu} strictU={sc.su} sample {k} yP={f15 yP} " ++
          s!"qP={f15 qP} x={f15 x} y={f15 y} q={f15 q} minRatioCrest={f3 sc.mr}")
    IO.println s!"sample {k} base crestU={sb.cu}: max {mx} {row}"
    (← IO.getStdout).flush
  IO.println s!"best {best}"

/-! tilt: heights for a coplanar configuration, killing the first-order splitting of chosen
    mirror pairs (A_j(h) = sum_i q_i h_i / R_ij^3 = 0), scanning the size eps. -/
def tiltMain (args : List String) : IO Unit := do
  let c ← parseCfg <$> IO.FS.readFile args[0]!
  let seed := args[1]!.toNat!.toUInt64
  let nt := args[2]!.toNat!
  let S := args[3]!.toNat!
  let outp := args[4]!
  let L := c.scale
  let r0 := census c (3 * S) 0 (seed + 1)
  IO.println s!"tilt of {args[0]!}:"
  printCensus c r0 false
  let pairs := r0.eqs.filter fun e => e.crest && e.zeroW && e.x.z > 0.0
  IO.println s!"  mirror crest pairs: {pairs.size}"
  let avec : Array (Array Float) := pairs.map fun e =>
    (Array.range c.n).map fun i => c.q[i]! / Float.pow (e.x - c.p[i]!).norm 3.0
  let base := eqPts r0
  let mut st : UInt64 := seed * 6364136223846793005 + 1442695040888963407
  let mut best := 0
  let mut bestc := c
  for t in [0:nt] do
    -- subset of pairs to kill
    let mut T : Array (Array Float) := #[]
    let mut mask := ""
    for j in [0:pairs.size] do
      let (u, s') := unif.run st
      st := s'
      if u < 0.6 then T := T.push avec[j]!; mask := mask ++ "1" else mask := mask ++ "0"
    let mut h : Array Float := #[]
    for _ in [0:c.n] do
      let (g, s') := gauss.run st
      st := s'
      h := h.push g
    -- Gram-Schmidt projection
    let mut Bs : Array (Array Float) := #[]
    for a in T do
      let mut v := a
      for b in Bs do
        let d := (Array.range c.n).foldl (fun s i => s + v[i]! * b[i]!) 0.0
        v := (Array.range c.n).map fun i => v[i]! - d * b[i]!
      let nv := Float.sqrt (v.foldl (fun s x => s + x * x) 0.0)
      if nv > 1e-12 then Bs := Bs.push (v.map (· / nv))
    for b in Bs do
      let d := (Array.range c.n).foldl (fun s i => s + h[i]! * b[i]!) 0.0
      h := (Array.range c.n).map fun i => h[i]! - d * b[i]!
    let hm := h.foldl (fun m x => max m (Float.abs x)) 0.0
    h := h.map (· / hm)
    let (le0, s') := (unifIn (-5.0) (-1.0)).run st
    st := s'
    for k in [0:5] do
      let eps := L * Float.pow 10.0 (le0 + 0.25 * k.toFloat)
      let p2 := (Array.range c.n).map fun i => (⟨c.p[i]!.x, c.p[i]!.y, eps * h[i]!⟩ : V3)
      let c2 : Cfg := ⟨p2, c.q⟩
      let ex := base ++ base.map (fun x => (⟨x.x, x.y, -x.z⟩ : V3))
      let r := census c2 S 0 (seed * 7 + t.toUInt64 * 11 + k.toUInt64) ex
      let sc := scoreOf c2 r
      if sc.ok && sc.su > best then
        best := sc.su
        bestc := c2
        IO.println (s!"  trial {t} mask {mask} eps={f3 eps}: strict crests {sc.su} " ++
          s!"(crestU {sc.cu}) minRatioCrest={f3 sc.mr} minRatio={f3 sc.mrAll}")
        (← IO.getStdout).flush
        IO.FS.writeFile s!"{outp}_best.cfg" (fmtCfg c2)
  IO.println s!"  best strict crests {best}"

end Max.Hypotheses.PolyMax.Scratch.Census.Lift.Search

open Max.Hypotheses.PolyMax.Scratch.Census.Lift.Search in
def main (args : List String) : IO Unit := do
  match args with
  | "tilt" :: rest => tiltMain rest
  | "split" :: rest => splitMain rest
  | "split2" :: rest => split2Main rest
  | "scan2" :: rest => scan2Main rest
  | "sym" :: rest => symMain rest
  | "climbW" :: rest => climbWMain rest
  | "climbS" :: rest => climbSMain rest
  | "qscan" :: rest => qscanMain rest
  | "degen" :: rest => degenMain rest
  | "symq" :: rest => symqMain rest
  | _ => mainX args
