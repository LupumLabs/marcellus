/-! # A Float check of lemma P1: λ_max(Hess V) + W ≥ 0 with two negative charges (evidence only)

`lemma N` draws `N` random configurations (m + 2 sites in a cube, m = 1 .. 6, the first two
charges negative, |q| log-uniform in 10⁻³ .. 10) and a random point x, and prints the minimum of
(λ_max(Hess V(x)) + W(x)) / Σ|w_i| (W = Σ q_i / r_i³, w_i = q_i / r_i³). It does the same for
the flattened configuration and point (all heights 0) and prints the largest over samples of
min_k |λ_k + W| / Σ|w_i|, which is 0 when some eigenvalue equals -W. The seed is fixed (12345).

Claim backed: P1 of `reports/Lift.txt` (the inequality, [Float] check with `N = 100000`). The
verifier's E1 (`reports/LiftCheck.txt`) notes that the coplanar line only tests that SOME
eigenvalue equals -W, not that λ_max does; the claimed "equality iff coplanar" holds only as
"equality ⇒ coplanar".

The library part (vectors, random numbers, census, I/O) is the same as in `Search.lean` of this
directory; only the jet, the Jacobi eigenvalues and the random draws are used. Written in the
fifteenth session. Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/lemma.c Max/Hypotheses/PolyMax/Scratch/Census/Lift/Lemma.lean` and
`leanc -O2 $TMPDIR/lemma.c -o $TMPDIR/lemma` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Lift.Lemma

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

end Max.Hypotheses.PolyMax.Scratch.Census.Lift.Lemma

open Max.Hypotheses.PolyMax.Scratch.Census.Lift.Lemma in
def main (args : List String) : IO Unit := do
  let N := args[0]!.toNat!
  let mut st : UInt64 := 12345
  let mut worst := 1e300
  let mut worstCop := 1e300
  for k in [0:N] do
    let (m, s1) := (randIdx 6).run st
    st := s1
    let m := m + 1
    let mut c : Cfg := ⟨#[], #[]⟩
    for i in [0:m+2] do
      let (p, s2) := cubePt.run st
      let (lq, s3) := (unifIn (-3.0) 1.0).run s2
      st := s3
      let q := Float.pow 10.0 lq
      c := c.add p (if i < 2 then -q else q)
    let (x, s4) := cubePt.run st
    st := s4
    let j := jet c ((1.5 : Float) * x)
    let ev := j.eig
    let val := (ev[2]! + j.w) / j.wabs
    worst := min worst val
    -- coplanar version: z = 0 for all sites and the point
    let cc : Cfg := ⟨c.p.map (fun p => (⟨p.x, p.y, 0.0⟩ : V3)), c.q⟩
    let x2 : V3 := ⟨1.5 * x.x, 1.5 * x.y, 0.0⟩
    let j2 := jet cc x2
    let ev2 := j2.eig
    worstCop := min worstCop
      (Float.abs (ev2.foldl (fun mm e => min mm (Float.abs (e + j2.w))) 1e300) / j2.wabs)
    if k < 0 then IO.println ""
  IO.println s!"random points {N}: min over samples of (lambda_max + W)/sum|w_i| = {f3 worst}"
  IO.println (s!"coplanar points: max over samples of min_k |lambda_k + W|/sum|w_i| = " ++
    s!"{f3 worstCop} (expected 0: the normal eigenvalue is -W)")
