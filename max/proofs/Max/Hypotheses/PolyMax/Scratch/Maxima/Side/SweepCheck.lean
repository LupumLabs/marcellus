/-! # Float checks of the sweep onto the wall (Lean `Float`)

`sweepCheck SEED NPOINT NCLOUD PANELS POINTS`: from the seed SEED, NPOINT samples of the sweep
of one point and NCLOUD samples of the sweep of a configuration. The definitions are
transcribed from the stubs `Place`, `Charge`, `Kernel`, `Unit`, `Wall`, `Certificate`,
`Sweep/Point` and `Cloud` of `Offplane/Side/Stub/` and from `Offplane/Side/Count.lean`. An
integral over the wall of `poisson s σ * g σ` is computed in the coordinates
σ = (c₁ + ρ cos φ / δ, c₂ + ρ sin φ) with ρ = c tan θ, where (c₁, c₂) are the coordinates of
the foot of s on the wall, c is the distance from s to the wall and δ is half the distance
between sites k and l. The Jacobian is (ρ / δ) c / cos² θ. The rule is composite five-point
Gauss-Legendre with PANELS panels in θ and the trapezoid rule with POINTS points in φ. The
density is the literal `poisson` of the stub.

A sample of a point is a frame (sites k and l at any distance, e of any length orthogonal to
the line through them, the unit normal v), a point s of space with ⟪e, s - p k⟫ < 0, a point
x of space with 0 < ⟪e, x - p k⟫, neither in the plane of the sites, and a direction ξ of
space. It prints the largest relative difference for the mass of the density (which is 1),
for `swept_newton` of `Offplane/Side/Sweep/Point.lean` and for `swept_push`, `swept_bend` of
`Offplane/Side/Sweep/Push.lean`.

A sample of a configuration is a frame, three more sites on the side of -e with positive
charges, and coordinates z, z' of the upper half-plane, taken in the region when 4000 random
candidates contain two points of the region. It prints, for `Offplane/Side/Cloud.lean` and
`Offplane/Side/Count.lean`:

* `swept_defect`: the largest relative difference of the integral and of
  pot z + dot (charge z) (chart z' - chart z) - pot z';
* `swept_curve`: the same for the integral of `cloud * curve` along a direction of space and
  the second derivative of the potential of the charges `charge z`, computed as a sum of
  `bend` over the sites and by second differences;
* `wall_curve` with `swept_curve`: -3/2 times the graph form of `link` at the three numbers
  of a direction orthogonal to v, against that second derivative;
* `cloud_nonneg`: the least value of the density met;
* `certificate`: the least margin of the inequality, relative to the size of its terms;
* for the pairs in the region, `link_form_nonneg` (the least eigenvalue of the graph form of
  `link` on the triples with last entry 0, relative to its trace) and `support` (the least
  margin, relative to the sum of the two potentials of the positive charges).

Evidence only. Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Side.SweepCheck

def pi : Float := 3.141592653589793

def sq (a : Float) : Float := a * a

def cube (a : Float) : Float := a * a * a

def pow5 (a : Float) : Float := a * a * a * a * a

structure V where
  x : Float
  y : Float
  z : Float
deriving Inhabited

namespace V

def add (a b : V) : V := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def sub (a b : V) : V := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def smul (c : Float) (a : V) : V := ⟨c * a.x, c * a.y, c * a.z⟩

def dot (a b : V) : Float := a.x * b.x + a.y * b.y + a.z * b.z

def norm (a : V) : Float := Float.sqrt (a.dot a)

def cross (a b : V) : V :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

end V

def dist (a b : V) : Float := (a.sub b).norm

/-- Sites k and l, the vector e and the unit normal v. -/
structure Frame where
  pk : V
  pl : V
  e : V
  v : V
deriving Inhabited

/-- `Side.place`. -/
def place (f : Frame) (z1 z2 : Float) : V :=
  ((V.smul 0.5 (f.pk.add f.pl)).add (V.smul (z1 / 2.0) (f.pl.sub f.pk))).add (V.smul z2 f.e)

/-- `Side.wall`. -/
def wall (f : Frame) (s1 s2 : Float) : V :=
  ((V.smul 0.5 (f.pk.add f.pl)).add (V.smul (s1 / 2.0) (f.pl.sub f.pk))).add (V.smul s2 f.v)

/-- `Side.newton`. -/
def newton (s x : V) : Float := 1.0 / dist x s

/-- `Side.push`. -/
def push (s x ξ : V) : Float := (x.sub s).dot ξ / cube (dist x s)

/-- `Side.bend`. -/
def bend (s x ξ : V) : Float :=
  3.0 * sq ((x.sub s).dot ξ) / pow5 (dist x s) - ξ.dot ξ / cube (dist x s)

/-- `Side.cramerA`. -/
def cramerA (g a b : V) : Float :=
  (g.dot a * b.dot b - g.dot b * a.dot b) / (a.dot a * b.dot b - sq (a.dot b))

/-- `Side.cramerB`. -/
def cramerB (g a b : V) : Float :=
  (g.dot b * a.dot a - g.dot a * a.dot b) / (a.dot a * b.dot b - sq (a.dot b))

/-- `Side.balance`. -/
def balance (f : Frame) (s x : V) : Float × Float :=
  let w := V.smul (1.0 / cube (dist x s)) (x.sub s)
  (cramerA w (x.sub f.pk) (x.sub f.pl) * cube (dist x f.pk),
    cramerB w (x.sub f.pk) (x.sub f.pl) * cube (dist x f.pl))

/-- `Side.gauge`. -/
def gauge (f : Frame) (x : V) : Float × Float := (1.0 / dist x f.pk, 1.0 / dist x f.pl)

/-- `Side.defect`. -/
def defect (f : Frame) (s x x' : V) : Float :=
  let β := balance f s x
  let g := gauge f x
  let g' := gauge f x'
  newton s x + (β.1 * (g'.1 - g.1) + β.2 * (g'.2 - g.2)) - newton s x'

/-- `Side.curve`. -/
def curve (f : Frame) (s x ξ : V) : Float :=
  let β := balance f s x
  bend s x ξ - β.1 * bend f.pk x ξ - β.2 * bend f.pl x ξ

/-- `Side.atoms`. -/
def atoms (f : Frame) (x : V) (s1 s2 : Float) : Array Float :=
  #[(1.0 - s1) / 2.0 * sq (dist x f.pk), (1.0 + s1) / 2.0 * sq (dist x f.pl),
    (s1 * s1 - 1.0) * sq (f.pl.sub f.pk).norm / 4.0 + s2 * s2]

/-- `Side.ratio`. -/
def ratio (f : Frame) (x x' : V) : Array Float :=
  #[dist x f.pk / dist x' f.pk, dist x f.pl / dist x' f.pl, 1.0]

/-- `Side.tilt`. -/
def tilt (f : Frame) (x ξ : V) : Array Float :=
  #[(x.sub f.pk).dot ξ / sq (dist x f.pk), (x.sub f.pl).dot ξ / sq (dist x f.pl), 0.0]

/-- `Side.hom4`. -/
def hom4 (t s : Float) : Float :=
  t * t * t * t + t * t * t * s + t * t * s * s + t * s * s * s + s * s * s * s

/-- `Side.baseKernel`. -/
def baseKernel (x y : Float) : Float :=
  sq (x - y) * (x + y) * (2.0 * x * x + x * y + 2.0 * y * y) / (2.0 * hom4 x y)

/-- `Side.tipKernel`. -/
def tipKernel (x y : Float) : Float :=
  sq (x - y) * (x * x + 3.0 * x * y + y * y) / (2.0 * hom4 x y)

/-- `Side.poisson`. -/
def poisson (f : Frame) (s : V) (s1 s2 : Float) : Float :=
  (f.pl.sub f.pk).norm / 2.0 * (-(f.e.dot (s.sub f.pk)) / f.e.norm) /
    (2.0 * pi * cube (dist s (wall f s1 s2)))

/-- `Challenge.potential` of charges Q at the sites. -/
def potential (sites : Array V) (Q : Array Float) (x : V) : Float := Id.run do
  let mut acc := 0.0
  for j in [0:sites.size] do
    acc := acc + Q[j]! / dist x sites[j]!
  return acc

/-- `Electrostatics.field` of charges Q at the sites. -/
def field (sites : Array V) (Q : Array Float) (x : V) : V := Id.run do
  let mut acc : V := ⟨0.0, 0.0, 0.0⟩
  for j in [0:sites.size] do
    acc := acc.add (V.smul (Q[j]! / cube (dist x sites[j]!)) (x.sub sites[j]!))
  return acc

/-- `Side.charges` for k = 0 and l = 1. -/
def charges (q : Array Float) (c : Float × Float) : Array Float :=
  (q.set! 0 (-c.1)).set! 1 (-c.2)

/-- `Side.chargeAt` for k = 0 and l = 1. -/
def chargeAt (f : Frame) (sites : Array V) (q : Array Float) (x : V) : Float × Float :=
  let g := field sites (charges q (0.0, 0.0)) x
  (cramerA g (x.sub f.pk) (x.sub f.pl) * cube (dist x f.pk),
    cramerB g (x.sub f.pk) (x.sub f.pl) * cube (dist x f.pl))

/-- The sum of the weights and `Offplane.fold` of charges Q at a point x. -/
def weightsFold (sites : Array V) (Q : Array Float) (x : V) : Float × Float := Id.run do
  let mut total := 0.0
  let mut pairs := 0.0
  for i in [0:sites.size] do
    let wi := Q[i]! / cube (dist x sites[i]!)
    total := total + wi
    for j in [0:sites.size] do
      let wj := Q[j]! / cube (dist x sites[j]!)
      pairs := pairs + wi * wj * (1.0 - sq ((x.sub sites[i]!).dot (x.sub sites[j]!)) /
        (sq (dist x sites[i]!) * sq (dist x sites[j]!)))
  return (total, 9.0 / 2.0 * pairs - 2.0 * sq total)

/-- Membership of the coordinates z in `Side.region`. -/
def inRegion (f : Frame) (sites : Array V) (q : Array Float) (z1 z2 : Float) : Bool :=
  let x := place f z1 z2
  let wf := weightsFold sites (charges q (chargeAt f sites q x)) x
  0.0 < z2 && wf.1 < 0.0 && 0.0 < wf.2

def glNodes : Array Float :=
  #[-0.9061798459386640, -0.5384693101056831, 0.0, 0.5384693101056831, 0.9061798459386640]

def glWeights : Array Float :=
  #[0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665,
    0.2369268850561891]

/-- The integrals over the wall of `poisson f s σ` times each of the m entries of `g σ`. -/
def sweep (m : Nat) (f : Frame) (s : V) (g : Float → Float → Array Float)
    (panels points : Nat) : Array Float := Id.run do
  let d := f.pl.sub f.pk
  let mid := V.smul 0.5 (f.pk.add f.pl)
  let c1 := 2.0 * (s.sub mid).dot d / d.dot d
  let c2 := (s.sub mid).dot f.v
  let δ := d.norm / 2.0
  let c := -(f.e.dot (s.sub f.pk)) / f.e.norm
  let w := pi / 2.0 / panels.toFloat
  let dφ := 2.0 * pi / points.toFloat
  let mut acc : Array Float := Array.replicate m 0.0
  for i in [0:panels] do
    for k in [0:5] do
      let θ := (i.toFloat + 0.5) * w + 0.5 * w * glNodes[k]!
      let ρ := c * Float.tan θ
      let weight := glWeights[k]! * 0.5 * w * dφ * (ρ / δ * c / sq (Float.cos θ))
      for j in [0:points] do
        let φ := (j.toFloat + 0.5) * dφ
        let s1 := c1 + ρ * Float.cos φ / δ
        let s2 := c2 + ρ * Float.sin φ
        let vals := g s1 s2
        let p := poisson f s s1 s2 * weight
        for a in [0:m] do
          acc := acc.set! a (acc[a]! + p * vals[a]!)
  return acc

def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- A uniform number in [lo, hi] from the state. -/
def uniform (lo hi : Float) : StateM UInt64 Float := do
  let s := step (← get)
  set s
  return lo + (hi - lo) * ((s >>> 11).toFloat / 9007199254740992.0)

def randomVec (r : Float) : StateM UInt64 V := do
  return ⟨← uniform (-r) r, ← uniform (-r) r, ← uniform (-r) r⟩

/-- A random frame and its orthonormal directions along the line and along e. -/
def randomFrame : StateM UInt64 (Frame × V × V) := do
  let a ← randomVec 1.0
  let b ← randomVec 1.0
  let f1 := V.smul (1.0 / a.norm) a
  let b' := b.sub (V.smul (b.dot f1) f1)
  let f2 := V.smul (1.0 / b'.norm) b'
  let f3 := f1.cross f2
  let mid ← randomVec 2.0
  let len ← uniform 0.6 3.0
  let el ← uniform 0.5 2.0
  let sign ← uniform (-1.0) 1.0
  let f : Frame :=
    { pk := mid.sub (V.smul (len / 2.0) f1), pl := mid.add (V.smul (len / 2.0) f1),
      e := V.smul el f2, v := if sign < 0.0 then V.smul (-1.0) f3 else f3 }
  return (f, f1, f2)

def rel (a b : Float) : Float :=
  if a == b then 0.0 else Float.abs (a - b) / (Float.abs a + Float.abs b)

def larger (a b : Float) : Float := if a < b then b else a

def smaller (a b : Float) : Float := if a < b then a else b

/-- A number in scientific notation with three digits. -/
def sci (x : Float) : String :=
  if x == 0.0 then "0" else
    let e := Float.floor (Float.log10 (Float.abs x))
    let digits := (Float.round (Float.abs x / Float.pow 10.0 e * 100.0)).toUInt64.toNat
    let lead := s!"{digits / 100}.{(digits % 100) / 10}{digits % 10}"
    let tail := if e < 0.0 then s!"e-{(-e).toUInt64.toNat}" else s!"e{e.toUInt64.toNat}"
    (if x < 0.0 then "-" else "") ++ lead ++ tail

/-- The second derivative of g at 0 by central differences with one step of Richardson. -/
def diff2 (g : Float → Float) (h : Float) : Float :=
  let d (h : Float) := (g h - 2.0 * g 0.0 + g (-h)) / (h * h)
  (4.0 * d h - d (2.0 * h)) / 3.0

def pointNames : Array String :=
  #["mass of poisson", "swept_newton", "swept_push", "swept_bend"]

/-- One sample of the sweep of a point: the relative differences in the order of
`pointNames`. -/
def pointSample (panels points : Nat) : StateM UInt64 (Array Float) := do
  let (f, _, _) ← randomFrame
  let height := f.e.norm
  let s := (place f (← uniform (-3.0) 3.0) (-(← uniform 0.4 2.0) / height)).add
    (V.smul (← uniform (-1.5) 1.5) f.v)
  let x := (place f (← uniform (-3.0) 3.0) ((← uniform 0.4 2.0) / height)).add
    (V.smul (← uniform (-1.5) 1.5) f.v)
  let ξ ← randomVec 1.0
  let res := sweep 4 f s (fun s1 s2 =>
    let ω := wall f s1 s2
    #[1.0, newton ω x, push ω x ξ, bend ω x ξ]) panels points
  let size := ξ.dot ξ / cube (dist x s)
  return #[rel res[0]! 1.0, rel res[1]! (newton s x),
    Float.abs (res[2]! - push s x ξ) / (ξ.norm / sq (dist x s)),
    Float.abs (res[3]! - bend s x ξ) / size]

def cloudNames : Array String :=
  #["mass of poisson at the sites", "swept_defect", "swept_curve (sum of bend)",
    "swept_curve (second differences)", "wall_curve with swept_curve"]

def cloudMargins : Array String :=
  #["cloud_nonneg", "certificate", "link_form_nonneg (region)", "support (region)"]

/-- One sample of the sweep of a configuration: the relative differences in the order of
`cloudNames`, the margins in the order of `cloudMargins` (the last two are 1 outside the
region), and whether the pair is in the region. -/
def cloudSample (panels points : Nat) : StateM UInt64 (Array Float × Array Float × Bool) := do
  let (f, f1, f2) ← randomFrame
  let height := f.e.norm
  let mut sites : Array V := #[f.pk, f.pl]
  let mut q : Array Float := #[0.0, 0.0]
  for _ in [0:3] do
    sites := sites.push (place f (← uniform (-2.5) 2.5) (-(← uniform 0.4 2.0) / height))
    q := q.push (← uniform 0.3 3.0)
  -- two points of the upper half-plane, in the region if candidates are found there
  let mut found : Array (Float × Float) := #[]
  for _ in [0:4000] do
    let z1 ← uniform (-2.5) 2.5
    let z2 := (← uniform 0.4 2.0) / height
    if found.size < 2 && inRegion f sites q z1 z2 then found := found.push (z1, z2)
  let region := found.size == 2
  let ra : Float × Float := (← uniform (-2.5) 2.5, (← uniform 0.4 2.0) / height)
  let rb : Float × Float := (← uniform (-2.5) 2.5, (← uniform 0.4 2.0) / height)
  let za := if region then found[0]! else ra
  let zb := if region then found[1]! else rb
  let x := place f za.1 za.2
  let x' := place f zb.1 zb.2
  let ξ ← randomVec 1.0
  let ξin := (V.smul (← uniform (-1.0) 1.0) f1).add (V.smul (← uniform (-1.0) 1.0) f2)
  -- the integrals against the density of each site: mass, defect, curve, the edges at the
  -- two points
  let mut total : Array Float := Array.replicate 21 0.0
  let mut mass := 0.0
  for j in [2:sites.size] do
    let res := sweep 21 f sites[j]! (fun s1 s2 =>
      let ω := wall f s1 s2
      let at0 := atoms f x s1 s2
      let at1 := atoms f x' s1 s2
      let big := pow5 (dist x ω)
      let big' := pow5 (dist x' ω)
      #[1.0, defect f ω x x', curve f ω x ξ,
        at0[0]! * at0[0]! / big, at0[0]! * at0[1]! / big, at0[0]! * at0[2]! / big,
        at0[1]! * at0[0]! / big, at0[1]! * at0[1]! / big, at0[1]! * at0[2]! / big,
        at0[2]! * at0[0]! / big, at0[2]! * at0[1]! / big, at0[2]! * at0[2]! / big,
        at1[0]! * at1[0]! / big', at1[0]! * at1[1]! / big', at1[0]! * at1[2]! / big',
        at1[1]! * at1[0]! / big', at1[1]! * at1[1]! / big', at1[1]! * at1[2]! / big',
        at1[2]! * at1[0]! / big', at1[2]! * at1[1]! / big', at1[2]! * at1[2]! / big'])
      panels points
    mass := larger mass (rel res[0]! 1.0)
    for a in [0:21] do
      total := total.set! a (total[a]! + q[j]! * res[a]!)
  let link (i j : Nat) : Float := total[3 + 3 * i + j]!
  let link' (i j : Nat) : Float := total[12 + 3 * i + j]!
  -- the other sides
  let q0 := charges q (0.0, 0.0)
  let cz := chargeAt f sites q x
  let frozen := charges q cz
  let g := gauge f x
  let g' := gauge f x'
  let defectRhs := potential sites q0 x + (cz.1 * (g'.1 - g.1) + cz.2 * (g'.2 - g.2)) -
    potential sites q0 x'
  let size := potential sites q0 x + potential sites q0 x'
  let mut hess := 0.0
  let mut hessIn := 0.0
  let mut hessSize := 0.0
  for j in [0:sites.size] do
    hess := hess + frozen[j]! * bend sites[j]! x ξ
    hessIn := hessIn + frozen[j]! * bend sites[j]! x ξin
    hessSize := hessSize + Float.abs frozen[j]! / cube (dist x sites[j]!)
  let second := diff2 (fun τ => potential sites frozen (x.add (V.smul τ ξ))) 2.0e-3
  let tl := tilt f x ξin
  let mut form := 0.0
  for i in [0:3] do
    for j in [0:3] do
      form := form + link i j * sq (tl[i]! - tl[j]!)
  let ids := #[mass, Float.abs (total[1]! - defectRhs) / size,
    Float.abs (total[2]! - hess) / (hessSize * ξ.dot ξ),
    Float.abs (total[2]! - second) / (hessSize * ξ.dot ξ),
    Float.abs (-(3.0 / 2.0) * form - hessIn) / (hessSize * ξin.dot ξin)]
  -- cloud_nonneg at random points of the wall
  let mut least := 1.0e300
  for _ in [0:200] do
    let s1 ← uniform (-6.0) 6.0
    let s2 ← uniform (-6.0) 6.0
    let mut density := 0.0
    for j in [0:sites.size] do
      density := density + q0[j]! * poisson f sites[j]! s1 s2
    least := smaller least density
  -- certificate
  let ρ := ratio f x x'
  let mut cert := 0.0
  let mut certSize := 0.0
  for i in [0:3] do
    for j in [0:3] do
      let u := 0.5 * link i j * baseKernel ρ[i]! ρ[j]! + 0.5 * link' i j * tipKernel ρ[i]! ρ[j]!
      cert := cert + u
      certSize := certSize + Float.abs u
  let certMargin := (defectRhs - cert) / (certSize + size)
  -- link_form_nonneg and support, in the region
  let eigen (l : Nat → Nat → Float) : Float :=
    let e1 := l 1 2 + l 2 1
    let e2 := l 0 2 + l 2 0
    let e3 := l 0 1 + l 1 0
    let tr := 2.0 * e3 + e1 + e2
    let det := (e3 + e2) * (e3 + e1) - e3 * e3
    (tr - Float.sqrt (larger 0.0 (tr * tr - 4.0 * det))) / 2.0 / Float.abs tr
  let formMargin := if region then smaller (eigen link) (eigen link') else 1.0
  let supportMargin :=
    if region then (potential sites frozen x - potential sites frozen x') / size else 1.0
  return (ids, #[least, certMargin, formMargin, supportMargin], region)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Side.SweepCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Side.SweepCheck in
def main (args : List String) : IO Unit := do
  let seed := (args.getD 0 "1").toNat!
  let nPoint := (args.getD 1 "10").toNat!
  let nCloud := (args.getD 2 "10").toNat!
  let panels := (args.getD 3 "200").toNat!
  let points := (args.getD 4 "400").toNat!
  let mut state : UInt64 := UInt64.ofNat (seed * 2654435761 + 88172645463325252)
  let mut worst : Array Float := Array.replicate pointNames.size 0.0
  for _ in [0:nPoint] do
    let (res, next) := Id.run ((pointSample panels points).run state)
    state := next
    for i in [0:pointNames.size] do
      worst := worst.set! i (larger worst[i]! res[i]!)
  if 0 < nPoint then
    for i in [0:pointNames.size] do
      IO.println s!"{pointNames[i]!}: largest relative difference {sci worst[i]!}"
  let mut worstCloud : Array Float := Array.replicate cloudNames.size 0.0
  let mut least : Array Float := Array.replicate cloudMargins.size 1.0e300
  let mut inside := 0
  for _ in [0:nCloud] do
    let ((ids, margins, region), next) := Id.run ((cloudSample panels points).run state)
    state := next
    if region then inside := inside + 1
    for i in [0:cloudNames.size] do
      worstCloud := worstCloud.set! i (larger worstCloud[i]! ids[i]!)
    for i in [0:cloudMargins.size] do
      least := least.set! i (smaller least[i]! margins[i]!)
  if 0 < nCloud then
    for i in [0:cloudNames.size] do
      IO.println s!"{cloudNames[i]!}: largest relative difference {sci worstCloud[i]!}"
    for i in [0:cloudMargins.size] do
      if i < 2 || 0 < inside then
        IO.println s!"{cloudMargins[i]!}: least margin {sci least[i]!}"
  IO.println (s!"SUMMARY seed={seed} points={nPoint} configurations={nCloud} " ++
    s!"pairs in the region {inside} panels={panels} points per circle={points}")
