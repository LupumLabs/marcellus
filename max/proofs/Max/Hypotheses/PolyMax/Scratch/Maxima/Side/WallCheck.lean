/-! # Float checks of the unit charge and of the wall (Lean `Float`)

`wallCheck SEED N`: N random samples from the seed SEED. A sample is a frame (sites k and l
at any distance, e of any length orthogonal to the line through them, the unit normal v), three
more sites on the side of -e with positive charges, coordinates z and z' in the upper
half-plane, coordinates σ of the wall, heights t and t₀, and directions. The definitions are
transcribed from `Offplane/Side/Stub/{Place, Charge, Kernel, Unit, Wall, Certificate}.lean`.
For each planned statement of `Offplane/Side/Unit.lean`, `Offplane/Side/Wall.lean` and
`Offplane/Side/Certificate.lean` that is an identity the program prints the largest relative
difference of its two sides, and for each inequality the least margin, which should not be
negative:

* Unit: `balance_eq`, `potential_eq_sum`, `field_inner`, `chargeAt_eq_sum`, `defect_sum`;
  `hessian_eq_sum` and `curve_sum` against second differences of the potential, and
  `newton_hasDerivAt`, `push_hasDerivAt` against central differences, all four with one step
  of Richardson and a step that is a fraction of the distance to the nearest site or source;
  `abs_push_le`, `abs_bend_le`.
* Wall: `lift_sub_wall`, `dist_lift_wall_sq`, `dist_place_wall_sq`, `dist_lift_sq`,
  `lift_side`, `height_le_dist`, `stewart`, `ratio_pos`, `atoms_ratio` and `edge_bound` (the
  largest |edge| √(1 + |σ|²) over σ up to 10⁶ in size).
* Certificate: `balance_wall`, `defect_wall`, `wall_curve`, `tilt_surj` (the direction is
  built by the rule of Cramer) and `wall_certificate` (the count of samples with a negative
  atom is printed).
* It also prints the field at the point of z of the charges with the opposite of the charge
  map of z at sites k and l, relative to the sum of the sizes of its terms. This is zero by
  `equilibrium_iff`, and it checks the transcription.

Evidence only. Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Side.WallCheck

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

/-- `Side.edge`. -/
def edge (f : Frame) (x : V) (s1 s2 : Float) (i j : Nat) : Float :=
  let a := atoms f x s1 s2
  a[i]! * a[j]! / pow5 (dist x (wall f s1 s2))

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

/-- The first derivative of g at 0 by central differences with one step of Richardson. -/
def diff1 (g : Float → Float) (h : Float) : Float :=
  let d (h : Float) := (g h - g (-h)) / (2.0 * h)
  (4.0 * d h - d (2.0 * h)) / 3.0

/-- The second derivative of g at 0 by central differences with one step of Richardson. -/
def diff2 (g : Float → Float) (h : Float) : Float :=
  let d (h : Float) := (g h - 2.0 * g 0.0 + g (-h)) / (h * h)
  (4.0 * d h - d (2.0 * h)) / 3.0

def identities : Array String :=
  #["lift_sub_wall", "dist_lift_wall_sq", "dist_place_wall_sq", "dist_lift_sq", "lift_side",
    "stewart", "atoms_ratio", "balance_wall", "defect_wall", "wall_curve", "tilt_surj",
    "balance_eq", "potential_eq_sum", "field_inner", "chargeAt_eq_sum", "defect_sum",
    "hessian_eq_sum (second differences)", "curve_sum (second differences)",
    "newton_hasDerivAt (central differences)", "push_hasDerivAt (central differences)",
    "field of the charges of the charge map (equilibrium_iff)"]

def inequalities : Array String :=
  #["height_le_dist", "wall_certificate", "abs_push_le", "abs_bend_le", "ratio_pos"]

/-- One random sample: the relative differences of the identities, the margins of the
inequalities relative to the size of their sides, whether an atom was negative, and the
largest |edge| √(1 + |σ|²) met. -/
def sample : StateM UInt64 (Array Float × Array Float × Bool × Float) := do
  -- the frame
  let a ← randomVec 1.0
  let b ← randomVec 1.0
  let f1 := V.smul (1.0 / a.norm) a
  let b' := b.sub (V.smul (b.dot f1) f1)
  let f2 := V.smul (1.0 / b'.norm) b'
  let f3 := f1.cross f2
  let mid ← randomVec 2.0
  let len ← uniform 0.5 3.0
  let el ← uniform 0.4 2.5
  let sign ← uniform (-1.0) 1.0
  let f : Frame :=
    { pk := mid.sub (V.smul (len / 2.0) f1), pl := mid.add (V.smul (len / 2.0) f1),
      e := V.smul el f2, v := if sign < 0.0 then V.smul (-1.0) f3 else f3 }
  -- three more sites on the side of -e, with positive charges
  let mut sites : Array V := #[f.pk, f.pl]
  let mut q : Array Float := #[← uniform (-2.0) 2.0, ← uniform (-2.0) 2.0]
  for _ in [0:3] do
    sites := sites.push (place f (← uniform (-3.0) 3.0) (-(← uniform 0.2 2.0)))
    q := q.push (← uniform 0.2 3.0)
  let q0 := charges q (0.0, 0.0)
  -- coordinates and points
  let z1 ← uniform (-3.0) 3.0
  let z2 ← uniform 0.2 2.5
  let w1 ← uniform (-3.0) 3.0
  let w2 ← uniform 0.2 2.5
  let s1 ← uniform (-4.0) 4.0
  let s2 ← uniform (-3.0) 3.0
  let t ← uniform (-2.0) 2.0
  let t0 ← uniform (-2.0) 2.0
  let x := place f z1 z2
  let x' := place f w1 w2
  let ω := wall f s1 s2
  let d := f.pl.sub f.pk
  let lifted := x.add (V.smul t f.v)
  let big := dist x ω
  let big' := dist x' ω
  let at0 := atoms f x s1 s2
  let at1 := atoms f x' s1 s2
  let ρ := ratio f x x'
  let mut ids : Array Float := #[]
  -- lift_sub_wall
  let lhs := lifted.sub ω
  let rhs := ((V.smul ((z1 - s1) / 2.0) d).add (V.smul z2 f.e)).add (V.smul (t - s2) f.v)
  ids := ids.push ((lhs.sub rhs).norm / (lhs.norm + rhs.norm))
  -- dist_lift_wall_sq, dist_place_wall_sq, dist_lift_sq, lift_side
  ids := ids.push (rel (sq (dist lifted ω))
    (sq ((z1 - s1) / 2.0) * sq d.norm + sq z2 * sq f.e.norm + sq (t - s2)))
  ids := ids.push (rel (sq big) (sq ((z1 - s1) / 2.0) * sq d.norm + sq z2 * sq f.e.norm + sq s2))
  ids := ids.push (rel (sq (dist lifted (x'.add (V.smul t0 f.v))))
    (sq ((z1 - w1) / 2.0) * sq d.norm + sq (z2 - w2) * sq f.e.norm + sq (t - t0)))
  ids := ids.push (rel (f.e.dot (lifted.sub f.pk)) (z2 * sq f.e.norm))
  -- stewart
  ids := ids.push (rel (at0[0]! + at0[1]! + at0[2]!) (sq big))
  -- atoms_ratio
  let mut worst := 0.0
  for i in [0:3] do
    worst := larger worst (rel (at0[i]! * sq (1.0 / ρ[i]!)) at1[i]!)
  ids := ids.push worst
  -- balance_wall
  let β := balance f ω x
  ids := ids.push (larger
    (rel β.1 ((1.0 - s1) / 2.0 * cube (dist x f.pk) / cube big))
    (rel β.2 ((1.0 + s1) / 2.0 * cube (dist x f.pl) / cube big)))
  -- defect_wall
  let dw := defect f ω x x'
  let dwRhs := (at0[0]! * ρ[0]! + at0[1]! * ρ[1]! + at0[2]! * ρ[2]!) / cube big - 1.0 / big'
  ids := ids.push (Float.abs (dw - dwRhs) / (1.0 / big + 1.0 / big'))
  -- wall_curve, for a direction orthogonal to v
  let ξ := (V.smul (← uniform (-1.0) 1.0) f1).add (V.smul (← uniform (-1.0) 1.0) f2)
  let tl := tilt f x ξ
  let mut form := 0.0
  let mut size := 0.0
  for i in [0:3] do
    for j in [0:3] do
      form := form + edge f x s1 s2 i j * sq (tl[i]! - tl[j]!)
      size := size + Float.abs (edge f x s1 s2 i j) * sq (tl[i]! - tl[j]!)
  ids := ids.push (Float.abs (curve f ω x ξ - -(3.0 / 2.0) * form) / (3.0 / 2.0 * size))
  -- tilt_surj: ξ = α A + β B with the two inner products prescribed
  let dd : Array Float := #[← uniform (-2.0) 2.0, ← uniform (-2.0) 2.0, ← uniform (-2.0) 2.0]
  let av := x.sub f.pk
  let bv := x.sub f.pl
  let g1 := (dd[0]! - dd[2]!) * sq (dist x f.pk)
  let g2 := (dd[1]! - dd[2]!) * sq (dist x f.pl)
  let gram := av.dot av * bv.dot bv - sq (av.dot bv)
  let η := (V.smul ((g1 * bv.dot bv - g2 * av.dot bv) / gram) av).add
    (V.smul ((g2 * av.dot av - g1 * av.dot bv) / gram) bv)
  let tη := tilt f x η
  worst := Float.abs (f.v.dot η) / η.norm
  for i in [0:3] do
    for j in [0:3] do
      worst := larger worst (Float.abs (tη[i]! - tη[j]! - (dd[i]! - dd[j]!)) / 4.0)
  ids := ids.push worst
  -- balance_eq, at a point of space and a source of space
  let y ← randomVec 3.0
  let s ← randomVec 3.0
  let ya := y.sub f.pk
  let yb := y.sub f.pl
  let yg := ya.dot ya * yb.dot yb - sq (ya.dot yb)
  let βy := balance f s y
  ids := ids.push (larger
    (rel βy.1 ((push s y ya * yb.dot yb - push s y yb * ya.dot yb) / yg * cube (dist y f.pk)))
    (rel βy.2 ((push s y yb * ya.dot ya - push s y ya * ya.dot yb) / yg * cube (dist y f.pl))))
  -- potential_eq_sum, field_inner
  let ζ ← randomVec 1.0
  let mut sumNewton := 0.0
  let mut sumPush := 0.0
  let mut sumBend := 0.0
  for j in [0:sites.size] do
    sumNewton := sumNewton + q[j]! * newton sites[j]! y
    sumPush := sumPush + q[j]! * push sites[j]! y ζ
    sumBend := sumBend + q[j]! * bend sites[j]! y ζ
  ids := ids.push (rel (potential sites q y) sumNewton)
  ids := ids.push (rel ((field sites q y).dot ζ) sumPush)
  -- chargeAt_eq_sum
  let cy := chargeAt f sites q y
  let mut c1 := 0.0
  let mut c2 := 0.0
  for j in [0:sites.size] do
    let βj := balance f sites[j]! y
    c1 := c1 + q0[j]! * βj.1
    c2 := c2 + q0[j]! * βj.2
  ids := ids.push (larger (rel cy.1 c1) (rel cy.2 c2))
  -- defect_sum
  let cz := chargeAt f sites q x
  let g := gauge f x
  let g' := gauge f x'
  let lhsD := potential sites q0 x + (cz.1 * (g'.1 - g.1) + cz.2 * (g'.2 - g.2)) -
    potential sites q0 x'
  let mut rhsD := 0.0
  for j in [0:sites.size] do
    rhsD := rhsD + q0[j]! * defect f sites[j]! x x'
  ids := ids.push (Float.abs (lhsD - rhsD) / (potential sites q0 x + potential sites q0 x'))
  -- hessian_eq_sum against second differences; the step is a fraction of the distance to
  -- the nearest site and the difference is relative to the sum of the sizes of the terms
  let mut nearY := 1.0e300
  let mut nearX := 1.0e300
  let mut sizeBend := 0.0
  for j in [0:sites.size] do
    nearY := smaller nearY (dist y sites[j]!)
    nearX := smaller nearX (dist x sites[j]!)
    sizeBend := sizeBend + Float.abs q[j]! * ζ.dot ζ / cube (dist y sites[j]!)
  ids := ids.push (Float.abs
    (diff2 (fun τ => potential sites q (y.add (V.smul τ ζ))) (2.0e-3 * nearY) - sumBend) /
      sizeBend)
  -- curve_sum against second differences, at the point of z and a direction of space
  let frozen := charges q cz
  let mut sumCurve := 0.0
  let mut sizeCurve := 0.0
  for j in [0:sites.size] do
    sumCurve := sumCurve + q0[j]! * curve f sites[j]! x ζ
    sizeCurve := sizeCurve + Float.abs frozen[j]! * ζ.dot ζ / cube (dist x sites[j]!)
  ids := ids.push (Float.abs
    (diff2 (fun τ => potential sites frozen (x.add (V.smul τ ζ))) (2.0e-3 * nearX) -
      sumCurve) / sizeCurve)
  -- newton_hasDerivAt, push_hasDerivAt, with a step that is a fraction of the distance to s
  let gap := dist y s
  ids := ids.push (Float.abs
    (diff1 (fun τ => newton s (y.add (V.smul τ ζ))) (1.0e-3 * gap) + push s y ζ) /
      (ζ.norm / sq gap))
  ids := ids.push (Float.abs
    (diff1 (fun τ => push s (y.add (V.smul τ ζ)) ζ) (1.0e-3 * gap) + bend s y ζ) /
      (ζ.dot ζ / cube gap))
  -- the field of the charges of the charge map vanishes at the point of z
  let mut sizeField := 0.0
  for j in [0:sites.size] do
    sizeField := sizeField + Float.abs frozen[j]! / sq (dist x sites[j]!)
  ids := ids.push ((field sites frozen x).norm / sizeField)
  -- inequalities
  let mut ineqs : Array Float := #[]
  ineqs := ineqs.push ((dist y ω - f.e.dot (y.sub f.pk) / f.e.norm) / dist y ω)
  let mut cert := 0.0
  let mut certSize := 0.0
  for i in [0:3] do
    for j in [0:3] do
      let u := 0.5 * edge f x s1 s2 i j * baseKernel ρ[i]! ρ[j]! +
        0.5 * edge f x' s1 s2 i j * tipKernel ρ[i]! ρ[j]!
      cert := cert + u
      certSize := certSize + Float.abs u
  ineqs := ineqs.push ((dw - cert) / (certSize + 1.0 / big + 1.0 / big'))
  ineqs := ineqs.push ((ζ.norm / sq (dist y s) - Float.abs (push s y ζ)) * sq (dist y s))
  ineqs := ineqs.push ((4.0 * ζ.dot ζ / cube (dist y s) - Float.abs (bend s y ζ)) *
    cube (dist y s))
  ineqs := ineqs.push (smaller ρ[0]! ρ[1]!)
  -- edge_bound: far points of the wall
  let mut far := 0.0
  for _ in [0:40] do
    let scale := Float.exp (← uniform 0.0 14.0)
    let u1 := scale * (← uniform (-1.0) 1.0)
    let u2 := scale * (← uniform (-1.0) 1.0)
    for i in [0:3] do
      for j in [0:3] do
        far := larger far (Float.abs (edge f x u1 u2 i j) * Float.sqrt (1.0 + u1 * u1 + u2 * u2))
  return (ids, ineqs, at0[0]! < 0.0 || at0[1]! < 0.0 || at0[2]! < 0.0, far)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Side.WallCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Side.WallCheck in
def main (args : List String) : IO Unit := do
  let seed := (args.getD 0 "1").toNat!
  let count := (args.getD 1 "1000").toNat!
  let mut state : UInt64 := UInt64.ofNat (seed * 2654435761 + 88172645463325252)
  let mut worst : Array Float := Array.replicate identities.size 0.0
  let mut least : Array Float := Array.replicate inequalities.size 1.0e300
  let mut negative := 0
  let mut far := 0.0
  for _ in [0:count] do
    let ((ids, ineqs, neg, edgeFar), next) := Id.run (sample.run state)
    state := next
    if neg then negative := negative + 1
    far := larger far edgeFar
    for i in [0:identities.size] do
      worst := worst.set! i (larger worst[i]! ids[i]!)
    for i in [0:inequalities.size] do
      least := least.set! i (smaller least[i]! ineqs[i]!)
  for i in [0:identities.size] do
    IO.println s!"{identities[i]!}: largest relative difference {sci worst[i]!}"
  for i in [0:inequalities.size] do
    IO.println s!"{inequalities[i]!}: least margin {sci least[i]!}"
  IO.println s!"edge_bound: largest |edge| sqrt(1 + |sigma|^2) {sci far}"
  IO.println s!"SUMMARY seed={seed} samples={count} with a negative atom {negative}"
