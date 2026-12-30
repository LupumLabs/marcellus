/-! # The corner family: two negative charges with dipoles and a uniform field (Lean `Float`)

Evidence only. The corner family is the closure of the configurations of the problem at the
degenerate corner named by the round-two hunt (a positive site running into `a` or `b`, another
one running to infinity):

  f(x) = -al/r_a - be/r_b + E.x + d_a.(x - a)/r_a^3 + d_b.(x - b)/r_b^3,

with `a = (-1, 0)`, `b = (1, 0)`, real `al`, `be`, a uniform field `E` (a far positive charge) and
dipoles `d_a`, `d_b` at the negative sites (a positive charge `|d|/eps` at distance `eps` from the
site, with `al` or `be` raised by the same amount). The eight coefficients enter linearly.

`corner search NPAIR NIN SEED [YMIN]`: for NPAIR random pairs `x1` in H+ and `x2` in H- (abscissae
in [-3, 3], heights in [YMIN, 3]) the four equations grad f(x1) = grad f(x2) = 0 leave a space of
dimension four of coefficient vectors; on its unit sphere the program maximises
  obj = min(margin(x1), margin(x2)),  margin = -lmax / (|lmax| + |lmin|)
of the two planar Hessians (NIN random starts, then a shrinking random walk). obj > 0 means both
points are nondegenerate local maxima of one member of the family. It prints the best pairs.

`corner climb NSTEP SEED x1 y1 x2 y2`: random-perturbation climb of the same objective over the
pair, from the given pair.

`corner show x1 y1 x2 y2`: the optimum for one pair with its coefficient vector
(al, be, Ex, Ey, dax, day, dbx, dby) and the eigenvalues at both points.

Claims backed: see `README.md` (the corner family has members with nondegenerate maxima on both
sides of the line ab).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Corner

@[noinline] def c0 : Float := 0.0
@[noinline] def c1 : Float := 1.0
@[noinline] def c2 : Float := 2.0
@[noinline] def c3 : Float := 3.0
@[noinline] def c15 : Float := 15.0
@[noinline] def cH : Float := 0.5
@[noinline] def cTiny : Float := 1e-300

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

/-- gradient and Hessian `#[gx, gy, hxx, hxy, hyy]` of `1/R` at `X = (u, v)` -/
def jetInv (u v : Float) : Array Float :=
  let r2 := u*u + v*v
  let r := Float.sqrt r2
  let r3 := r2*r
  let r5 := r3*r2
  #[-u/r3, -v/r3, (c3*u*u - r2)/r5, c3*u*v/r5, (c3*v*v - r2)/r5]

/-- gradient and Hessian of the dipole `(d.X)/R^3` at `X = (u, v)`, `d = (p, q)` -/
def jetDip (p q u v : Float) : Array Float :=
  let r2 := u*u + v*v
  let r := Float.sqrt r2
  let r3 := r2*r
  let r5 := r3*r2
  let r7 := r5*r2
  let dx := p*u + q*v
  #[p/r3 - c3*dx*u/r5, q/r3 - c3*dx*v/r5,
    -(c3*c2*p*u)/r5 - c3*dx/r5 + c15*dx*u*u/r7,
    -(c3*(p*v + q*u))/r5 + c15*dx*u*v/r7,
    -(c3*c2*q*v)/r5 - c3*dx/r5 + c15*dx*v*v/r7]

/-- jets of the eight basis functions at `(x, y)`:
`-1/r_a, -1/r_b, x, y, (x+1)/r_a^3, y/r_a^3, (x-1)/r_b^3, y/r_b^3` -/
def basisJets (x y : Float) : Array (Array Float) :=
  let ja := jetInv (x + c1) y
  let jb := jetInv (x - c1) y
  #[ja.map (fun t => -t), jb.map (fun t => -t),
    #[c1, c0, c0, c0, c0], #[c0, c1, c0, c0, c0],
    jetDip c1 c0 (x + c1) y, jetDip c0 c1 (x + c1) y,
    jetDip c1 c0 (x - c1) y, jetDip c0 c1 (x - c1) y]

def dot (a b : Array Float) : Float := Id.run do
  let mut s := c0
  for i in [0:a.size] do
    s := s + a[i]! * b[i]!
  return s

def axpy (t : Float) (a b : Array Float) : Array Float := Id.run do
  let mut r := b
  for i in [0:a.size] do
    r := r.set! i (b[i]! + t * a[i]!)
  return r

def normalize (a : Array Float) : Array Float :=
  let n := Float.sqrt (dot a a)
  if n > cTiny then a.map (· / n) else a

/-- orthonormal basis of the orthogonal complement of the rows (modified Gram-Schmidt on the
rows, then on the unit vectors) -/
def nullBasis (rows : Array (Array Float)) (n : Nat) : Array (Array Float) := Id.run do
  let mut q : Array (Array Float) := #[]
  for r in rows do
    let mut v := r
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-12 * Float.sqrt (dot r r) then
      q := q.push (normalize v)
  let mut out : Array (Array Float) := #[]
  for k in [0:n] do
    let mut v : Array Float := (Array.replicate n c0).set! k c1
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
      for w in out do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-7 then
      out := out.push (normalize v)
  return out

/-- eigenvalues `(lmin, lmax)` of the symmetric matrix `[[a, b], [b, c]]` -/
def eig2 (a b c : Float) : Float × Float :=
  let m := cH*(a + c)
  let d := Float.sqrt (cH*(a - c)*(cH*(a - c)) + b*b)
  (m - d, m + d)

def margin (a b c : Float) : Float :=
  let (l1, l2) := eig2 a b c
  let s := Float.abs l1 + Float.abs l2
  if s > cTiny then -l2 / s else -c1

structure Pair where
  nb : Array (Array Float)        -- null basis (coefficient vectors of length 8)
  h1 : Array (Array Float)        -- Hessian (3 numbers) at x1 of each null vector
  h2 : Array (Array Float)
deriving Inhabited

def mkPair (x1 y1 x2 y2 : Float) : Pair := Id.run do
  let j1 := basisJets x1 y1
  let j2 := basisJets x2 y2
  let row (j : Array (Array Float)) (i : Nat) : Array Float := j.map (fun t => t[i]!)
  let nb := nullBasis #[row j1 0, row j1 1, row j2 0, row j2 1] 8
  let hes (j : Array (Array Float)) (v : Array Float) : Array Float := Id.run do
    let mut a := c0
    let mut b := c0
    let mut c := c0
    for k in [0:8] do
      a := a + v[k]! * (j[k]!)[2]!
      b := b + v[k]! * (j[k]!)[3]!
      c := c + v[k]! * (j[k]!)[4]!
    return #[a, b, c]
  return { nb := nb, h1 := nb.map (hes j1), h2 := nb.map (hes j2) }

def objT (p : Pair) (t : Array Float) : Float := Id.run do
  let mut a1 := c0
  let mut b1 := c0
  let mut d1 := c0
  let mut a2 := c0
  let mut b2 := c0
  let mut d2 := c0
  for i in [0:p.nb.size] do
    let ti := t[i]!
    let u := p.h1[i]!
    let v := p.h2[i]!
    a1 := a1 + ti*u[0]!
    b1 := b1 + ti*u[1]!
    d1 := d1 + ti*u[2]!
    a2 := a2 + ti*v[0]!
    b2 := b2 + ti*v[1]!
    d2 := d2 + ti*v[2]!
  let m1 := margin a1 b1 d1
  let m2 := margin a2 b2 d2
  return (if m1 < m2 then m1 else m2)

def gauss (g : Rng) : Float × Rng :=
  let (u1, g) := g.next
  let (u2, g) := g.next
  (Float.sqrt (-c2 * Float.log (u1 + 1e-300)) * Float.cos (6.283185307179586 * u2), g)

def randUnit (k : Nat) (g : Rng) : Array Float × Rng := Id.run do
  let mut g := g
  let mut v : Array Float := #[]
  for _ in [0:k] do
    let (x, g') := gauss g
    g := g'
    v := v.push x
  return (normalize v, g)

/-- maximise `objT` on the unit sphere of the null space -/
def optPair (p : Pair) (nIn : Nat) (g : Rng) : Float × Array Float × Rng := Id.run do
  let k := p.nb.size
  let mut g := g
  let mut best := -c2
  let mut bt : Array Float := Array.replicate k c0
  for _ in [0:nIn] do
    let (t, g') := randUnit k g
    g := g'
    let o := objT p t
    if o > best then
      best := o
      bt := t
  let mut step := cH
  for _ in [0:40] do
    for _ in [0:30] do
      let (d, g') := randUnit k g
      g := g'
      let t := normalize (axpy step d bt)
      let o := objT p t
      if o > best then
        best := o
        bt := t
    step := step * 0.7
  return (best, bt, g)

def coeffs (p : Pair) (t : Array Float) : Array Float := Id.run do
  let mut c : Array Float := Array.replicate 8 c0
  for i in [0:p.nb.size] do
    c := axpy t[i]! p.nb[i]! c
  return c

def fmt (x : Float) : String := toString x

def getF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | none => d
  | some s =>
    let cs := s.toList
    let (neg, cs) := match cs with
      | '-' :: t => (true, t)
      | '+' :: t => (false, t)
      | t => (false, t)
    let rec go (cs : List Char) (mant : Nat) (frac : Nat) (dot : Bool) : Nat × Nat × List Char :=
      match cs with
      | [] => (mant, frac, [])
      | ch :: t =>
        if ch.isDigit then
          go t (mant * 10 + (ch.toNat - '0'.toNat)) (if dot then frac + 1 else frac) dot
        else if ch == '.' then go t mant frac true
        else (mant, frac, ch :: t)
    let (mant, frac, rest) := go cs 0 0 false
    let ex : Int := match rest with
      | 'e' :: t | 'E' :: t =>
        let (eneg, t) := match t with
          | '-' :: t' => (true, t')
          | '+' :: t' => (false, t')
          | t' => (false, t')
        let v := t.foldl
          (fun acc ch => if ch.isDigit then acc * 10 + (ch.toNat - '0'.toNat) else acc) 0
        if eneg then -(Int.ofNat v) else Int.ofNat v
      | _ => 0
    let e10 : Int := ex - Int.ofNat frac
    let v := if e10 >= 0 then Float.ofScientific (mant * 10 ^ e10.toNat) false 0
             else Float.ofScientific mant true (-e10).toNat
    if neg then -v else v

def getN (args : List String) (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

def showPair (x1 y1 x2 y2 : Float) (nIn : Nat) (g : Rng) : IO Unit := do
  let p := mkPair x1 y1 x2 y2
  let (o, t, _) := optPair p nIn g
  let c := coeffs p t
  IO.println s!"pair x1 = ({fmt x1}, {fmt y1})  x2 = ({fmt x2}, {fmt y2})  obj = {fmt o}"
  IO.println s!"  null dimension {p.nb.size}"
  IO.println s!"  al be Ex Ey dax day dbx dby = {c.toList.map fmt}"
  let j1 := basisJets x1 y1
  let j2 := basisJets x2 y2
  for (nm, j) in [("x1", j1), ("x2", j2)] do
    let mut v : Array Float := Array.replicate 5 c0
    for k in [0:8] do
      v := axpy c[k]! j[k]! v
    let (l1, l2) := eig2 v[2]! v[3]! v[4]!
    IO.println s!"  {nm}: grad = ({fmt v[0]!}, {fmt v[1]!})  eig = ({fmt l1}, {fmt l2})"

def runSearch (args : List String) : IO Unit := do
  let nPair := getN args 1 1000
  let nIn := getN args 2 100
  let seed := getN args 3 1
  let ymin := getF args 4 0.05
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 12345⟩
  let mut best : Array (Float × Array Float) := #[]
  let mut nPos := 0
  for _ in [0:nPair] do
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    let (r4, g4) := g3.next
    g := g4
    let x1 := -c3 + 6.0*r1
    let y1 := ymin + (c3 - ymin)*r2
    let x2 := -c3 + 6.0*r3
    let y2 := -(ymin + (c3 - ymin)*r4)
    let p := mkPair x1 y1 x2 y2
    let (o, _, g') := optPair p nIn g
    g := g'
    if o > c0 then nPos := nPos + 1
    best := best.push (o, #[x1, y1, x2, y2])
    if best.size > 400 then
      best := (best.qsort (fun a b => a.1 > b.1)).extract 0 20
  best := (best.qsort (fun a b => a.1 > b.1)).extract 0 20
  IO.println s!"pairs {nPair}  with obj > 0: {nPos}"
  for (o, v) in best do
    IO.println s!"obj {fmt o}  x1 ({fmt v[0]!}, {fmt v[1]!})  x2 ({fmt v[2]!}, {fmt v[3]!})"

def runClimb (args : List String) : IO Unit := do
  let nStep := getN args 1 2000
  let seed := getN args 2 1
  let mut v : Array Float :=
    #[getF args 3 0.0, getF args 4 1.0, getF args 5 0.0, getF args 6 (-1.0)]
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 999⟩
  let ev (v : Array Float) (g : Rng) : Float × Rng :=
    if v[1]! <= 1e-3 || v[3]! >= -1e-3 then (-c2, g) else
    let p := mkPair v[0]! v[1]! v[2]! v[3]!
    let (o, _, g') := optPair p 60 g
    (o, g')
  let (o0, g0) := ev v g
  g := g0
  let mut best := o0
  let mut step := 0.2
  for it in [0:nStep] do
    let (d, g') := randUnit 4 g
    g := g'
    let w := axpy step d v
    let (o, g'') := ev w g
    g := g''
    if o > best then
      best := o
      v := w
    if it % 200 == 199 then
      step := step * 0.8
      IO.println (s!"step {it + 1}  obj {fmt best}  x1 ({fmt v[0]!}, {fmt v[1]!})  " ++
        s!"x2 ({fmt v[2]!}, {fmt v[3]!})")
  showPair v[0]! v[1]! v[2]! v[3]! 400 g

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "search" => runSearch args
  | some "climb" => runClimb args
  | some "show" =>
    showPair (getF args 1 0.0) (getF args 2 1.0) (getF args 3 0.0) (getF args 4 (-1.0)) 2000 ⟨777⟩
  | _ => IO.println ("usage: corner search NPAIR NIN SEED [YMIN] | " ++
      "climb NSTEP SEED x1 y1 x2 y2 | show x1 y1 x2 y2")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Corner

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Corner.run args
