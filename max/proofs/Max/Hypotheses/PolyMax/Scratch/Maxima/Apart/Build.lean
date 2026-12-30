/-! # Configurations with prescribed maxima at two points (Lean `Float`)

Sites `a = (-1, 0)`, `b = (1, 0)`. For a pair `x1`, `x2` and one positive unit charge at `p`, the
program looks for a configuration with coplanar positive charges whose potential has zero
gradient at `x1` and `x2` and Hessians `-h1 I`, `-h2 I` there, `h1, h2 > 0`: two nondegenerate
maxima.

In the closure of the problem (coefficients of both signs on the eight corner functions
`1/r_a, 1/r_b, x, y` and the four dipoles at `a`, `b`) such a potential exists exactly when the
class of the jet of `1/|x - p|` modulo the corner jets equals the class of
`(0, 0, -h1 I, -h2 I)` with `h1, h2 > 0` (claim D2 of `reports/Apart.txt`); `h1, h2` solve a
two by two system.

`build find x1 y1 x2 y2 [NRING]`: search of `p` (rings about `x1`, `x2`, `a`, `b`, layers next
to the line ab and to the four lines through a point `x_i` and a site, then pattern search) for
the largest `min(h1 |p - x1|^3, h2 |p - x2|^3)`; positive means that the closure has a
potential with maxima at `x1` and `x2`.

`build make x1 y1 x2 y2 px py [EPSA] [EPSB] [DFAR] [PHI]`: the closure potential (its eight
corner coefficients), then a genuine configuration: the dipole at `a` is replaced by two
positive charges at distance EPSA from `a` in the directions of the dipole turned by `+-PHI`,
the same at `b` with EPSB, the uniform field by two positive charges at distance DFAR. The ten
unknowns (the charges at `a`, `b`, the six new charges, `h1`, `h2`) solve the ten linear
equations: zero gradients and Hessians `-h1 I`, `-h2 I` at `x1` and `x2`. The program prints
them, the residual, and the configuration as a `CFG` line (`x y z q` per site, `a` and `b`
first) when all ten are positive.

Claims backed: R1 of `reports/Apart.txt`; commands and records in `README.md`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Build

@[noinline] def c0 : Float := 0.0
@[noinline] def c1 : Float := 1.0
@[noinline] def c2 : Float := 2.0
@[noinline] def c3 : Float := 3.0
@[noinline] def c15 : Float := 15.0
@[noinline] def cH : Float := 0.5
@[noinline] def cTiny : Float := 1e-300
@[noinline] def cBad : Float := -1e300
@[noinline] def cTwoPi : Float := 6.283185307179586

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

def jet10 (j1 j2 : Array Float) : Array Float :=
  #[j1[0]!, j1[1]!, j2[0]!, j2[1]!, j1[2]!, j1[3]!, j1[4]!, j2[2]!, j2[3]!, j2[4]!]

def cornerJets (x y : Float) : Array (Array Float) :=
  #[jetInv (x + c1) y, jetInv (x - c1) y,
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

def nullBasis (rows : Array (Array Float)) (n : Nat) : Array (Array Float) := Id.run do
  let mut q : Array (Array Float) := #[]
  for r in rows do
    let mut v := normalize r
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-10 then
      q := q.push (normalize v)
  let mut out : Array (Array Float) := #[]
  for k in [0:n] do
    let mut v : Array Float := (Array.replicate n c0).set! k c1
    for _ in [0:2] do
      for w in q do
        v := axpy (-(dot v w)) w v
      for w in out do
        v := axpy (-(dot v w)) w v
    if Float.sqrt (dot v v) > 1e-6 then
      out := out.push (normalize v)
  return out

structure Frame where
  x1 : Float
  y1 : Float
  x2 : Float
  y2 : Float
  l1 : Array Float
  l2 : Array Float
  rows : Array (Array Float)
deriving Inhabited

def cornerRows (x1 y1 x2 y2 : Float) : Array (Array Float) := Id.run do
  let j1 := cornerJets x1 y1
  let j2 := cornerJets x2 y2
  let mut rows : Array (Array Float) := #[]
  for k in [0:8] do
    rows := rows.push (jet10 j1[k]! j2[k]!)
  return rows

def mkFrame (x1 y1 x2 y2 : Float) : Frame :=
  let rows := cornerRows x1 y1 x2 y2
  let nb := nullBasis rows 10
  let z : Array Float := Array.replicate 10 c0
  { x1 := x1, y1 := y1, x2 := x2, y2 := y2, l1 := nb.getD 0 z, l2 := nb.getD 1 z, rows := rows }

def chargeJet (f : Frame) (px py : Float) : Array Float :=
  jet10 (jetInv (f.x1 - px) (f.y1 - py)) (jetInv (f.x2 - px) (f.y2 - py))

def distTo (px py cx cy : Float) : Float :=
  Float.sqrt ((px - cx)*(px - cx) + (py - cy)*(py - cy))

def fmin (a b : Float) : Float := if a < b then a else b

def dmin (f : Frame) (px py : Float) : Float :=
  fmin (fmin (distTo px py f.x1 f.y1) (distTo px py f.x2 f.y2))
    (fmin (distTo px py (-c1) c0) (distTo px py c1 c0))

def scaleOf (f : Frame) : Float :=
  fmin (fmin (distTo f.x1 f.y1 f.x2 f.y2) c2)
    (fmin (fmin (distTo f.x1 f.y1 (-c1) c0) (distTo f.x1 f.y1 c1 c0))
      (fmin (distTo f.x2 f.y2 (-c1) c0) (distTo f.x2 f.y2 c1 c0)))

/-- the jets `(0, 0, I, 0)` and `(0, 0, 0, I)` -/
def jetI1 : Array Float := #[c0, c0, c0, c0, c1, c0, c1, c0, c0, c0]
def jetI2 : Array Float := #[c0, c0, c0, c0, c0, c0, c0, c1, c0, c1]

/-- `(h1, h2)` with class of the unit charge at `p` = class of `(0, 0, -h1 I, -h2 I)`; none if
the class is not resolved (below 1e-9 of the jet) or the two by two system is singular -/
def depths (f : Frame) (px py : Float) : Option (Float × Float) :=
  let j := chargeJet f px py
  let a := dot f.l1 j
  let b := dot f.l2 j
  let m := Float.sqrt (dot j j)
  if Float.sqrt (a*a + b*b) <= 1e-9 * m then none else
  let a1 := dot f.l1 jetI1
  let b1 := dot f.l2 jetI1
  let a2 := dot f.l1 jetI2
  let b2 := dot f.l2 jetI2
  let det := a1*b2 - a2*b1
  if Float.abs det < cTiny then none else
  -- h1 (a1, b1) + h2 (a2, b2) = -(a, b)
  some ((-(a*b2) + a2*b)/det, (-(a1*b) + a*b1)/det)

/-- relative depth of the pair of maxima made by the unit charge at `p`: the least of
`h_i |p - x_i|^3`, the Hessians over the Hessian of the charge itself -/
def objOf (f : Frame) (px py : Float) : Float :=
  match depths f px py with
  | none => cBad
  | some (h1, h2) =>
    let r1 := distTo px py f.x1 f.y1
    let r2 := distTo px py f.x2 f.y2
    fmin (h1*r1*r1*r1) (h2*r2*r2*r2)

def refine (f : Frame) (px py : Float) : Float × Float × Float := Id.run do
  let mut x := px
  let mut y := py
  let mut best := objOf f x y
  let mut step := 0.1 * dmin f px py
  let stop := 1e-11 * step
  for _ in [0:600] do
    let mut moved := false
    for k in [0:8] do
      let t := cTwoPi * k.toFloat / 8.0
      let nx := x + step * Float.cos t
      let ny := y + step * Float.sin t
      let v := objOf f nx ny
      if v > best then
        best := v
        x := nx
        y := ny
        moved := true
    if !moved then step := step * cH
    if step < stop then break
  return (x, y, best)

def candidates (f : Frame) (nRing : Nat) : Array (Float × Float) := Id.run do
  let mut out : Array (Float × Float) := #[]
  let nAng := 48
  let rmin := 1e-3 * scaleOf f
  let lr := Float.log 3e4 / nRing.toFloat
  let nR := (Float.log (30.0 / rmin) / lr).ceil.toUInt64.toNat + 1
  let taus : Array Float := #[0.0, 1e-4, 1e-3, 1e-2, 0.04]
  let pts : Array (Float × Float) := #[(f.x1, f.y1), (f.x2, f.y2), (-c1, c0), (c1, c0)]
  for cidx in [0:4] do
    let (cx, cy) := pts[cidx]!
    for k in [0:nR] do
      let r := rmin * Float.exp (lr * k.toFloat)
      for i in [0:nAng] do
        let t := cTwoPi * (i.toFloat + cH * (k % 2).toFloat) / nAng.toFloat
        out := out.push (cx + r * Float.cos t, cy + r * Float.sin t)
  let lines : Array (Nat × Nat) := #[(2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
  for (i, j) in lines do
    let (cx, cy) := pts[i]!
    let (dx, dy) := pts[j]!
    let len := distTo cx cy dx dy
    let ux := (dx - cx) / len
    let uy := (dy - cy) / len
    for (ox, oy) in #[(cx, cy), (dx, dy)] do
      for k in [0:4*nR] do
        let r := rmin * Float.exp (0.25 * lr * k.toFloat)
        for tau in taus do
          for s in [0:4] do
            let sx := if s % 2 == 0 then c1 else -c1
            let sy := if s < 2 then c1 else -c1
            if !(tau == c0 && s >= 2) then
              out := out.push (ox + sx*r*ux - sy*tau*r*uy, oy + sx*r*uy + sy*tau*r*ux)
  return out

def fmt (x : Float) : String := toString x

/-- 17 significant digits -/
def fmtE (x : Float) : String := Id.run do
  if x == c0 then return "0"
  let ax := Float.abs x
  let mut e := Float.floor (Float.log10 ax)
  let mut m := ax / Float.pow 10.0 e
  if m < c1 then
    m := m * 10.0
    e := e - c1
  if m >= 10.0 then
    m := m / 10.0
    e := e + c1
  let mut mi := (m * 1e16).round.toUInt64.toNat
  if mi >= 100000000000000000 then
    mi := mi / 10
    e := e + c1
  let cs := (toString mi).toList
  let ei : Int :=
    if e < c0 then -(Int.ofNat (-e).toUInt64.toNat) else Int.ofNat e.toUInt64.toNat
  return (if x < c0 then "-" else "") ++ String.ofList (cs.take 1) ++ "." ++
    String.ofList (cs.drop 1) ++ "e" ++ toString ei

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

def runFind (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let nRing := getN args 5 40
  let f := mkFrame x1 y1 x2 y2
  let cs := candidates f nRing
  let vals := cs.map (fun p => objOf f p.1 p.2)
  let idx := (Array.range cs.size).qsort (fun i j => vals[i]! > vals[j]!)
  IO.println s!"pair x1 ({fmtE x1}, {fmtE y1})  x2 ({fmtE x2}, {fmtE y2})  candidates {cs.size}"
  let mut chosen : Array (Float × Float) := #[]
  for k in [0:idx.size] do
    if k >= 2000 || chosen.size >= 12 then break
    let (px, py) := cs[idx[k]!]!
    let close (q : Float × Float) : Bool := distTo px py q.1 q.2 <= 0.3 * dmin f px py
    if !(chosen.any close) then chosen := chosen.push (px, py)
  let mut best := cBad
  let mut bx := c0
  let mut bY := c0
  for (px, py) in chosen do
    let (x, y, v) := refine f px py
    IO.println s!"  from ({fmt px}, {fmt py}) [{objOf f px py}] to ({fmtE x}, {fmtE y}): {v}"
    if v > best then
      best := v
      bx := x
      bY := y
  IO.println s!"best relative depth {best} at p = ({fmtE bx}, {fmtE bY})"
  match depths f bx bY with
  | some (h1, h2) => IO.println s!"  h1 = {h1}  h2 = {h2}  (unit charge at p)"
  | none => pure ()

/-- Gaussian elimination with partial pivoting on the columns scaled to unit norm -/
def solve (cols : Array (Array Float)) (rhs : Array Float) : Array Float := Id.run do
  let n := rhs.size
  let norms := cols.map (fun c => Float.sqrt (dot c c))
  -- matrix rows: a[i][j] = cols[j][i] / norms[j], augmented with rhs
  let mut a : Array (Array Float) := #[]
  for i in [0:n] do
    let mut row : Array Float := #[]
    for j in [0:n] do
      row := row.push ((cols[j]!)[i]! / norms[j]!)
    a := a.push (row.push rhs[i]!)
  for k in [0:n] do
    let mut piv := k
    for i in [k+1:n] do
      if Float.abs (a[i]!)[k]! > Float.abs (a[piv]!)[k]! then piv := i
    let tmp := a[k]!
    a := a.set! k a[piv]!
    a := a.set! piv tmp
    let rk := a[k]!
    for i in [k+1:n] do
      let ri := a[i]!
      let m := ri[k]! / rk[k]!
      a := a.set! i (axpy (-m) rk ri)
  let mut x : Array Float := Array.replicate n c0
  for kk in [0:n] do
    let k := n - 1 - kk
    let mut s := (a[k]!)[n]!
    for j in [k+1:n] do
      s := s - (a[k]!)[j]! * x[j]!
    x := x.set! k (s / (a[k]!)[k]!)
  return (Array.range n).map (fun j => x[j]! / norms[j]!)

/-- least-squares coefficients of `v` on the eight corner rows (normal equations) -/
def cornerCoeffs (f : Frame) (v : Array Float) : Array Float :=
  let cols : Array (Array Float) :=
    (Array.range 8).map (fun i => (Array.range 8).map (fun j => dot f.rows[i]! f.rows[j]!))
  solve cols ((Array.range 8).map (fun i => dot f.rows[i]! v))

def runMake (args : List String) : IO Unit := do
  let x1 := getF args 1 0.0
  let y1 := getF args 2 1.0
  let x2 := getF args 3 0.0
  let y2 := getF args 4 (-1.0)
  let px := getF args 5 0.0
  let py := getF args 6 0.5
  let epsA := getF args 7 0.01
  let epsB := getF args 8 (0.02 * distTo x2 y2 c1 c0)
  let dFar := getF args 9 1000.0
  let phi := getF args 10 0.5
  let f := mkFrame x1 y1 x2 y2
  let jp := chargeJet f px py
  IO.println s!"pair x1 ({fmtE x1}, {fmtE y1})  x2 ({fmtE x2}, {fmtE y2})"
  IO.println s!"unit positive charge at p = ({fmtE px}, {fmtE py})"
  match depths f px py with
  | none => IO.println "class of the charge not resolved"
  | some (h1, h2) =>
    IO.println s!"closure: h1 = {h1}  h2 = {h2}"
    -- closure potential: J(p) + h1 I1 + h2 I2 = sum gamma_j R_j
    let v := axpy h2 jetI2 (axpy h1 jetI1 jp)
    let gam := cornerCoeffs f v
    let mut res := v
    for j in [0:8] do
      res := axpy (-gam[j]!) f.rows[j]! res
    IO.println s!"  corner coefficients gamma (f = 1/|x-p| - sum gamma_j chi_j): {gam.toList}"
    IO.println s!"  residual {Float.sqrt (dot res res)} of {Float.sqrt (dot v v)}"
    -- directions of the dipoles and of the field in f
    let dax := -gam[4]!
    let day := -gam[5]!
    let dbx := -gam[6]!
    let dby := -gam[7]!
    let ex := -gam[2]!
    let ey := -gam[3]!
    IO.println (s!"  pole at a {-gam[0]!}  pole at b {-gam[1]!}  dipole at a ({dax}, {day})  " ++
      s!"dipole at b ({dbx}, {dby})  field ({ex}, {ey})")
    let rot (x y t : Float) : Float × Float :=
      (x * Float.cos t - y * Float.sin t, x * Float.sin t + y * Float.cos t)
    let unit (x y : Float) : Float × Float :=
      let n := Float.sqrt (x*x + y*y)
      if n > cTiny then (x/n, y/n) else (c1, c0)
    let (uax, uay) := unit dax day
    let (ubx, uby) := unit dbx dby
    let (uex, uey) := unit ex ey
    let mut sites : Array (Float × Float) := #[]
    for sg in [c1, -c1] do
      let (rx, ry) := rot uax uay (sg * phi)
      sites := sites.push (-c1 + epsA * rx, epsA * ry)
    for sg in [c1, -c1] do
      let (rx, ry) := rot ubx uby (sg * phi)
      sites := sites.push (c1 + epsB * rx, epsB * ry)
    for sg in [c1, -c1] do
      let (rx, ry) := rot uex uey (sg * phi)
      sites := sites.push (dFar * rx, dFar * ry)
    -- unknowns: alpha, beta, six charges, h1, h2
    let mut cols : Array (Array Float) :=
      #[f.rows[0]!.map (fun t => -t), f.rows[1]!.map (fun t => -t)]
    for (sx, sy) in sites do
      cols := cols.push (chargeJet f sx sy)
    cols := cols.push jetI1
    cols := cols.push jetI2
    let rhs := jp.map (fun t => -t)
    let u := solve cols rhs
    let mut chk := jp
    for j in [0:10] do
      chk := axpy u[j]! cols[j]! chk
    IO.println s!"genuine configuration: residual of the ten equations {Float.sqrt (dot chk chk)}"
    IO.println s!"  alpha = {fmtE u[0]!}  beta = {fmtE u[1]!}"
    for k in [0:6] do
      let (sx, sy) := sites[k]!
      IO.println s!"  charge {fmtE u[2+k]!} at ({fmtE sx}, {fmtE sy})"
    IO.println s!"  h1 = {fmtE u[8]!}  h2 = {fmtE u[9]!}"
    let ok := (Array.range 10).all (fun j => u[j]! > c0)
    if ok then
      let mut line := s!"CFG -1 0 0 {fmtE (-u[0]!)} 1 0 0 {fmtE (-u[1]!)} {fmtE px} {fmtE py} 0 1"
      for k in [0:6] do
        let (sx, sy) := sites[k]!
        line := line ++ s!" {fmtE sx} {fmtE sy} 0 {fmtE u[2+k]!}"
      IO.println line
    else
      IO.println "not all ten unknowns are positive: change EPSA, EPSB, DFAR or PHI"

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "find" => runFind args
  | some "make" => runMake args
  | _ => IO.println ("usage: build find x1 y1 x2 y2 [NRING] | " ++
      "make x1 y1 x2 y2 px py [EPSA] [EPSB] [DFAR] [PHI]")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Build

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Build.run args
