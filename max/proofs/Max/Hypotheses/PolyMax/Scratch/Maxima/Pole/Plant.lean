/-! # Planted maxima against all far measures at once (Lean `Float`, evidence only)

For points x_1 .. x_n of H+ and near sources p_1 .. p_k (point charges of H+, or the uniform
field y), is there a far background that makes every x_i a strict local maximum of
f = Σ w_s / |x - s| + Σ q_j φ_j - α / r_a - β / r_b with one choice of (w, q, α, β)?
The far sources s run over a grid of the closed lower half-plane (and, with `WALL`, of the wall
Σ, the plane through ab orthogonal to the plane of the sites). The conditions are linear in
(w, q, α, β): grad f (x_i) = 0 and v ᵀ Hess f (x_i) v ≤ -t for the directions v. The program
maximises the margin t by the simplex method, adds the top eigenvector of each Hessian as a new
direction and solves again (cutting planes), so t > 0 at the end is a configuration with n maxima
in H+ and k near charges, and t ≤ 0 says that no far measure on the grid does it.

Rows are scaled by L_i² (gradient) and L_i³ (Hessian), L_i the distance from x_i to the nearest
near charge, and the near charges sum to 1: so t is the margin of the Hessians in units of
w_i = q / r_i³, the curvature of the near charge at the point (claim P2 of the round-two report:
at a maximum the background has radial curvature below -2 w_i and tangential curvature below
w_i). Without a near charge, or with the uniform field alone, L_i is the distance to the nearest
of a, b and the line ab and the scaled weights sum to 1.
A margin printed as 7 is an unbounded problem; a margin below -1 is a problem whose gradient
equations alone have no solution.

Usage (all numbers are decimal):

* `plant pts SGN WALL K x1 y1 ... xn yn - px1 py1 ...` solves one problem. `SGN` 0 asks
  α, β ≥ 0, `SGN` 1 lets them be real. `WALL` 1 adds wall sources. `K` is the grid size
  parameter. A near source `inf inf` is the uniform field. Prints t, the active far sites and a
  `CFG` line (rows `x y z q`, a and b first) when t > 0.
* `plant two SGN WALL K N SEED [UNI]` draws N random pairs with one random near charge (the
  uniform field if `UNI` is 1) and reports how many are feasible; prints the feasible ones.
* `plant scan SGN WALL K G px py x1 y1 x2 y2 [x0 x1 y0 y1]` scans a third point over a G × G
  grid of the box (default [-3, 3] × [0.05, 4]) and prints the largest margin of the three-point
  problem with the one near charge (px, py).
* `plant tri SGN WALL K N SEED [UNI]` draws N random triples with one random near charge and
  reports the largest margin.
* `plant climb SGN WALL K NP NNEAR STEPS SEED` random-restart hill climbing of the margin over
  the positions of NP points and NNEAR near charges, the points kept apart.

Backs the claims F1 to F4 of `reports/Pole.txt`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Plant

@[noinline] def kZero : Float := 0.0
@[noinline] def kOne : Float := 1.0
@[noinline] def kThree : Float := 3.0
@[noinline] def kEps : Float := 1e-9
@[noinline] def kBig : Float := 1e300

-- ---------------------------------------------------------------- parsing and printing
def parseNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n =>
    if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat (ip ++ fp) | return none
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat d).map fun n => -(n : Int)
      | '+' :: d => (parseNat d).map fun n => (n : Int)
      | d => (parseNat d).map fun n => (n : Int)
  let some ex := ex | return none
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)

def fmt (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x == 0.0 then return "0"
  let neg := x < 0.0
  let a := Float.abs x
  let mut ee : Int := (Float.floor (Float.log a / Float.log 10.0)).toInt64.toInt
  let mut m := a / Float.pow 10.0 (Float.ofInt ee)
  if m >= 10.0 then m := m / 10.0; ee := ee + 1
  if m < 1.0 then m := m * 10.0; ee := ee - 1
  let mi := (Float.round (m * 1e11)).toUInt64.toNat
  let (mi, e) := if mi >= 1000000000000 then (mi / 10, ee + 1) else (mi, ee)
  let s := toString mi
  let body := s!"{s.take 1}.{s.drop 1}e{e}"
  return (if neg then "-" else "") ++ body

@[inline] def rstep (g : UInt64) : UInt64 :=
  let g := g ^^^ (g >>> 12)
  let g := g ^^^ (g <<< 25)
  g ^^^ (g >>> 27)
@[inline] def rfl01 (g : UInt64) : Float :=
  ((g * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

-- ---------------------------------------------------------------- sources and jets
/-- A unit source: a point charge at (x, y, z), or when `uni` the uniform field y (the field
-y when `dn`: a far charge at infinity below). -/
structure Src where
  x : Float
  y : Float
  z : Float
  uni : Bool := false
  dn : Bool := false
  deriving Inhabited

/-- Planar jet at (X, Y): gradient and Hessian entries (gx, gy, hxx, hxy, hyy). -/
structure Jet where
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  deriving Inhabited

def jet (s : Src) (X Y : Float) : Jet :=
  if s.uni then
    { gx := 0.0, gy := (if s.dn then -1.0 else 1.0), hxx := 0.0, hxy := 0.0, hyy := 0.0 }
  else
  let dx := X - s.x
  let dy := Y - s.y
  let l := dx*dx + dy*dy + s.z*s.z
  let r := Float.sqrt l
  let r3 := l*r
  let r5 := r3*l
  { gx := -dx/r3, gy := -dy/r3, hxx := (3.0*dx*dx - l)/r5, hxy := 3.0*dx*dy/r5,
    hyy := (3.0*dy*dy - l)/r5 }

-- ---------------------------------------------------------------- simplex
structure LPRes where
  status : Nat
  obj : Float
  x : Array Float
  infeas : Float
  y : Array Float
  deriving Inhabited

/-- Maximise c·x subject to A x = b, x ≥ 0 (A is R × N, row major). Status 0 optimal,
1 infeasible, 2 unbounded, 3 iteration limit. -/
def simplex (R N : Nat) (A : FloatArray) (b c : Array Float) (maxIt : Nat := 4000) : LPRes :=
  Id.run do
  let W := N + R + 1
  let eps := kEps
  let mut T : FloatArray := ⟨Array.replicate ((R+2)*W) 0.0⟩
  for r in [0:R] do
    let sg := if b[r]! < 0.0 then -1.0 else 1.0
    for j in [0:N] do
      T := T.set! (r*W+j) (sg * A[r*N+j]!)
    T := T.set! (r*W+N+r) 1.0
    T := T.set! (r*W+W-1) (sg * b[r]!)
  for j in [0:N] do
    T := T.set! (R*W+j) (-(c[j]!))
  for j in [0:N] do
    let mut s := 0.0
    for r in [0:R] do s := s + T[r*W+j]!
    T := T.set! ((R+1)*W+j) (-s)
  let mut sb := 0.0
  for r in [0:R] do sb := sb + T[r*W+W-1]!
  T := T.set! ((R+1)*W+W-1) (-sb)
  let mut basis : Array Nat := Array.ofFn (n := R) (fun r => N + r.val)
  let mut phase := 1
  let mut it := 0
  let mut status := 0
  let mut done := false
  while !done do
    it := it + 1
    if it > maxIt then
      status := 3
      done := true
    else
      let orow := if phase == 1 then R+1 else R
      -- entering column
      let bland := it > 600
      let mut pc := N
      let mut best := -eps
      for j in [0:N] do
        let d := T[orow*W+j]!
        if d < best then
          if bland then
            if pc == N then pc := j
          else
            best := d
            pc := j
      if pc == N then
        if phase == 1 then
          if T[(R+1)*W+W-1]! < -1e-7 then
            status := 1
            done := true
          else
            -- drive artificials out of the basis
            for r in [0:R] do
              if basis[r]! >= N then
                let mut jj := N
                let mut bv := 1e-7
                for j in [0:N] do
                  let v := Float.abs T[r*W+j]!
                  if v > bv then
                    bv := v
                    jj := j
                if jj < N then
                  let inv := 1.0 / T[r*W+jj]!
                  for j in [0:W] do T := T.set! (r*W+j) (T[r*W+j]! * inv)
                  for i in [0:R+2] do
                    if i != r then
                      let f := T[i*W+jj]!
                      if f != 0.0 then
                        for j in [0:W] do
                          T := T.set! (i*W+j) (T[i*W+j]! - f * T[r*W+j]!)
                  basis := basis.set! r jj
            phase := 2
        else
          done := true
      else
        -- ratio test
        let mut pr := R
        let mut br := kBig
        for r in [0:R] do
          let a := T[r*W+pc]!
          if a > eps then
            let q := T[r*W+W-1]! / a
            if q < br - 1e-12 || (q < br + 1e-12 && pr < R && basis[r]! < basis[pr]!) then
              br := q
              pr := r
        if pr == R then
          -- no pivot row: with the bound on t this is rounding in the reduced cost; drop it
          T := T.set! (orow*W+pc) 0.0
        else
          let inv := 1.0 / T[pr*W+pc]!
          for j in [0:W] do T := T.set! (pr*W+j) (T[pr*W+j]! * inv)
          for i in [0:R+2] do
            if i != pr then
              let f := T[i*W+pc]!
              if f != 0.0 then
                for j in [0:W] do
                  T := T.set! (i*W+j) (T[i*W+j]! - f * T[pr*W+j]!)
          basis := basis.set! pr pc
  let mut x : Array Float := Array.replicate N 0.0
  for r in [0:R] do
    if basis[r]! < N then x := x.set! basis[r]! T[r*W+W-1]!
  let mut yd : Array Float := Array.replicate R 0.0
  for r in [0:R] do yd := yd.set! r T[R*W+N+r]!
  return { status, obj := T[R*W+W-1]!, x, infeas := -(T[(R+1)*W+W-1]!), y := yd }

-- ---------------------------------------------------------------- the planted problem
structure Prob where
  px : Array Float
  py : Array Float
  near : Array Src
  far : Array Src
  sgn : Nat
  deriving Inhabited

structure Sol where
  ok : Bool
  t : Float
  w : Array Float
  q : Array Float
  alpha : Float
  beta : Float
  lam : Float
  grad : Float
  y : Array Float := #[]
  conv : Bool := false
  deriving Inhabited

def srcA : Src := { x := -1.0, y := 0.0, z := 0.0 }
def srcB : Src := { x := 1.0, y := 0.0, z := 0.0 }

def dist (x y a b : Float) : Float := Float.sqrt ((x-a)*(x-a) + (y-b)*(y-b))

def scaleAt (P : Prob) (i : Nat) : Float := Id.run do
  let X := P.px[i]!
  let Y := P.py[i]!
  let mut L := kBig
  for s in P.near do
    if !s.uni then L := min L (dist X Y s.x s.y)
  if L < kBig then return L
  return min Y (min (dist X Y (-1.0) 0.0) (dist X Y 1.0 0.0))

/-- Largest eigenvalue and its unit eigenvector of [[a, b], [b, c]]. -/
def topEig (a b c : Float) : Float × Float × Float :=
  let m := 0.5*(a + c)
  let d := 0.5*(a - c)
  let rr := Float.sqrt (d*d + b*b)
  let lam := m + rr
  -- eigenvector (b, lam - a) or (lam - c, b)
  let (vx, vy) := if Float.abs (lam - a) > Float.abs (lam - c) then (b, lam - a) else (lam - c, b)
  let nn := Float.sqrt (vx*vx + vy*vy)
  if nn < 1e-300 then (lam, 1.0, 0.0) else (lam, vx/nn, vy/nn)

/-- Entries of the unit source `s` (sign `sg`) on the rows of the points: for each point the
scaled gradient (2 rows) and the scaled second derivative along each direction of `dirs`. -/
def column (P : Prob) (dirs : Array (Array (Float × Float))) (s : Src) (sg : Float) :
    Array Float := Id.run do
  let mut col : Array Float := #[]
  for i in [0:P.px.size] do
    let X := P.px[i]!
    let Y := P.py[i]!
    let L := scaleAt P i
    let L2 := L*L
    let L3 := L2*L
    let j := jet s X Y
    col := col.push (sg*L2*j.gx)
    col := col.push (sg*L2*j.gy)
    for (vx, vy) in dirs[i]! do
      col := col.push (sg*L3*(j.hxx*vx*vx + 2.0*j.hxy*vx*vy + j.hyy*vy*vy))
  return col

def absMax (a : Array Float) : Float := Id.run do
  let mut m := 0.0
  for v in a do m := max m (Float.abs v)
  return (if m > 0.0 then m else 1.0)

/-- One LP with the far sources `act` (indices into `P.far`) and the given directions. -/
def solveDirs (P : Prob) (act : Array Nat) (dirs : Array (Array (Float × Float))) : Sol :=
  Id.run do
  let n := P.px.size
  let K := act.size
  let kn := P.near.size
  let nsrc := K + kn + 2
  -- structural columns: far, near, alpha(+), beta(+), [alpha-, beta-], t+, t-, slacks, bound
  let nab := if P.sgn == 1 then 4 else 2
  let mut nH := 0
  for d in dirs do nH := nH + d.size
  let N := K + kn + nab + 2 + nH + 1
  let R := 2*n + nH + 2
  let mut A : FloatArray := ⟨Array.replicate (R*N) 0.0⟩
  let mut cmax : Array Float := Array.replicate nsrc 1.0
  for c in [0:nsrc] do
    let (s, sg) :=
      if c < K then (P.far[act[c]!]!, 1.0)
      else if c < K + kn then (P.near[c-K]!, 1.0)
      else if c == K + kn then (srcA, -1.0) else (srcB, -1.0)
    let col := column P dirs s sg
    let m := absMax col
    cmax := cmax.set! c m
    for r in [0:R-2] do
      A := A.set! (r*N+c) (col[r]! / m)
  if P.sgn == 1 then
    for r in [0:R-2] do
      A := A.set! (r*N+nsrc) (-(A[r*N+K+kn]!))
      A := A.set! (r*N+nsrc+1) (-(A[r*N+K+kn+1]!))
  let tcol := K + kn + nab
  let mut sl := tcol + 2
  let mut row := 0
  for i in [0:n] do
    for d in [0:dirs[i]!.size] do
      A := A.set! ((row+2+d)*N+tcol) 1.0
      A := A.set! ((row+2+d)*N+tcol+1) (-1.0)
      A := A.set! ((row+2+d)*N+sl) 1.0
      sl := sl + 1
    row := row + 2 + dirs[i]!.size
  -- normalisation row: the near charges sum to one (all the scaled weights without a near source)
  for c in [0:K+kn+nab] do
    if kn == 0 then A := A.set! ((R-1)*N+c) 1.0
    else if K <= c && c < K + kn then A := A.set! ((R-1)*N+c) (1.0 / cmax[c]!)
  let mut b : Array Float := Array.replicate R 0.0
  b := b.set! (R-1) 1.0
  -- bound row: t ≤ 10, so that the problem is never unbounded
  A := A.set! ((R-2)*N+tcol) 1.0
  A := A.set! ((R-2)*N+N-1) 1.0
  b := b.set! (R-2) 10.0
  let mut cobj : Array Float := Array.replicate N 0.0
  cobj := cobj.set! tcol 1.0
  cobj := cobj.set! (tcol+1) (-1.0)
  let res := simplex R N A b cobj
  if res.status != 0 then
    let tt := if res.status == 1 then -1.0 - res.infeas else -1.0
    return { ok := false, t := tt, w := #[], q := #[], alpha := 0.0, beta := 0.0, lam := 0.0,
             grad := 0.0, y := res.y }
  -- unscale
  let mut w : Array Float := Array.replicate P.far.size 0.0
  for c in [0:K] do
    w := w.set! act[c]! (res.x[c]! / cmax[c]!)
  let mut q : Array Float := #[]
  for c in [K:K+kn] do
    q := q.push (res.x[c]! / cmax[c]!)
  let alpha := (res.x[K+kn]! - (if P.sgn == 1 then res.x[nsrc]! else 0.0)) / cmax[K+kn]!
  let beta := (res.x[K+kn+1]! - (if P.sgn == 1 then res.x[nsrc+1]! else 0.0)) / cmax[K+kn+1]!
  return { ok := true, t := res.obj, w, q, alpha, beta, lam := 0.0, grad := 0.0, y := res.y }

/-- Scaled Hessian (L³ H) and scaled gradient (L² g) of the solution at point i. -/
def evalAt (P : Prob) (S : Sol) (i : Nat) : Float × Float × Float × Float × Float := Id.run do
  let X := P.px[i]!
  let Y := P.py[i]!
  let L := scaleAt P i
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  for c in [0:P.far.size] do
    let wc := S.w[c]!
    if wc != 0.0 then
      let j := jet P.far[c]! X Y
      gx := gx + wc*j.gx; gy := gy + wc*j.gy
      hxx := hxx + wc*j.hxx; hxy := hxy + wc*j.hxy; hyy := hyy + wc*j.hyy
  for c in [0:P.near.size] do
    let wc := S.q[c]!
    let j := jet P.near[c]! X Y
    gx := gx + wc*j.gx; gy := gy + wc*j.gy
    hxx := hxx + wc*j.hxx; hxy := hxy + wc*j.hxy; hyy := hyy + wc*j.hyy
  let ja := jet srcA X Y
  let jb := jet srcB X Y
  gx := gx - S.alpha*ja.gx - S.beta*jb.gx
  gy := gy - S.alpha*ja.gy - S.beta*jb.gy
  hxx := hxx - S.alpha*ja.hxx - S.beta*jb.hxx
  hxy := hxy - S.alpha*ja.hxy - S.beta*jb.hxy
  hyy := hyy - S.alpha*ja.hyy - S.beta*jb.hyy
  let L2 := L*L
  let L3 := L2*L
  return (L2*gx, L2*gy, L3*hxx, L3*hxy, L3*hyy)

def baseDirs (J : Nat) : Array (Float × Float) := Id.run do
  let mut d : Array (Float × Float) := #[]
  for k in [0:J] do
    let th := 3.141592653589793 * k.toFloat / J.toFloat
    d := d.push (Float.cos th, Float.sin th)
  return d

/-- Row and column generation. Rows: the top eigenvector of each Hessian that violates the
margin becomes a new direction. Columns: the far sources of the pool `P.far` with the most
negative reduced cost enter the active set. At the end `t` is the LP margin over the whole pool
up to the tolerances, `lam` the largest scaled eigenvalue of the Hessians of the solution (so
`t > 0` and `lam < 0` certify n strict maxima of that solution) and `conv` tells whether the
loop ended with nothing to add. -/
def solve (P : Prob) (rounds : Nat := 30) : Sol := Id.run do
  let n := P.px.size
  let pool := P.far.size
  let stride := max 1 (pool / 120)
  let mut inAct : Array Bool := Array.replicate pool false
  let mut act : Array Nat := #[]
  for c in [0:pool] do
    if c % stride == 0 || P.far[c]!.uni then
      act := act.push c
      inAct := inAct.set! c true
  let mut dirs : Array (Array (Float × Float)) := Array.replicate n (baseDirs 4)
  let mut best : Sol := default
  for _ in [0:rounds] do
    let S := solveDirs P act dirs
    if !S.ok then
      -- gradient equations infeasible on the active set: add everything once, then give up
      if act.size == pool then return S
      act := Array.range pool
      inAct := Array.replicate pool true
      continue
    let mut lam := -kBig
    let mut gr := 0.0
    let mut changed := false
    let mut newDirs := dirs
    for i in [0:n] do
      let (gx, gy, hxx, hxy, hyy) := evalAt P S i
      let (l, vx, vy) := topEig hxx hxy hyy
      gr := max gr (max (Float.abs gx) (Float.abs gy))
      if l > lam then lam := l
      if l > -S.t + 1e-7 + 1e-4 * Float.abs S.t then
        newDirs := newDirs.modify i (fun a => a.push (vx, vy))
        changed := true
    best := { S with lam := lam, grad := gr }
    -- pricing of the far sources outside the active set (rows of the current LP)
    if act.size < pool then
      let mut cand : Array (Float × Nat) := #[]
      for c in [0:pool] do
        if !inAct[c]! then
          let col := column P dirs P.far[c]! 1.0
          let m := absMax col
          let mut d0 := 0.0
          for r in [0:col.size] do d0 := d0 + S.y[r]! * col[r]!
          let d := d0 / m + (if P.near.size == 0 then S.y[S.y.size-1]! else 0.0)
          if d < -1e-7 then cand := cand.push (d, c)
      if cand.size > 0 then
        let sorted := cand.qsort (fun a b => a.1 < b.1)
        for k in [0:min 16 sorted.size] do
          let c := sorted[k]!.2
          act := act.push c
          inAct := inAct.set! c true
        changed := true
    if !changed then return { best with conv := true }
    dirs := newDirs
  return best

-- ---------------------------------------------------------------- the pairwise relaxation
/-- Value of the unit source at (X, Y). -/
def val (s : Src) (X Y : Float) : Float :=
  if s.uni then (if s.dn then -Y else Y) else
  let dx := X - s.x
  let dy := Y - s.y
  1.0 / Float.sqrt (dx*dx + dy*dy + s.z*s.z)

/-- The pairwise relaxation of the three-point problem with one near charge. Each pair of
points (1,2), (1,3), (2,3) gets its own far measure; the three measures must give the same
Hessian at each common point, the gradient equations hold for each measure at both its points,
and the level differences they define add up to zero around the triangle. The margin is the
one of `solveDirs` for the common Hessians. A positive margin for a triple whose exact problem
is infeasible says that no combination of two-point inequalities for far potentials (values,
gradients and Hessians at the two points) can exclude the triple. Returns (status, margin,
largest scaled eigenvalue of the common Hessians). -/
def relaxOnce (P : Prob) (dirs : Array (Array (Float × Float))) (drop : Nat) :
    Nat × Float × Float × Array (Float × Float × Float) := Id.run do
  let K := P.far.size
  let pairs : Array (Nat × Nat) := #[(0, 1), (0, 2), (1, 2)]
  -- measure used for the Hessian of each point, and the other measure through that point
  let hessOf : Array Nat := #[0, 0, 1]
  let otherOf : Array Nat := #[1, 2, 2]
  let mut nH := 0
  for d in dirs do nH := nH + d.size
  -- columns: 3K far, q, alpha, beta, t+, t-, slacks (nH), bound slack
  let N := 3*K + 3 + 2 + nH + 1
  -- rows: 12 gradient, 9 consistency, 1 cocycle, nH directions, bound, normalisation
  let R := 12 + 9 + 1 + nH + 2
  let mut A : FloatArray := ⟨Array.replicate (R*N) 0.0⟩
  let L : Array Float := #[scaleAt P 0, scaleAt P 1, scaleAt P 2]
  let Lbar := Float.exp ((Float.log L[0]! + Float.log L[1]! + Float.log L[2]!)/3.0)
  let dirRow0 := 22
  let mut dirRowOf : Array Nat := #[]
  let mut acc := dirRow0
  for i in [0:3] do
    dirRowOf := dirRowOf.push acc
    acc := acc + dirs[i]!.size
  -- far columns
  for m in [0:3] do
    let (i, j) := pairs[m]!
    for s in [0:K] do
      let c := m*K + s
      let src := P.far[s]!
      -- gradient rows of the measure m at its two points: rows 4m .. 4m+3
      let ji := jet src P.px[i]! P.py[i]!
      let jj := jet src P.px[j]! P.py[j]!
      A := A.set! ((4*m)*N+c) (L[i]!*L[i]!*ji.gx)
      A := A.set! ((4*m+1)*N+c) (L[i]!*L[i]!*ji.gy)
      A := A.set! ((4*m+2)*N+c) (L[j]!*L[j]!*jj.gx)
      A := A.set! ((4*m+3)*N+c) (L[j]!*L[j]!*jj.gy)
      -- consistency and direction rows of the points this measure passes through
      for e in [i, j] do
        let je := if e == i then ji else jj
        let L3 := L[e]!*L[e]!*L[e]!
        let sg := if hessOf[e]! == m then 1.0 else -1.0
        A := A.set! ((12+3*e)*N+c) (sg*L3*je.hxx)
        A := A.set! ((12+3*e+1)*N+c) (sg*L3*je.hxy)
        A := A.set! ((12+3*e+2)*N+c) (sg*L3*je.hyy)
        if hessOf[e]! == m then
          let ds := dirs[e]!
          for d in [0:ds.size] do
            let (vx, vy) := ds[d]!
            A := A.set! ((dirRowOf[e]!+d)*N+c)
              (L3*(je.hxx*vx*vx + 2.0*je.hxy*vx*vy + je.hyy*vy*vy))
      -- cocycle row 21: (1,2): v1 - v2; (1,3): v3 - v1; (2,3): v2 - v3
      let vi := val src P.px[i]! P.py[i]!
      let vj := val src P.px[j]! P.py[j]!
      let cc := if m == 1 then vj - vi else vi - vj
      A := A.set! (21*N+c) (Lbar*cc)
  -- near charge and atoms
  for a in [0:3] do
    let c := 3*K + a
    let (src, sg) := if a == 0 then (P.near[0]!, 1.0) else if a == 1 then (srcA, -1.0)
      else (srcB, -1.0)
    for m in [0:3] do
      let (i, j) := pairs[m]!
      let ji := jet src P.px[i]! P.py[i]!
      let jj := jet src P.px[j]! P.py[j]!
      A := A.set! ((4*m)*N+c) (sg*L[i]!*L[i]!*ji.gx)
      A := A.set! ((4*m+1)*N+c) (sg*L[i]!*L[i]!*ji.gy)
      A := A.set! ((4*m+2)*N+c) (sg*L[j]!*L[j]!*jj.gx)
      A := A.set! ((4*m+3)*N+c) (sg*L[j]!*L[j]!*jj.gy)
    for e in [0:3] do
      let je := jet src P.px[e]! P.py[e]!
      let L3 := L[e]!*L[e]!*L[e]!
      let ds := dirs[e]!
      for d in [0:ds.size] do
        let (vx, vy) := ds[d]!
        A := A.set! ((dirRowOf[e]!+d)*N+c)
          (sg*L3*(je.hxx*vx*vx + 2.0*je.hxy*vx*vy + je.hyy*vy*vy))
  -- scale the source columns
  let mut cmax : Array Float := Array.replicate (3*K+3) 1.0
  for c in [0:3*K+3] do
    let mut m0 := 0.0
    for r in [0:R-2] do m0 := max m0 (Float.abs A[r*N+c]!)
    let m := if m0 > 0.0 then m0 else 1.0
    cmax := cmax.set! c m
    for r in [0:R-2] do A := A.set! (r*N+c) (A[r*N+c]! / m)
  -- `drop` 1 or 3 removes the cocycle row, 2 or 3 the consistency of the Hessians
  if drop == 1 || drop == 3 then
    for c in [0:N] do A := A.set! (21*N+c) 0.0
  if drop == 2 || drop == 3 then
    for r in [12:21] do
      for c in [0:N] do A := A.set! (r*N+c) 0.0
  let tcol := 3*K + 3
  let mut sl := tcol + 2
  for r in [dirRow0:dirRow0+nH] do
    A := A.set! (r*N+tcol) 1.0
    A := A.set! (r*N+tcol+1) (-1.0)
    A := A.set! (r*N+sl) 1.0
    sl := sl + 1
  let mut b : Array Float := Array.replicate R 0.0
  A := A.set! ((R-2)*N+tcol) 1.0
  A := A.set! ((R-2)*N+N-1) 1.0
  b := b.set! (R-2) 10.0
  A := A.set! ((R-1)*N+3*K) (1.0 / cmax[3*K]!)
  b := b.set! (R-1) 1.0
  let mut cobj : Array Float := Array.replicate N 0.0
  cobj := cobj.set! tcol 1.0
  cobj := cobj.set! (tcol+1) (-1.0)
  let res := simplex R N A b cobj 20000
  if res.status != 0 then return (res.status, -1.0 - res.infeas, 0.0, #[])
  -- residual of the equality rows (scaled units; the near charge has scaled weight about 1)
  let mut resid := 0.0
  for r in [0:R] do
    let mut s := -(b[r]!)
    for c in [0:N] do s := s + A[r*N+c]! * res.x[c]!
    resid := max resid (Float.abs s)
  if resid > 1e-7 then return (8, -1.0, resid, #[])
  -- the common Hessians (scaled) from the measures hessOf
  let q := res.x[3*K]! / cmax[3*K]!
  let al := res.x[3*K+1]! / cmax[3*K+1]!
  let be := res.x[3*K+2]! / cmax[3*K+2]!
  let mut hs : Array (Float × Float × Float) := #[]
  let mut lam := -kBig
  for e in [0:3] do
    let m := hessOf[e]!
    let L3 := L[e]!*L[e]!*L[e]!
    let jp := jet P.near[0]! P.px[e]! P.py[e]!
    let ja := jet srcA P.px[e]! P.py[e]!
    let jb := jet srcB P.px[e]! P.py[e]!
    let mut hxx := q*jp.hxx - al*ja.hxx - be*jb.hxx
    let mut hxy := q*jp.hxy - al*ja.hxy - be*jb.hxy
    let mut hyy := q*jp.hyy - al*ja.hyy - be*jb.hyy
    for s in [0:K] do
      let w := res.x[m*K+s]! / cmax[m*K+s]!
      if w != 0.0 then
        let j := jet P.far[s]! P.px[e]! P.py[e]!
        hxx := hxx + w*j.hxx; hxy := hxy + w*j.hxy; hyy := hyy + w*j.hyy
    hs := hs.push (L3*hxx, L3*hxy, L3*hyy)
    let (l, _, _) := topEig (L3*hxx) (L3*hxy) (L3*hyy)
    if l > lam then lam := l
  let _ := otherOf
  return (0, res.obj, lam, hs)

/-- The pairwise relaxation with cutting planes on the directions. -/
def relax (P : Prob) (drop : Nat := 0) (rounds : Nat := 12) : Nat × Float × Float := Id.run do
  let mut dirs : Array (Array (Float × Float)) := Array.replicate 3 (baseDirs 4)
  let mut out : Nat × Float × Float := (9, -1.0, 0.0)
  for _ in [0:rounds] do
    let (st, t, lam, hs) := relaxOnce P dirs drop
    out := (st, t, lam)
    if st != 0 then return out
    let mut changed := false
    for e in [0:3] do
      let (hxx, hxy, hyy) := hs[e]!
      let (l, vx, vy) := topEig hxx hxy hyy
      if l > -t + 1e-7 + 1e-4 * Float.abs t then
        dirs := dirs.modify e (fun a => a.push (vx, vy))
        changed := true
    if !changed then return out
  return out

-- ---------------------------------------------------------------- far grids
/-- Planar far sites: ξ in [-5, 5], depths 0.02 · ratio^j up to 30, a ring of distant sites
(radii 10 to 1000 in the lower half-plane) and the field -y; with `wall`, wall sources too. -/
def farGrid (K : Nat) (wall : Bool) : Array Src := Id.run do
  let mut a : Array Src := #[]
  let nx := 2*K + 1
  let X := 5.0
  let nd := K + 4
  let ratio := Float.exp (Float.log 1500.0 / (nd.toFloat - 1.0))
  for i in [0:nx] do
    let xi := -X + 2.0*X*i.toFloat/(nx.toFloat - 1.0)
    let mut d := 0.02
    for _ in [0:nd] do
      a := a.push { x := xi, y := -d, z := 0.0 }
      d := d*ratio
  for rr in [10.0, 30.0, 100.0, 300.0, 1000.0] do
    for k in [0:K+1] do
      let th := 3.141592653589793 * k.toFloat / K.toFloat
      a := a.push { x := rr*Float.cos th, y := -(rr*Float.sin th), z := 0.0 }
  a := a.push { x := 0.0, y := 0.0, z := 0.0, uni := true, dn := true }
  if wall then
    for i in [0:nx] do
      let xi := -X + 2.0*X*i.toFloat/(nx.toFloat - 1.0)
      let mut d := 0.02
      for _ in [0:nd] do
        a := a.push { x := xi, y := 0.0, z := d }
        d := d*ratio
  return a

def srcStr (f : Src) (w : Float) : String :=
  if f.uni then (if f.dn then s!" inf -inf 0 {fmt w}" else s!" inf inf 0 {fmt w}")
  else s!" {fmt f.x} {fmt f.y} {fmt f.z} {fmt w}"

def cfgLine (P : Prob) (S : Sol) : String := Id.run do
  let mut s := s!"CFG -1 0 0 {fmt (-S.alpha)} 1 0 0 {fmt (-S.beta)}"
  for c in [0:P.far.size] do
    if S.w[c]! > 0.0 then s := s ++ srcStr P.far[c]! S.w[c]!
  for c in [0:P.near.size] do
    s := s ++ srcStr P.near[c]! S.q[c]!
  return s

def describe (P : Prob) (S : Sol) : String := Id.run do
  let mut nact := 0
  if S.ok then
    for c in [0:P.far.size] do
      if S.w[c]! > 0.0 then nact := nact + 1
  return s!"t={fmt S.t} lam={fmt S.lam} grad={fmt S.grad} far={nact} alpha={fmt S.alpha} " ++
    s!"beta={fmt S.beta}"

def getF (args : List String) (i : Nat) (d : Float) : Float :=
  ((args[i]?) >>= parseFloat).getD d
def getN (args : List String) (i : Nat) (d : Nat) : Nat :=
  ((args[i]?) >>= String.toNat?).getD d

def uniSrc : Src := { x := 0.0, y := 0.0, z := 0.0, uni := true }

/-- A random point of H+: x in [-3, 3], y log-uniform in [0.03, 5]. -/
def rndPt (g : UInt64) : Float × Float × UInt64 :=
  let g1 := rstep g
  let x := -3.0 + 6.0*rfl01 g1
  let g2 := rstep g1
  let y := Float.exp (Float.log 0.03 + (Float.log 5.0 - Float.log 0.03)*rfl01 g2)
  (x, y, g2)

/-- State of a search: the first `np` entries are the planted points, the others near charges
(a near charge with `uni` set is the uniform field and its coordinates are ignored). -/
structure St where
  xs : Array Float
  ys : Array Float
  np : Nat
  uni : Bool
  deriving Inhabited

def St.prob (s : St) (far : Array Src) (sgn : Nat) : Prob :=
  { px := s.xs.extract 0 s.np, py := s.ys.extract 0 s.np,
    near := (Array.range (s.xs.size - s.np)).map (fun j =>
      if s.uni then uniSrc else ({ x := s.xs[s.np+j]!, y := s.ys[s.np+j]!, z := 0.0 } : Src)),
    far, sgn }

/-- Least relative separation d(i, j) / min(y_i, y_j) over the pairs of points and charges. -/
def St.sep (s : St) : Float := Id.run do
  let mut m := kBig
  let n := if s.uni then s.np else s.xs.size
  for i in [0:n] do
    for j in [0:i] do
      let d := dist s.xs[i]! s.ys[i]! s.xs[j]! s.ys[j]!
      m := min m (d / (min s.ys[i]! s.ys[j]!))
  return m

/-- Margin of the state, -2 when two of its points are closer than `sepMin`. -/
def St.margin (s : St) (far : Array Src) (sgn : Nat) (sepMin : Float) : Float :=
  if s.sep < sepMin then -3.0 else
  let S := solve (s.prob far sgn)
  if S.ok then (if S.grad > 1e-6 then -0.5 else min S.t (-S.lam)) else S.t

/-- Random local search on the margin: `steps` proposals moving one point or charge. -/
def climbSt (s0 : St) (far : Array Src) (sgn : Nat) (sepMin : Float) (steps : Nat) (g0 : UInt64)
    (stopPos : Bool) : St × Float × UInt64 := Id.run do
  let mut s := s0
  let mut g := g0
  let mut cur := s.margin far sgn sepMin
  let mut step := 0.3
  let nmov := if s.uni then s.np else s.xs.size
  for _ in [0:steps] do
    if stopPos && cur > 1e-5 then break
    g := rstep g
    let k := g.toNat % nmov
    g := rstep g
    let dx := step*(2.0*rfl01 g - 1.0)
    g := rstep g
    let dy := step*(2.0*rfl01 g - 1.0)
    let nx := s.xs[k]! + dx*(max s.ys[k]! 0.2)
    let ny := s.ys[k]! * Float.exp dy
    let s' : St := { xs := s.xs.set! k nx, ys := s.ys.set! k ny, np := s.np, uni := s.uni }
    let t1 := s'.margin far sgn sepMin
    if t1 > cur then
      cur := t1
      s := s'
      step := min 0.5 (step*1.1)
    else
      step := max 0.003 (step*0.95)
  return (s, cur, g)

def St.show (s : St) : String := Id.run do
  let mut o := ""
  for i in [0:s.np] do o := o ++ s!" x{i}=({fmt s.xs[i]!}, {fmt s.ys[i]!})"
  for j in [s.np:s.xs.size] do
    o := o ++ (if s.uni then " p=uniform" else s!" p{j-s.np}=({fmt s.xs[j]!}, {fmt s.ys[j]!})")
  return o

def St.args (s : St) : String := Id.run do
  let mut o := ""
  for i in [0:s.np] do o := o ++ s!" {fmt s.xs[i]!} {fmt s.ys[i]!}"
  o := o ++ " -"
  for j in [s.np:s.xs.size] do
    o := o ++ (if s.uni then " inf inf" else s!" {fmt s.xs[j]!} {fmt s.ys[j]!}")
  return o

/-- Print a line and flush, so that long runs show their progress in a redirected file. -/
def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Plant

open Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Plant in
def main (args : List String) : IO Unit := do
  let mode := args[0]?.getD "help"
  let sgn := getN args 1 0
  let wall := getN args 2 0 == 1
  let K := getN args 3 10
  let far := farGrid K wall
  if mode == "pts" then
    let rest := args.drop 4
    let (a, b) := rest.span (· != "-")
    let nums := a.filterMap parseFloat
    let mut px : Array Float := #[]
    let mut py : Array Float := #[]
    for i in [0:nums.length/2] do
      px := px.push nums[2*i]!
      py := py.push nums[2*i+1]!
    let bt := (b.drop 1).toArray
    let mut near : Array Src := #[]
    for i in [0:bt.size/2] do
      if bt[2*i]! == "inf" then near := near.push uniSrc
      else
        near := near.push { x := (parseFloat bt[2*i]!).getD 0.0,
                            y := (parseFloat bt[2*i+1]!).getD 1.0, z := 0.0 }
    let P : Prob := { px, py, near, far, sgn }
    let S := solve P
    IO.println s!"points={px.size} near={near.size} farGrid={far.size} ok={S.ok} {describe P S}"
    if S.ok then
      for c in [0:far.size] do
        if S.w[c]! > 0.0 then IO.println s!"  far{srcStr far[c]! S.w[c]!}"
      for c in [0:near.size] do
        IO.println s!"  near q={fmt S.q[c]!}"
      if S.t > 0.0 && S.lam < 0.0 then IO.println (cfgLine P S)
  else if mode == "two" || mode == "tri" then
    let N := getN args 4 100
    let seed := getN args 5 1
    let uni := getN args 6 0 == 1
    let np := if mode == "two" then 2 else 3
    let mut g : UInt64 := (seed.toUInt64 + 7) * 0x9E3779B97F4A7C15
    let mut feas := 0
    let mut bestT := -9.0
    let mut shown := 0
    for it in [0:N] do
      let mut xs : Array Float := #[]
      let mut ys : Array Float := #[]
      for _ in [0:np+1] do
        let (x, y, g') := rndPt g
        g := g'
        xs := xs.push x
        ys := ys.push y
      let st : St := { xs, ys, np, uni }
      let P := st.prob far sgn
      let S := solve P
      if S.t > bestT then bestT := S.t
      if S.ok && S.t > 1e-7 && S.lam < 0.0 then
        feas := feas + 1
        if shown < 40 then
          shown := shown + 1
          IO.println (s!"FEAS it={it}" ++ st.show ++ " " ++ describe P S)
          IO.println ("  " ++ cfgLine P S)
    IO.println s!"{mode}: N={N} seed={seed} uni={uni} sgn={sgn} wall={wall} far={far.size}:"
    IO.println s!"  feasible {feas}, best margin {fmt bestT}"
  else if mode == "scan" then
    let G := getN args 4 20
    let qx := getF args 5 0.0
    let qy := getF args 6 1.0
    let x1 := getF args 7 0.0
    let y1 := getF args 8 1.0
    let x2 := getF args 9 0.0
    let y2 := getF args 10 1.0
    let bx0 := getF args 11 (-3.0)
    let bx1 := getF args 12 3.0
    let by0 := getF args 13 0.05
    let by1 := getF args 14 4.0
    let near : Array Src := #[{ x := qx, y := qy, z := 0.0 }]
    let P2 : Prob := { px := #[x1, x2], py := #[y1, y2], near, far, sgn }
    let S2 := solve P2
    IO.println s!"two points: ok={S2.ok} {describe P2 S2}"
    let mut bestT := -9.0
    let mut bestX := 0.0
    let mut bestY := 0.0
    let mut npos := 0
    for i in [0:G] do
      let mut line := ""
      for j in [0:G] do
        let x3 := bx0 + (bx1 - bx0)*(j.toFloat + 0.5)/G.toFloat
        let y3 := by0 + (by1 - by0)*((G - 1 - i).toFloat + 0.5)/G.toFloat
        let P : Prob := { px := #[x1, x2, x3], py := #[y1, y2, y3], near, far, sgn }
        let S := solve P
        let t := S.t
        if t > bestT then
          bestT := t
          bestX := x3
          bestY := y3
        if S.ok && t > 1e-7 && S.lam < 0.0 then npos := npos + 1
        let ch := if !S.ok then "?" else if t > 1e-7 then "#" else if t > -1e-3 then "+"
          else if t > -1e-2 then "=" else if t > -1e-1 then "-" else "."
        line := line ++ ch
      IO.println line
    IO.println (s!"scan: best margin {fmt bestT} at ({fmt bestX}, {fmt bestY});" ++
      s!" feasible cells {npos}")
  else if mode == "scan2" then
    -- scan2 SGN WALL K G px py x1 y1 x2 y2 [x0 x1 y0 y1]: pairs and triple with a third point
    let G := getN args 4 20
    let qx := getF args 5 0.0
    let qy := getF args 6 1.0
    let x1 := getF args 7 0.0
    let y1 := getF args 8 1.0
    let x2 := getF args 9 0.0
    let y2 := getF args 10 1.0
    let bx0 := getF args 11 (-3.0)
    let bx1 := getF args 12 3.0
    let by0 := getF args 13 0.05
    let by1 := getF args 14 4.0
    let near : Array Src := #[{ x := qx, y := qy, z := 0.0 }]
    let P2 : Prob := { px := #[x1, x2], py := #[y1, y2], near, far, sgn }
    let S2 := solve P2
    IO.println s!"two points: ok={S2.ok} {describe P2 S2}"
    let mut nT := 0
    let mut n3 := 0
    let mut bestT := -9.0
    for i in [0:G] do
      let mut line := ""
      for j in [0:G] do
        let x3 := bx0 + (bx1 - bx0)*(j.toFloat + 0.5)/G.toFloat
        let y3 := by0 + (by1 - by0)*((G - 1 - i).toFloat + 0.5)/G.toFloat
        let S13 := solve { px := #[x1, x3], py := #[y1, y3], near, far, sgn }
        let S23 := solve { px := #[x2, x3], py := #[y2, y3], near, far, sgn }
        let f13 := S13.ok && S13.t > 1e-7 && S13.lam < 0.0
        let f23 := S23.ok && S23.t > 1e-7 && S23.lam < 0.0
        let mut ch := if f13 then "1" else if f23 then "2" else "."
        if f13 && f23 then
          let S := solve { px := #[x1, x2, x3], py := #[y1, y2, y3], near, far, sgn }
          if S.t > bestT then bestT := S.t
          if S.ok && S.t > 1e-7 && S.lam < 0.0 then
            ch := "#"
            n3 := n3 + 1
          else
            ch := "T"
            nT := nT + 1
        line := line ++ ch
      IO.println line
    IO.println (s!"scan2: cells where both pairs are feasible but not the triple: {nT};" ++
      s!" triple feasible: {n3}; best triple margin there {fmt bestT}")
  else if mode == "tri3" then
    -- tri3 SGN WALL K TRIALS SEED SEP G [MINPAIR]: random feasible pairs with one near charge
    -- (pole in [-2, 2] × [0.15, 2.5], points at log-uniform distances 0.05 .. 2.5 from it), then
    -- the best third point: grid on the cells where both new pairs are feasible, then a local
    -- search on the third point alone
    let trials := getN args 4 10
    let seed := getN args 5 1
    let sepMin := getF args 6 0.2
    let G := getN args 7 12
    let minPair := getF args 8 0.01
    let mut g : UInt64 := (seed.toUInt64 + 17) * 0x9E3779B97F4A7C15
    let mut bestT := -9.0
    let mut nbase := 0
    let mut nfeas := 0
    let mut ndraw := 0
    let mut nTcells := 0
    for tr in [0:trials] do
      -- rejection sampling of a feasible pair
      let mut found := false
      let mut x1 := 0.0
      let mut y1 := 1.0
      let mut x2 := 0.0
      let mut y2 := 1.0
      let mut qx := 0.0
      let mut qy := 1.0
      let mut tB := -9.0
      for _ in [0:400] do
        if found then break
        ndraw := ndraw + 1
        g := rstep g
        qx := -2.0 + 4.0*rfl01 g
        g := rstep g
        qy := Float.exp (Float.log 0.15 + (Float.log 2.5 - Float.log 0.15)*rfl01 g)
        let mut ok := true
        let mut px : Array Float := #[]
        let mut py : Array Float := #[]
        for _ in [0:2] do
          g := rstep g
          let r := Float.exp (Float.log 0.05 + (Float.log 2.5 - Float.log 0.05)*rfl01 g)
          g := rstep g
          let th := 6.283185307179586*rfl01 g
          let x := qx + r*Float.cos th
          let y := qy + r*Float.sin th
          if y < 0.05 then ok := false
          px := px.push x
          py := py.push y
        if ok then
          let st : St := { xs := px.push qx, ys := py.push qy, np := 2, uni := false }
          let t := st.margin far sgn sepMin
          if t > minPair then
            found := true
            x1 := px[0]!; y1 := py[0]!; x2 := px[1]!; y2 := py[1]!
            tB := t
      if found then
        nbase := nbase + 1
        let xlo := (min x1 (min x2 qx)) - 2.0
        let xhi := (max x1 (max x2 qx)) + 2.0
        let ylo := 0.05
        let yhi := 3.0 * (max y1 (max y2 qy))
        let mk := fun (x3 y3 : Float) =>
          ({ xs := #[x1, x2, x3, qx], ys := #[y1, y2, y3, qy], np := 3, uni := false } : St)
        let pairOk := fun (x3 y3 : Float) =>
          let a : St := { xs := #[x1, x3, qx], ys := #[y1, y3, qy], np := 2, uni := false }
          let b : St := { xs := #[x2, x3, qx], ys := #[y2, y3, qy], np := 2, uni := false }
          a.margin far sgn sepMin > 0.0 && b.margin far sgn sepMin > 0.0
        let mut bT := -9.0
        let mut bX := 0.0
        let mut bY := 1.0
        for i in [0:G] do
          for j in [0:G] do
            let x3 := xlo + (xhi - xlo)*(j.toFloat + 0.5)/G.toFloat
            let y3 := Float.exp (Float.log ylo + (Float.log yhi - Float.log ylo)*
              (i.toFloat + 0.5)/G.toFloat)
            if pairOk x3 y3 then
              nTcells := nTcells + 1
              let t := (mk x3 y3).margin far sgn sepMin
              if t > bT then
                bT := t
                bX := x3
                bY := y3
        if bT > -8.0 then
          let mut step := 0.2
          for _ in [0:50] do
            g := rstep g
            let dx := step*(2.0*rfl01 g - 1.0)
            g := rstep g
            let dy := step*(2.0*rfl01 g - 1.0)
            let x3 := bX + dx*(max bY 0.2)
            let y3 := bY * Float.exp dy
            let t := (mk x3 y3).margin far sgn sepMin
            if t > bT then
              bT := t
              bX := x3
              bY := y3
              step := min 0.5 (step*1.1)
            else step := max 0.003 (step*0.93)
          if bT > bestT then bestT := bT
          if bT > 1e-7 then nfeas := nfeas + 1
          say (s!"trial {tr}: pair {fmt tB} triple {fmt bT} args:" ++ (mk bX bY).args)
        else
          say (s!"trial {tr}: pair {fmt tB} no cell with both new pairs feasible; pair:" ++
            (mk 0.0 1.0).args)
    IO.println (s!"tri3: trials={trials} seed={seed} sep={fmt sepMin} wall={wall} " ++
      s!"far={far.size}: draws {ndraw}, pairs {nbase}, cells with three feasible pairs " ++
      s!"{nTcells}, feasible triples {nfeas}, best triple margin {fmt bestT}")
  else if mode == "relax" then
    -- relax SGN WALL K x1 y1 x2 y2 x3 y3 px py: exact and pairwise-relaxed margins
    let px := #[getF args 4 0.0, getF args 6 0.0, getF args 8 0.0]
    let py := #[getF args 5 1.0, getF args 7 1.0, getF args 9 1.0]
    let near : Array Src := #[{ x := getF args 10 0.0, y := getF args 11 1.0, z := 0.0 }]
    let P : Prob := { px, py, near, far, sgn }
    let S := solve P
    IO.println s!"exact: ok={S.ok} conv={S.conv} {describe P S}"
    for (i, j) in [(0, 1), (0, 2), (1, 2)] do
      let S2 := solve { px := #[px[i]!, px[j]!], py := #[py[i]!, py[j]!], near, far, sgn }
      IO.println s!"pair ({i},{j}): ok={S2.ok} t={fmt S2.t} lam={fmt S2.lam}"
    for drop in [0, 1, 2, 3] do
      let (st, t, lam) := relax P drop
      IO.println s!"relaxed (drop {drop}): status={st} t={fmt t} lam={fmt lam} (far {far.size})"
  else if mode == "climb" then
    -- climb SGN WALL K NP NNEAR STEPS SEED SEP [UNI] [coordinates of a start state]
    let np := getN args 4 3
    let nn := getN args 5 1
    let steps := getN args 6 200
    let seed := getN args 7 1
    let sepMin := getF args 8 0.2
    let uni := getN args 9 0 == 1
    let mut g : UInt64 := (seed.toUInt64 + 11) * 0x9E3779B97F4A7C15
    let mut xs : Array Float := #[]
    let mut ys : Array Float := #[]
    let given := (args.drop 10).filterMap parseFloat
    if given.length >= 2*(np+nn) then
      for i in [0:np+nn] do
        xs := xs.push given[2*i]!
        ys := ys.push given[2*i+1]!
    else
      for _ in [0:np+nn] do
        let (x, y, g') := rndPt g
        g := g'
        xs := xs.push x
        ys := ys.push y
    let st0 : St := { xs, ys, np, uni }
    let (st, t1, _) := climbSt st0 far sgn sepMin steps g false
    let P := st.prob far sgn
    let S := solve P
    IO.println (s!"climb: np={np} nn={nn} seed={seed} sep={fmt st.sep} margin {fmt t1}:" ++
      st.show)
    IO.println ("  " ++ describe P S)
    IO.println ("  args:" ++ st.args)
    if S.ok && S.t > 0.0 && S.lam < 0.0 then IO.println ("  " ++ cfgLine P S)
  else if mode == "hunt" then
    -- hunt SGN WALL K NP TRIALS SEED SEP S1 S2 [UNI]: NP-1 points made feasible, then a NP-th
    let np := getN args 4 3
    let trials := getN args 5 10
    let seed := getN args 6 1
    let sepMin := getF args 7 0.2
    let s1 := getN args 8 150
    let s2 := getN args 9 200
    let uni := getN args 10 0 == 1
    let mut g : UInt64 := (seed.toUInt64 + 13) * 0x9E3779B97F4A7C15
    let mut bestT := -9.0
    let mut nfeas := 0
    let mut nbase := 0
    for tr in [0:trials] do
      let mut xs : Array Float := #[]
      let mut ys : Array Float := #[]
      for _ in [0:np] do
        let (x, y, g') := rndPt g
        g := g'
        xs := xs.push x
        ys := ys.push y
      let st0 : St := { xs, ys, np := np - 1, uni }
      let (stA, tA, g') := climbSt st0 far sgn sepMin s1 g true
      g := g'
      if tA > 1e-6 then
        nbase := nbase + 1
        -- improve the base a little, then look for the best extra point on a coarse grid
        let (stB, tB, g'') := climbSt stA far sgn sepMin 40 g false
        g := g''
        let mut bT := -9.0
        let mut bX := 0.0
        let mut bY := 1.0
        let G := 12
        for i in [0:G] do
          for j in [0:G] do
            let x3 := -3.0 + 6.0*(j.toFloat + 0.5)/G.toFloat
            let y3 := Float.exp (Float.log 0.05 + (Float.log 5.0 - Float.log 0.05)*
              (i.toFloat + 0.5)/G.toFloat)
            let stC : St := { xs := (stB.xs.extract 0 (np-1)).push x3 ++ stB.xs.extract (np-1) np,
                              ys := (stB.ys.extract 0 (np-1)).push y3 ++ stB.ys.extract (np-1) np,
                              np, uni }
            let t := stC.margin far sgn sepMin
            if t > bT then
              bT := t
              bX := x3
              bY := y3
        let stC : St := { xs := (stB.xs.extract 0 (np-1)).push bX ++ stB.xs.extract (np-1) np,
                          ys := (stB.ys.extract 0 (np-1)).push bY ++ stB.ys.extract (np-1) np,
                          np, uni }
        let (stD, tD, g3) := climbSt stC far sgn sepMin s2 g false
        g := g3
        if tD > bestT then bestT := tD
        if tD > 1e-7 then nfeas := nfeas + 1
        IO.println (s!"trial {tr}: base {fmt tB} grid {fmt bT} final {fmt tD} sep={fmt stD.sep}"
          ++ " args:" ++ stD.args)
    IO.println (s!"hunt: np={np} trials={trials} seed={seed} sep={fmt sepMin} uni={uni} " ++
      s!"far={far.size}: bases {nbase}, feasible {nfeas}, best margin {fmt bestT}")
  else
    IO.println "usage: plant pts|two|tri|scan|climb|hunt SGN WALL K ...  (see the module docstring)"
