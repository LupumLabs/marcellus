/-! # The certificate LP against all positive measures of wall sources (Lean `Float`)

`cert1 NPAIR SEED [R THETA1 THETA2 THETA3 XANG]`: `NPAIR` random pairs of points (or the one
pair given by `R`, the three vertex angles and `XANG`) in the Klein-disc model; for each, the LP
on a grid of wall sources with tangential dipoles at the vertices, solved by the Big-M simplex of
the library part. Prints one `PAIR` line per pair (status, optimum `t*`, the two dual forms with
their trace and determinant ratio) and the basic columns.

Claim backed: F4 of `reports/Support.txt` (`./cert1 40 1`: optimum ≥ 0 in 40 of 40, both dual
forms of rank one). The verifier did not rerun it. Written by the prover of the fifteenth
session, round two (`max.XqJaaw2x`): the parts `LPLib.lean`, `Cert1Main.lean`, concatenated by
`build.sh Cert1 cert1 ...` and inlined here.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/cert1.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/CertLp.lean` and
`leanc -O2 $TMPDIR/cert1.c -o $TMPDIR/cert1` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.CertLp

-- LPLib.lean: a small dense LP solver (Big-M primal simplex on  min c.x, A x = b, x >= 0  with few
--   rows),
-- a random generator, and small helpers.  Lean 4 Float only.
def f0 : Float := 0.0
def f1 : Float := 1.0
def f2 : Float := 2.0
def f3 : Float := 3.0
def fhalf : Float := 0.5
def fpi : Float := 3.141592653589793
def ftiny : Float := 1.0e-300

structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

/-- Solve the n x n system M x = r (rows of M), Gaussian elimination with partial pivoting. -/
def solveSys (n : Nat) (M : Array (Array Float)) (r : Array Float) : Array Float := Id.run do
  let mut a := M
  let mut b := r
  for k in [0:n] do
    let mut piv := k
    let mut best := Float.abs (a[k]!)[k]!
    for i in [k+1:n] do
      let v := Float.abs (a[i]!)[k]!
      if v > best then
        best := v
        piv := i
    if piv != k then
      let tmp := a[k]!
      a := a.set! k a[piv]!
      a := a.set! piv tmp
      let tb := b[k]!
      b := b.set! k b[piv]!
      b := b.set! piv tb
    let rk := a[k]!
    let akk := rk[k]!
    for i in [k+1:n] do
      let f := (a[i]!)[k]! / akk
      if f != 0.0 then
        let mut row := a[i]!
        for j in [k:n] do
          row := row.set! j (row[j]! - f * rk[j]!)
        a := a.set! i row
        b := b.set! i (b[i]! - f * b[k]!)
  let mut x := Array.replicate n 0.0
  for kk in [0:n] do
    let k := n - 1 - kk
    let mut s := b[k]!
    for j in [k+1:n] do
      s := s - (a[k]!)[j]! * x[j]!
    x := x.set! k (s / (a[k]!)[k]!)
  return x

structure LPRes where
  -- 0 optimal, 1 unbounded, 2 iteration limit, 3 infeasible (artificial left)
  status : Nat
  obj : Float
  dual : Array Float      -- multipliers of the rows
  basis : Array Nat       -- column indices (>= n means artificial)
  xb : Array Float
  iters : Nat
deriving Inhabited

/-- min c.x, sum_j x_j cols[j] = b, x >= 0.  m rows; b >= 0.  Big-M with artificial identity
columns. -/
def lpSolve (m : Nat) (cols : Array (Array Float)) (c : Array Float) (b : Array Float)
    (bigM : Float) (maxIt : Nat) : LPRes := Id.run do
  let n := cols.size
  let col (j : Nat) : Array Float :=
    if j < n then cols[j]! else (Array.replicate m 0.0).set! (j - n) 1.0
  let cost (j : Nat) : Float := if j < n then c[j]! else bigM
  -- column norms for pricing
  let mut nrm : Array Float := Array.replicate n 0.0
  for j in [0:n] do
    let cj := cols[j]!
    let mut s := 1.0e-30
    for i in [0:m] do
      s := s + cj[i]! * cj[i]!
    nrm := nrm.set! j (Float.sqrt s)
  let mut basis : Array Nat := Array.replicate m 0
  for i in [0:m] do
    basis := basis.set! i (n + i)
  let mut xb := b
  let mut inB : Array Bool := Array.replicate n false
  let mut it := 0
  let mut status := 2
  let mut lastObj := 1.0e300
  let mut stall := 0
  let mut dual : Array Float := Array.replicate m 0.0
  while it < maxIt do
    it := it + 1
    -- basis matrix B (columns basis[i]); rows of B^T are the basic columns
    let mut bt : Array (Array Float) := #[]
    let mut cb : Array Float := #[]
    for i in [0:m] do
      bt := bt.push (col basis[i]!)
      cb := cb.push (cost basis[i]!)
    -- B as rows
    let mut brow : Array (Array Float) := #[]
    for r in [0:m] do
      let mut row : Array Float := Array.replicate m 0.0
      for i in [0:m] do
        row := row.set! i ((bt[i]!)[r]!)
      brow := brow.push row
    xb := solveSys m brow b
    dual := solveSys m bt cb
    let mut obj := 0.0
    for i in [0:m] do
      obj := obj + cb[i]! * xb[i]!
    if obj < lastObj - 1.0e-13 * (1.0 + Float.abs obj) then
      stall := 0
      lastObj := obj
    else
      stall := stall + 1
    -- pricing
    let useBland := stall > 30
    let mut q := n + m
    let mut bestv := -1.0e-9
    for j in [0:n] do
      if !inB[j]! then
        let cj := cols[j]!
        let mut d := c[j]!
        for i in [0:m] do
          d := d - dual[i]! * cj[i]!
        let dn := d / nrm[j]!
        if useBland then
          if dn < -1.0e-9 && q == n + m then
            q := j
        else
          if dn < bestv then
            bestv := dn
            q := j
    if q == n + m then
      status := 0
      break
    let dq := solveSys m brow (col q)
    let mut r := m
    let mut bestr := 1.0e300
    for i in [0:m] do
      if dq[i]! > 1.0e-11 then
        let ratio := (if xb[i]! > 0.0 then xb[i]! else 0.0) / dq[i]!
        if ratio < bestr - 1.0e-15 then
          bestr := ratio
          r := i
        else if ratio <= bestr + 1.0e-15 && r < m && basis[i]! > basis[r]! then
          -- prefer to remove artificials / higher indices on ties
          bestr := ratio
          r := i
    if r == m then
      status := 1
      break
    let old := basis[r]!
    if old < n then inB := inB.set! old false
    inB := inB.set! q true
    basis := basis.set! r q
  let mut obj := 0.0
  let mut art := false
  for i in [0:m] do
    obj := obj + (cost basis[i]!) * xb[i]!
    if basis[i]! >= n && Float.abs xb[i]! > 1.0e-9 then art := true
  if status == 0 && art then status := 3
  return { status, obj, dual, basis, xb, iters := it }

def fmt (x : Float) : String :=
  let s := toString x
  s

def getF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | none => d
  | some s =>
    -- parse decimal with optional sign, fraction and exponent
    let cs := s.toList
    let (neg, cs) := match cs with
      | '-' :: t => (true, t)
      | '+' :: t => (false, t)
      | t => (false, t)
    let rec go (cs : List Char) (mant : Nat) (frac : Nat) (seenDot : Bool) :
        Nat × Nat × List Char :=
      match cs with
      | [] => (mant, frac, [])
      | ch :: t =>
        if ch.isDigit then
          go t (mant * 10 + (ch.toNat - '0'.toNat)) (if seenDot then frac + 1 else frac) seenDot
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
-- Cert1Main.lean: the certificate LP for (GK) against ALL positive measures of wall sources.
-- Klein-disc model: points X of the unit disc = points of H+, sources Y of the unit disc = wall
--   sources,
-- three ideal vertices V_i on the unit circle = (a, b, infinity).  y_i(X) = 1 - X.V_i, l(X,Y) = 1 -
--   X.Y,
-- lambda(Y) = barycentric coordinates of Y in the triangle V.  X1 = 0 (no loss), X2 = X.
--   D_Y   = sum_i lambda_i rho_i - (1 - X.Y)^(-1/2),  rho_i = (1 - X.V_i)^(-1/2)      (defect of
--     (GK), source Y)
--   Q1_Y  = diag(lambda) - lambda lambda^T            (edge weights lambda_i lambda_j)   (-Hess/3
--     at X1)
--   Q2_Y  = l2^(-5/2) (l2 diag(c) - c c^T), c = lambda o y(X)  (edge weights l2^(-5/2) c_i c_j)
--     (-Hess/3 at X2)
-- LP (primal, in the measure nu):  min sum nu_Y D_Y  s.t.  Q1_nu, Q2_nu PSD, sum nu_Y N_Y = 1.
-- Dual optimum = (A1, A2, t): D_Y - <A1,Q1_Y> - <A2,Q2_Y> >= t N_Y for all Y, A1, A2 PSD.
-- usage: cert1 NPAIR SEED [R THETA1 THETA2 THETA3 XANG]   (fixed pair when R is given)
structure P2 where
  x : Float
  y : Float
deriving Inhabited

def bary (v0 v1 v2 p : P2) : Array Float :=
  let d := (v1.x - v0.x)*(v2.y - v0.y) - (v2.x - v0.x)*(v1.y - v0.y)
  let l1 := ((p.x - v0.x)*(v2.y - v0.y) - (v2.x - v0.x)*(p.y - v0.y)) / d
  let l2 := ((v1.x - v0.x)*(p.y - v0.y) - (p.x - v0.x)*(v1.y - v0.y)) / d
  #[1.0 - l1 - l2, l1, l2]

/-- raw column of a source Y: #[w1_ab, w1_bc, w1_ca, w2_ab, w2_bc, w2_ca, N, D] -/
def rawCol (v : Array P2) (xp : P2) (yp : P2) : Array Float :=
  let lam := bary v[0]! v[1]! v[2]! yp
  let ya := 1.0 - xp.x*(v[0]!).x - xp.y*(v[0]!).y
  let yb := 1.0 - xp.x*(v[1]!).x - xp.y*(v[1]!).y
  let yc := 1.0 - xp.x*(v[2]!).x - xp.y*(v[2]!).y
  let l2 := 1.0 - xp.x*yp.x - xp.y*yp.y
  let ra := 1.0/Float.sqrt ya
  let rb := 1.0/Float.sqrt yb
  let rc := 1.0/Float.sqrt yc
  let la := lam[0]!
  let lb := lam[1]!
  let lc := lam[2]!
  let d := la*ra + lb*rb + lc*rc - 1.0/Float.sqrt l2
  let ca := la*ya
  let cb := lb*yb
  let cc := lc*yc
  let s2 := 1.0/(l2*l2*Float.sqrt l2)
  let dist (i : Nat) : Float :=
    let dx := yp.x - (v[i]!).x
    let dy := yp.y - (v[i]!).y
    dx*dx + dy*dy
  let nn := (1.0 - yp.x*yp.x - yp.y*yp.y) + dist 0 * dist 1 * dist 2
  #[la*lb, lb*lc, lc*la, s2*ca*cb, s2*cb*cc, s2*cc*ca, nn, d]

def onCircle (th : Float) : P2 := ⟨Float.cos th, Float.sin th⟩

/-- tangential derivative of the raw column at the vertex of angle th (fourth-order difference along
the circle) -/
def tangCol (v : Array P2) (xp : P2) (th : Float) : Array Float := Id.run do
  let h := 1.0e-3
  let c1 := rawCol v xp (onCircle (th + h))
  let c2 := rawCol v xp (onCircle (th - h))
  let c3 := rawCol v xp (onCircle (th + 2.0*h))
  let c4 := rawCol v xp (onCircle (th - 2.0*h))
  let mut out : Array Float := #[]
  for i in [0:8] do
    out := out.push ((8.0*(c1[i]! - c2[i]!) - (c3[i]! - c4[i]!))/(12.0*h))
  return out

def slackW (t : Float) : Array Float :=
  let da := Float.cos t
  let db := Float.cos (t + 2.0943951023931953)
  let dc := Float.cos (t + 4.1887902047863905)
  #[-(da*db), -(db*dc), -(dc*da)]

structure CMeta where
  -- 0 grid source, 1 tangential dipole (+), 2 tangential dipole (-), 3 slack Q1, 4 slack Q2
  kind : Nat
  px : Float
  py : Float
deriving Inhabited

def buildLP (v : Array P2) (ths : Array Float) (xp : P2) (nRad nAng nSl : Nat) :
    Array (Array Float) × Array Float × Array CMeta := Id.run do
  let mut cols : Array (Array Float) := #[]
  let mut cost : Array Float := #[]
  let mut mta : Array CMeta := #[]
  let addSrc (cols : Array (Array Float)) (cost : Array Float) (mta : Array CMeta) (yp : P2) :
      Array (Array Float) × Array Float × Array CMeta :=
    let rc := rawCol v xp yp
    let nn := rc[6]!
    if nn > 1.0e-200 then
      (cols.push #[rc[0]!/nn, rc[1]!/nn, rc[2]!/nn, rc[3]!/nn, rc[4]!/nn, rc[5]!/nn, 1.0],
       cost.push (rc[7]!/nn), mta.push ⟨0, yp.x, yp.y⟩)
    else (cols, cost, mta)
  -- polar grid
  for k in [0:nRad] do
    let r := 1.0 - Float.exp (-(0.35 * (k.toFloat + 0.5)))
    for j in [0:nAng] do
      let th := 2.0*fpi*(j.toFloat + 0.5*(k % 2).toFloat)/nAng.toFloat
      (cols, cost, mta) := addSrc cols cost mta ⟨r*Float.cos th, r*Float.sin th⟩
  -- centre
  (cols, cost, mta) := addSrc cols cost mta ⟨0.0, 0.0⟩
  -- local grids at the vertices (inside the closed disc)
  for i in [0:3] do
    let th := ths[i]!
    for k in [4:26] do
      let dd := Float.exp (-(0.5756462732485114 * k.toFloat))   -- 10^(-k/4)
      for j in [0:17] do
        -- direction angle from the inward normal: phi in [-pi/2, pi/2]
        let phi := -0.5*fpi + fpi*j.toFloat/16.0
        -- point: V + dd*( -cos(phi) n + sin(phi) t ), pulled inside the disc
        let nx := Float.cos th
        let ny := Float.sin th
        let tx := -ny
        let ty := nx
        let px := nx + dd*(-(Float.cos phi)*nx + (Float.sin phi)*tx)
        let py := ny + dd*(-(Float.cos phi)*ny + (Float.sin phi)*ty)
        let rr := Float.sqrt (px*px + py*py)
        let (px, py) := if rr >= 1.0 then (px/rr, py/rr) else (px, py)
        (cols, cost, mta) := addSrc cols cost mta ⟨px, py⟩
  -- tangential dipoles at the vertices, both signs (N = 0)
  for i in [0:3] do
    let tc := tangCol v xp ths[i]!
    cols := cols.push #[tc[0]!, tc[1]!, tc[2]!, tc[3]!, tc[4]!, tc[5]!, 0.0]
    cost := cost.push tc[7]!
    mta := mta.push ⟨1, (v[i]!).x, (v[i]!).y⟩
    cols := cols.push #[-tc[0]!, -tc[1]!, -tc[2]!, -tc[3]!, -tc[4]!, -tc[5]!, 0.0]
    cost := cost.push (-tc[7]!)
    mta := mta.push ⟨2, (v[i]!).x, (v[i]!).y⟩
  -- slack generators
  for r in [0:nSl] do
    let t := fpi * r.toFloat / nSl.toFloat
    let w := slackW t
    cols := cols.push #[-w[0]!, -w[1]!, -w[2]!, 0.0, 0.0, 0.0, 0.0]
    cost := cost.push 0.0
    mta := mta.push ⟨3, t, 0.0⟩
    cols := cols.push #[0.0, 0.0, 0.0, -w[0]!, -w[1]!, -w[2]!, 0.0]
    cost := cost.push 0.0
    mta := mta.push ⟨4, t, 0.0⟩
  return (cols, cost, mta)

/-- form data from the three edge values W = (A[e_a-e_b], A[e_b-e_c], A[e_c-e_a]): (trace-like, det
ratio) -/
def formInfo (w : Array Float) : Float × Float :=
  let a11 := w[0]!
  let a22 := w[1]!
  let a12 := (w[2]! - w[0]! - w[1]!)/2.0
  let det := a11*a22 - a12*a12
  let tr := a11 + a22
  (tr, if tr*tr > 0.0 then 4.0*det/(tr*tr) else 0.0)

def runPair (ths : Array Float) (r xang : Float) (verbose : Bool) : IO (Float × Nat) := do
  let v : Array P2 := #[onCircle ths[0]!, onCircle ths[1]!, onCircle ths[2]!]
  let xp : P2 := ⟨r*Float.cos xang, r*Float.sin xang⟩
  let (cols, cost, mta) := buildLP v ths xp 40 96 180
  let b : Array Float := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0]
  let res := lpSolve 7 cols cost b 1.0e7 20000
  let w1 := #[res.dual[0]!, res.dual[1]!, res.dual[2]!]
  let w2 := #[res.dual[3]!, res.dual[4]!, res.dual[5]!]
  let (tr1, dr1) := formInfo w1
  let (tr2, dr2) := formInfo w2
  IO.println <| s!"PAIR th=({ths[0]!},{ths[1]!},{ths[2]!}) r={r} xang={xang} " ++
      s!"status={res.status} it={res.iters} t*={res.obj} W1={w1} tr1={tr1} detratio1={dr1} " ++
      s!"W2={w2} tr2={tr2} detratio2={dr2}"
  if verbose then
    for i in [0:7] do
      let j := res.basis[i]!
      if j < cols.size then
        let mt := mta[j]!
        IO.println <| s!"   basic kind={mt.kind} at ({mt.px},{mt.py}) value={res.xb[i]!} " ++
            s!"cost={cost[j]!}"
      else
        IO.println s!"   basic artificial {j - cols.size} value={res.xb[i]!}"
  return (res.obj, res.status)

def run (args : List String) : IO Unit := do
  let nPair := getN args 0 10
  let seed := getN args 1 1
  if args.length >= 7 then
    let r := getF args 2 0.5
    let t1 := getF args 3 0.0
    let t2 := getF args 4 2.0
    let t3 := getF args 5 4.0
    let xa := getF args 6 0.0
    let _ ← runPair #[t1, t2, t3] r xa true
  else
    let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 11)⟩
    let mut worst := 1.0e300
    let mut nbad := 0
    for _ in [0:nPair] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      let (u4, g4) := g3.next
      let (u5, g5) := g4.next
      g := g5
      let t1 := 2.0*fpi*u1
      let t2 := 2.0*fpi*u2
      let t3 := 2.0*fpi*u3
      -- hyperbolic radius of X uniform in [0, 4]: Klein radius tanh
      let hr := 4.0*u4
      let r := Float.tanh hr
      let xa := 2.0*fpi*u5
      let (o, st) ← runPair #[t1, t2, t3] r xa (args.length == 3)
      if st == 0 && o < worst then worst := o
      if st != 0 || o < -1.0e-7 then nbad := nbad + 1
    IO.println s!"SUMMARY pairs={nPair} worst t*={worst} flagged={nbad}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.CertLp

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.CertLp in
/-- Entry point: `CertLp.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
