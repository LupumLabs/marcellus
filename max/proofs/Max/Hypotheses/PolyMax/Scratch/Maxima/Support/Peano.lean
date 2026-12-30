/-! # The matrix Peano kernel on the segment of E, three atoms (Lean `Float`, refuted route)

`peano NCFG SEED NT`: `NCFG` random triples of ratios and weights; for each, Ψ against the
integral `∫₀¹ l_t^(-9/2) Wᵀ M(t) W dt` by quadrature on `NT` nodes, and the least principal 2 × 2
minor ratio and determinant ratio of `M(t)`. Prints the first five configurations and one
`SUMMARY` line.

Claim backed: R1 of `reports/Support.txt`, refuted (`./peano 200 1 2000`: the identity holds,
min 2x2 minor ratio -4.41, min det ratio -0.51); rerun by the verifier (claim
refuted-peano-matrix: -4.407 and -0.5097). Written by the prover of the fifteenth session, round
two (`max.XqJaaw2x`): the parts `LPLib.lean`, `PeanoMain.lean`, concatenated by
`build.sh Peano peano ...` and inlined here.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/peano.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/Peano.lean` and
`leanc -O2 $TMPDIR/peano.c -o $TMPDIR/peano` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Peano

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
-- PeanoMain.lean: the matrix Peano kernel on the E-segment for three atoms.
-- Atoms 0,1,2 with ratios rho_k > 0; weights c_k (real); e_k(t) = 1/(1 + t (rho_k - 1)); l_t = sum
--   c_k e_k^2.
-- Psi(c) = l0^(-3/2) sum c_k rho_k - l1^(-1/2) - l0^(-5/2) sum_{i<j} c_i c_j A1_ij - l1^(-5/2)
--   sum_{i<j} c_i c_j A2_ij/(rho_i rho_j)^2
--   (l0 = sum c_k, l1 = sum c_k rho_k^-2).
-- Claim tested: Psi(c) = int_0^1 l_t^(-9/2) W^T M(t) W dt, W = (c1 c2, c0 c2, c0 c1), with the
--   matrix M(t) below,
-- and M(t) is positive semidefinite.
-- usage: peano NCFG SEED NT
def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def a1k (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(2.0*x*x + x*y + 2.0*y*y)/(2.0*s5 x y)
def a2k (x y : Float) : Float := (x-y)*(x-y)*(x*x + 3.0*x*y + y*y)/(2.0*s5 x y)

def psiDirect (r c : Array Float) : Float := Id.run do
  let mut l0 := 0.0
  let mut l1 := 0.0
  let mut m1 := 0.0
  for k in [0:3] do
    l0 := l0 + c[k]!
    l1 := l1 + c[k]!/(r[k]!*r[k]!)
    m1 := m1 + c[k]!*r[k]!
  let mut q1 := 0.0
  let mut q2 := 0.0
  for i in [0:3] do
    for j in [i+1:3] do
      q1 := q1 + c[i]!*c[j]!*a1k r[i]! r[j]!
      q2 := q2 + c[i]!*c[j]!*a2k r[i]! r[j]!/(r[i]!*r[i]!*r[j]!*r[j]!)
  return m1/(l0*Float.sqrt l0) - 1.0/Float.sqrt l1 - q1/(l0*l0*Float.sqrt l0)
    - q2/(l1*l1*Float.sqrt l1)

/-- kappa_ij(t) and theta^(ij)_km(t) for the ordered pair (i,j) with rho_i > rho_j -/
def kappaTheta (r : Array Float) (e : Array Float) (i j : Nat) : Float × (Nat → Nat → Float) :=
  let ri := r[i]!
  let rj := r[j]!
  let rr := ri/rj
  let v := e[j]!/e[i]!
  let z := rr/v
  let kk := (v*(z-1.0)*(s5 z 1.0)/(5.0*z*z))*(a2k rr 1.0 - a2k z 1.0)
  let kap := 5.0*rj*(ri-rj)*kk*e[i]!*e[i]!*e[i]!
  let mu (k : Nat) : Float := (r[k]! - rj)/(ri - rj)
  let w (k : Nat) : Float := e[j]!/e[k]!
  let th (k m : Nat) : Float :=
    1.5*v*(mu m - mu k)*(mu m - mu k) + 2.0*(w k)*(w m)*(mu m + mu k - 2.0*(mu k)*(mu m))
  (kap, th)

/-- the matrix M(t): returns #[M00, M11, M22, M01, M02, M12] (index k of W_k = product of the other
two c) -/
def mMat (r : Array Float) (t : Float) : Array Float := Id.run do
  let e : Array Float :=
    #[1.0/(1.0 + t*(r[0]!-1.0)), 1.0/(1.0 + t*(r[1]!-1.0)), 1.0/(1.0 + t*(r[2]!-1.0))]
  let et : Array Float := #[e[0]!^4, e[1]!^4, e[2]!^4]
  -- ordered pairs with rho_i > rho_j
  let ord (i j : Nat) : Nat × Nat := if r[i]! > r[j]! then (i, j) else (j, i)
  let pr (i j : Nat) : Float × (Nat → Nat → Float) :=
    let (a, b) := ord i j
    kappaTheta r e a b
  let mut diag : Array Float := #[0.0, 0.0, 0.0]
  let mut off : Array Float := #[0.0, 0.0, 0.0]   -- M01, M02, M12
  for k in [0:3] do
    let i := (k + 1) % 3
    let j := (k + 2) % 3
    let (kap, th) := pr i j
    diag := diag.set! k (2.0*kap*(th i j)*et[i]!*et[j]!)
  -- off-diagonal M_ij with third index k
  let offIdx (i j : Nat) : Nat := if i + j == 1 then 0 else if i + j == 2 then 1 else 2
  for k in [0:3] do
    let i := (k + 1) % 3
    let j := (k + 2) % 3
    let (kij, thij) := pr i j
    let (kjk, thjk) := pr j k
    let (kik, thik) := pr i k
    let val := kij*(thij k k)*et[k]!*et[k]! + 2.0*kjk*(thjk k i)*et[k]!*et[i]!
      + 2.0*kik*(thik k j)*et[k]!*et[j]!
    off := off.set! (offIdx i j) (val/2.0)
  return #[diag[0]!, diag[1]!, diag[2]!, off[0]!, off[1]!, off[2]!]

def quadW (m : Array Float) (w : Array Float) : Float :=
  m[0]!*w[0]!*w[0]! + m[1]!*w[1]!*w[1]! + m[2]!*w[2]!*w[2]!
    + 2.0*(m[3]!*w[0]!*w[1]! + m[4]!*w[0]!*w[2]! + m[5]!*w[1]!*w[2]!)

/-- smallest eigenvalue indicators of the symmetric 3x3 matrix: (min principal 2x2 minor ratio, det
ratio) -/
def psdInfo (m : Array Float) : Float × Float :=
  let a := m[0]!
  let b := m[1]!
  let c := m[2]!
  let d := m[3]!
  let e := m[4]!
  let f := m[5]!
  let m01 := (a*b - d*d)/(a*b + 1.0e-300)
  let m02 := (a*c - e*e)/(a*c + 1.0e-300)
  let m12 := (b*c - f*f)/(b*c + 1.0e-300)
  let det := a*(b*c - f*f) - d*(d*c - f*e) + e*(d*f - b*e)
  let mn := if m01 < m02 then (if m01 < m12 then m01 else m12) else (if m02 < m12 then m02 else m12)
  (mn, det/(a*b*c + 1.0e-300))

def run (args : List String) : IO Unit := do
  let nCfg := getN args 0 200
  let seed := getN args 1 1
  let nT := getN args 2 400
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 23)⟩
  let mut worstId := 0.0
  let mut worstMinor := 1.0e300
  let mut worstDet := 1.0e300
  let mut worstDiag := 1.0e300
  for cfg in [0:nCfg] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    let (u5, g5) := g4.next
    let (u6, g6) := g5.next
    g := g6
    let r : Array Float :=
      #[Float.exp (3.0*(u1-0.5)), Float.exp (3.0*(u2-0.5)), Float.exp (3.0*(u3-0.5))]
    -- positive weights for the identity check (signed ones need l_t > 0 along the segment)
    let c : Array Float := #[0.2 + u4, 0.2 + u5, 0.2 + u6]
    let w : Array Float := #[c[1]!*c[2]!, c[0]!*c[2]!, c[0]!*c[1]!]
    -- Gauss-Legendre-free: composite Simpson on [0,1]
    let mut integ := 0.0
    for it in [0:nT+1] do
      let t := it.toFloat/nT.toFloat
      let m := mMat r t
      let mut lt := 0.0
      for k in [0:3] do
        let ek := 1.0/(1.0 + t*(r[k]!-1.0))
        lt := lt + c[k]!*ek*ek
      let f := quadW m w / (lt^4 * Float.sqrt lt)
      let wt := if it == 0 || it == nT then 1.0 else if it % 2 == 1 then 4.0 else 2.0
      integ := integ + wt*f
      let (mn, dt) := psdInfo m
      if it > 0 && it < nT then
        if mn < worstMinor then worstMinor := mn
        if dt < worstDet then worstDet := dt
        let dmin := if m[0]! < m[1]! then (if m[0]! < m[2]! then m[0]! else m[2]!)
          else (if m[1]! < m[2]! then m[1]! else m[2]!)
        if dmin < worstDiag then worstDiag := dmin
    integ := integ/(3.0*nT.toFloat)
    let pd := psiDirect r c
    let rel := Float.abs (integ - pd)/(Float.abs pd + 1.0e-300)
    if rel > worstId then worstId := rel
    if cfg < 5 then IO.println <| s!"cfg {cfg}: rho={r} c={c} Psi direct={pd} integral={integ} " ++
        s!"rel.err={rel}"
  IO.println <| s!"SUMMARY cfgs={nCfg}: max rel. error of the identity={worstId}; min " ++
      s!"diag={worstDiag}; min 2x2 minor ratio={worstMinor}; min det ratio={worstDet}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Peano

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Peano in
/-- Entry point: `Peano.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
