/-! # Theorem A for three atoms on a grid of real weights (Lean `Float`)

`mu0 NCFG SEED NGRID RANGE`: `NCFG` random triples of ratios ρ; for each, Ψ on a grid of
`NGRID × NGRID` real weights in `[-RANGE, RANGE]` on the plane `∑ p = 1` (where `σ > 0`), and the
slack of the triangle inequality of the square roots of the edge values of `A¹`, `A²`. Prints
`NEG` lines for the first negatives and one `SUMMARY` line.

Claim backed: F4 of `reports/Support.txt` (`./mu0 300 1 80 3.0`: Ψ ≥ 0 for n = 3 on a grid of
real weights, 300 triples). The verifier did not rerun it. Written by the prover of the fifteenth
session, round two (`max.XqJaaw2x`): the parts `LPLib.lean`, `Mu0Main.lean`, concatenated by
`build.sh Mu0 mu0 ...` and inlined here.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/mu0.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/MuZero.lean` and
`leanc -O2 $TMPDIR/mu0.c -o $TMPDIR/mu0` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.MuZero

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
-- Mu0Main.lean: test of the "mu = 0" certificate.
-- For positive rho_1..rho_3 put  S5(x,y) = x^4+x^3y+x^2y^2+xy^3+y^4,
--   A1(x,y) = (x-y)^2 (x+y)(2x^2+xy+2y^2) / (2 S5),   A2(x,y) = (x-y)^2 (x^2+3xy+y^2) / (2 S5).
-- For real weights p (sum 1) with sigma = sum p_i rho_i^-2 > 0:
--   Psi(p) = sum p_i rho_i - sigma^(-1/2) - sum_{i<j} p_i p_j A1(rho_i,rho_j)
--            - sigma^(-5/2) sum_{i<j} p_i p_j rho_i^-2 rho_j^-2 A2(rho_i,rho_j).
-- Checks: (1) are the forms with edge values A1_ij, A2_ij PSD (triangle inequality of square
--   roots);
--         (2) min of Psi over a grid of p in the plane sum p = 1 (all real p with sigma > 0).
-- usage: mu0 NCFG SEED NGRID RANGE
def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def a1 (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(2.0*x*x + x*y + 2.0*y*y)/(2.0*s5 x y)
def a2 (x y : Float) : Float := (x-y)*(x-y)*(x*x + 3.0*x*y + y*y)/(2.0*s5 x y)

def psi (r : Array Float) (p : Array Float) : Float := Id.run do
  let n := r.size
  let mut m1 := 0.0
  let mut sg := 0.0
  for i in [0:n] do
    m1 := m1 + p[i]! * r[i]!
    sg := sg + p[i]! / (r[i]! * r[i]!)
  if sg <= 0.0 then return 1.0e300
  let mut q1 := 0.0
  let mut q2 := 0.0
  for i in [0:n] do
    for j in [i+1:n] do
      q1 := q1 + p[i]! * p[j]! * a1 r[i]! r[j]!
      q2 := q2 + p[i]! * p[j]! * a2 r[i]! r[j]! / (r[i]!*r[i]!*r[j]!*r[j]!)
  return m1 - 1.0/Float.sqrt sg - q1 - q2/(sg*sg*Float.sqrt sg)

/-- slack of the triangle inequality: min over the three of (sum of two roots - third root)/sum -/
def triSlack (x y z : Float) : Float :=
  let a := Float.sqrt x
  let b := Float.sqrt y
  let c := Float.sqrt z
  let s := a + b + c
  let m1 := (a + b - c)/s
  let m2 := (b + c - a)/s
  let m3 := (c + a - b)/s
  if m1 < m2 then (if m1 < m3 then m1 else m3) else (if m2 < m3 then m2 else m3)

def run (args : List String) : IO Unit := do
  let nCfg := getN args 0 1000
  let seed := getN args 1 1
  let ng := getN args 2 60
  let rng := getF args 3 3.0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 5)⟩
  let mut worstPsi := 1.0e300
  let mut worstT1 := 1.0e300
  let mut worstT2 := 1.0e300
  let mut nneg := 0
  for t in [0:nCfg] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    g := g3
    let r : Array Float :=
      #[Float.exp (2.0*(u1-0.5)*1.6), Float.exp (2.0*(u2-0.5)*1.6), Float.exp (2.0*(u3-0.5)*1.6)]
    let t1 := triSlack (a1 r[0]! r[1]!) (a1 r[1]! r[2]!) (a1 r[2]! r[0]!)
    let t2 := triSlack (a2 r[0]! r[1]!) (a2 r[1]! r[2]!) (a2 r[2]! r[0]!)
    if t1 < worstT1 then worstT1 := t1
    if t2 < worstT2 then worstT2 := t2
    let mut mn := 1.0e300
    let mut arg : Array Float := #[]
    for i in [0:ng+1] do
      for j in [0:ng+1] do
        let pa := -rng + 2.0*rng*i.toFloat/ng.toFloat
        let pb := -rng + 2.0*rng*j.toFloat/ng.toFloat
        let p := #[pa, pb, 1.0 - pa - pb]
        let v := psi r p
        -- normalise by a quantity that vanishes to second order at the vertices
        let d0 := (pa-1.0)*(pa-1.0) + pb*pb + (1.0-pa-pb)*(1.0-pa-pb)
        let d1 := pa*pa + (pb-1.0)*(pb-1.0) + (1.0-pa-pb)*(1.0-pa-pb)
        let d2 := pa*pa + pb*pb + (pa+pb)*(pa+pb)
        let dn := d0*d1*d2/(d0*d1 + d1*d2 + d2*d0 + 1.0e-300)
        if v < 1.0e299 && dn > 1.0e-12 then
          let vv := v/dn
          if vv < mn then
            mn := vv
            arg := p
    if mn < worstPsi then worstPsi := mn
    if mn < -1.0e-9 then
      nneg := nneg + 1
      if nneg <= 10 then IO.println <| s!"NEG cfg {t}: rho={r} min Psi/dn={mn} at p={arg} " ++
          s!"tri1={t1} tri2={t2}"
  IO.println <| s!"SUMMARY cfgs={nCfg} grid={ng} range={rng}: min Psi/dn={worstPsi}, " ++
      s!"negatives={nneg}, min triangle slack A1={worstT1}, A2={worstT2}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.MuZero

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.MuZero in
/-- Entry point: `MuZero.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
