/-! # Theorem A: the certificate identity and its sum of squares, n atoms (Lean `Float`)

`mi N NCFG SEED NQUAD`: `NCFG` random pairs of points for `N` atoms with signed weights; prints
one `SUMMARY` line with the largest gap between Ψ and the closed sum of squares (RHS1), the
largest gap to the integral form of section 3.3(iii) by quadrature on `NQUAD` nodes (RHS2, skipped
when `NQUAD = 0`), the least Ψ over the absolute scale and the number of negatives.

Claim backed: F1 of `reports/Support.txt` (Theorem A, `./mi 2 40000 1 0` ... `./mi 8 40000 7 0`,
`./mi 3 400 5 20000`, `./mi 5 400 6 20000`); rerun by the verifier (`./mi 3 40000 2 0`,
`./mi 8 40000 7 0`, claims TheoremA-source-certificate and float-end-to-end). Written by the
prover of the fifteenth session, round two (`max.XqJaaw2x`): the parts `LPLib.lean`,
`SciLib.lean`, `MIMain.lean`, concatenated by `build.sh MI mi ...` and inlined here.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/mi.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/Master.lean` and
`leanc -O2 $TMPDIR/mi.c -o $TMPDIR/mi` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Master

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
/-- scientific notation with 3 significant digits -/
def sci (x : Float) : String :=
  if x == 0.0 then "0" else
  if x != x then "NaN" else
  let ax := Float.abs x
  let e := Float.floor (Float.log10 ax)
  let mant := ax / Float.exp (e * Float.log 10.0)
  let m1000 := (Float.round (mant * 1000.0)).toUInt64.toNat
  let sgn := if x < 0.0 then "-" else ""
  let d := m1000 / 1000
  let f := m1000 % 1000
  let fs := toString f
  let pad := String.ofList (List.replicate (3 - fs.length) '0')
  let ei : Int :=
    if e < 0.0 then -(Int.ofNat ((-e).toUInt64.toNat)) else Int.ofNat (e.toUInt64.toNat)
  s!"{sgn}{d}.{pad}{fs}e{ei}"
-- MIMain.lean: test of Theorem A (the certificate identity and its sum-of-squares form) for n
--   atoms, signed weights.
-- Phi(E) = (sum_i lam_i E_i^-2)^(-1/2) on (0,inf)^n, two points E1, E2; rho_i = E2_i/E1_i, t_i =
--   1/rho_i,
-- c_i = lam_i E1_i^-2, l1 = sum c_i > 0, l2 = sum c_i t_i^2 > 0, tau = sqrt(l2/l1).
--   LHS  = grad Phi(E1).E2 - Phi(E2) - sum_{i<j} A1(rho_i,rho_j) w1_ij - sum_{i<j} A2(rho_i,rho_j)
--     w2_ij,
--          w1_ij = E1_i E1_j d_ij Phi(E1)/3 = l1^(-5/2) c_i c_j,   w2_ij = l2^(-5/2) c_i c_j t_i^2
--            t_j^2
--   RHS1 = (5/4) l1^(-5/2) tau^-5 sum_{i,j} c_i c_j (t_i - tau)(t_j - tau)
--     S33(t_i,t_j,tau)/S5(t_i,t_j)
--   RHS2 = (5/4) l1^(-5/2) tau^-5 sum_{k=0..3} tau^k (sin(pi(k+1)/5)/pi) int_0^inf s^((k+1)/5)
--     (sum_i c_i (t_i-tau) t_i^(3-k)/(s+t_i^5))^2 ds
-- usage: mi N NCFG SEED NQUAD
def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def a1k (x y : Float) : Float := x + y - 2.5*x*y*(x+y)*(x*x+y*y)/(s5 x y)
def a2k (x y : Float) : Float := 0.5 - 2.5*x*x*y*y/(s5 x y)
def powN (x : Float) (k : Nat) : Float := Id.run do
  let mut r := 1.0
  for _ in [0:k] do
    r := r*x
  return r

def s33 (t s u : Float) : Float :=
  t*t*t*s*s*s + u*t*t*s*s*(t+s) + u*u*t*s*(t*t + t*s + s*s) + u*u*u*(t*t*t + t*t*s + t*s*s + s*s*s)

def run (args : List String) : IO Unit := do
  let n := getN args 0 3
  let nCfg := getN args 1 1000
  let seed := getN args 2 1
  let nQ := getN args 3 0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 29)⟩
  let mut worst1 := 0.0
  let mut worst2 := 0.0
  let mut minL := 1.0e300
  let mut used := 0
  let mut nneg := 0
  for _ in [0:nCfg] do
    let mut e1 : Array Float := #[]
    let mut e2 : Array Float := #[]
    let mut lam : Array Float := #[]
    for _ in [0:n] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      g := g3
      e1 := e1.push (Float.exp (3.0*(u1-0.5)))
      e2 := e2.push (Float.exp (3.0*(u2-0.5)))
      lam := lam.push (2.0*u3 - 0.7)          -- signed weights
    let mut l1 := 0.0
    let mut l2 := 0.0
    let mut c : Array Float := #[]
    let mut t : Array Float := #[]
    let mut rho : Array Float := #[]
    for i in [0:n] do
      let ci := lam[i]!/(e1[i]!*e1[i]!)
      c := c.push ci
      let ti := e1[i]!/e2[i]!
      t := t.push ti
      rho := rho.push (1.0/ti)
      l1 := l1 + ci
      l2 := l2 + ci*ti*ti
    if l1 > 0.05 && l2 > 0.05 then
      used := used + 1
      let tau := Float.sqrt (l2/l1)
      -- LHS
      let mut d := 0.0
      for i in [0:n] do
        d := d + c[i]!*rho[i]!
      d := d/(l1*Float.sqrt l1) - 1.0/Float.sqrt l2
      let mut q1 := 0.0
      let mut q2 := 0.0
      for i in [0:n] do
        for j in [i+1:n] do
          q1 := q1 + a1k rho[i]! rho[j]! * c[i]!*c[j]!
          q2 := q2 + a2k rho[i]! rho[j]! * c[i]!*c[j]!*t[i]!*t[i]!*t[j]!*t[j]!
      let lhs := d - q1/(l1*l1*Float.sqrt l1) - q2/(l2*l2*Float.sqrt l2)
      -- RHS1
      let mut r1 := 0.0
      for i in [0:n] do
        for j in [0:n] do
          r1 := r1 + c[i]!*c[j]!*(t[i]!-tau)*(t[j]!-tau)*(s33 t[i]! t[j]! tau)/(s5 t[i]! t[j]!)
      let pref := 1.25/(l1*l1*Float.sqrt l1*tau^5)
      let rhs1 := pref*r1
      let mut sa := 1.0/Float.sqrt l2
      for i in [0:n] do
        sa := sa + Float.abs c[i]!*rho[i]!/(l1*Float.sqrt l1)
        for j in [i+1:n] do
          sa := sa + a1k rho[i]! rho[j]! * Float.abs (c[i]!*c[j]!)/(l1*l1*Float.sqrt l1)
            + a2k rho[i]! rho[j]! * Float.abs (c[i]!*c[j]!)*t[i]!*t[i]!*t[j]!*t[j]!
              /(l2*l2*Float.sqrt l2)
      let scale := sa
      let e1r := Float.abs (lhs - rhs1)/scale
      if e1r > worst1 then worst1 := e1r
      if lhs/scale < minL then minL := lhs/scale
      if lhs < -1.0e-10*scale then nneg := nneg + 1
      -- RHS2 by quadrature in x = log s
      if nQ > 0 then
        let mut tot := 0.0
        for k in [0:4] do
          let th := (k.toFloat + 1.0)/5.0
          let x0 := -80.0
          let x1 := 260.0
          let h := (x1 - x0)/nQ.toFloat
          let mut acc := 0.0
          for iq in [0:nQ+1] do
            let x := x0 + h*iq.toFloat
            let s := Float.exp x
            let mut sm := 0.0
            for i in [0:n] do
              sm := sm + c[i]!*(t[i]!-tau)*(powN t[i]! (3 - k))/(s + t[i]!^5)
            let f := Float.exp (x*(th + 1.0))*sm*sm
            let wt := if iq == 0 || iq == nQ then 0.5 else 1.0
            acc := acc + wt*f
          tot := tot + (powN tau k)*(Float.sin (fpi*th)/fpi)*acc*h
        let rhs2 := pref*tot
        let e2r := Float.abs (lhs - rhs2)/scale
        if e2r > worst2 then worst2 := e2r
  IO.println <| s!"SUMMARY n={n} cfgs used={used}/{nCfg}: max " ++
      s!"|LHS-RHS1|/absscale={sci worst1}, max |LHS-RHS2|/absscale={sci worst2} (nQuad={nQ}), " ++
      s!"min LHS/absscale={sci minL}, negatives={nneg}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Master

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Master in
/-- Entry point: `Master.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
