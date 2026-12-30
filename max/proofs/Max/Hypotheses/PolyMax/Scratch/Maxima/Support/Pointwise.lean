/-! # The pointwise certificate inequality, first driver (Lean `Float`, evidence only)

`pci M NCFG SEED NPAIR MODE`: `NCFG` configurations of `M` positives (mode 0 one-sided planar,
1 both sides of the line, the control, 2 wall sources), `NPAIR` random pairs each. Prints `BAD`
lines for the first violations and one `SUMMARY` line: least margin of the inequality of
Theorem 1, number of violations, pairs of K x K and (GK) failures.

Claim backed: F3 of `reports/Support.txt` (`./pci 1 300 1 2000 0`, `./pci 3 300 2 2000 0`,
`./pci 6 200 3 2000 0`, control `./pci 2 300 5 2000 1`); rerun by the verifier
(`./pci 3 300 2 2000 0`, `./pci 2 300 5 2000 1`, claim float-end-to-end). Written by the prover
of the fifteenth session, round two (`max.XqJaaw2x`): the parts `LPLib.lean`, `PCIMain.lean`,
concatenated by `build.sh PCI pci ...` and inlined here.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/pci.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/Pointwise.lean` and
`leanc -O2 $TMPDIR/pci.c -o $TMPDIR/pci` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Pointwise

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
-- PCIMain.lean: end-to-end test of the pointwise certificate inequality (PCI) on planar one-sided
--   configurations.
-- a = (-1,0), b = (1,0); positives p_k = (px_k, py_k) with py_k < 0 (mode 0), or on both sides
--   (mode 1, control),
-- or wall sources (mode 2: kernel ((x-c)^2 + y^2 + z^2)^(-1/2)).
-- u = (1/r_a, 1/r_b), E = (u_a, u_b, 1), rho_i = E_i(x2)/E_i(x1).
--   D   = P(x1) + grad_u P(x1).(u2 - u1) - P(x2)
--   w_ab = u_a u_b P_ab / 3, w_ac = -u_a (u_a P_aa + u_b P_ab)/3, w_bc = -u_b (u_a P_ab + u_b
--     P_bb)/3   (u-derivatives)
--   A1(x,y) = x + y - (5/2) x y (x^4-y^4)/(x^5-y^5),   A2(x,y) = 1/2 - (5/2) x^2 y^2
--     (x-y)/(x^5-y^5)
--   PCI:  D >= sum_{i<j} A1(rho_i,rho_j) w_ij(x1) + sum_{i<j} A2(rho_i,rho_j) w_ij(x2)
-- usage: pci M NCFG SEED NPAIR MODE
def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def a1k (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(2.0*x*x + x*y + 2.0*y*y)/(2.0*s5 x y)
def a2k (x y : Float) : Float := (x-y)*(x-y)*(x*x + 3.0*x*y + y*y)/(2.0*s5 x y)

structure Jet where
  p : Float
  ga : Float     -- dP/du_a
  gb : Float
  haa : Float    -- u-Hessian
  hab : Float
  hbb : Float
  ua : Float
  ub : Float
deriving Inhabited

/-- value, x-gradient, x-Hessian of sum q_k ((x-px)^2 + (y-py)^2 + pz^2)^(-1/2) -/
def xjet (px py pz q : FloatArray) (x y : Float) : Array Float := Id.run do
  let mut p := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  for k in [0:px.size] do
    let dx := x - px[k]!
    let dy := y - py[k]!
    let r2 := dx*dx + dy*dy + pz[k]!*pz[k]!
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    let c := q[k]!
    p := p + c/r
    gx := gx - c*dx/r3
    gy := gy - c*dy/r3
    hxx := hxx + c*(3.0*dx*dx - r2)/r5
    hxy := hxy + c*(3.0*dx*dy)/r5
    hyy := hyy + c*(3.0*dy*dy - r2)/r5
  return #[p, gx, gy, hxx, hxy, hyy]

def ujet (px py pz q : FloatArray) (x y : Float) : Jet :=
  let xj := xjet px py pz q x y
  let ax := x + 1.0
  let bx := x - 1.0
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let ra3 := ra2*ra
  let rb3 := rb2*rb
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  -- J = du/dx : rows grad u_a, grad u_b
  let j11 := -ax/ra3
  let j12 := -y/ra3
  let j21 := -bx/rb3
  let j22 := -y/rb3
  let det := j11*j22 - j12*j21
  -- grad_x P = J^T grad_u P  =>  solve
  let gx := xj[1]!
  let gy := xj[2]!
  -- J^T = [[j11, j21],[j12, j22]]
  let ga := (gx*j22 - j21*gy)/det
  let gb := (j11*gy - j12*gx)/det
  -- Hess_x u_a, u_b
  let aaxx := (3.0*ax*ax - ra2)/ra5
  let aaxy := (3.0*ax*y)/ra5
  let aayy := (3.0*y*y - ra2)/ra5
  let bbxx := (3.0*bx*bx - rb2)/rb5
  let bbxy := (3.0*bx*y)/rb5
  let bbyy := (3.0*y*y - rb2)/rb5
  let mxx := xj[3]! - ga*aaxx - gb*bbxx
  let mxy := xj[4]! - ga*aaxy - gb*bbxy
  let myy := xj[5]! - ga*aayy - gb*bbyy
  -- Hess_u = J^-T M J^-1 ; J^-1 = (1/det) [[j22, -j12],[-j21, j11]]
  let i11 := j22/det
  let i12 := -j12/det
  let i21 := -j21/det
  let i22 := j11/det
  -- (M J^-1)
  let n11 := mxx*i11 + mxy*i21
  let n12 := mxx*i12 + mxy*i22
  let n21 := mxy*i11 + myy*i21
  let n22 := mxy*i12 + myy*i22
  -- J^-T (M J^-1): J^-T = transpose of J^-1
  let haa := i11*n11 + i21*n21
  let hab := i11*n12 + i21*n22
  let hbb := i12*n12 + i22*n22
  { p := xj[0]!, ga, gb, haa, hab, hbb, ua := 1.0/ra, ub := 1.0/rb }

def run (args : List String) : IO Unit := do
  let m := getN args 0 3
  let nCfg := getN args 1 200
  let seed := getN args 2 1
  let nPair := getN args 3 2000
  let mode := getN args 4 0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 17)⟩
  let mut worst := 1.0e300
  let mut nbad := 0
  let mut tot := 0
  let mut nKK := 0
  let mut worstKK := 1.0e300
  let mut badGK := 0
  for t in [0:nCfg] do
    let mut pxl : Array Float := #[]
    let mut pyl : Array Float := #[]
    let mut pzl : Array Float := #[]
    let mut ql : Array Float := #[]
    for k in [0:m] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      let (u4, g4) := g3.next
      g := g4
      pxl := pxl.push (8.0*u1 - 4.0)
      let h := Float.exp (Float.log 10.0 * (-3.0 + 3.7*u2))
      if mode == 0 then
        pyl := pyl.push (-h)
        pzl := pzl.push 0.0
      else if mode == 1 then
        pyl := pyl.push (if k % 2 == 0 then -h else h)
        pzl := pzl.push 0.0
      else
        pyl := pyl.push 0.0
        pzl := pzl.push h
      ql := ql.push (Float.exp (Float.log 10.0 * (-2.0 + 3.0*u3 + 0.0*u4)))
    let px := FloatArray.mk pxl
    let py := FloatArray.mk pyl
    let pz := FloatArray.mk pzl
    let q := FloatArray.mk ql
    for _ in [0:nPair] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      let (u4, g4) := g3.next
      g := g4
      let x1 := 12.0*u1 - 6.0
      let y1 := Float.exp (Float.log 10.0 * (-2.5 + 3.5*u2))
      let x2 := 12.0*u3 - 6.0
      let y2 := Float.exp (Float.log 10.0 * (-2.5 + 3.5*u4))
      let j1 := ujet px py pz q x1 y1
      let j2 := ujet px py pz q x2 y2
      let d := j1.p + j1.ga*(j2.ua - j1.ua) + j1.gb*(j2.ub - j1.ub) - j2.p
      let ra := j2.ua/j1.ua
      let rb := j2.ub/j1.ub
      let rc := 1.0
      let w1ab := j1.ua*j1.ub*j1.hab/3.0
      let w1ac := -j1.ua*(j1.ua*j1.haa + j1.ub*j1.hab)/3.0
      let w1bc := -j1.ub*(j1.ua*j1.hab + j1.ub*j1.hbb)/3.0
      let w2ab := j2.ua*j2.ub*j2.hab/3.0
      let w2ac := -j2.ua*(j2.ua*j2.haa + j2.ub*j2.hab)/3.0
      let w2bc := -j2.ub*(j2.ua*j2.hab + j2.ub*j2.hbb)/3.0
      let c1 := a1k ra rb * w1ab + a1k ra rc * w1ac + a1k rb rc * w1bc
      let c2 := a2k ra rb * w2ab + a2k ra rc * w2ac + a2k rb rc * w2bc
      let scale := Float.abs d + Float.abs c1 + Float.abs c2 + 1.0e-300
      let v := (d - c1 - c2)/scale
      tot := tot + 1
      if v < worst then worst := v
      if v < -1.0e-7 then
        nbad := nbad + 1
        if nbad <= 5 then IO.println <| s!"BAD cfg {t} x1=({x1},{y1}) x2=({x2},{y2}) D={d} " ++
            s!"c1={c1} c2={c2} px={pxl} py={pyl} pz={pzl} q={ql}"
      -- both points in K (u-Hessian negative definite)?
      let k1 := j1.haa + j1.hbb < 0.0 && j1.haa*j1.hbb - j1.hab*j1.hab > 0.0
      let k2 := j2.haa + j2.hbb < 0.0 && j2.haa*j2.hbb - j2.hab*j2.hab > 0.0
      if k1 && k2 then
        nKK := nKK + 1
        let dn := d/(Float.abs j1.p + Float.abs j2.p)
        if dn < worstKK then worstKK := dn
        if d < 0.0 then badGK := badGK + 1
  IO.println <| s!"SUMMARY m={m} mode={mode} cfgs={nCfg} pairs={tot}: min " ++
      s!"(D-c1-c2)/scale={worst}, violations={nbad}; pairs in KxK={nKK}, min " ++
      s!"D/(P1+P2)={worstKK}, GK failures={badGK}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Pointwise

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Pointwise in
/-- Entry point: `Pointwise.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
