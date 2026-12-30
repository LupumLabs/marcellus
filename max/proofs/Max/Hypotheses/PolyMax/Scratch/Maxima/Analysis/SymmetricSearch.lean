/-! # Verifier, attack A1 on T1: symmetric far-side configurations (Lean `Float`, evidence)

`symmetricSearch M NT NE1 NE2 NQ NX NY TMIN TMAX`: a = (-1,0), b = (1,0); positives (±T, -e₁)
with charge 1 and, for M = 3, (0, -e₂) with charge q₂; T on NT values in [TMIN/100, TMAX/100],
e₁, e₂ on NE1, NE2 log-spaced values in [10⁻³, 3], q₂ on NQ values in [10⁻², 10²]. For α = β the
potential is symmetric in ξ, so a point of K with ξ > 0 and α(x) = β(x) would give two maxima in
H+. On an NX × NY grid of the quadrant (y log-spaced from 10⁻³ to 8) it counts the points of K
with D = α - β < 0 and the neighbouring points of K with opposite signs of D. The `SUMMARY`
line gives the configurations, the grid points of K, those with D < 0 and the hits.

Backs attack A1 in `reports/AnalysisCheck.txt`, section 4. Written by the verifier of round
one (fifteenth session) as `Sym2.lean` (parts `SymLib.lean`, `SymMain.lean`). Compile from
`proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.SymmetricSearch

-- SymLib.lean: fast evaluation of the charge map F and of the Hessian of f at the charges F(x). a =
-- (-1,0), b = (1,0); positives px, py, q. (Float literals inside hot loops are compiled to calls of
-- Float.ofScientific; use top-level constants.)
def k0 : Float := 0.0
def k1 : Float := 1.0
def k3 : Float := 3.0

structure Ev where
  al : Float
  be : Float
  tr : Float
  det : Float
deriving Inhabited

partial def acc (px py q : FloatArray) (x y : Float) (k : Nat)
    (gx gy hxx hxy hyy : Float) : Ev :=
  if k < px.size then
    let dx := x - px[k]!
    let dy := y - py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    let c := q[k]!
    acc px py q x y (k+1) (gx - c * dx / r3) (gy - c * dy / r3)
      (hxx + c * (k3*dx*dx - r2) / r5) (hxy + c * (k3*dx*dy) / r5) (hyy + c * (k3*dy*dy - r2) / r5)
  else
    let ax := x + k1
    let bx := x - k1
    let ra2 := ax*ax + y*y
    let rb2 := bx*bx + y*y
    let ra := Float.sqrt ra2
    let rb := Float.sqrt rb2
    let ra3 := ra2*ra
    let rb3 := rb2*rb
    let Ax := -ax/ra3
    let Ay := -y/ra3
    let Bx := -bx/rb3
    let By := -y/rb3
    let d := Ax*By - Ay*Bx
    let al := (gx*By - gy*Bx)/d
    let be := (Ax*gy - Ay*gx)/d
    let ra5 := ra3*ra2
    let rb5 := rb3*rb2
    let hxx := hxx - al*(k3*ax*ax - ra2)/ra5 - be*(k3*bx*bx - rb2)/rb5
    let hxy := hxy - al*(k3*ax*y)/ra5 - be*(k3*bx*y)/rb5
    let hyy := hyy - al*(k3*y*y - ra2)/ra5 - be*(k3*y*y - rb2)/rb5
    { al, be, tr := hxx + hyy, det := hxx*hyy - hxy*hxy }

def ev (px py q : FloatArray) (x y : Float) : Ev := acc px py q x y 0 k0 k0 k0 k0 k0

def inK (e : Ev) : Bool := e.al > k0 && e.be > k0 && e.tr < k0 && e.det > k0

def lerpLog (lo hi : Float) (i n : Nat) : Float :=
  if n <= 1 then lo else lo * Float.exp (Float.log (hi/lo) * i.toFloat / (n.toFloat - 1.0))
def fz : Float := 0.0

-- column scan: returns updated (kPts, kNeg, hitFlag) packed; cur is the column of D values (0 when
-- not in K)
partial def col (px py q ys prev : FloatArray) (x : Float) (j : Nat) (cur : FloatArray)
    (kp kn : Nat) (hit : Bool) : FloatArray × Nat × Nat × Bool :=
  if j < ys.size then
    let e := ev px py q x ys[j]!
    if inK e then
      let d := e.al - e.be
      let h1 := j > 0 && cur[j-1]! * d < fz
      let h2 := prev.size > 0 && prev[j]! * d < fz
      col px py q ys prev x (j+1) (cur.push d) (kp+1) (if d < fz then kn+1 else kn)
        (hit || h1 || h2)
    else col px py q ys prev x (j+1) (cur.push fz) kp kn hit
  else (cur, kp, kn, hit)

def scan (px py q xs ys : FloatArray) : (Nat × Nat × Bool) := Id.run do
  let mut kPts := 0
  let mut kNeg := 0
  let mut hit := false
  let mut prev : FloatArray := FloatArray.emptyWithCapacity 0
  for i in [0:xs.size] do
    let (cur, kp, kn, h) :=
      col px py q ys prev xs[i]! 0 (FloatArray.emptyWithCapacity ys.size) 0 0 false
    kPts := kPts + kp
    kNeg := kNeg + kn
    hit := hit || h
    prev := cur
  return (kPts, kNeg, hit)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.SymmetricSearch

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.SymmetricSearch in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let m := geti 0 3
  let nT := geti 1 20
  let nE1 := geti 2 10
  let nE2 := geti 3 10
  let nQ := geti 4 10
  let nX := geti 5 100
  let nY := geti 6 80
  let tmin := (geti 7 10).toFloat / 100.0
  let tmax := (geti 8 500).toFloat / 100.0
  let mut xs : FloatArray := FloatArray.emptyWithCapacity nX
  for i in [0:nX] do xs := xs.push (6.0 * (i.toFloat + 0.5) / nX.toFloat)
  let mut ys : FloatArray := FloatArray.emptyWithCapacity nY
  for j in [0:nY] do ys := ys.push (lerpLog 1e-3 8.0 j nY)
  let mut found := 0
  let mut cfgs := 0
  let mut kPts := 0
  let mut kNeg := 0
  let nE2' := if m == 2 then 1 else nE2
  let nQ' := if m == 2 then 1 else nQ
  for iT in [0:nT] do
    let T := tmin + (tmax - tmin) * iT.toFloat / (max (nT - 1) 1).toFloat
    for iE1 in [0:nE1] do
      let e1 := lerpLog 1e-3 3.0 iE1 nE1
      for iE2 in [0:nE2'] do
        let e2 := lerpLog 1e-3 3.0 iE2 nE2'
        for iQ in [0:nQ'] do
          let q2 := lerpLog 1e-2 1e2 iQ nQ'
          cfgs := cfgs + 1
          let (px, py, q) :=
            if m == 2 then
              (FloatArray.mk #[-T, T], FloatArray.mk #[-e1, -e1], FloatArray.mk #[1.0, 1.0])
            else
              (FloatArray.mk #[-T, T, 0.0], FloatArray.mk #[-e1, -e1, -e2],
                FloatArray.mk #[1.0, 1.0, q2])
          let (kp, kn, hit) := scan px py q xs ys
          kPts := kPts + kp
          kNeg := kNeg + kn
          if hit then
            found := found + 1
            IO.println s!"HIT m={m} T={T} e1={e1} e2={e2} q2={q2} (K points {kp}, with D<0 {kn})"
          else if kn > 0 then
            IO.println (s!"NEG m={m} T={T} e1={e1} e2={e2} q2={q2}: K points {kp}, with D<0 " ++
              s!"{kn}, no adjacent sign change")
  IO.println (s!"SUMMARY m={m} configs={cfgs} gridpoints-in-K={kPts} of-which-D<0={kNeg} " ++
    s!"configs-with-hit={found}")
