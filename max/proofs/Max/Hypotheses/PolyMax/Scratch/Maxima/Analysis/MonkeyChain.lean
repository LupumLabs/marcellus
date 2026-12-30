/-! # Verifier, attack A2 on T1: monkey points of a symmetric collinear chain (Lean `Float`)

`monkeyChain NT NQ N TMIN TMAX [OFF] [THR]`: the chain +1 at -T, -α at -1, +q₂ at OFF/100,
-β at 1, +1 at T, all on one line, T on NT values in [TMIN/100, TMAX/100] and q₂ on NQ values.
For collinear sites the Hessian of f at a critical point off the line is traceless; a point of
H+ where it vanishes for the charges F(x) (DF(x) = 0, a monkey saddle) is where a lobe of K is
born when the positives leave the line. On an N × N log grid it finds the monkey points with
ξ > 0 (sign changes and Newton) and the sign of D = α - β there, printing those with
D/(α + β) < THR/100; with OFF = 0 a point with D = 0 would have a mirror twin with the same
charges. The `SUMMARY` line gives the monkey points, those with α, β > 0, the signs of D and the
smallest |D|/(α + β).

Backs attack A2 in `reports/AnalysisCheck.txt`, section 4. Written by the verifier of round
one (fifteenth session) as `Monkey.lean` (parts `SymLib.lean`, `MonkeyMain.lean`). Compile from
`proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyChain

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
structure Ev2 where
  al : Float
  be : Float
  a : Float      -- hxx
  b : Float      -- hxy
  tr : Float
deriving Inhabited

partial def acc2 (px py q : FloatArray) (x y : Float) (k : Nat)
    (gx gy hxx hxy hyy : Float) : Ev2 :=
  if k < px.size then
    let dx := x - px[k]!
    let dy := y - py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    let c := q[k]!
    acc2 px py q x y (k+1) (gx - c * dx / r3) (gy - c * dy / r3)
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
    { al, be, a := hxx, b := hxy, tr := hxx + hyy }

def ev2 (px py q : FloatArray) (x y : Float) : Ev2 := acc2 px py q x y 0 k0 k0 k0 k0 k0

-- Newton for (a, b) = 0 with finite-difference Jacobian
def newton (px py q : FloatArray) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  for _ in [0:60] do
    let e := ev2 px py q x y
    let h := 1e-6 * (1.0 + Float.sqrt (x*x + y*y))
    let ex := ev2 px py q (x+h) y
    let ey := ev2 px py q x (y+h)
    let j11 := (ex.a - e.a)/h
    let j12 := (ey.a - e.a)/h
    let j21 := (ex.b - e.b)/h
    let j22 := (ey.b - e.b)/h
    let det := j11*j22 - j12*j21
    if det == 0.0 then return none
    let dx := -(e.a*j22 - e.b*j12)/det
    let dy := -(j11*e.b - j21*e.a)/det
    -- damping
    let stp := Float.sqrt (dx*dx + dy*dy)
    let lim := 0.2 * (0.05 + y)
    let s := if stp > lim then lim/stp else 1.0
    x := x + s*dx
    y := y + s*dy
    if y <= 1e-6 || x <= 1e-6 || x > 50.0 || y > 50.0 then return none
    if stp < 1e-12 then return some (x, y)
  return none

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyChain

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyChain in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nT := geti 0 30
  let nQ := geti 1 30
  let n := geti 2 200
  let tmin := (geti 3 105).toFloat / 100.0
  let tmax := (geti 4 600).toFloat / 100.0
  let off := (geti 5 0).toFloat / 100.0
  let mut xs : FloatArray := FloatArray.emptyWithCapacity n
  for i in [0:n] do xs := xs.push (lerpLog 1e-2 8.0 i n)
  let thr := (geti 6 5).toFloat / 100.0
  let mut total := 0
  let mut posBoth := 0
  let mut dNeg := 0
  let mut dPos := 0
  let mut minRel := 1e300
  for iT in [0:nT] do
    let T := tmin + (tmax - tmin) * iT.toFloat / (max (nT - 1) 1).toFloat
    for iQ in [0:nQ] do
      let q2 := lerpLog 1e-3 1e3 iQ nQ
      let px := FloatArray.mk #[-T, T, off]
      let py := FloatArray.mk #[0.0, 0.0, 0.0]
      let q := FloatArray.mk #[1.0, 1.0, q2]
      let mut found : Array (Float × Float) := #[]
      let mut prevA : FloatArray := FloatArray.emptyWithCapacity 0
      let mut prevB : FloatArray := FloatArray.emptyWithCapacity 0
      for i in [0:n] do
        let mut curA : FloatArray := FloatArray.emptyWithCapacity n
        let mut curB : FloatArray := FloatArray.emptyWithCapacity n
        for j in [0:n] do
          let e := ev2 px py q xs[i]! xs[j]!
          curA := curA.push e.a
          curB := curB.push e.b
        if i > 0 then
          for j in [1:n] do
            let a00 := prevA[j-1]!
            let a01 := prevA[j]!
            let a10 := curA[j-1]!
            let a11 := curA[j]!
            let b00 := prevB[j-1]!
            let b01 := prevB[j]!
            let b10 := curB[j-1]!
            let b11 := curB[j]!
            let mixA := !((a00 > 0.0 && a01 > 0.0 && a10 > 0.0 && a11 > 0.0) ||
                (a00 < 0.0 && a01 < 0.0 && a10 < 0.0 && a11 < 0.0))
            let mixB := !((b00 > 0.0 && b01 > 0.0 && b10 > 0.0 && b11 > 0.0) ||
                (b00 < 0.0 && b01 < 0.0 && b10 < 0.0 && b11 < 0.0))
            if mixA && mixB then
              match newton px py q ((xs[i-1]! + xs[i]!)/2.0) ((xs[j-1]! + xs[j]!)/2.0) with
              | some (x, y) =>
                if !(found.any fun p => Float.abs (p.1 - x) + Float.abs (p.2 - y) < 1e-6) then
                  found := found.push (x, y)
              | none => pure ()
        prevA := curA
        prevB := curB
      for p in found do
        let e := ev2 px py q p.1 p.2
        total := total + 1
        if e.al > 0.0 && e.be > 0.0 then
          posBoth := posBoth + 1
          let rel := (e.al - e.be)/(e.al + e.be)
          if rel < 0.0 then dNeg := dNeg + 1 else dPos := dPos + 1
          if Float.abs rel < minRel then minRel := Float.abs rel
          if rel < thr then
            IO.println (s!"T={T} q2={q2}: monkey point x=({p.1}, {p.2}) alpha={e.al} " ++
              s!"beta={e.be} rel D={rel} trace={e.tr} res=({e.a},{e.b})")
  IO.println (s!"SUMMARY configs={nT*nQ} monkey points (xi>0, y>0) {total}; with alpha, beta > " ++
    s!"0: {posBoth}; of these D>0: {dPos}, D<0: {dNeg}; min |D|/(alpha+beta) = " ++
    s!"{minRel}")
