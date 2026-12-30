/-! # Verifier, attack A2 on T1: monkey points of random collinear configurations (`Float`)

`monkeyRandom M NCFG SEED N`: NCFG random configurations with a = (-1,0), b = (1,0) and M
positive charges on the line ab (positions in [-5,5], charges log-uniform over three decades).
On an N × N log grid of H+ it finds the monkey points (DF = 0, by sign changes of (f_xx, f_xy)
and Newton) with α, β > 0 and compares F between them. The `SUMMARY` line gives the histogram
of their number per configuration and the smallest relative separation of F between two.

Backs attack A2 and the collinear conjecture in `reports/AnalysisCheck.txt`, section 4.
Written by the verifier of round one (fifteenth session) as `Monkey2.lean` (parts
`SymLib.lean`, `MonkeyHead.lean`, `Monkey2Main.lean`). Compile from `proofs/` to a binary under
`$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyRandom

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
-- Monkey: collinear symmetric chain  +1 at -T, -alpha at -1, +q2 at 0, -beta at 1, +1 at T  (T >
-- 1), all on the line. For collinear sites the Hessian of f at a critical point off the line is
-- traceless (W = 0).  A point x of H+ where it vanishes for the charges F(x) (DF(x) = 0, a monkey
-- saddle of f) is where a lobe of K is born when the positives are pushed off the line.  If a
-- monkey point with xi > 0 had alpha(x) = beta(x), its mirror image would be a second monkey point
-- with the same charges: the candidate for two maxima in a far-side configuration. This program
-- lists the monkey points with xi > 0 and the sign of D = alpha - beta there. usage: monkey NT NQ N
-- TMIN(x100) TMAX(x100)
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

structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def findAll (px py q xs : FloatArray) : Array (Float × Float) := Id.run do
  let n := xs.size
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
  return found

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyRandom

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.MonkeyRandom in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let m := geti 0 3
  let nCfg := geti 1 200
  let seed := geti 2 1
  let n := geti 3 160
  let mut xs : FloatArray := FloatArray.emptyWithCapacity n
  for i in [0:n] do xs := xs.push (lerpLog 1e-2 12.0 i n)
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 5)⟩
  let mut hist : Array Nat := Array.replicate 8 0
  let mut minSep := 1e300
  for t in [0:nCfg] do
    let mut pxl : Array Float := #[]
    let mut ql : Array Float := #[]
    for _ in [0:m] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      g := g2
      let p := 10.0*u1 - 5.0
      let p := if Float.abs (p - 1.0) < 0.05 || Float.abs (p + 1.0) < 0.05 then p*1.3 else p
      pxl := pxl.push p
      ql := ql.push (Float.exp (Float.log 10.0 * (-2.0 + 3.0*u2)))
    let py := FloatArray.mk (Array.replicate m 0.0)
    let q := FloatArray.mk ql
    -- right half (xi > 0) and, by reflection, left half; alpha and beta are exchanged by the
    -- reflection
    let px := FloatArray.mk pxl
    let pxm := FloatArray.mk (pxl.map (fun v => -v))
    let mut fs : Array (Float × Float) := #[]
    for p in findAll px py q xs do
      let e := ev2 px py q p.1 p.2
      if e.al > 0.0 && e.be > 0.0 then fs := fs.push (e.al, e.be)
    for p in findAll pxm py q xs do
      let e := ev2 pxm py q p.1 p.2
      if e.al > 0.0 && e.be > 0.0 then fs := fs.push (e.be, e.al)
    hist := hist.modify (min fs.size 7) (· + 1)
    if fs.size >= 2 then
      for i in [0:fs.size] do
        for j in [i+1:fs.size] do
          let d := (Float.abs (fs[i]!.1 - fs[j]!.1) + Float.abs (fs[i]!.2 - fs[j]!.2)) /
            (fs[i]!.1 + fs[i]!.2 + fs[j]!.1 + fs[j]!.2)
          if d < minSep then minSep := d
      IO.println (s!"cfg {t}: {fs.size} monkey points with alpha, beta > 0; positions {pxl} " ++
        s!"charges {ql}; F = {fs}")
  IO.println (s!"SUMMARY m={m} configs={nCfg}: histogram of the number of monkey points with " ++
    s!"alpha, beta > 0: {hist}; min relative separation of F between two of them: " ++
    s!"{minSep}")
